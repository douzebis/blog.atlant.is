# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Run a long proof for Levine's hat game as checkpointed, re-solvable cases.

Specification: docs/specs/0012-case-dispatcher.md.

A proof claims that no strategy of a model scores more than an objective
limit.  It is split into cases (choices fixed for some towers); each case is
given to the solver with a time cap, and a case that does not close within
the cap is split on one more tower.  Everything that happens is appended to
a hash-chained ledger, from which the run is resumed, reported and verified.

Commands:
  run      start or resume a proof in a run directory
  reopen   make a split case open again (to apply new settings to it)
  report   regenerate a progress report from a ledger
  verify   check a ledger: hash chain, solver logs, cover of the whole problem
  resolve  solve closed cases again, possibly with another solver or mode
"""

import argparse
import concurrent.futures
import ctypes
import dataclasses
import datetime
import fcntl
import hashlib
import heapq
import json
import os
import pathlib
import random
import re
import shutil
import signal
import subprocess
import sys
import time
from typing import Any

import hats_lp
import hats_lp_asym
from hats_cases import choice_classes

Entry = dict[str, Any]
Fixes = frozenset[tuple[int, int]]

SOURCE = pathlib.Path(__file__).resolve().parent
CASE_KINDS = ("closed", "split", "refuted")
MAX_SNAPSHOT_INTERVAL = 6 * 3600
# A case whose solver run ends abnormally this many times is set aside.
MAX_FAILURES = 2


class DispatchError(Exception):
    """A condition that stops the command with a message."""


def sha256(data: bytes | str) -> str:
    if isinstance(data, str):
        data = data.encode()
    return hashlib.sha256(data).hexdigest()


def now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def seconds_between(start: str, end: str) -> float:
    form = "%Y-%m-%dT%H:%M:%SZ"
    first = datetime.datetime.strptime(start, form)
    return (datetime.datetime.strptime(end, form) - first).total_seconds()


# ---------------------------------------------------------------- cases


def case_id(fixed: Fixes) -> str:
    """The identifier of a case: its fixed choices, sorted ("" for the root)."""
    return ",".join(f"{t}:{p}" for t, p in sorted(fixed))


def parse_case(text: str) -> Fixes:
    if text in ("", "-", "root"):
        return frozenset()
    fixed = frozenset(
        (int(tower), int(position))
        for tower, position in (item.split(":") for item in text.split(","))
    )
    if len({t for t, _ in fixed}) != len(fixed):
        raise DispatchError(f"case {text!r} fixes a tower twice")
    return fixed


def label(case: str) -> str:
    return case or "root"


def depth(case: str) -> int:
    return case.count(":")


def independent(manifest: Entry) -> bool:
    """Whether the two towers of the model can be renamed separately."""
    return manifest["writer"] == "hats_lp_asym"


def split_children(
    n: int, case: str, tower: int, separately: bool = False
) -> list[str]:
    """One child per class of equivalent positions for `tower`."""
    fixed = parse_case(case)
    return [
        case_id(fixed | {(tower, positions[0])})
        for positions in choice_classes(n, fixed, tower, separately)
    ]


# ------------------------------------------------- manifest and settings


def load_manifest(text: str) -> Entry:
    """Parse and validate a manifest (the model and the claim)."""
    manifest = json.loads(text)
    if set(manifest) != {"writer", "options", "objective_limit"}:
        raise DispatchError("manifest keys must be writer, options, objective_limit")
    options = manifest["options"]
    if manifest["writer"] == "hats_lp":
        allowed = {"n", "formulation", "cuts", "user_cuts"}
    elif manifest["writer"] == "hats_lp_asym":
        allowed = {"n", "weights"}
        # Without `weights` the writer fixes both choices for the all-white
        # tower, which the case symmetry does not respect.
        if not options.get("weights"):
            raise DispatchError("hats_lp_asym needs the weights option here")
    else:
        raise DispatchError(f"unknown writer {manifest['writer']!r}")
    if "n" not in options or not set(options) <= allowed:
        raise DispatchError(f"options for this writer: {sorted(allowed)}")
    if not isinstance(manifest["objective_limit"], str):
        raise DispatchError("objective_limit must be a string, as SCIP prints it")
    float(manifest["objective_limit"])
    return manifest


def model_towers(manifest: Entry) -> list[int]:
    """The towers whose choice a case may fix."""
    options = manifest["options"]
    n = options["n"]
    full = (1 << n) - 1
    if manifest["writer"] == "hats_lp":
        return list(range(1, full))
    return [t for t in range(1, full + 1) if t.bit_count() in options["weights"]]


def case_model(manifest: Entry, fixed: Fixes, at_least: int | None = None) -> str:
    """The model file of a case.  Depends on the manifest and the case only."""
    options = manifest["options"]
    choices = sorted(fixed)
    if manifest["writer"] == "hats_lp":
        return hats_lp.write_lp(
            options["n"],
            options.get("formulation", "weak"),
            False,
            False,
            at_least,
            list(options.get("cuts", [])),
            list(options.get("user_cuts", [])),
            choices,
        )
    if at_least is not None:
        raise DispatchError("this writer has no at-least row")
    return hats_lp_asym.write_lp(options["n"], list(options["weights"]), choices)


def default_candidates(manifest: Entry) -> list[int]:
    """Towers in the order they are split on: balanced towers first."""
    n = manifest["options"]["n"]
    return sorted(model_towers(manifest), key=lambda t: (abs(2 * t.bit_count() - n), t))


SETTINGS_DEFAULTS: Entry = {
    "solver": ["scip"],
    "solver_commands_before_read": [],
    "solver_commands": ["set display freq 1000"],
    "time_cap": 300,
    "split": {"candidates": None, "window": 1, "probe_seconds": 0, "min_depth": 0},
    "snapshot": {"interval": 3600, "directory": None},
    "alerts": {
        "open_growth_reports": 6,
        "depth": 16,
        "subtree": {"depth": 4, "cases": 20000, "open_fraction": 0.5},
        "command": None,
    },
}


def merge_defaults(given: Entry, defaults: Entry, where: str) -> Entry:
    unknown = set(given) - set(defaults)
    if unknown:
        raise DispatchError(f"unknown settings in {where}: {sorted(unknown)}")
    merged: Entry = {}
    for key, default in defaults.items():
        if isinstance(default, dict):
            merged[key] = merge_defaults(given.get(key, {}), default, f"{where}.{key}")
        else:
            merged[key] = given.get(key, default)
    return merged


def load_settings(text: str) -> Entry:
    """Parse and validate settings (how the proof is run), defaults filled in."""
    settings = merge_defaults(json.loads(text), SETTINGS_DEFAULTS, "settings")
    interval = settings["snapshot"]["interval"]
    if not 0 < interval <= MAX_SNAPSHOT_INTERVAL:
        raise DispatchError("snapshot interval must be positive, at most 6 hours")
    if settings["time_cap"] <= 0 or settings["split"]["window"] < 1:
        raise DispatchError("time_cap and split.window must be positive")
    return settings


# --------------------------------------------------------------- ledger


class LedgerError(DispatchError):
    pass


def encode(entry: Entry) -> str:
    return json.dumps(entry, sort_keys=True, separators=(",", ":"))


def read_ledger(path: pathlib.Path, repair: bool = False) -> list[tuple[Entry, str]]:
    """The entries of a ledger with their digests, after checking the chain.

    A last line without its newline was never completed, so nothing was done
    on its account; with `repair` it is cut off, otherwise it is an error.
    """
    data = path.read_bytes()
    if data and not data.endswith(b"\n"):
        if not repair:
            raise LedgerError(f"{path}: last line is incomplete")
        data = data[: data.rfind(b"\n") + 1]
        with path.open("r+b") as handle:
            handle.truncate(len(data))
            os.fsync(handle.fileno())
    entries: list[tuple[Entry, str]] = []
    previous = ""
    for number, line in enumerate(data.decode().splitlines(), 1):
        try:
            entry = json.loads(line)
        except ValueError as error:
            raise LedgerError(f"{path}: line {number} is not JSON") from error
        if encode(entry) != line:
            raise LedgerError(f"{path}: line {number} is not in canonical form")
        if entry.get("prev") != previous:
            raise LedgerError(f"{path}: hash chain broken at line {number}")
        previous = sha256(line)
        entries.append((entry, previous))
    return entries


class Ledger:
    """Append-only file of JSON lines, each holding the digest of the last."""

    def __init__(self, path: pathlib.Path, digest: str) -> None:
        self.path = path
        self.digest = digest
        created = not path.exists()
        self.handle = path.open("ab")
        if created:
            sync_directory(path.parent)

    def append(self, entry: Entry) -> Entry:
        """Write an entry and return only once it is on disk."""
        entry = dict(entry, prev=self.digest)
        entry.setdefault("time", now())
        line = encode(entry)
        self.handle.write(line.encode() + b"\n")
        self.handle.flush()
        os.fsync(self.handle.fileno())
        self.digest = sha256(line)
        return entry

    def close(self) -> None:
        self.handle.close()


def sync_directory(path: pathlib.Path) -> None:
    descriptor = os.open(path, os.O_RDONLY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


# ---------------------------------------------------------------- state


@dataclasses.dataclass(frozen=True)
class Mark:
    """What a report needs to remember of an earlier ledger position."""

    index: int
    time: str
    closed: int
    open: int


class State:
    """The proof as the ledger describes it, rebuilt entry by entry."""

    def __init__(self) -> None:
        self.manifest: Entry = {}
        self.manifest_text = ""
        self.manifest_sha = ""
        self.limit = ""
        self.n = 0
        self.settings: Entry = {}
        self.settings_entry: Entry = {}
        self.status: dict[str, Entry] = {}
        self.settings_of: dict[str, Entry] = {}
        self.attempts: dict[str, int] = {}
        self.open: set[str] = {""}
        self.refuted: list[str] = []
        self.entries = 0
        self.digest = ""
        self.time = ""
        self.start = Mark(0, "", 0, 1)
        self.marks: list[Mark] = []
        self.nodes = 0
        self.seconds = 0.0
        self.closed_events = 0

    @classmethod
    def replay(cls, entries: list[tuple[Entry, str]]) -> "State":
        state = cls()
        for entry, digest in entries:
            state.apply(entry, digest)
        return state

    def apply(self, entry: Entry, digest: str) -> None:
        kind = entry.get("kind")
        if (self.entries == 0) != (kind == "manifest"):
            raise LedgerError("the manifest must be the first entry, and only it")
        if kind == "manifest":
            if sha256(entry["text"]) != entry["sha256"]:
                raise LedgerError("manifest digest does not match its text")
            self.manifest = load_manifest(entry["text"])
            self.manifest_text = entry["text"]
            self.manifest_sha = entry["sha256"]
            self.limit = self.manifest["objective_limit"]
            self.n = self.manifest["options"]["n"]
            self.start = Mark(0, entry["time"], 0, 1)
        elif kind == "settings":
            if sha256(entry["text"]) != entry["sha256"]:
                raise LedgerError("settings digest does not match its text")
            self.settings = load_settings(entry["text"])
            self.settings_entry = entry
        elif kind in CASE_KINDS:
            case = entry["case"]
            self.status[case] = entry
            self.settings_of[case] = self.settings_entry
            self.attempts[case] = self.attempts.get(case, 0) + 1
            self.open.discard(case)
            self.nodes += entry["nodes"]
            self.seconds += entry["seconds"] + entry.get("probe_seconds", 0.0)
            if kind == "closed":
                self.closed_events += 1
            elif kind == "refuted":
                self.refuted.append(case)
            else:
                for child in entry["children"]:
                    self._reach(child)
        elif kind == "reopen":
            self._reopen(entry["case"])
        elif kind == "snapshot":
            self.marks.append(
                Mark(self.entries, entry["time"], self.closed_events, len(self.open))
            )
        else:
            raise LedgerError(f"unknown entry kind {kind!r}")
        self.entries += 1
        self.digest = digest
        self.time = entry["time"]

    def _reach(self, case: str) -> None:
        stack = [case]
        while stack:
            current = stack.pop()
            entry = self.status.get(current)
            if entry is None:
                self.open.add(current)
            elif entry["kind"] == "split":
                stack.extend(entry["children"])

    def reachable(self, case: str) -> bool:
        """Whether a case belongs to the current splitting tree."""
        fixed = parse_case(case)
        current = ""
        while current != case:
            entry = self.status.get(current)
            if entry is None or entry["kind"] != "split":
                return False
            following = [
                child for child in entry["children"] if parse_case(child) <= fixed
            ]
            if len(following) != 1:
                return False
            current = following[0]
        return True

    def _reopen(self, case: str) -> None:
        entry = self.status.get(case)
        if entry is None or entry["kind"] != "split" or not self.reachable(case):
            raise LedgerError(f"reopen of {label(case)}, which is not a split case")
        # The cases below are no longer part of the tree.  Their split
        # entries are forgotten; their closed entries stay valid and are used
        # again if a later split produces the same case.
        fixed = parse_case(case)
        below = [
            other
            for other in list(self.status) + list(self.open)
            if fixed <= parse_case(other)
        ]
        for other in below:
            self.open.discard(other)
            if self.status.get(other, {}).get("kind") == "split":
                del self.status[other]
        self.open.add(case)


# --------------------------------------------------------------- report


def survey(state: State) -> tuple[Entry, list[str]]:
    """Counts over the current splitting tree, and the alerts they raise."""
    alerts_set = state.settings.get("alerts", SETTINGS_DEFAULTS["alerts"])
    group_depth = alerts_set["subtree"]["depth"]
    by_depth: dict[int, list[int]] = {}
    branches: dict[str, list[int]] = {}
    groups: dict[str, list[int]] = {}
    column = {"closed": 0, "refuted": 0, "split": 1, "open": 2}
    stack: list[tuple[str, str | None, str | None]] = [("", None, None)]
    while stack:
        case, branch, group = stack.pop()
        level = depth(case)
        if level == 1:
            branch = case
        if level == group_depth:
            group = case
        entry = state.status.get(case)
        kind = "open" if entry is None else entry["kind"]
        by_depth.setdefault(level, [0, 0, 0])[column[kind]] += 1
        if branch is not None and kind != "split":
            branches.setdefault(branch, [0, 0])[kind == "open"] += 1
        if group is not None:
            counts = groups.setdefault(group, [0, 0])
            counts[0] += 1
            counts[1] += kind == "open"
        if entry is not None and kind == "split":
            stack.extend((child, branch, group) for child in entry["children"])

    alerts: list[str] = []
    wanted = alerts_set["open_growth_reports"]
    opens = [mark.open for mark in state.marks]
    if wanted and len(opens) > wanted:
        last = opens[-wanted - 1 :]
        if all(a < b for a, b in zip(last, last[1:])):
            alerts.append(
                f"open cases grew over the last {wanted} snapshots: {last[0]} to {last[-1]}"
            )
    deepest = max(by_depth)
    if alerts_set["depth"] and deepest >= alerts_set["depth"]:
        alerts.append(f"a case has reached depth {deepest}")
    for group, (total, still_open) in sorted(groups.items()):
        limits = alerts_set["subtree"]
        if total > limits["cases"] and still_open > limits["open_fraction"] * total:
            alerts.append(
                f"below {label(group)}: {total} cases, {still_open} of them open"
            )
    counts = {"by_depth": by_depth, "branches": branches}
    return counts, alerts


def report(state: State) -> tuple[str, list[str]]:
    """The progress report for the ledger position of `state`, and its alerts.

    Derived from the ledger alone: the same position gives the same text.
    """
    counts, alerts = survey(state)
    by_depth: dict[int, list[int]] = counts["by_depth"]
    closed = sum(row[0] for row in by_depth.values())
    split = sum(row[1] for row in by_depth.values())
    still_open = sum(row[2] for row in by_depth.values())
    lines = [
        f"== report {state.time}, ledger entries {state.entries}, digest {state.digest}",
        f"cases in the tree: {closed} closed, {split} split, {still_open} open"
        + (
            f"; REFUTED by {', '.join(map(label, state.refuted))}"
            if state.refuted
            else ""
        ),
        "depth  closed   split    open",
    ]
    for level in sorted(by_depth):
        row = by_depth[level]
        lines.append(f"{level:5d} {row[0]:7d} {row[1]:7d} {row[2]:7d}")
    lines.append(
        f"solver runs recorded: {state.nodes} nodes, {state.seconds:.0f} s"
        f" ({state.seconds / 3600:.1f} core-hours)"
    )
    earlier = [mark for mark in state.marks if mark.index < state.entries - 1]
    previous = earlier[-1] if earlier else state.start
    hours = seconds_between(previous.time, state.time) / 3600
    gained = state.closed_events - previous.closed
    rate = f"{gained / hours:.1f} per hour" if hours > 0 else "no time elapsed"
    lines.append(
        f"closed since the previous snapshot: {gained} in {hours:.2f} h ({rate})"
    )
    deepest = sorted(state.open, key=lambda case: (-depth(case), case))[:5]
    lines.append("deepest open cases: " + ("; ".join(map(label, deepest)) or "none"))
    root = state.status.get("")
    if root is not None and root["kind"] == "split":
        lines.append(f"below each child of the root's split (tower {root['tower']}):")
        for child in root["children"]:
            done, waiting = counts["branches"].get(child, [0, 0])
            lines.append(f"  {child:8s} closed {done:7d}  open {waiting:7d}")
    lines += [f"ALERT: {alert}" for alert in alerts]
    return "\n".join(lines) + "\n", alerts


# ---------------------------------------------------------- solver runs


@dataclasses.dataclass(frozen=True)
class Outcome:
    kind: str  # closed, capped, refuted or error
    status: str
    nodes: int
    seconds: float
    dual: float | None


def log_header(manifest_sha: str, case: str) -> str:
    return f"dispatcher case, manifest {manifest_sha}, fixes {case or '-'}"


def log_outcome(text: str, manifest_sha: str, case: str, limit: str) -> Outcome:
    """What a SCIP log shows for a case.

    "closed" only when the log is the one of this case, shows the manifest's
    objective limit being set, and ends with SCIP's "infeasible" status: no
    solution exceeds the limit.
    """

    def number(pattern: str) -> float | None:
        found = re.findall(pattern, text, re.MULTILINE)
        return float(found[-1]) if found else None

    statuses = re.findall(r"^SCIP Status +: (.*)$", text, re.MULTILINE)
    nodes = number(r"^Solving Nodes +: (\d+)")
    seconds = number(r"^Solving Time \(sec\) : (\S+)")
    primal = number(r"^Primal Bound +: (\S+)")
    dual = number(r"^Dual Bound +: (\S+)")

    def outcome(kind: str, status: str) -> Outcome:
        return Outcome(kind, status, int(nodes or 0), seconds or 0.0, dual)

    if text.split("\n", 1)[0] != log_header(manifest_sha, case):
        return outcome("error", "the log is not the one of this case")
    if f"\nobjective value limit set to {limit}\n" not in text:
        return outcome("error", "the objective limit was not set")
    if len(statuses) != 1:
        return outcome("error", "no solver status" if not statuses else "two statuses")
    status = statuses[0]
    if primal is not None and primal > float(limit) + 1e-6:
        return outcome("refuted", status)
    if status.startswith("problem is solved [infeasible]"):
        return outcome("closed", status)
    if status.startswith("solving was interrupted [") and "limit reached]" in status:
        return outcome("capped", status)
    return outcome("error", status)


def highs_outcome(text: str, manifest_sha: str, case: str) -> Outcome:
    """What a HiGHS log shows for a case model with an "at least" row."""
    statuses = re.findall(r"^ +Status +(.*)$", text, re.MULTILINE)
    nodes = re.findall(r"^ +Nodes +(\d+)", text, re.MULTILINE)
    seconds = re.findall(r"^ +Timing +(\S+)", text, re.MULTILINE)
    status = statuses[-1].strip() if statuses else "no solver status"
    if text.split("\n", 1)[0] != log_header(manifest_sha, case):
        kind = "error"
    elif status == "Infeasible":
        kind = "closed"
    elif status == "Optimal":
        kind = "refuted"
    elif status == "Time limit reached":
        kind = "capped"
    else:
        kind = "error"
    return Outcome(
        kind,
        status,
        int(nodes[-1]) if nodes else 0,
        float(seconds[-1]) if seconds else 0.0,
        None,
    )


def die_with_parent() -> None:
    """Have the kernel kill this process when its parent dies (Linux)."""
    ctypes.CDLL(None, use_errno=True).prctl(1, signal.SIGKILL)


def solve_case(job: Entry) -> int:
    """Worker process: write the model of a case, run the solver on it."""
    die_with_parent()
    manifest = load_manifest(job["manifest"])
    fixed = parse_case(job["case"])
    plain = case_model(manifest, fixed)
    model = pathlib.Path(job["model"])
    if job["mode"] == "highs":
        # HiGHS does not read the "User Cuts" section; those rows are
        # redundant, so the model without them has the same solutions.
        options = {k: v for k, v in manifest["options"].items() if k != "user_cuts"}
        limit = float(manifest["objective_limit"])
        model.write_text(
            case_model(dict(manifest, options=options), fixed, int(limit) + 1)
        )
        argv = job["solver"] + ["--time_limit", str(job["cap"]), str(model)]
    else:
        model.write_text(plain)
        commands = (
            job["before_read"]
            + [f"read {model}", f"set limits objective {manifest['objective_limit']}"]
            + [f"set limits time {job['cap']}"]
            + job["commands"]
            + ["optimize", "quit"]
        )
        argv = job["solver"] + [part for c in commands for part in ("-c", c)]
    with open(job["log"], "w") as handle:
        handle.write(log_header(sha256(job["manifest"]), job["case"]) + "\n")
        handle.flush()
        start = now()
        code = subprocess.run(
            argv,
            stdout=handle,
            stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
            preexec_fn=die_with_parent,
            cwd=model.parent,
            check=False,
        ).returncode
        end = now()
    model.unlink()
    result = {"model_sha256": sha256(plain), "start": start, "end": end, "code": code}
    scratch = pathlib.Path(job["result"] + ".tmp")
    scratch.write_text(json.dumps(result))
    scratch.replace(job["result"])
    return 0


def worker_command(job: Entry) -> list[str]:
    return [
        sys.executable,
        str(SOURCE / "hats_dispatch.py"),
        "solve-case",
        json.dumps(job),
    ]


# ----------------------------------------------------------- dispatcher


@dataclasses.dataclass
class Job:
    case: str
    stem: str
    cap: float
    probe_for: str | None
    process: subprocess.Popen[bytes]
    started: float
    overran: bool = False


@dataclasses.dataclass
class Finished:
    """A solver run that ended, with what a ledger entry needs of it."""

    case: str
    outcome: Outcome
    fields: Entry
    log: pathlib.Path


@dataclasses.dataclass
class Probe:
    """A capped case waiting for short runs of its possible children."""

    capped: Finished
    towers: dict[int, list[str]]
    waiting: set[str]
    results: dict[str, Finished | None] = dataclasses.field(default_factory=dict)


class Dispatcher:
    def __init__(
        self,
        directory: pathlib.Path,
        ledger: Ledger,
        state: State,
        jobs: int,
        only: Fixes | None = None,
        announce: bool = True,
    ) -> None:
        self.directory = directory
        self.ledger = ledger
        self.state = state
        self.jobs = jobs
        self.only = only
        self.announce = announce
        self.settings = state.settings
        self.candidates: list[int] = self.settings["split"][
            "candidates"
        ] or default_candidates(state.manifest)
        unknown = set(self.candidates) - set(model_towers(state.manifest))
        if unknown:
            raise DispatchError(
                f"split candidates outside the model: {sorted(unknown)}"
            )
        self.work = directory / "work"
        self.logs = directory / "logs"
        self.control = directory / "control.json"
        self.control_seen: tuple[float, Any] = (0.0, None)
        target = self.settings["snapshot"]["directory"]
        self.snapshots = pathlib.Path(target) if target else directory / "snapshots"
        self.queue: list[tuple[int, str]] = []
        self.probe_queue: list[tuple[str, str]] = []
        self.probes: dict[str, Probe] = {}
        self.running: list[Job] = []
        self.failures: dict[str, int] = {}
        self.held: set[str] = set()
        self.stop: str | None = None
        self.report_wanted = False

    # -- small helpers

    def say(self, text: str) -> None:
        if self.announce:
            print(f"{now()} {text}", flush=True)

    def record(self, entry: Entry) -> Entry:
        """Append to the ledger (on disk before returning), then act on it."""
        written = self.ledger.append(entry)
        self.state.apply(written, self.ledger.digest)
        return written

    def push(self, case: str) -> None:
        heapq.heappush(self.queue, (-depth(case), case))

    def stem(self, case: str) -> str:
        return f"{sha256(case)[:16]}-{self.state.attempts.get(case, 0)}"

    def log_path(self, stem: str) -> pathlib.Path:
        return self.logs / stem[:2] / f"{stem}.log"

    # -- starting and reaping solver runs

    def start(self, case: str, cap: float, probe_for: str | None) -> None:
        stem = self.stem(case) + ("-probe" if probe_for is not None else "")
        log = self.log_path(stem)
        log.parent.mkdir(parents=True, exist_ok=True)
        job = {
            "manifest": self.state.manifest_text,
            "case": case,
            "mode": "scip",
            "solver": self.settings["solver"],
            "before_read": self.settings["solver_commands_before_read"],
            "commands": self.settings["solver_commands"],
            "cap": cap,
            "model": str(self.work / f"{stem}.lp"),
            "log": str(log),
            "result": str(self.work / f"{stem}.json"),
        }
        process = subprocess.Popen(
            worker_command(job),
            stdin=subprocess.DEVNULL,
            start_new_session=True,
            preexec_fn=die_with_parent,
        )
        self.running.append(Job(case, stem, cap, probe_for, process, time.monotonic()))

    def kill(self, job: Job) -> None:
        try:
            os.killpg(job.process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    def finished(self, job: Job) -> Finished:
        log = self.log_path(job.stem)
        result_path = self.work / f"{job.stem}.json"
        text = log.read_text(errors="replace") if log.exists() else ""
        outcome = log_outcome(text, self.state.manifest_sha, job.case, self.state.limit)
        result: Entry = {}
        if result_path.exists():
            result = json.loads(result_path.read_text())
            result_path.unlink()
        elif outcome.kind != "error":
            outcome = dataclasses.replace(
                outcome, kind="error", status="no result file"
            )
        (self.work / f"{job.stem}.lp").unlink(missing_ok=True)
        if job.overran and outcome.kind == "error":
            # The solver overran its cap and was killed: same as a capped run.
            status = (
                f"killed by the dispatcher after {time.monotonic() - job.started:.0f} s"
            )
            outcome = Outcome("capped", status, outcome.nodes, job.cap, outcome.dual)
            result = {"model_sha256": "", "start": "", "end": now()}
        fields = {
            "case": job.case,
            "outcome": outcome.status,
            "nodes": outcome.nodes,
            "seconds": outcome.seconds,
            "start": result.get("start", ""),
            "end": result.get("end", ""),
            "model_sha256": result.get("model_sha256", ""),
            "log_sha256": sha256(text),
            "log": str(log.relative_to(self.directory)),
        }
        return Finished(job.case, outcome, fields, log)

    def reap(self) -> None:
        for job in list(self.running):
            if job.process.poll() is None:
                if (
                    not job.overran
                    and time.monotonic() - job.started > 1.5 * job.cap + 120
                ):
                    job.overran = True
                    self.kill(job)
                continue
            self.running.remove(job)
            done = self.finished(job)
            if self.stop == "kill":
                done.log.unlink(missing_ok=True)
                continue
            if job.probe_for is not None:
                self.probe_result(job.probe_for, done)
            else:
                self.case_result(done)

    def case_result(self, done: Finished) -> None:
        kind = done.outcome.kind
        if kind == "closed":
            self.record(dict(done.fields, kind="closed"))
        elif kind == "refuted":
            self.refute(done)
        elif kind == "capped":
            self.begin_split(done)
        else:
            self.failure(done)

    def refute(self, done: Finished) -> None:
        self.record(dict(done.fields, kind="refuted"))
        self.say(f"REFUTED: a solution above the limit in case {label(done.case)}")
        self.stop = "kill"

    def failure(self, done: Finished) -> None:
        case = done.case
        self.failures[case] = self.failures.get(case, 0) + 1
        failed = self.directory / "failed"
        failed.mkdir(exist_ok=True)
        if done.log.exists():
            done.log.replace(failed / f"{done.log.stem}-{self.failures[case]}.log")
        self.say(f"abnormal solver run for {label(case)}: {done.outcome.status}")
        if self.failures[case] < MAX_FAILURES:
            self.push(case)
        else:
            self.hold(case, f"{MAX_FAILURES} abnormal runs")

    def hold(self, case: str, reason: str) -> None:
        """Set a case aside: it stays open and is not run again by this process."""
        self.held.add(case)
        self.say(f"case {label(case)} set aside: {reason}")

    # -- splitting

    def begin_split(self, done: Finished) -> None:
        fixed_towers = {t for t, _ in parse_case(done.case)}
        split = self.settings["split"]
        towers = [t for t in self.candidates if t not in fixed_towers][
            : split["window"]
        ]
        if not towers:
            self.hold(done.case, "capped with no tower left to split on")
            return
        if len(towers) == 1 or split["probe_seconds"] <= 0:
            self.finish_split(done, towers[0], {}, 0.0)
            return
        probe = Probe(
            done,
            {
                t: split_children(
                    self.state.n, done.case, t, independent(self.state.manifest)
                )
                for t in towers
            },
            set(),
        )
        for group in probe.towers.values():
            for child in group:
                known = self.state.status.get(child)
                if known is not None and known["kind"] == "closed":
                    probe.results[child] = None  # closed earlier: nothing to run
                else:
                    probe.waiting.add(child)
                    self.probe_queue.append((done.case, child))
        self.probes[done.case] = probe
        if not probe.waiting:
            self.choose_split(done.case)

    def probe_result(self, case: str, done: Finished) -> None:
        probe = self.probes[case]
        probe.results[done.case] = done
        probe.waiting.discard(done.case)
        if done.outcome.kind == "refuted":
            self.refute(done)
        elif not probe.waiting:
            self.choose_split(case)

    def choose_split(self, case: str) -> None:
        """Take the tower whose children the probes left closest to the limit."""
        probe = self.probes.pop(case)
        limit = float(self.state.limit)

        def excess(child: str) -> float:
            result = probe.results[child]
            if result is None or result.outcome.kind == "closed":
                return 0.0
            dual = result.outcome.dual
            if result.outcome.kind != "capped" or dual is None:
                return float(1 << self.state.n) ** 2
            return max(0.0, dual - limit)

        tower = min(probe.towers, key=lambda t: sum(map(excess, probe.towers[t])))
        runs = [result for result in probe.results.values() if result is not None]
        spent = sum(result.outcome.seconds for result in runs)
        self.finish_split(probe.capped, tower, probe.results, spent)
        for result in runs:
            if result.log.exists():
                result.log.unlink()

    def split_unsolved(self, case: str) -> None:
        """Split a case without running it (settings: split.min_depth).
        Splitting needs no evidence, so this entry has no log."""
        fixed_towers = {t for t, _ in parse_case(case)}
        towers = [t for t in self.candidates if t not in fixed_towers]
        if not towers:
            self.hold(case, "no tower left to split on")
            return
        fields = {
            "case": case,
            "outcome": "not run: depth below split.min_depth",
            "nodes": 0,
            "seconds": 0.0,
            "start": "",
            "end": now(),
            "model_sha256": "",
            "log_sha256": "",
            "log": "",
        }
        self.finish_split(
            Finished(case, Outcome("capped", "", 0, 0.0, None), fields, self.work),
            towers[0],
            {},
            0.0,
        )

    def finish_split(
        self,
        done: Finished,
        tower: int,
        probed: dict[str, Finished | None],
        probe_seconds: float,
    ) -> None:
        children = split_children(
            self.state.n, done.case, tower, independent(self.state.manifest)
        )
        entry = dict(done.fields, kind="split", tower=tower, children=children)
        if probe_seconds:
            entry["probe_seconds"] = probe_seconds
        self.record(entry)
        for child in children:
            result = probed.get(child)
            if result is not None and result.outcome.kind == "closed":
                # A probe closed this child: keep its log as the case's log.
                kept = self.log_path(self.stem(child))
                result.log.replace(kept)
                fields = dict(result.fields, log=str(kept.relative_to(self.directory)))
                self.record(dict(fields, kind="closed"))
            elif child in self.state.open:
                self.push(child)

    # -- control, snapshots, reports

    def read_control(self) -> None:
        try:
            stamp = self.control.stat().st_mtime
            if stamp == self.control_seen[0]:
                return
            control = json.loads(self.control.read_text())
        except (OSError, ValueError):
            return
        jobs = control.get("jobs")
        if isinstance(jobs, int) and jobs >= 0 and jobs != self.jobs:
            self.say(f"jobs: {self.jobs} -> {jobs}")
            self.jobs = jobs
        if control.get("stop") in ("wait", "kill") and self.stop != "kill":
            self.stop = control["stop"]
        if control.get("report") != self.control_seen[1] and self.control_seen[0]:
            self.report_wanted = True
        self.control_seen = (stamp, control.get("report"))

    def on_signal(self, number: int, _frame: object) -> None:
        if number == signal.SIGUSR1:
            self.report_wanted = True
        else:
            self.stop = "kill" if self.stop is not None else "wait"

    def write_report(self) -> None:
        text, alerts = report(self.state)
        with (self.directory / "report.txt").open("a") as handle:
            handle.write(text + "\n")
        command = self.settings["alerts"]["command"]
        for alert in alerts:
            self.say(f"ALERT: {alert}")
            if command:
                subprocess.run(
                    command,
                    shell=True,
                    env=dict(os.environ, HATS_ALERT=alert),
                    stdin=subprocess.DEVNULL,
                    timeout=60,
                    check=False,
                )

    def snapshot(self) -> None:
        self.record({"kind": "snapshot"})
        self.snapshots.mkdir(parents=True, exist_ok=True)
        scratch = self.snapshots / "ledger.jsonl.tmp"
        shutil.copyfile(self.ledger.path, scratch)
        with scratch.open("rb") as handle:
            os.fsync(handle.fileno())
        scratch.replace(self.snapshots / "ledger.jsonl")
        with (self.snapshots / "digests.txt").open("a") as handle:
            handle.write(
                f"{self.state.time} {self.state.entries} {self.state.digest}\n"
            )
        sync_directory(self.snapshots)
        self.write_report()
        self.say(
            f"snapshot: {self.state.entries} entries, {len(self.state.open)} open cases,"
            f" digest to sign {self.state.digest}"
        )

    # -- main loop

    def run(self) -> int:
        shutil.rmtree(self.work, ignore_errors=True)
        self.work.mkdir(parents=True)
        self.control.write_text(json.dumps({"jobs": self.jobs, "stop": None}) + "\n")
        for case in self.state.open:
            self.push(case)
        for number in (signal.SIGINT, signal.SIGTERM, signal.SIGUSR1):
            signal.signal(number, self.on_signal)
        interval = self.settings["snapshot"]["interval"]
        next_snapshot = time.monotonic() + interval
        self.say(f"{len(self.state.open)} open cases, {self.jobs} jobs")
        if self.state.refuted:
            self.say("the claim is refuted in this ledger; nothing to run")
            return 2
        while True:
            self.read_control()
            self.reap()
            if self.stop == "kill":
                for job in self.running:
                    self.kill(job)
                for job in self.running:
                    job.process.wait()
                self.reap()
                break
            if self.stop is None:
                self.fill()
            if not self.running and (
                self.stop is not None or not (self.queue or self.probe_queue)
            ):
                break
            if self.report_wanted:
                self.report_wanted = False
                self.write_report()
            if time.monotonic() >= next_snapshot:
                self.snapshot()
                next_snapshot = time.monotonic() + interval
            time.sleep(0.05 if self.running else 0.01)
        self.snapshot()
        if self.state.refuted:
            return 2
        if not self.state.open:
            self.say("all cases are closed; run the verify command on the ledger")
            return 0
        if self.held and self.stop is None:
            self.say(f"{len(self.held)} cases set aside; see the messages above")
            return 3
        self.say(f"stopped with {len(self.state.open)} open cases")
        return 0

    def fill(self) -> None:
        probe_cap = self.settings["split"]["probe_seconds"]
        while len(self.running) < self.jobs:
            if self.probe_queue:
                case, child = self.probe_queue.pop(0)
                self.start(child, probe_cap, case)
            elif self.queue:
                _, case = heapq.heappop(self.queue)
                if case not in self.state.open or case in self.held:
                    continue
                fixed = parse_case(case)
                if self.only is not None and not (
                    fixed <= self.only or self.only <= fixed
                ):
                    continue  # outside the region asked for: stays open
                if depth(case) < self.settings["split"]["min_depth"]:
                    self.split_unsolved(case)
                else:
                    self.start(case, self.settings["time_cap"], None)
            else:
                break


# ------------------------------------------------------------- commands


def source_revision() -> tuple[str, bool]:
    """The commit of the source tree and whether tracked files differ from it."""

    def git(*arguments: str) -> str:
        return subprocess.run(
            ["git", "-C", str(SOURCE), *arguments],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()

    return git("rev-parse", "HEAD"), bool(git("status", "--porcelain", "-uno"))


def environment(settings: Entry) -> Entry:
    """What the settings entry records besides the settings file."""
    revision, dirty = source_revision()
    pinned = None
    for parent in [SOURCE, *SOURCE.parents]:
        # The nixpkgs pin of the shell: next to the programs, or the one of
        # the repository that holds them.
        for name in ("default.nix", "nix/nixpkgs.nix"):
            if pinned is None and (parent / name).is_file():
                pinned = re.search(
                    r"nixpkgs/archive/([0-9a-f]+)\.tar", (parent / name).read_text()
                )
        if pinned is not None or (parent / ".git").exists():
            break
    version = subprocess.run(
        settings["solver"] + ["--version"], capture_output=True, text=True, check=False
    ).stdout.split("\n", 1)[0]
    return {
        "revision": revision,
        "dirty": dirty,
        "nixpkgs": pinned.group(1) if pinned else "",
        "solver_version": version,
    }


def lock(directory: pathlib.Path) -> int:
    descriptor = os.open(directory / "lock", os.O_CREAT | os.O_RDWR)
    try:
        fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError as error:
        raise DispatchError(f"{directory} is in use by another dispatcher") from error
    return descriptor


def open_run(directory: pathlib.Path) -> tuple[Ledger, State]:
    path = directory / "ledger.jsonl"
    entries = read_ledger(path, repair=True) if path.exists() else []
    state = State.replay(entries)
    return Ledger(path, state.digest), state


def command_run(args: argparse.Namespace) -> int:
    directory = pathlib.Path(args.dir).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    held = lock(directory)
    ledger, state = open_run(directory)

    def record(entry: Entry) -> None:
        state.apply(ledger.append(entry), ledger.digest)

    if args.manifest:
        text = pathlib.Path(args.manifest).read_text()
        load_manifest(text)
        if state.entries == 0:
            record({"kind": "manifest", "text": text, "sha256": sha256(text)})
        elif sha256(text) != state.manifest_sha:
            raise DispatchError(
                "this run directory holds a proof with another manifest"
            )
    elif state.entries == 0:
        raise DispatchError("a new run needs --manifest")

    if args.settings:
        text = pathlib.Path(args.settings).read_text()
    elif state.settings_entry:
        text = state.settings_entry["text"]
    else:
        raise DispatchError("a new run needs --settings")
    proposed = dict(
        environment(load_settings(text)),
        kind="settings",
        text=text,
        sha256=sha256(text),
    )
    if proposed["dirty"] and not args.allow_dirty:
        raise DispatchError(
            "tracked files have uncommitted changes; commit them (or pass"
            " --allow-dirty, which the ledger records)"
        )
    recorded = {key: state.settings_entry.get(key) for key in proposed}
    if recorded != proposed:
        record(proposed)

    only = parse_case(args.only) if args.only is not None else None
    code = Dispatcher(directory, ledger, state, args.jobs, only).run()
    os.close(held)
    return code


def command_reopen(args: argparse.Namespace) -> int:
    directory = pathlib.Path(args.dir).resolve()
    held = lock(directory)
    ledger, state = open_run(directory)
    case = case_id(parse_case(args.case))
    entry = state.status.get(case)
    if entry is None or entry["kind"] != "split" or not state.reachable(case):
        raise DispatchError(f"{label(case)} is not a split case of the current tree")
    state.apply(ledger.append({"kind": "reopen", "case": case}), ledger.digest)
    print(f"reopened {label(case)}; {len(state.open)} open cases")
    os.close(held)
    return 0


def command_report(args: argparse.Namespace) -> int:
    entries = read_ledger(pathlib.Path(args.ledger))
    if args.at is not None:
        entries = entries[: args.at]
    text, _ = report(State.replay(entries))
    sys.stdout.write(text)
    return 0


def covered(state: State, case: str, used: set[str]) -> bool:
    """Whether every strategy of a case lies in a closed case of the tree, up
    to renaming of the positions.  The children of a split are computed
    again here, not taken from the ledger."""
    entry = state.status.get(case)
    if entry is None:
        return False
    if entry["kind"] == "closed":
        used.add(case)
        return True
    if entry["kind"] != "split":
        return False
    fixed = parse_case(case)
    tower = entry["tower"]
    if tower not in model_towers(state.manifest) or tower in {t for t, _ in fixed}:
        return False
    return all(
        any(covered(state, case_id(fixed | {(tower, p)}), used) for p in positions)
        for positions in choice_classes(
            state.n, fixed, tower, independent(state.manifest)
        )
    )


def command_verify(args: argparse.Namespace) -> int:
    path = pathlib.Path(args.ledger)
    entries = read_ledger(path)
    state = State.replay(entries)
    print(f"hash chain: {len(entries)} entries, last digest {state.digest}")
    print(f"manifest {state.manifest_sha}, objective limit {state.limit}")
    base = pathlib.Path(args.logs) if args.logs else path.parent
    problems = 0
    checked = 0
    expected = {"closed": "closed", "split": "capped", "refuted": "refuted"}
    for entry, _ in entries:
        kind = entry["kind"]
        if kind not in CASE_KINDS or args.without_logs:
            continue
        if kind == "split" and (
            not entry["log"] or entry["outcome"].startswith("killed by the dispatcher")
        ):
            continue  # splitting needs no evidence; there is no complete log
        log = base / entry["log"]
        text = log.read_text(errors="replace") if log.exists() else None
        if text is None:
            problem = "log missing"
        elif sha256(text) != entry["log_sha256"]:
            problem = "log digest differs"
        else:
            shown = log_outcome(text, state.manifest_sha, entry["case"], state.limit)
            problem = "" if shown.kind == expected[kind] else f"log shows {shown.kind}"
        checked += 1
        if problem:
            problems += 1
            print(f"{label(entry['case'])} ({kind}): {problem}")
    if args.without_logs:
        print("solver logs: not checked")
    else:
        print(f"solver logs: {checked} checked, {problems} problems")
    used: set[str] = set()
    complete = covered(state, "", used)
    print(f"cover: {len(used)} closed cases needed, {len(state.open)} cases open")
    if state.refuted:
        print(f"REFUTED by {', '.join(map(label, state.refuted))}")
        return 2
    if args.again:
        # Results of `resolve`: every closed case of the cover must have
        # been closed again, in the given mode, from the recorded model.
        again: set[str] = set()
        for text in pathlib.Path(args.again).read_text().splitlines():
            line = json.loads(text)
            entry = state.status.get(line["case"])
            if (
                entry is not None
                and line.get("mode") == args.mode
                and line.get("outcome") == "closed"
                and line.get("model_sha256") == entry["model_sha256"]
            ):
                again.add(line["case"])
        missing = sorted(used - again)
        for case in missing[:20]:
            print(f"{label(case)}: not closed again in mode {args.mode}")
        print(
            f"closed again in mode {args.mode}: {len(used & again)} of the"
            f" {len(used)} closed cases of the cover"
        )
        problems += len(missing)
    verdict = complete and not problems
    print("COMPLETE" if verdict else "INCOMPLETE")
    return 0 if verdict else 1


def command_resolve(args: argparse.Namespace) -> int:
    directory = pathlib.Path(args.dir).resolve()
    entries = read_ledger(directory / "ledger.jsonl")
    state = State.replay(entries)
    closed = sorted(c for c, e in state.status.items() if e["kind"] == "closed")
    if args.case:
        cases = [case_id(parse_case(text)) for text in args.case]
        missing = [label(case) for case in cases if case not in closed]
        if missing:
            raise DispatchError(f"not closed cases: {missing}")
    elif args.all:
        cases = closed
    else:
        cases = random.Random(args.seed).sample(closed, min(args.sample, len(closed)))
    out = directory / "resolve"
    out.mkdir(exist_ok=True)
    # Cases that an earlier call already closed again in this mode are not
    # solved a third time, so an interrupted pass can be continued.
    record = directory / "resolve.jsonl"
    before: set[str] = set()
    if record.exists():
        for text in record.read_text().splitlines():
            if not text.strip():
                continue
            try:
                line = json.loads(text)
            except json.JSONDecodeError:
                continue  # A line cut short by an interruption.
            if (
                line.get("mode") == args.mode
                and line.get("outcome") == "closed"
                and line.get("same_model")
                and line.get("model_sha256")
                == state.status.get(line["case"], {}).get("model_sha256")
            ):
                before.add(line["case"])
    recorded = [case for case in cases if case in before]
    extra: list[str] = args.command or []
    todo = [case for case in cases if case not in before]

    def solve(case: str) -> Entry:
        settings = load_settings(state.settings_of[case]["text"])
        stem = f"{sha256(case)[:16]}-{args.mode}"
        if extra:
            # Other solver commands: the log of an earlier attempt is kept.
            stem += "-" + sha256(json.dumps(extra))[:8]
        job = {
            "manifest": state.manifest_text,
            "case": case,
            "mode": "highs" if args.mode == "highs" else "scip",
            "solver": ["highs"] if args.mode == "highs" else settings["solver"],
            "before_read": settings["solver_commands_before_read"],
            "commands": settings["solver_commands"],
            "cap": args.cap,
            "model": str(out / f"{stem}.lp"),
            "log": str(out / f"{stem}.log"),
            "result": str(out / f"{stem}.json"),
        }
        if args.mode == "exact":
            # Exact mode crashes in conflict analysis (README.md, "Exact mode").
            job["before_read"] = ["set exact enable TRUE", "set conflict enable FALSE"]
        job["commands"] = job["commands"] + extra
        if args.solver:
            job["solver"] = args.solver.split()
        subprocess.run(worker_command(job), stdin=subprocess.DEVNULL, check=False)
        text = pathlib.Path(job["log"]).read_text(errors="replace")
        if args.mode == "highs":
            shown = highs_outcome(text, state.manifest_sha, case)
        else:
            shown = log_outcome(text, state.manifest_sha, case, state.limit)
        result_path = pathlib.Path(job["result"])
        result = json.loads(result_path.read_text()) if result_path.exists() else {}
        return {
            "case": case,
            "mode": args.mode,
            "outcome": shown.kind,
            "status": shown.status,
            "nodes": shown.nodes,
            "seconds": shown.seconds,
            "same_model": result.get("model_sha256")
            == state.status[case]["model_sha256"],
            "model_sha256": result.get("model_sha256"),
            "extra_commands": extra,
            "log": job["log"],
        }

    agree = len(recorded)
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        with record.open("a") as handle:
            if record.stat().st_size and not record.read_text().endswith("\n"):
                handle.write("\n")
            pending = [pool.submit(solve, case) for case in todo]
            for future in concurrent.futures.as_completed(pending):
                line = future.result()
                handle.write(json.dumps(line, sort_keys=True) + "\n")
                handle.flush()
                os.fsync(handle.fileno())
                good = line["outcome"] == "closed" and line["same_model"]
                agree += good
                print(
                    f"{'agrees  ' if good else 'DIFFERS '} {label(line['case'])}:"
                    f" {line['outcome']} ({line['status']}), {line['nodes']} nodes,"
                    f" {line['seconds']} s, same model: {line['same_model']}",
                    flush=True,
                )
    print(
        f"{agree} of {len(cases)} cases closed again from the same model"
        f" ({len(recorded)} of them recorded by an earlier call)"
    )
    return 0 if agree == len(cases) else 1


def main() -> int:
    if len(sys.argv) == 3 and sys.argv[1] == "solve-case":
        return solve_case(json.loads(sys.argv[2]))
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    commands = parser.add_subparsers(dest="command", required=True)

    run = commands.add_parser("run", help="start or resume a proof")
    run.add_argument("--dir", required=True, help="run directory")
    run.add_argument("--manifest", help="manifest file (needed for a new run)")
    run.add_argument("--settings", help="settings file (new run, or to change them)")
    run.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    run.add_argument(
        "--only",
        metavar="CASE",
        help="run only the cases above and below this one; the others stay open",
    )
    run.add_argument(
        "--allow-dirty",
        action="store_true",
        help="start although tracked files have uncommitted changes",
    )
    run.set_defaults(function=command_run)

    reopen = commands.add_parser("reopen", help="make a split case open again")
    reopen.add_argument("--dir", required=True)
    reopen.add_argument("case", help='case identifier, like "7:3,11:3", or "root"')
    reopen.set_defaults(function=command_reopen)

    again = commands.add_parser("report", help="regenerate a progress report")
    again.add_argument("ledger")
    again.add_argument("--at", type=int, help="ledger position (number of entries)")
    again.set_defaults(function=command_report)

    verify = commands.add_parser("verify", help="check a ledger and its logs")
    verify.add_argument("ledger")
    verify.add_argument("--logs", help="run directory holding the logs")
    verify.add_argument(
        "--without-logs",
        action="store_true",
        help="check the hash chain and the cover only",
    )
    verify.add_argument("--again", help="a results file of the resolve command")
    verify.add_argument(
        "--mode",
        choices=["scip", "exact", "highs"],
        default="exact",
        help="the mode that the results of --again must have (default: exact)",
    )
    verify.set_defaults(function=command_verify)

    resolve = commands.add_parser("resolve", help="solve closed cases again")
    resolve.add_argument("--dir", required=True)
    resolve.add_argument("--case", action="append", help="a case to solve again")
    resolve.add_argument(
        "--sample", type=int, default=10, help="size of a random sample"
    )
    resolve.add_argument("--all", action="store_true", help="every closed case")
    resolve.add_argument("--seed", type=int, default=0)
    resolve.add_argument("--mode", choices=["scip", "exact", "highs"], default="scip")
    resolve.add_argument("--solver", help="solver command replacing the recorded one")
    resolve.add_argument("--cap", type=float, default=3600, help="time limit per case")
    resolve.add_argument(
        "--command",
        action="append",
        help="one more solver command before optimize (scip and exact modes)",
    )
    resolve.add_argument("--jobs", type=int, default=1)
    resolve.set_defaults(function=command_resolve)

    args = parser.parse_args()
    try:
        return args.function(args)
    except DispatchError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
