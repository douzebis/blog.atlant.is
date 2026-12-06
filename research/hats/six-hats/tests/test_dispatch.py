# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Tests of the case dispatcher (docs/specs/0012-case-dispatcher.md).

Each invariant of docs/invariants has its regression test here, named in
the invariant's file.  The solver is replaced by tests/fake_scip.py except
in the test that needs SCIP itself.

Run with: python -m unittest discover -s tests
"""

import itertools
import json
import os
import pathlib
import random
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))

import hats_dispatch as hd  # noqa: E402
from hats_cases import choice_classes, rename  # noqa: E402

DISPATCH = [sys.executable, str(REPO / "hats_dispatch.py")]
FAKE = [sys.executable, str(REPO / "tests" / "fake_scip.py")]
MANIFEST = {
    "writer": "hats_lp",
    "options": {"n": 4, "cuts": ["weight"]},
    "objective_limit": "89.5",
}


def fake_settings(mode: str = "plain", depth: int = 3, delay: float = 0.0, **more):
    settings = {"solver": FAKE + [mode, str(depth), str(delay)], "time_cap": 30}
    settings.update(more)
    return settings


class RunDirectory(unittest.TestCase):
    """A temporary run directory and helpers to drive the dispatcher."""

    def setUp(self) -> None:
        self.base = pathlib.Path(tempfile.mkdtemp(prefix="hats-dispatch-test-"))
        self.addCleanup(shutil.rmtree, self.base, ignore_errors=True)
        self.run_dir = self.base / "run"
        self.ledger = self.run_dir / "ledger.jsonl"
        self.write("manifest.json", MANIFEST)

    def write(self, name: str, content: object) -> pathlib.Path:
        path = self.base / name
        path.write_text(json.dumps(content))
        return path

    def arguments(self, settings: object, jobs: int) -> list[str]:
        return DISPATCH + [
            "run",
            "--dir",
            str(self.run_dir),
            "--manifest",
            str(self.base / "manifest.json"),
            "--settings",
            str(self.write("settings.json", settings)),
            "--jobs",
            str(jobs),
            "--allow-dirty",
        ]

    def dispatch(self, settings: object, jobs: int = 4, **environment: str):
        return subprocess.run(
            self.arguments(settings, jobs),
            capture_output=True,
            text=True,
            env=dict(os.environ, **environment),
            check=False,
        )

    def launch(self, settings: object, jobs: int = 4) -> subprocess.Popen[str]:
        return subprocess.Popen(
            self.arguments(settings, jobs), stdout=subprocess.PIPE, text=True
        )

    def command(self, *arguments: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            DISPATCH + list(arguments), capture_output=True, text=True, check=False
        )

    def verify(self) -> subprocess.CompletedProcess[str]:
        return self.command("verify", str(self.ledger))

    def state(self) -> hd.State:
        return hd.State.replay(hd.read_ledger(self.ledger))

    def wait_for_entries(self, count: int) -> None:
        deadline = time.monotonic() + 60
        while time.monotonic() < deadline:
            if (
                self.ledger.exists()
                and len(self.ledger.read_bytes().splitlines()) >= count
            ):
                return
            time.sleep(0.02)
        self.fail(f"the ledger did not reach {count} entries")


def covers(state: hd.State, case: str, with_open: bool) -> bool:
    """Cover check written apart from the dispatcher's, counting open cases
    as covered when asked (they will be run)."""
    entry = state.status.get(case)
    if entry is None:
        return with_open and case in state.open
    if entry["kind"] == "closed":
        return True
    fixed = hd.parse_case(case)
    return all(
        any(
            covers(state, hd.case_id(fixed | {(entry["tower"], p)}), with_open)
            for p in cls
        )
        for cls in choice_classes(state.n, fixed, entry["tower"])
    )


# ------------------------------------------------- cases and the cover check


def random_tree(n: int, towers: list[int], rng: random.Random) -> hd.State:
    """A state whose root is split at random on some of `towers`, with the
    leaves closed, except some left out at random."""
    state = hd.State()
    state.n = n
    state.manifest = {"writer": "hats_lp", "options": {"n": n}, "objective_limit": "0"}

    def grow(case: str, left: list[int]) -> None:
        if not left or rng.random() < 0.25:
            if rng.random() < 0.85:
                state.status[case] = {"kind": "closed"}
            return
        tower = left[0]
        children = hd.split_children(n, case, tower)
        state.status[case] = {"kind": "split", "tower": tower, "children": children}
        for child in children:
            grow(child, left[1:])

    order = towers[:]
    rng.shuffle(order)
    grow("", order)
    return state


def exhaustive_cover(n: int, towers: list[int], state: hd.State) -> bool:
    """Whether every assignment of a position to each of `towers` (a set
    closed under renaming) agrees with a closed case after some renaming."""
    closed = [
        hd.parse_case(c) for c, e in state.status.items() if e["kind"] == "closed"
    ]
    renamings = list(itertools.permutations(range(n)))
    for choice in itertools.product(range(n), repeat=len(towers)):
        strategy = dict(zip(towers, choice))
        found = False
        for g in renamings:
            renamed = {rename(n, g, t): g[p] for t, p in strategy.items()}
            if any(all(renamed[t] == p for t, p in case) for case in closed):
                found = True
                break
        if not found:
            return False
    return True


class CoverTest(unittest.TestCase):
    def check(self, n: int, towers: list[int], seed: int) -> None:
        rng = random.Random(seed)
        verdicts = set()
        for _ in range(40):
            state = random_tree(n, towers, rng)
            claimed = hd.covered(state, "", set())
            verdicts.add(claimed)
            if claimed:
                self.assertTrue(exhaustive_cover(n, towers, state))
            self.assertEqual(claimed, covers(state, "", False))
        self.assertEqual(verdicts, {True, False}, "both verdicts must be exercised")

    def test_three_hats_all_towers(self) -> None:
        self.check(3, list(range(1, 7)), 1)

    def test_four_hats_weight_one(self) -> None:
        self.check(4, [1, 2, 4, 8], 2)

    def test_four_hats_weight_three(self) -> None:
        self.check(4, [7, 11, 13, 14], 3)

    def test_complete_tree_is_a_cover(self) -> None:
        state = random_tree(3, list(range(1, 7)), random.Random(4))
        for case in list(state.status):
            if state.status[case]["kind"] == "split":
                for child in state.status[case]["children"]:
                    state.status.setdefault(child, {"kind": "closed"})
        self.assertTrue(hd.covered(state, "", set()))
        self.assertTrue(exhaustive_cover(3, list(range(1, 7)), state))

    def test_case_identifiers(self) -> None:
        fixed = frozenset({(11, 3), (7, 0)})
        self.assertEqual(hd.case_id(fixed), "7:0,11:3")
        self.assertEqual(hd.parse_case("11:3,7:0"), fixed)
        self.assertEqual(hd.parse_case("root"), frozenset())
        with self.assertRaises(hd.DispatchError):
            hd.parse_case("7:0,7:1")


# ------------------------------------------------------------------ ledger


class LedgerTest(RunDirectory):
    def fill(self) -> pathlib.Path:
        path = self.base / "ledger.jsonl"
        ledger = hd.Ledger(path, "")
        for number in range(5):
            ledger.append({"kind": "snapshot", "number": number})
        ledger.close()
        return path

    def test_chain_is_checked(self) -> None:
        path = self.fill()
        self.assertEqual(len(hd.read_ledger(path)), 5)
        lines = path.read_text().splitlines()
        altered = lines[:]
        altered[2] = altered[2].replace('"number":2', '"number":7')
        path.write_text("\n".join(altered) + "\n")
        with self.assertRaises(hd.LedgerError):
            hd.read_ledger(path)
        path.write_text("\n".join(lines[:2] + lines[3:]) + "\n")
        with self.assertRaises(hd.LedgerError):
            hd.read_ledger(path)

    def test_incomplete_last_line(self) -> None:
        path = self.fill()
        whole = path.read_bytes()
        path.write_bytes(whole + b'{"kind":"snap')
        with self.assertRaises(hd.LedgerError):
            hd.read_ledger(path)
        self.assertEqual(len(hd.read_ledger(path, repair=True)), 5)
        self.assertEqual(path.read_bytes(), whole)

    def test_invariant_5_entry_on_disk_before_use(self) -> None:
        """Invariant 0005: append returns only after write, flush and fsync,
        and the dispatcher acts on an entry only after append returned."""
        path = self.base / "ledger.jsonl"
        ledger = hd.Ledger(path, "")
        self.addCleanup(ledger.close)
        events: list[str] = []
        real_fsync = os.fsync

        def fsync(descriptor: int) -> None:
            # At fsync time the line must already be in the file.
            events.append(f"fsync with {len(path.read_bytes().splitlines())} lines")
            real_fsync(descriptor)

        state = hd.State()
        real_apply = state.apply

        def apply(entry: hd.Entry, digest: str) -> None:
            events.append("apply")
            real_apply(entry, digest)

        dispatcher = hd.Dispatcher.__new__(hd.Dispatcher)
        dispatcher.ledger, dispatcher.state = ledger, state
        text = json.dumps(MANIFEST)
        with (
            mock.patch.object(os, "fsync", fsync),
            mock.patch.object(state, "apply", apply),
        ):
            dispatcher.record(
                {"kind": "manifest", "text": text, "sha256": hd.sha256(text)}
            )
        self.assertEqual(events, ["fsync with 1 lines", "apply"])


# ------------------------------------------------------- outcome of a log


LOG = """{header}
read problem <x.lp>
objective value limit set to {limit}

SCIP Status        : {status}
Solving Time (sec) : 1.50
Solving Nodes      : 7
Primal Bound       : {primal} (objective limit)
Dual Bound         : +9.10000000000000e+01
"""
INFEASIBLE = "problem is solved [infeasible] (objective limit reached)"


class OutcomeTest(unittest.TestCase):
    def outcome(self, **changes: str) -> hd.Outcome:
        values = {
            "header": hd.log_header("abc", "7:0"),
            "limit": "89.5",
            "status": INFEASIBLE,
            "primal": "+8.95000000000000e+01",
        }
        values.update(changes)
        return hd.log_outcome(LOG.format(**values), "abc", "7:0", "89.5")

    def test_invariant_7_closed_needs_the_infeasible_outcome(self) -> None:
        """Invariant 0007: closed only for this case's log, with the
        manifest's limit set and SCIP's infeasible status."""
        self.assertEqual(self.outcome(), hd.Outcome("closed", INFEASIBLE, 7, 1.5, 91.0))
        self.assertEqual(self.outcome(limit="88.5").kind, "error")
        self.assertEqual(self.outcome(limit="89.55").kind, "error")
        self.assertEqual(self.outcome(header=hd.log_header("abc", "7:1")).kind, "error")
        self.assertEqual(self.outcome(header=hd.log_header("abd", "7:0")).kind, "error")
        self.assertEqual(
            self.outcome(status="problem is solved [unbounded]").kind, "error"
        )
        self.assertEqual(
            self.outcome(status="solving was interrupted [user interrupt]").kind,
            "error",
        )
        self.assertEqual(
            self.outcome(status="solving was interrupted [time limit reached]").kind,
            "capped",
        )
        doubled = LOG.format(
            header=hd.log_header("abc", "7:0"),
            limit="89.5",
            status=INFEASIBLE,
            primal="+1",
        )
        doubled += "SCIP Status        : problem is solved [optimal solution found]\n"
        self.assertEqual(hd.log_outcome(doubled, "abc", "7:0", "89.5").kind, "error")

    def test_solution_above_the_limit_refutes(self) -> None:
        for status in (
            "problem is solved [optimal solution found]",
            "solving was interrupted [time limit reached]",
        ):
            self.assertEqual(
                self.outcome(status=status, primal="+9.00000000000000e+01").kind,
                "refuted",
            )


class LiarTest(RunDirectory):
    def test_invariant_7_no_closed_entry_without_evidence(self) -> None:
        """Invariant 0007: a solver that says "infeasible" without the
        objective limit closes nothing."""
        done = self.dispatch(fake_settings("liar", depth=0))
        self.assertEqual(done.returncode, 3, done.stdout + done.stderr)
        state = self.state()
        self.assertEqual(state.status, {})
        self.assertEqual(state.open, {""})
        self.assertEqual(self.verify().returncode, 1)


# ------------------------------------------------------------------- model


class ModelTest(unittest.TestCase):
    def test_invariant_8_model_depends_on_manifest_and_case_only(self) -> None:
        """Invariant 0008: byte-identical model files for the same case,
        in different processes and under different settings."""
        manifest = dict(
            MANIFEST, options={"n": 4, "cuts": ["weight"], "user_cuts": ["coset1"]}
        )
        program = (
            "import sys, json, hats_dispatch as hd;"
            "m = hd.load_manifest(sys.argv[1]);"
            "sys.stdout.write(hd.sha256(hd.case_model(m, hd.parse_case('7:1,3:0'))))"
        )
        digests = set()
        for seed in ("0", "1", "12345"):
            digests.add(
                subprocess.run(
                    [sys.executable, "-c", program, json.dumps(manifest)],
                    capture_output=True,
                    text=True,
                    check=True,
                    cwd=REPO,
                    env=dict(os.environ, PYTHONHASHSEED=seed),
                ).stdout
            )
        here = hd.case_model(
            hd.load_manifest(json.dumps(manifest)), hd.parse_case("3:0,7:1")
        )
        self.assertEqual(digests, {hd.sha256(here)})

    def test_model_recorded_in_the_ledger_can_be_regenerated(self) -> None:
        with tempfile.TemporaryDirectory() as base:
            jobs = {}
            for name, commands in (("a", []), ("b", ["set display freq 5"])):
                jobs[name] = {
                    "manifest": json.dumps(MANIFEST),
                    "case": "3:0",
                    "mode": "scip",
                    "solver": FAKE + ["plain", "1", "0"],
                    "before_read": [],
                    "commands": commands,
                    "cap": 5,
                    "model": f"{base}/{name}.lp",
                    "log": f"{base}/{name}.log",
                    "result": f"{base}/{name}.json",
                }
                subprocess.run(hd.worker_command(jobs[name]), check=True)
            results = [
                json.loads(pathlib.Path(job["result"]).read_text())
                for job in jobs.values()
            ]
            expected = hd.sha256(hd.case_model(MANIFEST, hd.parse_case("3:0")))
            self.assertEqual([r["model_sha256"] for r in results], [expected, expected])


# -------------------------------------------------------------- dispatcher


class DispatcherTest(RunDirectory):
    def assert_complete(self) -> hd.State:
        checked = self.verify()
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("COMPLETE", checked.stdout)
        state = self.state()
        self.assertFalse(state.open)
        self.assertTrue(covers(state, "", False))
        return state

    def test_full_run(self) -> None:
        done = self.dispatch(fake_settings())
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        state = self.assert_complete()
        kinds = {entry["kind"] for entry in state.status.values()}
        self.assertEqual(kinds, {"closed", "split"})
        # Deleting the log of a closed case must be noticed.
        closed = next(e for e in state.status.values() if e["kind"] == "closed")
        (self.run_dir / closed["log"]).unlink()
        self.assertEqual(self.verify().returncode, 1)

    def test_invariant_6_resume_after_kill(self) -> None:
        """Invariant 0006: after kill -9 at any point, closed and open cases
        cover the root, and the resumed run completes."""
        settings = fake_settings(delay=0.05)
        for entries in (3, 6, 10, 15, 22):
            process = self.launch(settings, jobs=3)
            self.wait_for_entries(entries)
            process.send_signal(signal.SIGKILL)
            process.wait()
            assert process.stdout is not None
            process.stdout.close()
            state = hd.State.replay(hd.read_ledger(self.ledger, repair=True))
            self.assertTrue(covers(state, "", True), f"after kill at {entries} entries")
        done = self.dispatch(settings)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assert_complete()

    def test_solver_killed_mid_run(self) -> None:
        marker = str(self.base / "marker")
        done = self.dispatch(fake_settings("crash"), FAKE_MARKER=marker)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertIn("abnormal solver run", done.stdout)
        self.assertTrue(list((self.run_dir / "failed").iterdir()))
        self.assert_complete()

    def test_jobs_changed_while_running(self) -> None:
        process = self.launch(fake_settings(delay=0.05), jobs=1)
        self.wait_for_entries(3)
        control = self.run_dir / "control.json"
        self.assertEqual(json.loads(control.read_text())["jobs"], 1)
        control.write_text(json.dumps({"jobs": 4}))
        output, _ = process.communicate(timeout=120)
        self.assertEqual(process.returncode, 0, output)
        self.assertIn("jobs: 1 -> 4", output)
        self.assert_complete()

    def test_stop_on_request_waits_for_running_cases(self) -> None:
        process = self.launch(fake_settings(delay=0.2), jobs=2)
        self.wait_for_entries(3)
        process.send_signal(signal.SIGTERM)
        output, _ = process.communicate(timeout=120)
        self.assertEqual(process.returncode, 0, output)
        self.assertIn("stopped with", output)
        state = self.state()
        self.assertTrue(state.open)
        self.assertTrue(covers(state, "", True))
        self.assertFalse(list((self.run_dir / "work").iterdir()))

    def test_invariant_9_settings_change_and_reopen(self) -> None:
        """Invariant 0009: a change of settings or a reopen keeps the
        earlier entries, and closed and open cases still cover the root."""
        first = self.dispatch(fake_settings(depth=2))
        self.assertEqual(first.returncode, 0, first.stdout + first.stderr)
        before = self.ledger.read_bytes()
        state = self.assert_complete()
        split = sorted(
            c for c, e in state.status.items() if e["kind"] == "split" and c
        )[0]

        refused = self.command("reopen", "--dir", str(self.run_dir), "1:0,2:0")
        self.assertEqual(refused.returncode, 1)
        reopened = self.command("reopen", "--dir", str(self.run_dir), split)
        self.assertEqual(reopened.returncode, 0, reopened.stderr)
        state = self.state()
        self.assertEqual(state.open, {split})
        self.assertTrue(covers(state, "", True))
        self.assertEqual(self.verify().returncode, 1)

        # New settings: another order of towers and a solver that needs
        # three fixed choices, so the reopened region is split differently.
        towers = sorted(hd.model_towers(MANIFEST), reverse=True)
        second = self.dispatch(fake_settings(depth=3, split={"candidates": towers}))
        self.assertEqual(second.returncode, 0, second.stdout + second.stderr)
        after = self.ledger.read_bytes()
        self.assertTrue(after.startswith(before))
        kinds = [entry["kind"] for entry, _ in hd.read_ledger(self.ledger)]
        self.assertEqual(kinds.count("settings"), 2)
        self.assertEqual(kinds.count("reopen"), 1)
        state = self.assert_complete()
        self.assertEqual(depth_of_leaves(state, split), {3})

    def test_alerts(self) -> None:
        flag = self.base / "alerted"
        settings = fake_settings(
            delay=0.3,
            depth=3,
            snapshot={"interval": 0.2},
            alerts={
                "open_growth_reports": 1,
                "depth": 2,
                "subtree": {"depth": 1, "cases": 2, "open_fraction": 0.0},
                "command": f'echo "$HATS_ALERT" >> {flag}',
            },
        )
        done = self.dispatch(settings, jobs=1)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        text = (self.run_dir / "report.txt").read_text()
        alerts = [line for line in text.splitlines() if line.startswith("ALERT: ")]
        for expected in ("open cases grew", "a case has reached depth", "of them open"):
            self.assertTrue(any(expected in line for line in alerts), expected)
            self.assertIn(expected, flag.read_text())

    def test_invariant_10_report_can_be_regenerated(self) -> None:
        """Invariant 0010: the report regenerated from a ledger position is
        the one the dispatcher wrote there."""
        settings = fake_settings(delay=0.05, snapshot={"interval": 0.3})
        process = self.launch(settings, jobs=2)
        self.wait_for_entries(5)
        process.send_signal(signal.SIGUSR1)  # a report on request
        output, _ = process.communicate(timeout=120)
        self.assertEqual(process.returncode, 0, output)
        blocks = [
            b for b in (self.run_dir / "report.txt").read_text().split("\n\n") if b
        ]
        self.assertGreater(len(blocks), 3)
        positions = set()
        for block in blocks:
            position = block.split("ledger entries ")[1].split(",")[0]
            positions.add(position)
            again = self.command("report", str(self.ledger), "--at", position)
            self.assertEqual(again.stdout.rstrip("\n"), block.rstrip("\n"))
        self.assertGreater(len(positions), 2)

    def test_split_chosen_by_probes(self) -> None:
        towers = [7, 11, 13, 14, 3, 5]
        settings = fake_settings(
            depth=3, split={"candidates": towers, "window": 2, "probe_seconds": 5}
        )
        done = self.dispatch(settings)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        state = self.assert_complete()
        splits = [e for e in state.status.values() if e["kind"] == "split"]
        self.assertTrue(all(e["tower"] in towers for e in splits))
        self.assertTrue(
            any(e["tower"] != towers[0] for e in splits) or len(splits) == 1
        )
        leftovers = [p for p in (self.run_dir / "logs").rglob("*-probe.log")]
        self.assertEqual(leftovers, [])

    def test_minimum_depth_and_region(self) -> None:
        settings = fake_settings(depth=3, split={"min_depth": 2})
        region = "3:0,5:1"
        process = subprocess.run(
            self.arguments(settings, 4) + ["--only", region],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(process.returncode, 0, process.stdout + process.stderr)
        state = self.state()
        unsolved = [e for c, e in state.status.items() if hd.depth(c) < 2]
        self.assertTrue(unsolved)
        self.assertTrue(all(e["kind"] == "split" and not e["log"] for e in unsolved))
        self.assertTrue(state.open)
        wanted = hd.parse_case(region)
        for case, entry in state.status.items():
            fixed = hd.parse_case(case)
            self.assertTrue(fixed <= wanted or wanted <= fixed, case)
        self.assertTrue(covers(state, "", True))
        self.assertTrue(covers(state, region, False))
        done = self.dispatch(settings)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assert_complete()

    def test_refuted_claim_stops_the_run(self) -> None:
        done = self.dispatch(fake_settings("refute", depth=2))
        self.assertEqual(done.returncode, 2, done.stdout + done.stderr)
        self.assertIn("REFUTED", done.stdout)
        self.assertTrue(self.state().refuted)
        self.assertEqual(self.verify().returncode, 2)
        again = self.dispatch(fake_settings("refute", depth=2))
        self.assertEqual(again.returncode, 2)

    def test_second_dispatcher_is_refused(self) -> None:
        process = self.launch(fake_settings(delay=0.3), jobs=1)
        self.wait_for_entries(2)
        second = self.dispatch(fake_settings(delay=0.3))
        process.send_signal(signal.SIGTERM)
        process.communicate(timeout=120)
        self.assertEqual(second.returncode, 1)
        self.assertIn("in use", second.stderr)

    def test_other_manifest_is_refused(self) -> None:
        self.assertEqual(self.dispatch(fake_settings()).returncode, 0)
        self.write("manifest.json", dict(MANIFEST, objective_limit="90.5"))
        refused = self.dispatch(fake_settings())
        self.assertEqual(refused.returncode, 1)
        self.assertIn("another manifest", refused.stderr)

    def test_uncommitted_changes_are_refused(self) -> None:
        arguments = [
            a for a in self.arguments(fake_settings(), 1) if a != "--allow-dirty"
        ]
        with (
            mock.patch.object(hd, "source_revision", lambda: ("0" * 40, True)),
            mock.patch.object(sys, "argv", arguments[1:]),
            mock.patch.object(sys, "stderr"),
        ):
            self.assertEqual(hd.main(), 1)
        kinds = [entry["kind"] for entry, _ in hd.read_ledger(self.ledger)]
        self.assertEqual(kinds, ["manifest"])


def depth_of_leaves(state: hd.State, case: str) -> set[int]:
    """Depths of the closed cases below a case of the current tree."""
    entry = state.status[case]
    if entry["kind"] == "closed":
        return {hd.depth(case)}
    return set().union(*(depth_of_leaves(state, child) for child in entry["children"]))


@unittest.skipUnless(shutil.which("scip"), "needs SCIP")
class ScipTest(RunDirectory):
    def test_four_hats_with_scip(self) -> None:
        """The 4-hat optimum (89) proved by cases: a node limit makes the
        first cases stop early, so they are split."""
        self.write(
            "manifest.json",
            dict(MANIFEST, options=dict(MANIFEST["options"], user_cuts=["coset1"])),
        )
        settings = {"solver_commands": ["set limits nodes 3"], "time_cap": 120}
        done = self.dispatch(settings)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        state = self.state()
        self.assertEqual(state.status[""]["kind"], "split")
        self.assertEqual(self.verify().returncode, 0)
        for mode in ("scip", "highs"):
            if mode == "highs" and not shutil.which("highs"):
                continue
            again = self.command(
                "resolve", "--dir", str(self.run_dir), "--sample", "2", "--mode", mode
            )
            self.assertEqual(again.returncode, 0, again.stdout + again.stderr)
        # A pass over every case skips what an earlier call closed again.
        closed = sum(e["kind"] == "closed" for e in state.status.values())
        whole = self.command("resolve", "--dir", str(self.run_dir), "--all")
        self.assertEqual(whole.returncode, 0, whole.stdout + whole.stderr)
        self.assertIn(
            f"{closed} of {closed} cases closed again from the same model"
            " (2 of them recorded",
            whole.stdout,
        )
        lines = (self.run_dir / "resolve.jsonl").read_text().splitlines()
        scip = [json.loads(line)["case"] for line in lines if '"mode": "scip"' in line]
        self.assertEqual(len(scip), closed)
        self.assertEqual(len(set(scip)), closed)
        once_more = self.command("resolve", "--dir", str(self.run_dir), "--all")
        self.assertIn(f"({closed} of them recorded", once_more.stdout)
        # The verification can ask that every case was closed again.
        results = str(self.run_dir / "resolve.jsonl")
        checked = self.command(
            "verify", str(self.ledger), "--again", results, "--mode", "scip"
        )
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn(f"{closed} of the {closed} closed cases", checked.stdout)
        short = self.command("verify", str(self.ledger), "--again", results)
        self.assertEqual(short.returncode, 1, short.stdout + short.stderr)
        self.assertIn("not closed again in mode exact", short.stdout)
        self.assertIn("INCOMPLETE", short.stdout)
        # Without the logs: the hash chain and the cover only.
        moved = self.run_dir.with_name("elsewhere.jsonl")
        shutil.copy(self.ledger, moved)
        self.assertEqual(self.command("verify", str(moved)).returncode, 1)
        bare = self.command("verify", str(moved), "--without-logs")
        self.assertEqual(bare.returncode, 0, bare.stdout + bare.stderr)
        self.assertIn("solver logs: not checked", bare.stdout)
        # One more solver command: recorded, and in a log file of its own.
        other = self.command(
            "resolve",
            "--dir",
            str(self.run_dir),
            "--sample",
            "1",
            "--mode",
            "exact",
            "--command",
            "set separating emphasis off",
        )
        self.assertEqual(other.returncode, 0, other.stdout + other.stderr)
        last = json.loads((self.run_dir / "resolve.jsonl").read_text().splitlines()[-1])
        self.assertEqual(last["extra_commands"], ["set separating emphasis off"])
        self.assertIn("separating/", pathlib.Path(last["log"]).read_text())
        self.assertRegex(pathlib.Path(last["log"]).name, r"-exact-[0-9a-f]{8}\.log$")

    def test_claim_below_the_optimum_is_refuted(self) -> None:
        self.write("manifest.json", dict(MANIFEST, objective_limit="88.5"))
        done = self.dispatch({"time_cap": 120})
        self.assertEqual(done.returncode, 2, done.stdout + done.stderr)


def best_score(n: int, worn: list[int], fixed: dict[int, int]) -> int:
    """Brute force for the model with two strategies (hats_lp_asym.py):
    the best number of hits when player B's choices in `fixed` are imposed."""
    towers = range(1, 1 << n)
    free = [t for t in worn if t not in fixed]
    best = 0
    for values in itertools.product(range(n), repeat=len(free)):
        g = dict(fixed) | dict(zip(free, values))
        score = sum(
            max(
                sum(1 for t in worn if (t >> p) & 1 and (u >> g[t]) & 1)
                for p in range(n)
            )
            for u in towers
        )
        best = max(best, score)
    return best


class SeparateRenamings(unittest.TestCase):
    """Classes of choices when the two towers are renamed separately."""

    def test_equivalent_choices_have_the_same_best_score(self) -> None:
        n = 4
        worn = [t for t in range(1, 1 << n) if t.bit_count() == 2]
        rng = random.Random(5)
        merged = 0
        for _ in range(12):
            towers = rng.sample(worn, 3)
            fixed = {t: rng.randrange(n) for t in towers[:2]}
            classes = choice_classes(n, frozenset(fixed.items()), towers[2], True)
            self.assertEqual(sorted(p for cls in classes for p in cls), list(range(n)))
            for cls in classes:
                scores = {best_score(n, worn, fixed | {towers[2]: p}) for p in cls}
                self.assertEqual(len(scores), 1, (fixed, towers[2], cls))
                merged += len(cls) - 1
        self.assertGreater(merged, 0)

    def test_classes_match_the_enumeration_of_both_renamings(self) -> None:
        n = 4
        worn = [t for t in range(1, 1 << n) if t.bit_count() == 2]
        rng = random.Random(6)
        permutations = list(itertools.permutations(range(n)))
        for _ in range(40):
            towers = rng.sample(worn, rng.randrange(1, 5))
            fixed = frozenset((t, rng.randrange(n)) for t in towers[:-1])
            tower = towers[-1]
            expected = set()
            for position in range(n):
                orbit = frozenset(
                    r[position]
                    for s in permutations
                    if rename(n, s, tower) == tower
                    for r in permutations
                    if frozenset((rename(n, s, t), r[p]) for t, p in fixed) == fixed
                )
                expected.add(orbit)
            classes = choice_classes(n, fixed, tower, True)
            self.assertEqual({frozenset(cls) for cls in classes}, expected)

    def test_coarser_than_one_renaming(self) -> None:
        fixed = frozenset({(7, 0), (56, 3)})
        one = choice_classes(6, fixed, 11)
        both = choice_classes(6, fixed, 11, True)
        self.assertLess(len(both), len(one))
        for cls in one:
            self.assertTrue(any(set(cls) <= set(other) for other in both))


if __name__ == "__main__":
    unittest.main()
