<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0012 — Case dispatcher for long proofs

**Status:** implemented
**App:** research/hats/six-hats
**Implemented in:** 2026-12-02 (`hats_dispatch.py`, `tests/test_dispatch.py`)

## Context

Proving an optimum for Levine's hat game (for example "no strategy on 6 hats
scores more than 1433") is too hard for one solver run. On 2026-11-15 the
weight-3 family bound for 6 hats was settled by hand in this way: split into
cases by fixing choices, one solver process per case, the hardest case split
again (see `research/hats/six-hats/README.md`, "How the method was found", and `hats_cases.py`). That run had no
resume point, fixed time limits that could not be extended, and a split that
was checked only afterwards.

A real run may last several weeks on a shared machine. This spec describes
the program that runs such a proof.

## Goals

1. Run a proof as many independent cases, using a configurable number of
   cores, with idle cores always taking the next open case.
2. Keep a complete checkpoint on disk at all times, so that the run can be
   resumed after a crash and can be stopped on request to free the machine.
   Required by the user: a complete checkpoint at least every 6 hours.
3. Split cases that do not close within a time cap, automatically.
4. Leave a record from which every case can be regenerated and re-solved
   independently, and whose integrity can be checked and signed.
5. Verify that the cases of a finished run cover the whole problem.
6. Allow the run's settings (time cap, split rule, solver settings) to be
   changed while the proof is under way, with every change recorded, so
   that the record stays complete and verifiable. Closed cases are never
   redone because of a change.
7. Report progress at each snapshot and raise an alert when a region of
   the search is not converging, so that the run needs a glance, not
   constant watching.

## Non-goals

- Choosing the mathematical model or the inequalities (see `hats_lp.py`,
  `hats_lp_asym.py`, `hats_families.py`).
- Running on several machines.
- Exact arithmetic or solver certificates. The dispatcher records what is
  needed to re-solve a case with another solver or mode; doing so is a
  separate step.
- Producing signatures. The dispatcher prints the digest to sign; signing is
  done by the user with their own key.

## Specification

### Proof definition

A proof is defined by a small file, the *manifest*. It never changes during
a proof:

- the model: writer (`hats_lp.py` or `hats_lp_asym.py`) and its options;
- the claim: the objective limit given to the solver (for example 1433.5).

How the proof is run is described by a second file, the *settings*, which
may be replaced during the run (see "Changing the settings"):

- the solver command and solver settings;
- the source revision and the nixpkgs revision of `default.nix`;
- the time cap per case;
- the split rule (candidate towers, probe length) and the alert thresholds.

The model file of a case depends on the manifest and the case only, never
on the settings.

### Cases

A case is a set of fixed choices `(tower, position)`. The root case fixes
nothing. Splitting a case on a tower gives one child per class of equivalent
positions, where two positions are equivalent when a renaming of the
positions keeps the case and the tower unchanged (`hats_cases.py`,
`choice_classes`). In the model with two strategies (`hats_lp_asym.py`)
the positions of the two players' towers are renamed separately, which
merges more choices: a fixed choice `(t, p)` becomes `(s(t), r(p))` for
two renamings `s` and `r`. A case is identified by its sorted list of
fixed choices.

A case is *closed* when the solver reports that no solution exceeds the
objective limit, or when a solution above the limit is found (which refutes
the claim and stops the run).

### Dispatcher

- Keeps a queue of open cases and at most `--jobs N` solver processes.
- For each case: generates the model file from the manifest and the case,
  runs the solver with the time cap, reads the outcome from the solver log.
- Closed case: appends an entry to the ledger.
- Case that reaches the cap: appends a "split" entry and queues its
  children. The work done on the capped case is discarded.
- `--jobs` can be changed while running (a control file re-read by the
  dispatcher); lowering it lets running cases finish and starts no new ones.
- Stop request (signal or control file): starts no new case; either waits
  for running cases or kills them, as requested. Killed cases stay open.

### Changing the settings

- The settings are changed by stopping the dispatcher and resuming it with
  a new settings file. The dispatcher appends a "settings" entry holding
  the full text of the new settings and its SHA-256. The first settings
  entry is written at the start of the run, right after the manifest
  entry.
- Every later entry was produced under the latest settings entry before it
  in the ledger; no entry names its settings otherwise.
- A change applies to cases started after it. Cases already closed stay
  closed: a closed case is a statement about the manifest's model and
  claim, whatever settings produced it.
- To apply new settings to a region already split, the operator names a
  split case to *reopen*. The dispatcher appends a "reopen" entry for it;
  the case is open again and its earlier split and everything below it are
  ignored from then on (the entries stay in the ledger). Closed cases
  below a reopened case are not reused unless the new split produces the
  same case again.
- The dispatcher never changes settings or reopens a case by itself.

### Progress report and alerts

- At each snapshot, and on request (signal or control file), the
  dispatcher appends to a report file: date; numbers of closed, open and
  split cases, in total and per depth; totals of nodes and solver time;
  cases closed per hour since the previous report; the deepest open cases;
  and, for each child of the root's split, the numbers of open and closed
  cases below it.
- The report is derived from the ledger alone and can be regenerated from
  it by a separate command. It is not part of the checkpoint.
- Alerts, with thresholds in the settings:
  - the number of open cases has grown over the last K reports;
  - a case has reached depth D;
  - the cases below one case (at a configured depth) exceed M and more than
    a configured fraction of them are open.
- On an alert the dispatcher writes it to the report and runs a command
  given in the settings (for example a notification). It keeps running;
  deciding what to do is the operator's job.

### Ledger (the checkpoint)

- One append-only text file, one JSON object per line.
- Case entry: case identifier, kind (closed / split / refuted / reopen),
  outcome, nodes, solver time, wall-clock start and end, SHA-256 of the
  model file, SHA-256 of the solver log, path of the kept log. A split
  entry also holds the tower chosen.
- The first entry holds the text and SHA-256 of the manifest; "settings"
  entries hold the text and SHA-256 of the settings.
- Every entry holds the SHA-256 of the previous entry (hash chain).
- Each entry is written with `fsync` before the dispatcher acts on it.
- Resume: read the ledger, verify the chain, and rebuild the queue. For each
  case, only its entries after its last "reopen" entry count. Starting from
  the root, the open cases are the reachable cases that are neither closed
  nor split, where a split case reaches its children. No other state is
  needed.
- Snapshot: at a configurable interval (default 1 hour, at most 6 hours) the
  dispatcher copies the ledger to a second location and prints the digest of
  its last entry, which is the value to sign.

### Verification

A separate command reads a ledger and checks, without solving anything:

- the hash chain and the digests of the manifest and of each settings
  entry;
- that every kept log shows the outcome recorded for it, with the
  manifest's objective limit;
- that the closed cases cover the root case (the check of `hats_cases.py`,
  generalized to read the ledger).

The cover check follows the same reachability rule as resuming, so cases
below a reopened split that are no longer reachable are not counted.

A second command re-solves a chosen case, or a random sample of cases, from
the manifest and the settings in force for that case, optionally with
another solver or with SCIP exact mode, and compares outcomes.

### Bounds on lost work

- Crash: at most one time cap per running case.
- Stop on request: nothing if running cases are allowed to finish.

## Invariants

Written as `docs/invariants/0005` to `0010`, in this order, each with its
regression test in `research/hats/six-hats/tests/test_dispatch.py`. (This
spec was written in the working repository `levine-hats`, where it was
number 0001 and the invariants 0001 to 0006; the ledgers of the runs name
commits of that repository.)

1. An entry is on disk (`fsync`) before any action that depends on it.
2. Resuming after a kill at any point gives a run whose set of closed and
   open cases covers the root case.
3. A case is never recorded as closed unless its log shows the solver's
   "infeasible under the objective limit" outcome for the manifest's limit.
4. Two runs from the same manifest generate byte-identical model files for
   the same case, whatever the settings.
5. A change of settings or a reopen never removes or alters an earlier
   ledger entry, and after it the closed and open cases still cover the
   root case.
6. The progress report regenerated from a ledger equals the one the
   dispatcher wrote for the same ledger position.

## Test plan

- Unit tests for case splitting and the cover check on 3 and 4 hats, against
  exhaustive enumeration.
- Dry run on the 5-hat proof (optimum 358, known), including: kill -9 of the
  dispatcher and of a solver mid-run, then resume; change of `--jobs`
  mid-run; a deliberately tiny time cap to force re-splitting; a change of
  settings mid-run and a reopen of a split case, followed by verification;
  alert thresholds set low enough to trigger each alert once.
- Re-run of the 6-hat weight-3 bound (468, 14 leaf cases on 2026-11-15) as a
  larger test with a known answer.

## Decisions (2026-11-16)

1. Time cap: a clock-based cap per case is kept. The real run will not be
   on a laptop, so a host suspend (which made a 6-hour limit trigger after
   4.3 hours of computation on 2026-11-16, see `research/hats/six-hats/README.md`) is not designed
   for. The dispatcher records wall-clock start and end of each case so
   that a clock jump remains visible in the ledger.
2. Solver logs: all are kept (about 30 kB per case), with their digests in
   the ledger.
3. Solver settings: SCIP defaults. The probe of 2026-11-15 on one case
   found no variant that beat them (`research/hats/six-hats/README.md`).
4. Source revision: the project is a git repository since 2026-11-16; the
   settings record the commit, and the dispatcher refuses to start from a
   working tree with uncommitted changes to tracked files.
5. Split choice: each candidate tower is tried with a short probe and the
   one that tightens the limit most is taken. The probe length and the list
   of candidates are set in the settings; the choice made is recorded in the
   "split" entry, so that resuming and verifying never repeat the probe.

## Implementation notes (2026-12-02)

Points the text above left open, and how `hats_dispatch.py` settles them.
Items 1, 6 and 7 add to the specification.

1. **Snapshot entries.** Each snapshot appends a "snapshot" entry before
   the ledger is copied. The report is then a function of a ledger
   position alone: its date is the time of the last entry (every entry
   holds its time of writing), "since the previous report" means since the
   previous snapshot entry, and the growth alert compares the open counts
   at the last snapshot entries. The digest to sign is that of the
   snapshot entry. `report LEDGER --at N` regenerates the report of the
   first N entries.
2. **Split entries hold their children**, so that resuming and reporting
   do not compute symmetries again. The verification does not trust them:
   it computes the classes of equivalent positions itself.
3. **Probes (decision 5).** `split.window` candidates are compared (the
   first towers of `split.candidates` not yet fixed); every child of each
   is run for `split.probe_seconds`. The tower taken is the one whose
   children exceed the limit least: the sum, over its children, of the
   dual bound minus the limit (0 for a closed child). Ties go to the
   earlier candidate. Children of the chosen tower that a probe closed are
   recorded as closed, with the probe's log; the other probe logs are
   deleted. With a window of 1, the default, no probe is run. A stop or a
   crash during the probes of a case leaves the case open, so the lost
   work can exceed one time cap there.
4. **Outcome of a run.** Closed: see invariant 3 of the list above. Split: SCIP stopped at
   a limit. Refuted: the log shows a primal bound above the limit,
   whatever the status. Anything else is an abnormal run: the case is run
   once more, then set aside (it stays open, the dispatcher goes on and
   ends with exit code 3). A solver still running at 1.5 times the cap
   plus two minutes is killed and the case is split.
5. **Uncommitted changes.** `--allow-dirty` starts anyway, for dry runs;
   the settings entry then holds `"dirty": true`. The settings entry also
   holds the commit, the nixpkgs revision read from `default.nix` and the
   first line of the solver's `--version`.
6. **`split.min_depth`** (settings, default 0): a case with fewer fixed
   choices is split without being run; its split entry has no log. The
   6-hat pilot showed that such cases never close, and each costs a full
   time cap during which nothing else can start.
7. **`run --only CASE`**: only the cases above and below CASE are run;
   the others stay open. Used to measure one region and to choose the
   order of the work; nothing is recorded about it.
8. **Models.** `hats_lp.py` without its `--symmetry` and `--relax`
   options; `hats_lp_asym.py` only with `weights` (without it that writer
   fixes the choices for the all-white tower, which the renaming of
   positions does not respect).
9. **Solving again** (`resolve`): `--mode scip` uses the settings in
   force when the case was closed; `--mode exact` adds SCIP's exact mode
   with conflict analysis off; `--mode highs` gives HiGHS the case's model
   with one more row asking for a score above the limit, which must be
   infeasible (symmetric writer only). Each run also checks that the
   regenerated model has the digest recorded in the ledger. Results go to
   `resolve.jsonl`, not to the ledger. `--all` takes every closed case
   instead of a sample; a case that an earlier call already closed again
   in the same mode, from the same model, is not solved again, so an
   interrupted pass is continued by repeating the command (added
   2026-12-04). `--command` adds a solver command before `optimize`; it
   is recorded with the result, and the run has a log file of its own
   (added 2026-12-05, for cases where exact mode stalls while separating).
   `verify --again FILE` also asks that every closed case of the cover has
   a result in that file, closed in the mode given by `--mode` (default
   `exact`) from the model recorded in the ledger; `verify --without-logs`
   checks the hash chain and the cover only, for a ledger kept apart from
   its solver logs (both added 2026-12-05).
10. **Files of a run directory**: `ledger.jsonl`; `logs/` (one file per
    recorded run, named by a digest of the case and an attempt number);
    `report.txt`; `control.json` (`{"jobs": N, "stop": "wait" | "kill",
    "report": any new value}`); `snapshots/` unless the settings name
    another directory; `failed/` (logs of abnormal runs); `work/`
    (scratch). SIGTERM or SIGINT asks for a stop that waits, a second one
    kills; SIGUSR1 asks for a report.
11. **Order of the work**: the open case with the most fixed choices
    first, so that the number of open cases stays small.

## Open questions

1. Time cap value and probe length. Too small wastes work on re-splits, too
   large delays them. Measured on one region of the 6-hat proof, see
   `research/hats/six-hats/README.md`, "Measurements".
2. Use of the remaining position symmetry inside a case: SCIP detects it in
   normal mode but not in exact mode. This matters only for re-solving
   cases in exact mode, which is outside this spec.
