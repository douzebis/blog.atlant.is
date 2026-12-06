<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# Six hats: no strategy shared by both players scores more than 1433 of 4096

This directory holds a computer-assisted proof, its programs and its
record. It is documentation of a computation, not an article.

## The result

Two players, six hats each, both using the same strategy: the best number
of winning configurations is 1433 out of 4096. The Carter strategy on six
hats reaches 1433 (`Hats.hits_carter` in `formal/hats/`, and
`research/hats/check_article.py`), and the computation recorded here shows
that no strategy shared by both players reaches 1434.

What is not shown here:

- **Two different strategies.** Whether the two players can score more
  than 1433 on six hats with different strategies is open. The three
  bounds for weight classes below do hold for different strategies.
- **A proof without a computer.** Every step is the answer of a program:
  an enumeration in integer arithmetic for the small bounds, and the
  solver SCIP 10.0.2 in exact rational arithmetic for the rest. SCIP's
  exact mode is trusted; no certificate was produced or checked.

Status of the parts (2026-12-06): all four claims are complete.

| Claim | Directory | State |
|---|---|---|
| Weight 2: at most 267 hits | `claims/weight-2/` | complete, exact arithmetic: 4 closed cases |
| Weight 3: at most 468 hits | `claims/weight-3/` | complete, exact arithmetic: 50 closed cases |
| Weight 4: at most 427 hits | `claims/weight-4/` | complete, exact arithmetic: 4 closed cases |
| Six hats, one strategy: at most 1433 hits | `claims/six-hats/` | complete: 15,684 closed cases in floating point, each closed again in exact arithmetic |

## Conventions

The programs of this directory were written apart from the article and use
the opposite color: a tower of `n` hats is a number below `2^n`, a hat is
**white** when its bit is 1, and the players point at **white** hats (the
article says black). Positions are numbered from 0, the units bit. A
strategy gives, for each tower seen, the position pointed at; a pair of
towers is a hit when both players point at a white hat. A choice is
written `tower:position`, for example `7:3`: seeing tower 7 (white at
positions 0, 1, 2), point at position 3.

The weight of a tower is its number of white hats.

## The argument

1. **Hint inequalities** (Buhler et al., Section 3; `hats_families.py`).
   Tell one player that her tower is in a family `F`. Whatever the two
   strategies are, the hits `(s, b)` with `s` in `F` number at most `U(F)`,
   a quantity defined by a finite maximum. For small families
   `hats_families.py` computes `U(F)` by enumeration, in integers.
2. **Weight classes.** For `F` the towers of weight `w` on six hats, `U(F)`
   is 63, 267, 468, 427, 191 for `w` = 1 to 5, and 32 for the all-white
   tower. The values for `w` = 1 and 5 come from the enumeration. Those
   for `w` = 2, 3, 4 are too large for it; each is the best score of a
   game with two strategies in which one player's tower is restricted to
   the class (`hats_lp_asym.py --weights`), and each is a claim of its own
   below. Their sum is 1448: no pair of strategies scores more than 1448.
3. **The model** (`hats_lp.py -n 6 --cuts weight --user-cuts coset1`). The
   strategy is a 0/1 variable per tower and position; the score is linear
   in variables for the pairs of towers. The six weight-class inequalities
   are rows of the model. The inequalities for pairs of towers
   `{t, t xor v}` (`coset1`, by enumeration) are given to the solver as
   optional cuts.
4. **Cases.** A case fixes the strategy's choice for some towers of weight
   3, taken in the order 7, 11, 13, 14, 19, 21, 22, 25, 26. A case is
   **closed** when the solver reports that the model with these choices
   and the requirement "score above 1433.5" is infeasible. A case that is
   not closed within a time limit is **split** on the next tower: one new
   case for each choice of that tower.
5. **Symmetry.** Renaming the positions maps strategies to strategies with
   the same score. So when a case is split on a tower, two choices that a
   renaming exchanges, while keeping the choices already fixed, need only
   one case (`choice_classes` of `hats_cases.py`). With this, the first
   four towers give 2, 9, 45, 221 cases, not 6, 36, 216, 1296.

   In the models of the weight classes the two players have their own
   strategies, and a case fixes choices of one player only. There the
   positions of the two players' towers can be renamed separately: the
   pair `(t, u)` becomes `(s(t), r(u))`, a fixed choice `t:p` becomes
   `s(t):r(p)`, and hits are kept. The classes of choices are taken under
   both renamings, which merges more: for weight 3, the towers 7, 56, 11,
   14, 13 give 1, 2, 5, 15, 50 cases, not 2, 6, 29, 155, 843.
6. **Cover.** The record is a tree of cases. The claim holds when every
   leaf is closed and every split lists a case for each class of choices
   of step 5, which the `verify` command recomputes.

To beat 1433 a strategy may lose at most 14 points against the weight-class
maxima, and the maximum 468 of weight 3 is reached only by particular
patterns. That is why fixing choices for the towers of weight 3 closes
cases early: most ways of fixing seven or eight of them lose more than 14
points in that class alone.

## The record of each claim

Each directory under `claims/` holds:

- `manifest.json`: the model and the claim (the objective limit). Nothing
  else enters the model of a case.
- `settings.json`: solver, time limit and splitting rule of the run. They
  change how long a run takes, not what it proves.
- `ledger.jsonl.xz`: the record of the run, one line per event (a case
  closed, a case split, the settings in force, hourly snapshots). Each
  line carries the SHA-256 digest of the previous one. A closed case names
  the digest of its model file and of its solver log.
- `digests.txt`: the digest of the ledger at each snapshot.
- `verify.txt`: the output of the `verify` command at the end of the run,
  with the solver logs at hand.
- `exact.jsonl.xz` (six hats): the results of solving every closed case
  again in exact arithmetic.

The solver logs are not in the repository. They are in one file,
`hats-six-hats-logs.tar.xz` (8 MB; 219 MB and 50,700 files unpacked),
attached to the release `hats-six-hats` of this repository; its SHA-256
digest is
`6192b36b6f85f38ebcd25d1ddaee4770961de2043a2d8f1f522741b74892e8bb`. It
holds, for each claim, a directory with the `logs/` of the run, and for
six hats also `resolve/`, the logs of the second pass. The ledger holds
the digest of every log of the run.

In `exact.jsonl` the path of each log was rewritten to be relative
(`resolve/NAME`); nothing else differs from the file the run wrote.

The ledgers name the commit of the source tree as it was in the working
repository where the programs were written (`levine-hats`: commits
`dc1e14b` and `e80ec9b` for six hats, `a9f4e71` for the weight classes),
not a commit of this repository. What ties a
record to the programs here is the model: the programs of this directory
write, for every case, a model file with the digest recorded in the
ledger (checked for every closed case of the three weight-class ledgers
and on a sample of 40 cases of the six-hat ledger; the `resolve` command
checks it for each case it solves).

## How to check

In the shell of this directory (`nix-shell research/hats/six-hats/shell.nix`,
which gives SCIP 10.0.2 and HiGHS 1.14.0 at the repository's nixpkgs
revision), from `research/hats/six-hats/`:

| What | Command | What to expect |
|---|---|---|
| The programs do what their specification says | `python -m unittest discover -s tests` | `OK` after 32 tests; a minute and a half |
| The record of a claim is whole and its cases cover everything | `xz -dk claims/six-hats/ledger.jsonl.xz`, then `python hats_dispatch.py verify claims/six-hats/ledger.jsonl --without-logs` | `cover: 15684 closed cases needed, 0 cases open`, then `COMPLETE`; seconds |
| Every case of the cover was closed again in exact arithmetic | the same with `--again claims/six-hats/exact.jsonl` (after `xz -dk`) | `closed again in mode exact: 15684 of the 15684 closed cases of the cover`, then `COMPLETE` |
| The solver logs say what the ledger says | with the log archive unpacked in `DIR`: `python hats_dispatch.py verify claims/six-hats/ledger.jsonl --logs DIR/hats-six-hats-logs/six-hats` | `solver logs: 18808 checked, 0 problems`, then `COMPLETE` |
| The same for a weight class | `xz -dk claims/weight-3/ledger.jsonl.xz`, then `python hats_dispatch.py verify claims/weight-3/ledger.jsonl --logs DIR/hats-six-hats-logs/weight-3` (or `--without-logs`) | `solver logs: 50 checked, 0 problems`, `cover: 50 closed cases needed, 0 cases open`, `COMPLETE`; 6 logs and 4 cases for weights 2 and 4 |
| One case, solved again | in an empty directory `RUN` holding `ledger.jsonl`: `python hats_dispatch.py resolve --dir RUN --case 7:3,11:3,13:3,14:1,19:3,21:4,22:4 --mode exact` | `agrees`, `same model: True`; minutes |
| A sample of cases with another solver | `python hats_dispatch.py resolve --dir RUN --sample 20 --mode highs` | `20 of 20 cases closed again from the same model` |
| A whole proof on five hats (at most 358), as a trial of the method | `python hats_dispatch.py run --dir RUN5 --manifest claims/five-hats/manifest.json --settings claims/five-hats/settings.json`, then `verify RUN5/ledger.jsonl` | `COMPLETE`; under a minute on 8 cores |
| A weight-class bound again | `run` with `claims/weight-3/manifest.json` and `settings.json` | 67 hours of one processor thread for weight 3; 3 hours for weight 2 or 4 |
| The whole six-hat proof again | `run` with `claims/six-hats/manifest.json` and `settings.json` | about 2,000 hours of one processor thread in floating point |

What `verify` trusts: that a solver log with the recorded digest is what
SCIP wrote. What it checks itself: the chain of digests, that each closed
case has a log of that case showing "infeasible" under the limit of the
manifest, and the cover (steps 5 and 6 above).

## How it was computed

Machine: two Xeon E5-2698 v4 (40 cores, 80 threads), NixOS, SCIP 10.0.2
with SoPlex 8.0.1, from the nixpkgs revision of this repository.

**Six hats, first pass, floating point.** From 2026-12-03 02:22 UTC to
2026-12-04 04:42 UTC (26 h 20 min, 76 cases at a time, never interrupted),
time limit 900 s per case, no solver run for cases with fewer than four
choices fixed.

- 15,684 closed cases and 3,181 splits; closed cases by number of choices
  fixed: 5: 294, 6: 4,437, 7: 8,401, 8: 2,454, 9: 98.
- 12,710,954 nodes of search, 1,960 thread-hours.
- No case refuted, none set aside.

**Six hats, second pass, exact arithmetic.** Every closed case solved
again from the same model with SCIP's exact mode (`resolve --all --mode
exact`), from 2026-12-04 04:56 UTC to 2026-12-05 19:36 UTC (38 h 40 min).

- 15,684 of 15,684 cases closed again; none contradicted.
- 15,632 closed with the settings of the first pass. The other 52 made no
  progress at the root node within 7,200 s (see "Exact mode" below) and
  closed with cutting planes off; their lines in `exact.jsonl` carry the
  extra command.
- 24,711,182 nodes and 2,626 thread-hours for the runs that closed, and
  105 thread-hours in the 52 runs that did not.
- A sample of 20 cases was also closed again with the solver HiGHS 1.14.0
  (floating point; 20 of 20, 2.5 thread-hours).

**Weight classes, exact arithmetic.** On 2026-12-06, from 00:03 UTC, by
the dispatcher with SCIP's exact mode from the start (no floating-point
pass), the three runs sharing the machine.

| Class | Bound | Closed cases | Splits by time limit | Nodes | Thread-hours | Wall time |
|---|---|---|---|---|---|---|
| Weight 2 | 267 | 4 (three choices fixed) | 2 | 331,800 | 3.1 | 1 h 25 min |
| Weight 3 | 468 | 50 (five choices fixed) | 0 | 3,713,178 | 66.8 | 3 h 28 min |
| Weight 4 | 427 | 4 (three choices fixed) | 2 | 281,153 | 2.9 | 1 h 20 min |

For weight 3 the towers are taken in the order 7, 56, 11, 14, 13 and no
solver is run before five choices are fixed; the slowest case took 3 h
28 min, under the limit of 4 h. For weights 2 and 4 the time limit is
one hour.

**In all:** about 4,770 thread-hours (1,960 in floating point, 2,731 for
the second pass, 73 for the weight classes, 2.5 for HiGHS) and 68 hours
of wall time. Runs that were tried and abandoned are not counted; they
are described under "Exact mode".

## Exact mode

SCIP 10 has a mode in which the linear programs are solved, and all bounds
derived, in rational arithmetic (`set exact enable TRUE`). Three things
were learned about it on these models:

- On the five-hat model it failed in conflict analysis (error -15); with
  `set conflict enable FALSE` it works. All exact runs here have conflict
  analysis off.
- It does not detect symmetry (its log says so: the constraints of exact
  mode give no symmetry information; SCIP issue 205). For the six-hat
  cases this matters little, since few symmetries are left once seven
  choices are fixed. For the weight classes it matters a great deal: the
  model with two strategies has 720^3 symmetries (two renamings of the
  hats and the choice for the all-white tower), and floating-point SCIP
  finds and uses them. Exact mode on the whole weight-2 model passed
  259,000 nodes without closing, where floating point needs 17,417. One
  weight-3 case with four choices fixed closed in 872 s in floating
  point, and in more than an hour in floating point with symmetry off or
  in exact mode. A first exact run for weight 3 that merged choices
  under one renaming only was stopped after more than 160 thread-hours with
  552 cases open. Merging under both renamings (step 5 of the argument)
  is what made the three bounds cheap.
- It costs about twice the time of the floating-point runs on the six-hat
  cases, with about 2.5 times the nodes.
- About one case in 300 stalled: after the first cutting planes at the
  root node the solver made no further progress until its time limit, with
  no solution and no bound in conflict with the floating-point result.
  With cutting planes off (`resolve --command "set separating emphasis
  off"`) these cases close. Each such result records the extra command.

## How the method was found

The files under `history/` are kept as they were; see `history/README.md`.

- A plain run of SCIP on the six-hat model does not get anywhere: 20
  minutes take the bound from 1586 to 1534.
- With the weight-class inequalities the bound starts at 1448, and stays
  there: one run of 110,396 nodes (`history/unsplit-run.log`, 2026-11-16)
  ended with the bound still at 1448.
- Fixing choices for towers of weight 3 changes that. Fixing eight of them
  at random closed 30 cases of 30 (mean 27 s); near good strategies, 45 of
  45 (mean 108 s). Fixing two or four did not close in 10 minutes.
- One hard case with four choices fixed (`7:3,11:3,13:3,14:1`) was then
  closed completely by splitting on demand with a time limit of two
  minutes: 871 closed cases, 20.6 core-hours
  (`history/pilot/`, 2026-11-16). This gave the method and the estimate of
  1,000 to 5,000 core-hours for the whole proof.
- The bound 468 for weight 3 was first obtained on 2026-11-15 by a split
  made by hand, in floating point (`history/weight-3-first-proof/`, 14
  cases, about 30 core-hours).

The dispatcher (`hats_dispatch.py`, specified in
`docs/specs/0012-case-dispatcher.md`) was written after the pilot, to make
a run of that kind safe over days: nothing is acted on before it is on
disk, a run can be killed and resumed at any point, and the cover is
checked from the record alone. Its guarantees are
`docs/invariants/0005` to `0010`.

## Measurements

- **Time limit.** The hard case of the pilot, closed again with three time
  limits, the runs sharing the machine: 120 s: 511 closed cases, 11.9
  thread-hours; 300 s: 281 cases, 11.7 thread-hours; 900 s: 71 cases, 9.3
  thread-hours. Hence 900 s.
- **Five hats as a trial** (at most 358): with a time limit of 2 s, to
  force many splits, a run that was killed, resumed, stopped, given new
  settings and one reopened case ended with a complete cover of 886 closed
  cases; with 10 s it takes 39 s.
- **Tower order for weight 3.** With the order 7, 11, 13, 14 and a time
  limit of 300 s, a run for the bound 468 used 124 thread-hours for 6 of
  its 221 regions and was stopped. The order 7, 56, 11, 14 of the first
  proof, with long time limits, is the one used for the claim.
- **Splitting deeper is not always cheaper.** In the exact run for
  weight 3 that was stopped, cases with four choices fixed did not close
  in an hour, and each of their five children still took 25 minutes to
  more than an hour.

## Programs

- `hats_lp.py`: the model for one strategy shared by both players.
- `hats_lp_asym.py`: the model for two strategies, with one player's tower
  restricted to weight classes.
- `hats_families.py`: the hint bounds `U(F)`.
- `hats_cases.py`: classes of equivalent choices; a cover check for logs
  of cases launched by hand.
- `hats_dispatch.py`: the dispatcher, with the commands `run`, `reopen`,
  `report`, `verify` and `resolve`.
- `tests/`: its tests, with a stand-in for the solver.
- `shell.nix`: the solvers at the pinned versions.
