<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# Earlier runs, kept as they were

These files are evidence of how the method was found. They are not part of
the proof, and the scripts are prototypes with paths of the machine they
ran on; they are not meant to be run again.

- `unsplit-run.log` (2026-11-16): one run of SCIP on the six-hat model
  with the weight-class inequalities, asking for a score above 1433.5.
  110,396 nodes, bound still 1448 at the end. The machine was suspended
  for 5.3 hours during the run, which the solver counted as solving time.
- `pilot/pilot.py`: runs a fixed list of cases with a node or time limit.
- `pilot/nest.py`: closes one case by splitting on demand; the ancestor of
  the dispatcher.
- `pilot/nest-7p3_11p3_13p3_14p1/`: its record for the case
  `7:3,11:3,13:3,14:1` (results, and an archive of the 1,045 solver logs):
  871 closed cases, 174 splits, 20.6 core-hours.
- `weight-3-first-proof/` (2026-11-15): the first proof of the bound 468
  for the towers of weight 3, in floating point: a split made by hand on
  the towers 7 and 56, then 11, then 14, into 14 cases (`...-w3-cube*`).
  `python hats_cases.py -n 6 --limit 468.5 history/weight-3-first-proof`
  rebuilds the tree from these logs and checks the cover. The logs
  `...-w1`, `-w2`, `-w4`, `-w5` are the single runs that gave 63, 267, 427
  and 191. All of this is replaced by the runs in exact arithmetic under
  `claims/`.
