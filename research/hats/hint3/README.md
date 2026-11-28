<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# Three players: upper bounds from hint games

Buhler et al. prove `V_3 <= 89/256 = 0.347656` with a hint to A (2
candidates) and a hint to B (6 candidates on 4 kinds of levels), none to
C, by going through all the plans of C.

**Result of 2026-11-28: `V_3 <= 27/80 = 0.3375`.** The hint to B has 6
kinds of levels and 10 candidates, the blocks of the 2-(6,3,2) design
(as sets of levels: 045, 013, 125, 124, 023, 345, 235, 134, 024, 015).
Every plan of C, that is every partition of the 20 pairs of candidates,
has value at most 27/80, with equality for 60 partitions (one orbit of
the 120 symmetries).

- `hint3c.c` (build: `gcc -O3 -Wall -Wextra -fopenmp -o hint3c hint3c.c
  -lm`): the exhaustive search, with three rules to drop partial plans
  (sub-hints, symmetries, the columns not yet placed); the header and
  the comments have the statements and their proofs. `hint3c HB
  --selftest`, `--exhaust`, `--prove N FAMILY [CHECKPOINT]`.
- `hintc.c` (build: `gcc -O3 -Wall -Wextra -o hintc hintc.c -lm`): an
  independent program that scores a plan from the definition of the game
  and looks for good plans by annealing. For the hint above it finds
  27/80 and never more.
- `hint3.py` (needs OR-Tools): a hint to every player; the game is then
  finite and a solver finds its value. These bounds are weak (0.375 and
  more).

Checks, in `results/`:

- `W4-exhaust.log`, `W4-prove.log`: the case of Buhler et al., all
  4,213,597 partitions without any rule: 89/256, 16 optimal partitions;
  the same with the rules.
- `P7-exhaust.log`, `P7-prove.log`, `P7-prove-weak.log`: a hint with 7
  candidates, 190,899,322 partitions without any rule and with the
  rules: the same maximum 45/128 and the same 36 optimal partitions.
- `D10-7077888.log` (the proof: 398 s on 6 threads),
  `D10-7077888-order2.log` (the candidates in another order),
  `D10-7077888-no-frames.log` (without the rule of sub-hints),
  `D10-7077888-rerun.log` (run again from the source, rebuilt, in a
  second session): each proves the bound and finds the same orbit of 60.
- `D10-7077887-not-proved.log`: the same search with the target one unit
  lower fails, as it must.
- `estimates-*.log`: annealing on other hints (nothing proved): the
  affine hint with 14 candidates would give about 0.3265 and the 20
  columns of weight 3 on 6 levels about 0.3289, both out of reach of
  this program; 100 random hints of 10 or 12 candidates do no better
  than 0.3424.

All the runs share one scoring routine; the independence comes from
`hintc.c` and from the comparisons with plain exhaustion.

State: `docs/papers/hats/tracks.md`, track 18.
