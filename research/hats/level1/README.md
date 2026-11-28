<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# Two players: level-one coefficients

`level1.c` (build: `gcc -O3 -Wall -Wextra -o level1 level1.c -lm`)
searches for strategies through the n by n matrix of the level-one
Fourier coefficients of their level sets; the header has the formula.

Results of 2026-11-28 (annealing from random strategies, 8 restarts):

- the game (mode 1): exactly the scores of the Carter strategies on 3 to
  10 hats (22, 89, 358, 1433, 5734, 22937, 91750, 367001 hits), never
  more; on 11 and 12 hats the runs stop a little below;
- the sum of squares (mode 0): exactly 1/2 for every n from 3 to 8, so
  the Cauchy-Schwarz inequality gives the bound 3/8 and no better.

State: `docs/papers/hats/tracks.md`, track 23.
