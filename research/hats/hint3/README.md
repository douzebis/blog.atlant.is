<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# Three players: upper bounds from hint games

Buhler et al. prove `V_3 <= 89/256 = 0.347656` with a hint to A (2
candidates) and a hint to B (6 candidates on 4 kinds of levels), none to
C, by going through all the plans of C.

- `hint3.py` (needs OR-Tools): every player gets a hint; the game is
  finite and a solver finds its value. These bounds are weak (0.375 and
  more with the hints tried).
- `hintc.c` (build: `gcc -O3 -Wall -Wextra -o hintc hintc.c -lm`): hints
  to A and B only; a search over the plans of C. It finds 267/768 =
  89/256 again for the hints of Buhler et al. Its output for other hints
  is a lower estimate of the bound that an exhaustive search would
  prove.

State and results: `docs/papers/hats/tracks.md`, track 18.
