<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# Three players: tables with the symbol "up"

`up.c` (build: `gcc -O3 -Wall -Wextra -o up up.c -lm`): a table on T
hats whose entries are a position or "up" (forget the block, play the
same table above); the win rate on infinite stacks from counts, and a
search by annealing. Tables need not be symmetric. The header of the
file has the equations.

For any number of players, with symmetric tables:
`../playersn/manyup.c`, and the exact evaluator `../playersn/upvalue.py`.

`upexact.py` (needs numpy) recounts a table of `up.c` with exact
fractions, independently. `results/`: the best tables found on 4 to 8
hats, named by their values.

State and results: `docs/papers/hats/tracks.md`, track 13.
