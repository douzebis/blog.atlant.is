# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Three players: hint games in which every player gets a hint.

usage: hint3.py HINT_A HINT_B HINT_C [SECONDS]

Upper bounds on V_3 by the device of Buhler et al. (arXiv:1407.4711v8,
the matrix game and the theorem V_3 <= 89/256).  A hint for a player is
a 0/1 matrix whose columns have as many zeros as ones: the referee says
that the player's stack is one of the columns, each as likely as the
others, the rows being the kinds of levels of the stack.  The other
players see the column; the player points at a row.  Hints can only help
the players, so the best win rate of the game with hints is an upper
bound on V_3.

With a hint for each of the three players the game is finite: player A
chooses a row for each pair of columns of B and C, and so on, and the
plan wins for the triples of columns in which the three entries pointed
at are 1.  This program finds the best plan with the CP-SAT solver of
OR-Tools and prints the bound when the solver proves that it is best.

Hints: I2 (2 by 2: a stack or its complement), W4 (4 by 6: the columns
of weight 2), W6 (6 by 20: the columns of weight 3), A3 (8 by 14) and A4
(16 by 30): the non-constant affine functions on 3 and 4 bits.
"""

import itertools
import sys
from fractions import Fraction

from ortools.sat.python import cp_model

Matrix = list[list[int]]


def weight_columns(rows: int) -> Matrix:
    cols = [c for c in itertools.combinations(range(rows), rows // 2)]
    return [[1 if r in c else 0 for c in cols] for r in range(rows)]


def affine(d: int) -> Matrix:
    points = list(itertools.product((0, 1), repeat=d))
    cols = []
    for v in itertools.product((0, 1), repeat=d):
        if not any(v):
            continue
        for c in (0, 1):
            cols.append([(sum(a * b for a, b in zip(v, x)) + c) % 2 for x in points])
    return [[col[r] for col in cols] for r in range(len(points))]


HINTS = {
    "I2": lambda: weight_columns(2),
    "W4": lambda: weight_columns(4),
    "W6": lambda: weight_columns(6),
    "A3": lambda: affine(3),
    "A4": lambda: affine(4),
}


def solve(names: list[str], seconds: float) -> tuple[int, int, bool, int]:
    hints = [HINTS[n]() for n in names]
    rows = [len(m) for m in hints]
    cols = [len(m[0]) for m in hints]
    model = cp_model.CpModel()
    # choice[p][others][r]: player p points at row r on seeing the columns `others`
    choice: list[dict[tuple[int, int], list[cp_model.IntVar]]] = []
    for p in range(3):
        o1, o2 = [q for q in range(3) if q != p]
        table = {}
        for c1 in range(cols[o1]):
            for c2 in range(cols[o2]):
                xs = [model.NewBoolVar(f"x{p}_{c1}_{c2}_{r}") for r in range(rows[p])]
                model.AddExactlyOne(xs)
                table[c1, c2] = xs
        choice.append(table)
    wins = []
    for ca in range(cols[0]):
        for cb in range(cols[1]):
            for cc in range(cols[2]):
                triple = (ca, cb, cc)
                w = model.NewBoolVar(f"w_{ca}_{cb}_{cc}")
                for p in range(3):
                    o1, o2 = [q for q in range(3) if q != p]
                    xs = choice[p][triple[o1], triple[o2]]
                    good = [xs[r] for r in range(rows[p]) if hints[p][r][triple[p]]]
                    model.Add(sum(good) >= w)
                wins.append(w)
    model.Maximize(sum(wins))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 6
    status = solver.Solve(model)
    best = int(round(solver.ObjectiveValue()))
    bound = int(round(solver.BestObjectiveBound()))
    return best, len(wins), status == cp_model.OPTIMAL, bound


def main() -> int:
    names = sys.argv[1:4]
    seconds = float(sys.argv[4]) if len(sys.argv) > 4 else 300.0
    best, total, proved, bound = solve(names, seconds)
    rate = Fraction(best, total)
    if proved:
        print(
            f"{' '.join(names)}: best plan {best} of {total} = {rate} = {float(rate):.6f} (proved best)"
        )
    else:
        top = Fraction(bound, total)
        print(
            f"{' '.join(names)}: a plan with {best} of {total} = {float(rate):.6f};"
            f" not more than {bound} of {total} = {float(top):.6f} (search stopped)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
