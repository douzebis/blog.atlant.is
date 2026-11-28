# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""N players: the exact value of a symmetric table with the symbol "up".

usage: upvalue.py [--levels J] < TABLE

Reads a table in the format of manyup.c (a line "N T", a line of digits;
the digit T means "up") and computes, with exact fractions and
independently of that program, the probabilities q_k that k given
players all hit a black hat when everybody plays the table on infinite
stacks; q_N is the win rate.

With --levels J it also plays the game itself on J T hats, by going
through all the placements (small cases): a player who would go up from
the top block points at the bottom hat of the stack.  The win rate of
this strategy on finite stacks is printed next to the value that the
equations give for J levels; they must agree.
"""

import itertools
import math
import sys
from fractions import Fraction

Table = dict[tuple[int, ...], int]


def load(text: str) -> tuple[int, int, Table]:
    fields = text.split()
    n, t, digits = int(fields[0]), int(fields[1]), fields[2]
    seen = list(itertools.combinations_with_replacement(range(2**t), n - 1))
    seen.sort(key=lambda a: sum(math.comb(a[i] + i, i + 1) for i in range(n - 1)))
    assert len(digits) == len(seen), "not a table for these numbers"
    table = {a: int(d) for a, d in zip(seen, digits)}
    assert all(0 <= p <= t for p in table.values()), "not a table with up"
    return n, t, table


def counts(n: int, t: int, table: Table) -> list[list[Fraction]]:
    """c[k][j]: the placements of the T lowest hats, each with the share
    of the sets of k players of which j go up and the others hit."""
    c = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for low in itertools.combinations_with_replacement(range(2**t), n):
        ways = math.factorial(n)
        for v in set(low):
            ways //= math.factorial(low.count(v))
        nup = nhit = 0
        for i in range(n):
            g = table[low[:i] + low[i + 1 :]]
            if g == t:
                nup += 1
            elif low[i] >> g & 1:
                nhit += 1
        for k in range(1, n + 1):
            for j in range(0, min(k, nup) + 1):
                if k - j <= nhit:
                    share = Fraction(
                        math.comb(nup, j) * math.comb(nhit, k - j), math.comb(n, k)
                    )
                    c[k][j] += ways * share
    return c


def limit(n: int, t: int, c: list[list[Fraction]]) -> list[Fraction]:
    q = [Fraction(1)]
    for k in range(1, n + 1):
        q.append(sum(c[k][j] * q[j] for j in range(k)) / (2 ** (n * t) - c[k][k]))
    return q


def play(n: int, t: int, table: Table, count: int) -> Fraction:
    """The game on `count` blocks of T hats, placement by placement."""
    size = 2 ** (t * count)
    mask = 2**t - 1
    wins = 0
    for stacks in itertools.product(range(size), repeat=n):
        ok = True
        for i in range(n):
            others = stacks[:i] + stacks[i + 1 :]
            position = 0
            for level in range(count):
                seen = tuple(sorted(o >> (t * level) & mask for o in others))
                g = table[seen]
                if g < t:
                    position = t * level + g
                    break
            if not stacks[i] >> position & 1:
                ok = False
                break
        wins += ok
    return Fraction(wins, size**n)


def main() -> int:
    n, t, table = load(sys.stdin.read())
    c = counts(n, t, table)
    q = limit(n, t, c)
    for k in range(1, n + 1):
        print(f"q_{k} = {q[k]} = {float(q[k]):.9f}")
    print(f"{n} players, table with up on {t} hats: value {q[n]} = {float(q[n]):.9f}")
    if "--levels" in sys.argv:
        count = int(sys.argv[sys.argv.index("--levels") + 1])
        for j in range(1, count + 1):
            rate = play(n, t, table, j)
            print(f"{j} levels, played: {rate} = {float(rate):.9f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
