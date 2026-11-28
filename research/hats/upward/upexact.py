# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Three players: the exact value of a table with the symbol "up".

usage: upexact.py T < TABLE

Reads a table of up.c (2^T lines of 2^T digits; the digit T is "up")
and computes its value on infinite stacks with exact fractions,
independently of that program: the counts are taken with numpy over the
8^T placements of the lowest hats, the equations are those in the header
of up.c.
"""

import sys
from fractions import Fraction

import numpy as np


def main() -> int:
    t = int(sys.argv[1])
    size = 2**t
    rows = [line.strip() for line in sys.stdin if line.strip() and line[0] != "#"]
    assert len(rows) == size and all(len(r) == size for r in rows), "not a table"
    f = np.array([[int(ch) for ch in r] for r in rows], dtype=np.int64)
    assert f.min() >= 0 and f.max() <= t
    stacks = np.arange(size, dtype=np.int64)
    a = stacks[:, None, None]
    b = stacks[None, :, None]
    c = stacks[None, None, :]
    # what each player is told: A sees (b, c), B sees (a, c), C sees (a, b)
    told = [f[None, :, :], f[:, None, :], f[:, :, None]]
    own = [a, b, c]
    up = [np.broadcast_to(g == t, (size, size, size)) for g in told]
    hit = [
        np.broadcast_to((o >> np.minimum(g, t - 1)) & 1 == 1, (size, size, size)) & ~u
        for o, g, u in zip(own, told, up)
    ]
    fine = [u | h for u, h in zip(up, hit)]  # up, or stays and hits
    everybody_fine = fine[0] & fine[1] & fine[2]
    number_up = up[0].astype(np.int8) + up[1] + up[2]
    total = size**3
    count_a = int((everybody_fine & (number_up == 0)).sum())
    count_b = int((everybody_fine & (number_up == 1)).sum())
    count_r = int((number_up == 3).sum())
    value = Fraction(2 * count_a + count_b, 2)
    for i, j, k in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        # the pair (i, j) goes up and k stays and hits
        pair_up = int((up[i] & up[j] & hit[k]).sum())
        both_stay = int((hit[i] & hit[j]).sum())
        one_up = int((up[i] & hit[j]).sum()) + int((up[j] & hit[i]).sum())
        both_up = int((up[i] & up[j]).sum())
        d = Fraction(2 * both_stay + one_up, 2 * (total - both_up))
        value += pair_up * d
    value /= total - count_r
    print(f"3 players, table with up on {t} hats: value {float(value):.9f}")
    print(f"exactly {value}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
