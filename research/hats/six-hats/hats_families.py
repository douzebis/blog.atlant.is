# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Valid inequalities for Levine's hat game from "hint" arguments.

Following Buhler et al. (arXiv 1407.4711, Section 3): tell player A that her
tower belongs to a family F of towers.  Player B, who sees her tower, picks a
position on his own head; this partitions F into classes (one per position
picked).  Player A, who sees B's tower, then points at one position.  Hence,
whatever the two strategies are,

    hits(F) := #{(s, b) : s in F, (s, b) is a hit}  <=  U(F),

    U(F) = 2^n * max over partitions of F into at most n classes of
           2^(-C) * sum over u in {0,1}^C of
           max over positions i of #{s in F : s white at i, u[class(s)] = 1}.

The bound holds for different strategies of the two players, so also for a
common one.  `family_bound` computes U(F) by enumerating the partitions.
"""

import argparse
import itertools
import math
import sys
from fractions import Fraction


# Bounds for the weight classes of 6 hats (all towers with a given number of
# white hats), too large for the enumeration below.  Computed with SCIP as
# the optimum of the two-strategy game with player A's tower restricted to
# the class (hats_lp_asym.py --weights).  Weight 3 was split into 14 cases
# by fixing player B's choice for up to four towers (hats_lp_asym.py --fix),
# each case showing that no split scores more than 468; one case attains
# 468.  Those solver logs are in history/weight-3-first-proof; the three
# bounds were proved again in exact arithmetic, see claims/weight-2,
# claims/weight-3 and claims/weight-4.
WEIGHT_CLASS_BOUNDS = {(6, 2): 267, (6, 3): 468, (6, 4): 427}


def family_bound(n: int, family: list[int]) -> Fraction:
    """U(F) for a family of towers on n hats (exact, or an upper bound for
    the families listed in WEIGHT_CLASS_BOUNDS)."""
    size = len(family)
    weights = {s.bit_count() for s in family}
    if len(weights) == 1:
        weight = weights.pop()
        known = WEIGHT_CLASS_BOUNDS.get((n, weight))
        if known is not None and size == math.comb(n, weight):
            return Fraction(known)
    # white[i]: bitmask of the members of the family that are white at i.
    white = [
        sum(1 << k for k, s in enumerate(family) if (s >> i) & 1) for i in range(n)
    ]
    best = Fraction(0)
    classes: list[int] = []  # bitmask of members, one per class

    def value() -> Fraction:
        count = len(classes)
        total = 0
        for chosen in range(1, 1 << count):
            active = 0
            for c in range(count):
                if (chosen >> c) & 1:
                    active |= classes[c]
            total += max((active & white[i]).bit_count() for i in range(n))
        return Fraction(total, 1 << count)

    def extend(member: int) -> None:
        nonlocal best
        if member == size:
            best = max(best, value())
            return
        bit = 1 << member
        for c in range(len(classes)):
            classes[c] |= bit
            extend(member + 1)
            classes[c] ^= bit
        if len(classes) < n:
            classes.append(bit)
            extend(member + 1)
            classes.pop()

    extend(0)
    return best * (1 << n)


def subgroups(n: int, dimension: int) -> list[list[int]]:
    """All subgroups of (Z/2)^n of the given dimension, as sorted lists."""
    found = set()
    for basis in itertools.combinations(range(1, 1 << n), dimension):
        span = {0}
        for vector in basis:
            span |= {x ^ vector for x in span}
        if len(span) == 1 << dimension:
            found.add(tuple(sorted(span)))
    return [list(group) for group in sorted(found)]


def families(n: int, kinds: list[str]) -> dict[str, list[list[int]]]:
    """Candidate families of towers, grouped by kind."""
    towers = range(1 << n)
    result: dict[str, list[list[int]]] = {}
    if "weight" in kinds:
        result["weight"] = [
            [t for t in towers if t.bit_count() == w] for w in range(1, n + 1)
        ]
    for dimension in (1, 2, 3):
        name = f"coset{dimension}"
        if name not in kinds:
            continue
        cosets = set()
        for group in subgroups(n, dimension):
            for shift in towers:
                cosets.add(tuple(sorted(x ^ shift for x in group)))
        result[name] = [list(coset) for coset in sorted(cosets)]
    if "ball" in kinds:
        result["ball"] = [[t] + [t ^ (1 << i) for i in range(n)] for t in towers]
    if "sphere" in kinds:
        result["sphere"] = [[t ^ (1 << i) for i in range(n)] for t in towers]
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, required=True, help="number of hats")
    parser.add_argument(
        "--kinds",
        default="weight,coset1,coset2,coset3,ball,sphere",
        help="comma-separated kinds of families",
    )
    args = parser.parse_args()
    for kind, members in families(args.n, args.kinds.split(",")).items():
        bounds: dict[Fraction, int] = {}
        for family in members:
            bound = family_bound(args.n, family)
            bounds[bound] = bounds.get(bound, 0) + 1
        sizes = sorted({len(family) for family in members})
        summary = ", ".join(
            f"{count} x U={float(bound):g} ({float(bound) / (len(members[0]) << args.n):.4f})"
            for bound, count in sorted(bounds.items())
        )
        print(f"n={args.n} {kind}: {len(members)} families of size {sizes}: {summary}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
