# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Write Levine's hat game with two players, n hats and possibly different
strategies for the two players as a mixed-integer program in CPLEX LP format.

Player A wears tower t and sees tower u; she points at position f(u).
Player B wears tower u and sees tower t; he points at position g(t).
The pair (t, u) is a hit when bit f(u) of t and bit g(t) of u are both 1.
"""

import argparse
import sys


def write_lp(
    n: int,
    weights: list[int] | None = None,
    fixed: list[tuple[int, int]] | None = None,
) -> str:
    full = (1 << n) - 1
    # A player who sees an all-black tower cannot win, so tower 0 is left out.
    towers = range(1, full + 1)
    # With `weights`, player A's tower is restricted to the towers with these
    # numbers of white hats; the optimum is then the hint bound U(F) of
    # hats_families.py for that family F.
    worn = [t for t in towers if weights is None or t.bit_count() in weights]
    positions = range(n)
    rows: list[str] = []
    hits: list[str] = []

    def white(t: int) -> list[int]:
        return [p for p in positions if (t >> p) & 1]

    for u in towers:
        rows.append(" + ".join(f"a_{u}_{p}" for p in positions) + " = 1")
    for t in worn:
        rows.append(" + ".join(f"b_{t}_{p}" for p in positions) + " = 1")
    # Facing an all-white tower, every position inside the tower gives the
    # same number of hits, so that choice can be fixed for both players
    # (when all towers can be worn).
    if weights is None:
        rows.append(f"a_{full}_0 = 1")
        rows.append(f"b_{full}_0 = 1")

    # Player B's choice for some towers, to split the search into cases.
    for t, p in fixed or []:
        rows.append(f"b_{t}_{p} = 1")

    for t in worn:
        for u in towers:
            z = f"z_{t}_{u}"
            hits.append(z)
            rows.append(z + "".join(f" - a_{u}_{p}" for p in white(t)) + " <= 0")
            rows.append(z + "".join(f" - b_{t}_{q}" for q in white(u)) + " <= 0")

    lines = ["Maximize", " obj: " + " + ".join(hits), "Subject To"]
    lines += [f" c{i}: {row}" for i, row in enumerate(rows)]
    lines.append("Bounds")
    lines += [f" 0 <= {z} <= 1" for z in hits]
    lines.append("Binary")
    lines += [f" a_{u}_{p}" for u in towers for p in positions]
    lines += [f" b_{t}_{p}" for t in worn for p in positions]
    lines.append("End")
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, required=True, help="number of hats")
    parser.add_argument(
        "--weights",
        default=None,
        help="comma-separated numbers of white hats allowed in player A's tower",
    )
    parser.add_argument(
        "--fix",
        default="",
        help="comma-separated TOWER:POSITION choices imposed on player B",
    )
    parser.add_argument("output", help="path of the .lp file to write")
    args = parser.parse_args()
    with open(args.output, "w") as handle:
        weights = None
        if args.weights is not None:
            weights = [int(w) for w in args.weights.split(",")]
        fixed = [
            (int(tower), int(position))
            for tower, position in (
                item.split(":") for item in args.fix.split(",") if item
            )
        ]
        handle.write(write_lp(args.n, weights, fixed))
    return 0


if __name__ == "__main__":
    sys.exit(main())
