# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Write Levine's hat game (two players, n hats, symmetric strategies) as a
mixed-integer program in CPLEX LP format, for SCIP, HiGHS and the like.

Formulations:
  weak  one variable z per pair of towers, with z <= each "points at white".
  rlt   one variable y per pair of towers and pair of positions, equal to the
        product of the two choices (level-1 reformulation-linearization).
"""

import argparse
import sys

from hats_families import families, family_bound


def write_lp(
    n: int,
    formulation: str,
    symmetry: bool,
    relax: bool,
    at_least: int | None,
    cuts: list[str],
    user_cuts: list[str] | None = None,
    fixed: list[tuple[int, int]] | None = None,
) -> str:
    full = (1 << n) - 1
    # The all-black tower never hits.  The all-white tower may point anywhere
    # inside the tower and then scores 2^n - 1 hits in total, whatever the
    # rest of the strategy is; both are left out of the model, which keeps
    # it symmetric under renaming of the positions.
    towers = range(1, full)
    positions = range(n)
    objective: dict[str, int] = {"one": full}
    rows: list[str] = []
    family_rows: list[str] = []
    continuous: list[str] = []

    def white(t: int) -> list[int]:
        return [p for p in positions if (t >> p) & 1]

    for t in towers:
        rows.append(" + ".join(f"x_{t}_{p}" for p in positions) + " = 1")
        for p in white(t):
            objective[f"x_{t}_{p}"] = 1

    for t in towers:
        for u in towers:
            if u <= t:
                continue
            if formulation == "weak":
                z = f"z_{t}_{u}"
                continuous.append(z)
                objective[z] = 2
                rows.append(z + "".join(f" - x_{t}_{p}" for p in white(u)) + " <= 0")
                rows.append(z + "".join(f" - x_{u}_{q}" for q in white(t)) + " <= 0")
            else:
                for p in positions:
                    rows.append(
                        " + ".join(f"y_{t}_{p}_{u}_{q}" for q in positions)
                        + f" - x_{t}_{p} = 0"
                    )
                for q in positions:
                    rows.append(
                        " + ".join(f"y_{t}_{p}_{u}_{q}" for p in positions)
                        + f" - x_{u}_{q} = 0"
                    )
                for p in positions:
                    for q in positions:
                        y = f"y_{t}_{p}_{u}_{q}"
                        continuous.append(y)
                        if (u >> p) & (t >> q) & 1:
                            objective[y] = 2

    # The strategy's choice for some towers, to split the search into cases.
    for t, p in fixed or []:
        rows.append(f"x_{t}_{p} = 1")

    if symmetry:
        for p in range(n - 1):
            more = " + ".join(f"x_{t}_{p}" for t in towers)
            less = "".join(f" - x_{t}_{p + 1}" for t in towers)
            rows.append(f"{more}{less} >= 0")

    optional = user_cuts or []
    if (cuts or optional) and formulation != "weak":
        raise ValueError("family cuts need the weak formulation")
    for kind, members in families(n, cuts + optional).items():
        for family in members:
            # Ordered hits (s, b) with s in the family and b any tower of
            # the model.  The hits with the all-white tower are subtracted
            # from the bound, for the position it points at that suits the
            # family best (the score does not depend on that position).
            weight: dict[str, int] = {}
            for s in family:
                if s in (0, full):
                    continue
                for p in white(s):
                    weight[f"x_{s}_{p}"] = 1
                for b in towers:
                    if b != s:
                        z = f"z_{min(s, b)}_{max(s, b)}"
                        weight[z] = weight.get(z, 0) + 1
            if not weight:
                continue
            bound = family_bound(n, family)
            limit = bound.numerator // bound.denominator
            limit -= max(
                sum((s >> p) & 1 for s in family if s != full) for p in positions
            )
            if full in family:
                limit -= 1 << (n - 1)
            row = " + ".join(f"{c} {v}" for v, c in weight.items()) + f" <= {limit}"
            if kind in cuts:
                rows.append(row)
            else:
                family_rows.append(row)

    score = " + ".join(f"{c} {v}" for v, c in objective.items())
    if at_least is not None:
        rows.append(f"{score} >= {at_least}")

    lines = ["Maximize", f" obj: {score}", "Subject To"]
    lines += [f" c{i}: {row}" for i, row in enumerate(rows)]
    if family_rows:
        # Redundant rows that the solver may add only when they are violated.
        lines.append("User Cuts")
        lines += [f" u{i}: {row}" for i, row in enumerate(family_rows)]
    lines.append("Bounds")
    lines.append(" one = 1")
    lines += [f" 0 <= {v} <= 1" for v in continuous]
    binaries = [f"x_{t}_{p}" for t in towers for p in positions]
    if relax:
        lines += [f" 0 <= {v} <= 1" for v in binaries]
    else:
        lines.append("Binary")
        lines += [f" {v}" for v in binaries]
    lines.append("End")
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, required=True, help="number of hats")
    parser.add_argument("--formulation", choices=["weak", "rlt"], default="weak")
    parser.add_argument(
        "--symmetry", action="store_true", help="order positions by usage"
    )
    parser.add_argument(
        "--relax", action="store_true", help="drop integrality (LP bound)"
    )
    parser.add_argument("--at-least", type=int, default=None, help="require this score")
    parser.add_argument(
        "--cuts",
        default="",
        help="comma-separated kinds of tower families whose hint bounds are added",
    )
    parser.add_argument(
        "--user-cuts",
        default="",
        help="kinds of families whose bounds are written as user cuts, which "
        "the solver adds only when they are violated",
    )
    parser.add_argument(
        "--fix",
        default="",
        help="comma-separated TOWER:POSITION choices imposed on the strategy",
    )
    parser.add_argument("output", help="path of the .lp file to write")
    args = parser.parse_args()
    fixed = [
        (int(tower), int(position))
        for tower, position in (item.split(":") for item in args.fix.split(",") if item)
    ]
    with open(args.output, "w") as handle:
        handle.write(
            write_lp(
                args.n,
                args.formulation,
                args.symmetry,
                args.relax,
                args.at_least,
                [kind for kind in args.cuts.split(",") if kind],
                [kind for kind in args.user_cuts.split(",") if kind],
                fixed,
            )
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
