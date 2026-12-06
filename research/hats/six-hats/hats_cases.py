# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Check that a list of solved cases covers a whole family bound.

The bound U(F) for a weight class F (hats_families.py) is computed with
hats_lp_asym.py as a two-strategy game.  When that is too hard as one
problem, it is split into cases by fixing player B's choice for a few towers
of F (hats_lp_asym.py --fix), one tower after the other.

Renaming the positions maps towers to towers, weight classes to themselves
and strategies to strategies with the same number of hits.  So, at a node of
the splitting tree where the choices S = {(tower, position), ...} are fixed,
two choices p and q for the next tower t are equivalent when some renaming
keeps S and t unchanged and sends p to q: only one of them needs solving.

This script rebuilds the splitting tree from the solver logs of the leaf
cases and checks that, at every node, each class of equivalent choices is
covered by a solved leaf or by a node that is itself covered.  A log counts
as solved when SCIP reports the case infeasible under the expected objective
limit, that is, no strategy in the case scores more than the claimed bound.

The first line of each log names the choices fixed in the case.  It was
written by the launching command, not by the solver; rebuilding the model
with hats_lp_asym.py --fix and solving it again is the way to check a log.
"""

import argparse
import itertools
import pathlib
import re
import sys

Fixes = frozenset[tuple[int, int]]


def rename(n: int, permutation: tuple[int, ...], tower: int) -> int:
    """The tower obtained by moving the hat at position i to permutation[i]."""
    return sum(1 << permutation[i] for i in range(n) if (tower >> i) & 1)


def choice_classes(
    n: int, fixed: Fixes, tower: int, independent: bool = False
) -> list[list[int]]:
    """Positions for `tower`, grouped into classes of equivalent choices.

    A renaming of the hats that keeps `tower` and the fixed choices maps a
    strategy of the case to a strategy of the case with the same score, so
    two positions exchanged by such a renaming need only one case.

    With `independent` (model with two strategies, hats_lp_asym.py), the
    positions of player A's tower and those of player B's tower are renamed
    separately, by s and r: the pair (t, u) becomes (s(t), r(u)), a fixed
    choice (t, p) of player B becomes (s(t), r(p)), and hits are kept.  The
    renaming s must keep `tower` and send fixed towers to fixed towers; r
    is then imposed on the positions already chosen (and must be a
    one-to-one map there) and free on the others.
    """
    if not independent:
        keeping = [
            g
            for g in itertools.permutations(range(n))
            if rename(n, g, tower) == tower
            and frozenset((rename(n, g, t), g[p]) for t, p in fixed) == fixed
        ]
        images = [{g[position] for g in keeping} for position in range(n)]
    else:
        choice = dict(fixed)
        chosen = set(choice.values())
        images = [
            {position} if position in chosen else set(range(n)) - chosen
            for position in range(n)
        ]
        for s in itertools.permutations(range(n)):
            if rename(n, s, tower) != tower:
                continue
            moved = {t: rename(n, s, t) for t in choice}
            if set(moved.values()) != set(choice):
                continue
            r = {choice[t]: choice[moved[t]] for t in choice}
            if any(
                (choice[a] == choice[b]) != (choice[moved[a]] == choice[moved[b]])
                for a in choice
                for b in choice
            ):
                continue
            for position, image in r.items():
                images[position].add(image)
    classes: list[list[int]] = []
    seen: set[int] = set()
    for position in range(n):
        if position not in seen:
            orbit = sorted(images[position])
            seen.update(orbit)
            classes.append(orbit)
    return classes


def read_log(path: pathlib.Path, limit: str) -> tuple[Fixes, bool] | None:
    """The choices fixed in a case log and whether the log shows it solved.

    Returns None for a log that does not describe a case.
    """
    text = path.read_text()
    first = text.split("\n", 1)[0]
    match = re.search(r"fixes ([0-9:,]+)$", first)
    if match is None:
        return None
    fixed = frozenset(
        (int(tower), int(position))
        for tower, position in (item.split(":") for item in match.group(1).split(","))
    )
    solved = (
        f"objective value limit set to {limit}" in text
        and "problem is solved [infeasible]" in text
    )
    return fixed, solved


def covered(
    n: int, fixed: Fixes, leaves: set[Fixes], used: set[Fixes], report: list[str]
) -> bool:
    """Whether every strategy that agrees with `fixed` lies in a solved leaf,
    up to renaming of the positions."""
    if fixed in leaves:
        used.add(fixed)
        return True
    # The towers on which the cases below this node fix one more choice.
    towers_fixed = {t for t, _ in fixed}
    candidates = {
        t
        for leaf in leaves
        if fixed < leaf
        for t, _ in leaf - fixed
        if t not in towers_fixed
    }
    label = ",".join(f"{t}:{p}" for t, p in sorted(fixed)) or "(no choice fixed)"
    for tower in sorted(candidates):
        trial: set[Fixes] = set()
        notes: list[str] = []
        if all(
            any(
                covered(n, fixed | {(tower, p)}, leaves, trial, notes)
                for p in positions
            )
            for positions in choice_classes(n, fixed, tower)
        ):
            used.update(trial)
            classes = choice_classes(n, fixed, tower)
            report.append(f"{label}: split on tower {tower}, choice classes {classes}")
            report.extend(notes)
            return True
    return False


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, required=True, help="number of hats")
    parser.add_argument(
        "--limit",
        required=True,
        help="objective limit given to the solver, as it prints it (e.g. 468.5)",
    )
    parser.add_argument("logs", help="directory holding the solver logs of the cases")
    args = parser.parse_args()

    leaves: set[Fixes] = set()
    for path in sorted(pathlib.Path(args.logs).iterdir()):
        case = read_log(path, args.limit)
        if case is None:
            continue
        fixed, solved = case
        if solved:
            leaves.add(fixed)
        else:
            print(f"not solved: {path.name}")

    used: set[Fixes] = set()
    report: list[str] = []
    complete = covered(args.n, frozenset(), leaves, used, report)
    for line in report:
        print(line)
    print(f"solved cases: {len(leaves)}, needed for the cover: {len(used)}")
    print("COMPLETE" if complete else "INCOMPLETE")
    return 0 if complete else 1


if __name__ == "__main__":
    sys.exit(main())
