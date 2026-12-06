# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Split pilot: run cases of the 6-hat model with a node or time limit.

usage: pilot.py JOBS NODES SECONDS FIX [FIX ...]     (FIX like 7:0,56:3 or "-")
Prints one line per case: fixes, status, nodes, open nodes, dual bound.
"""

import concurrent.futures
import pathlib
import re
import subprocess
import sys

REPO = pathlib.Path("/home/experiment/code/levine-hats")
OUT = REPO / "out" / "pilot"
LOGS = pathlib.Path("/tmp/levine-hats-pilot")


def run(fix: str, nodes: str, seconds: str) -> str:
    name = fix.replace(":", "p").replace(",", "_") if fix != "-" else "root"
    model = OUT / f"{name}.lp"
    args = [
        "python",
        "hats_lp.py",
        "-n",
        "6",
        "--cuts",
        "weight",
        "--user-cuts",
        "coset1",
    ]
    if fix != "-":
        args += ["--fix", fix]
    subprocess.run(args + [str(model)], cwd=REPO, check=True)
    log = LOGS / f"{name}-n{nodes}.log"
    with log.open("w") as handle:
        handle.write(f"pilot case, fixes {fix}\n")
        handle.flush()
        subprocess.run(
            [
                "scip",
                "-c",
                f"read {model}",
                "-c",
                "set limits objective 1433.5",
                "-c",
                f"set limits nodes {nodes}",
                "-c",
                f"set limits time {seconds}",
                "-c",
                "set display freq 200",
                "-c",
                "optimize",
                "-c",
                "quit",
            ],
            stdout=handle,
            stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
            check=False,
        )
    text = log.read_text()

    def grab(pattern: str) -> str:
        found = re.search(pattern, text)
        return found.group(1).strip() if found else "?"

    return (
        f"{fix:28s} {grab(r'SCIP Status +: (.*)'):55s} nodes {grab(r'Solving Nodes +: (\d+)'):>7s}"
        f"  dual {grab(r'Dual Bound +: (\S+)')}"
    )


def main() -> None:
    jobs, nodes, seconds = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    OUT.mkdir(parents=True, exist_ok=True)
    LOGS.mkdir(exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for line in pool.map(lambda f: run(f, nodes, seconds), sys.argv[4:]):
            print(line, flush=True)


main()
