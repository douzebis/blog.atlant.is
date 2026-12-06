# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Close one case completely by adaptive splitting (scratch prototype).

usage: nest.py JOBS CAP_SECONDS ROOT_FIX      (ROOT_FIX like 7:3,11:3)
A case that does not close within the cap is split on the next weight-3
tower.  Results are appended to results.jsonl; a rerun skips recorded cases.
"""

import json
import pathlib
import queue
import re
import subprocess
import sys
import threading

REPO = pathlib.Path("/home/experiment/code/levine-hats")
sys.path.insert(0, str(REPO))
from hats_cases import choice_classes  # noqa: E402

WORK = pathlib.Path("/tmp/levine-hats-nest")
ORDER = [t for t in range(1, 63) if t.bit_count() == 3]
lock = threading.Lock()


def name(fixed):
    return ",".join(f"{t}:{p}" for t, p in sorted(fixed))


def solve(fixed, cap):
    label = name(fixed)
    stem = label.replace(":", "p").replace(",", "_")
    model = WORK / "models" / f"{stem}.lp"
    subprocess.run(
        [
            "python",
            "hats_lp.py",
            "-n",
            "6",
            "--cuts",
            "weight",
            "--user-cuts",
            "coset1",
            "--fix",
            label,
            str(model),
        ],
        cwd=REPO,
        check=True,
    )
    log = WORK / "logs" / f"{stem}.log"
    with log.open("w") as handle:
        handle.write(f"nest case, fixes {label}\n")
        handle.flush()
        subprocess.run(
            [
                "scip",
                "-c",
                f"read {model}",
                "-c",
                "set limits objective 1433.5",
                "-c",
                f"set limits time {cap}",
                "-c",
                "set display freq 1000",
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
    model.unlink()
    text = log.read_text()
    status = re.search(r"SCIP Status +: (.*)", text)
    nodes = re.search(r"Solving Nodes +: (\d+)", text)
    seconds = re.search(r"Solving Time \(sec\) : (\S+)", text)
    state = status.group(1) if status else "no status"
    if "infeasible" in state:
        kind = "closed"
    elif "time limit" in state:
        kind = "split"
    else:
        kind = "other: " + state
    return {
        "case": label,
        "kind": kind,
        "nodes": int(nodes.group(1)) if nodes else -1,
        "seconds": float(seconds.group(1)) if seconds else -1.0,
    }


def main():
    jobs, cap, root = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    (WORK / "models").mkdir(parents=True, exist_ok=True)
    (WORK / "logs").mkdir(exist_ok=True)
    results = WORK / "results.jsonl"
    known = {}
    if results.exists():
        for line in results.read_text().splitlines():
            entry = json.loads(line)
            known[entry["case"]] = entry
    todo = queue.Queue()
    todo.put(
        frozenset((int(t), int(p)) for t, p in (i.split(":") for i in root.split(",")))
    )

    def worker():
        while True:
            fixed = todo.get()
            try:
                entry = known.get(name(fixed))
                if entry is None:
                    entry = solve(fixed, cap)
                    with lock, results.open("a") as handle:
                        handle.write(json.dumps(entry) + "\n")
                        handle.flush()
                if entry["kind"] == "split":
                    done = {t for t, _ in fixed}
                    tower = next(t for t in ORDER if t not in done)
                    for cls in choice_classes(6, fixed, tower):
                        todo.put(fixed | {(tower, cls[0])})
            finally:
                todo.task_done()

    for _ in range(jobs):
        threading.Thread(target=worker, daemon=True).start()
    todo.join()
    print("all cases done")


main()
