# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Stand-in for SCIP in the dispatcher's tests.

usage: fake_scip.py MODE DEPTH DELAY [SCIP ARGUMENTS]

Reads the model named by the "read" command and counts its fixed choices.
A case with at least DEPTH fixed choices is reported infeasible under the
objective limit; a shallower one reaches its time limit.  Modes:
  plain   as above
  liar    reports "infeasible" without having set the objective limit
  refute  reports a solution above the limit instead of "infeasible"
  crash   kills itself on its first run (marker file in $FAKE_MARKER)
"""

import os
import pathlib
import re
import signal
import sys
import time


def main() -> int:
    mode, depth, delay = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    if "--version" in sys.argv:
        print("FAKE SCIP version 0")
        return 0
    commands = [sys.argv[i + 1] for i, word in enumerate(sys.argv) if word == "-c"]
    model = next(c.split(" ", 1)[1] for c in commands if c.startswith("read "))
    limit = next(c.rsplit(" ", 1)[1] for c in commands if "limits objective" in c)
    text = pathlib.Path(model).read_text()
    fixes = len(re.findall(r"^ c\d+: [xb]_\d+_\d+ = 1$", text, re.MULTILINE))
    marker = os.environ.get("FAKE_MARKER", "")
    if mode == "crash" and marker and not os.path.exists(marker):
        pathlib.Path(marker).write_text("crashed once\n")
        os.kill(os.getpid(), signal.SIGKILL)
    print(f"read problem <{model}>")
    if mode != "liar":
        print(f"objective value limit set to {limit}")
    sys.stdout.flush()
    time.sleep(delay)
    print()
    if fixes < depth:
        print("SCIP Status        : solving was interrupted [time limit reached]")
        primal, dual = float(limit), float(limit) + 10 - fixes
    elif mode == "refute":
        print("SCIP Status        : problem is solved [optimal solution found]")
        primal = dual = float(limit) + 0.5
    else:
        print(
            "SCIP Status        : problem is solved [infeasible] (objective limit reached)"
        )
        primal, dual = float(limit), -1e20
    print(f"Solving Time (sec) : {delay:.2f}")
    print(f"Solving Nodes      : {fixes + 1}")
    print(f"Primal Bound       : {primal:+.14e} (objective limit)")
    print(f"Dual Bound         : {dual:+.14e}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
