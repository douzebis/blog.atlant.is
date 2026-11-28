# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Two players: can each best strategy be made monotone by its free choices?

usage: monotone.py N < STRATEGIES

STRATEGIES: one word per line, the best strategies on N hats (3, 4 or 5)
as best-search/best_all prints them ("crushed": one for each class of
renamings).  A strategy s is monotone when, for every position j and
every hat a, the set of the stacks t with s(t) = j is increasing or
decreasing in hat a.  Renaming the positions and exchanging the colors
keep this property.  For each strategy the program tries all the values
on its free stacks (those where another value keeps the score) and
prints the least number of pairs (j, a) that are not monotone.

Found on 2026-11-28: 3 hats, 4 strategies, all can be made monotone;
4 hats, 102 strategies, all; 5 hats, 1,014 strategies: 366 can, and 648
keep three pairs that are not monotone whatever the free choices.
"""

import itertools
import sys
import collections
import check_article as ca


def hits(n, s):
    N = 1 << n
    return sum(
        ((t >> s[u]) & 1) & ((u >> s[t]) & 1) for t in range(N) for u in range(N)
    )


def mixed(n, s):
    """the pairs (j, a) for which the set {s = j} is not monotone in hat a"""
    N = 1 << n
    out = []
    for j in range(n):
        for a in range(n):
            up = dn = False
            for x in range(N):
                if (x >> a) & 1:
                    continue
                lo, hi = s[x] == j, s[x | 1 << a] == j
                if hi and not lo:
                    up = True
                if lo and not hi:
                    dn = True
            if up and dn:
                out.append((j, a))
    return out


def variants(n, s, best):
    """all the best strategies that differ from s on its free stacks only"""
    N = 1 << n
    base = hits(n, s)
    assert base == best
    free = {}
    for t in range(N):
        ok = []
        for v in range(n):
            if v == s[t]:
                ok.append(v)
                continue
            r = s[:]
            r[t] = v
            if hits(n, r) == best:
                ok.append(v)
        if len(ok) > 1:
            free[t] = ok
    keys = sorted(free)
    for combo in itertools.product(*(free[t] for t in keys)):
        r = s[:]
        for t, v in zip(keys, combo):
            r[t] = v
        if hits(n, r) == best:
            yield r


def main():
    n = int(sys.argv[1])
    best = {3: 22, 4: 89, 5: 358}[n]
    strategies = [ca.strategy(w) for w in sys.stdin.read().split()]
    stats = collections.Counter()
    examples = {}
    for s in strategies:
        s = list(s)
        m = min((len(mixed(n, r)), r) for r in variants(n, s, best))
        stats[m[0]] += 1
        examples.setdefault(
            m[0], ("".join(map(str, s)), "".join(map(str, m[1])), mixed(n, m[1]))
        )
    print(
        n,
        "hats:",
        len(strategies),
        "best strategies; least number of non-monotone pairs over the free choices ->",
        dict(sorted(stats.items())),
    )
    for k, (a, b, mx) in sorted(examples.items()):
        print("   ", k, "e.g.", a, "->", b, mx)


if __name__ == "__main__":
    main()
