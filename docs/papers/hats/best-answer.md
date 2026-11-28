<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# The Carter strategies are best answers to themselves

Written 2026-11-28. A proof on paper, checked by programs on 1 to 9 hats
(`research/hats/` scratch programs; the recursion formulas on random
strategies). In Lean: `carter_best_answer`,
`formal/hats/Hats/BestAnswer.lean`. Track 26 of `tracks.md`.

## Statement

For a strategy `s` on `h` hats, a stack `t` and a position `j`, let

    G_s(t, j) = #{ u : t is black at s(u), and u is black at j }

the number of stacks `u` of the partner for which the pair wins when the
partner plays `s` and the player who sees `t` points at `j`. Let
`A_s(t) = #{ u : t is black at s(u) }`.

**Theorem.** For every `h >= 1`, every stack `t` and every position `j`,
`G(t, C_h(t)) >= G(t, j)` for `s = C_h`: seeing `t`, no answer is better
than the one of `C_h`, the partner playing `C_h`.

Consequences: no change of `C_h` at one stack, for one player or for
both, gains a hit. In the words of team decision theory, `C_h` is
person-by-person optimal.

## The count is linear in the stack seen

`G_s(t, j)` is the sum, over the positions `i` where `t` is black, of
`K[i][j] = #{ u : s(u) = i, u black at j }`. So the best answer to `t`
maximizes a sum of rows of one `h` by `h` matrix (the matrix `c` of
track 23, up to a constant).

## Two formulas for shifts (any strategy `s` on `n` hats)

Write `t = (l, x)`: `l` the `n` lowest hats, `x` the hats above; `B` and
`W` the all-black and all-white stacks of `n` hats; `b = 1` if `l` is
black at `s(B)`, `w = 1` if `l` is black at `s(W)`; `[h]` = 1 if hat
number `h` of `t` is black.

**Black shift** (`n` black hats under a white one send to the new hat
`n`), for `j < n`:

    G'(t, j) = 2 G(l, j) - b + [n]
    G'(t, n) = A(l)
    A'(t)    = 2 A(l) - b + [n]

**Double shift** (`n` black hats under a white hat send to hat `n`; `n`
white hats with hat `n + 1` black send to hat `n + 1`), for `j < n`:

    G'(t, j)     = 4 G(l, j) - 2 b + 2 [n]
    G'(t, n)     = 2 A(l) - w + [n + 1]
    G'(t, n + 1) = 2 A(l) - b - 2 w + [n] + 2 [n + 1]
    A'(t)        = 4 A(l) - 2 b - 2 w + 2 [n] + 2 [n + 1]

Proof: sort the stacks `u` of the partner by their `n` lowest hats; only
those with lowest hats `B` or `W` are treated differently by the shift.

## The induction

For `C_h` with `h` odd, `s(B) = s(W) = 0`, so `b = w = [0]` (the bottom
hat of `t`). Claim, for every odd `h`:

1. `G(t, C_h(t)) >= G(t, j)` for all `t`, `j`;
2. `2 G(t, C_h(t)) - A(t) >= 1` for every `t` that is not of a single
   color (the answer of `C_h` beats a fresh hat, with a margin).

`h = 1`: `G(B, 0) = 1`, `G(W, 0) = 0`, and there is no mixed stack.

From `h` to `h + 2` (`C_{h+2}` is the double shift of `C_h`), with
`g = G(l, C_h(l))`:

- `l` mixed. `C_{h+2}(t) = C_h(l)`. Among `j < h` the formula adds the
  same number to all, so 1 for `h` gives the best. Against hats `h` and
  `h + 1`: `4 g - 2 b + 2 [h]` is at least `2 A - w + [h + 1]` and
  `2 A - b - 2 w + [h] + 2 [h + 1]` because `4 g - 2 A >= 2` by 2, and
  the differences needed are at most 2. Margin:
  `2 G' - A' = 4 (2 g - A) + 2 [h] - 2 [h + 1] >= 2`.
- `l = B` (`N = 2^h`, `A = N`, `G(B, j) = N / 2`, `b = w = 1`). The
  three values are `2N - 2 + 2 [h]`, `2N - 1 + [h + 1]`,
  `2N - 3 + [h] + 2 [h + 1]`. If hat `h` is white the shift answers `h`:
  best. If it is black the answer is `C_h(B) = 0`, with `2N`: best (ties
  when hat `h + 1` is black). Margin for mixed `t`: 2.
- `l = W` (`A = 0`, `G = 0`, `b = w = 0`). Values `2 [h]`, `[h + 1]`,
  `[h] + 2 [h + 1]`. If hat `h + 1` is black the shift answers `h + 1`:
  best. Otherwise the answer is `0`, with `2 [h]`: best. Margin for
  mixed `t`: 2.

Even `h + 1` (`C_{h+1}` is the black shift of `C_h`, `h` odd):

- `l` mixed: `2 g - b + [h] >= A` by 2;
- `l = B`: values `N - 1 + [h]` below and `N` at hat `h`; hat `h` white:
  the shift answers `h`, best; black: answer `0`, tie;
- `l = W`: values `[h]` below and `0` at hat `h`: answer `0`, best.

## Remarks

- Ties exist (the changes that keep the score: 2, 4, 8, 12, 22, 36, 68,
  124 on 2 to 9 hats), so the best answer is not unique.
- The same formulas say when the shift of any strategy that is a best
  answer to itself, with margin, is again one: a way to test other
  operations (twisted double shift, resets).
