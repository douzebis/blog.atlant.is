<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# The hats paper: sheet for a deposit on HAL

Prepared 2026-11-28; nothing has been deposited. The deposit is made by
the author from the author's account. A deposit with its file, once put
online by HAL's moderators, is public and cannot be withdrawn; later
versions are added next to it (v2, v3), and all remain readable.

## File

The version to deposit is the one of the tag `hats-paper-v1` of the
repository (commit 283be0d, 2026-11-28): 18 pages, 469,572 bytes,
SHA-256 `d820b75575ca087c4c196cc7593b5bd4df23acaba96e52555dfd79da1a48d427`.
It is built by `nix-build arxiv/hats -o result-hats`
(`result-hats/paper.pdf`) and served at
<https://douzebis.github.io/blog.atlant.is/papers/hats-draft.pdf>; check
the size or the checksum of the file downloaded before the deposit. The
sources for arXiv, with the tables as ancillary files, are
`result-hats/arxiv-source.tar.gz`.

## Fields

| Field | Value |
|---|---|
| Type of document | Preprint (Prépublication) |
| Title | New bounds in Levine's hat game, and a substitution theorem |
| Author | Frédéric Ruget; IdHAL `douzebis`; ORCID `0009-0007-1956-602X`; email `fred@atlant.is`; affiliation: the structure "Chercheur indépendant = Independent researcher" of HAL's directory (HAL requires at least one affiliated author) |
| Language | English |
| Domain | Mathematics [math] / Combinatorics [math.CO]; second: Probability [math.PR]; third: Computer Science / Logic in Computer Science [cs.LO] |
| Keywords | hat puzzles; Levine's hat problem; cooperative games; lower bounds; upper bounds; formal proof; Lean |
| MSC 2020 | 91A12; 05A05; 60C05; 68V20 |
| License | CC BY 4.0 (decided 2026-11-28) |
| Related resource | <https://github.com/douzebis/blog.atlant.is> (Lean sources, programs, tables) |

## Abstract (plain text)

In Levine's hat game each of n players wears a stack of hats, black or
white at random; each sees the stacks of the others and points at one
hat of their own stack; they win when all the hats pointed at are black.
The best probability of winning, V_n, is not known for any n >= 2. We
improve the known bounds for three players and more. From above, V_3 <=
27/80 = 0.3375, against 89/256 = 0.3477, by an exhaustive computer
search in a game with hints. From below, V_3 >= 73225/261950 =
0.279538..., V_4 >= 15191/64120 = 0.236915... and V_5 >= 1981/9602 =
0.206311..., from tables whose winning positions are counted inside the
Lean proof assistant; tables counted by programs give a little more for
three to seven players, in particular with a family of strategies in
which each player decides alone when to start again on the hats above.
For two players, where V_2 = 7/20 is conjectured, we give an exact
formula for the number of winning positions of a strategy obtained by
putting one strategy in the place of a hat of another (substitution), of
which the resets and shifts used so far are cases. It yields in one line
the known strategies with floor(7 4^h / 20) winning pairs on h hats, a
second way to add two hats with the best possible gain, and a reduction
of the conjecture to finite stacks when both players use the same
strategy; we also prove that each of these strategies is a best answer
to itself, and give a lower bound for hats that are black with
probability p different from 1/2 which beats the published ones for most
p. The theorems, except the upper bound for three players, are checked
in Lean; the text says which numbers rest on programs.

## Not in the paper (state of 2026-11-28)

The tables with "up" (`tracks.md`, track 13): results of programs, no
theorem yet; at most a remark in the first version.
