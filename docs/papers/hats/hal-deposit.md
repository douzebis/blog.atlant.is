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

`result-hats/paper.pdf`, built by `nix-build arxiv/hats -o result-hats`
(the same file as <https://douzebis.github.io/blog.atlant.is/papers/hats-draft.pdf>).
Before the deposit: decide the date line (it says "draft"), and name in
the paper the commit of the repository that the Lean names refer to.

## Fields

| Field | Value |
|---|---|
| Type of document | Preprint, working paper (Pré-publication, document de travail) |
| Title | Substitutions and resets in Levine's hat game: a structure theorem and new lower bounds |
| Author | Frédéric Ruget; IdHAL `douzebis`; ORCID `0009-0007-1956-602X`; email `fred@atlant.is`; affiliation: the structure "Chercheur indépendant = Independent researcher" of HAL's directory (HAL requires at least one affiliated author) |
| Language | English |
| Domain | Mathematics [math] / Combinatorics [math.CO]; second: Probability [math.PR]; third: Computer Science / Logic in Computer Science [cs.LO] |
| Keywords | hat puzzles; Levine's hat problem; cooperative games; lower bounds; formal proof; Lean |
| MSC 2020 | 91A12; 05A05; 60C05; 68V20 |
| License | CC BY 4.0 (decided 2026-11-28) |
| Related resource | <https://github.com/douzebis/blog.atlant.is> (Lean sources, programs, tables) |

## Abstract (plain text)

In Levine's hat game each of n players wears a stack of hats, black or
white at random; each sees the stacks of the others and points at one
hat of their own stack; they win when all the hats pointed at are black.
We give an exact formula for the number of winning positions of a
strategy obtained by putting one strategy in the place of a hat of
another (substitution), of which the resets and shifts used so far are
cases. For two players it yields in one line a known family of
strategies with floor(7 4^h / 20) winning pairs on h hats, a second way
to add two hats with the best possible gain, and a reduction of the
conjecture V_2 = 7/20 to finite stacks. With the same tools we improve
the best known lower bounds: for three players, V_3 >= 73225/261950 =
0.279538...; for four players, V_4 >= 15191/64120 = 0.236915...; for
five players, V_5 >= 1981/9602 = 0.206311...; and for two players with
hats black with probability p different from 1/2, a bound that beats the
published ones for most p. The statements, and the counts of the tables
behind these three bounds, are checked in the Lean proof assistant.
Tables counted by programs give slightly more for three, six and seven
players, and a wider family of strategies, in which each player decides
alone when to start again on the hats above, a little more again. In the
other direction, an exhaustive computer search gives V_3 <= 27/80 =
0.3375, against 89/256 = 0.3477.

## Not in the paper (state of 2026-11-28)

The tables with "up" (`tracks.md`, track 13): results of programs, no
theorem yet; at most a remark in the first version.
