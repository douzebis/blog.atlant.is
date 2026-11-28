<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# The game of hats: tracks to explore

A list kept up to date, with what each track could give and what it
costs. State on 2026-11-28. Done tracks move to the end with their
outcome; the results themselves are in `stock-2026-11-28.md`.

## Open

| # | Track | Could give | Cost | Source of the idea |
|---|---|---|---|---|
| 1 | **Five players and more.** Symmetric tables on 3 or 4 hats for 5 to 12 players, by the search that worked for 3 and 4; the limit formula is proved for every number of players | new lower bounds for `V_5` to `V_12` (those of Buhler et al. come from Latin squares on lowest black hats, not from a search) | small: a table is indexed by multisets of stacks | our Theorem 7; the bounds list of Buhler et al. |
| 2 | **Resets that overlap.** Start again on hats that overlap the block just read (Velleman and Wagon, even case; S1 of Buhler et al.) | better limits for 3 and 4 players from the tables we have; a theorem for overlapping resets | small for the experiment | the book of Velleman and Wagon |
| 3 | **Other rules to go up**, and tables made for them: a rule is a table over the kinds (white, black, mixed) of the stacks seen; about two million rules with one hat added | a better recursion than the reset for 3 players | small to try, medium to exploit | proofs of `wins3_reset` and `wins3_sub` side by side |
| 4 | **Biased coins.** Is `V(p)` the white-reset bound for small `p`? Best strategies on 3 to 5 hats at fixed `p`; three players with biased coins | a conjecture with evidence; maybe a better bound near 1/2 | small | `val_sub` |
| 5 | **Lean counts of larger tables** (seven hats, three players), by counting each multiset of stacks once | the bound 0.279603 with nothing trusted | small | `decide +kernel` on 262,144 placements |
| 6 | **Strategies that read the lowest black hats only**, or machines that read hats from the bottom, for 3 players | strategies on infinite stacks with a description; Reyes's matrices give 0.2617 | medium | `carter_cut`; Wagon's notes |
| 7 | **Stromquist's hand proof that 89 is best on four hats**, and his Hamming-distance form of upper bounds | a Lean proof without a compiled search; a second road to upper bounds | unknown: the argument is not published | Wagon's notes |
| 8 | **The hint game as equations**: prove that the expected number of equations given up is at least `2^d / 20` | the conjecture `V = 7/20` | large; a long shot | `hint_lines.py` |
| 9 | **One more hat gains at most a constant** (`h(n+1) <= 4 h(n) + c`) | `V <= 0.3503` from five hats | unknown; no route found | brainstorm of 2026-11-28 |
| 10 | **Six hats, two players**: is 1,433 best, also for two different strategies (Wagon's second question)? | a certified best score, or a counterexample to the conjecture | large by search; `H_5` would settle it | Wagon's notes; Proposition 17 |
| 11 | **A certified search on five hats** | Proposition 13 for four hats added, in Lean | medium to large | the one loose end of the Lean front |
| 12 | **Ask Wagon or Roche** about "64/225 with the reset strategy" for three players | removes a doubt on our three-player bound | an email | Wagon's notes |
| 13 | **Tables with the symbol "up"** (a form of track 3): an entry of the table is a position or "up", which means forget the block and play the same table above; each player decides alone. The win rate on infinite stacks follows from counts (`research/hats/upward/up.c`): one player up alone hits with probability 1/2, a pair up hits with its own probability `d`, given by an equation of the same kind. The reset by itself is one such table | better bounds for 3 players from small tables: results of 2026-11-28, recounted exactly: 0.278219, 0.279306, 0.279561, 0.279615, 0.279621 on 4 to 8 hats (resets: 0.278052, 0.279125, 0.279538, 0.279603, 0.279612); four players on 3 hats 0.234885, five players 0.206321; in the paper as results of programs | small; longer runs and larger tables for 4 to 7 players remain | writing the mixed cases of `wins3_reset` |
| 14 | **"Up" for four players and more** (first results 2026-11-28, recounted exactly: 4 players 0.236968 on 4 hats, 5 players 0.206616, 6 players 0.187446, 7 players no gain; in the paper as results of programs): needs the probability of every subset of players hitting together; with symmetric tables, one number per size | better bounds for `V_4` to `V_6` from the tables of track 1 | small to medium | track 13 |
| 15 | **A theorem and a Lean proof for tables with "up"** (the theorem is done, 2026-11-28: `Hats/Up.lean`, `winsS_up` and `tendsto_rateS`, any number of players; what remains is to count particular tables in Lean: for three players on six hats, about 15 counts of 262,144 placements, or one pass that packs the counts in one large number): the value formula as a limit of finite strategies (truncate after `j` levels, point at the bottom hat) | makes the bounds of track 13 proved | medium | track 13 |
| 16 | **Several tables in turn**: level `j` plays table `j mod 2`; or "up" to a different table according to what was seen (a finite machine whose states are tables) | more freedom than one table; contains track 6 | medium | track 13 |
| 17 | **"Up" for two players**, as evidence for the conjecture: best value over all tables with "up" | done for 3 hats (all 65,536 tables: exactly 7/20) and by climbing on 4 and 5 hats (7/20, never more): a wider class of strategies on infinite stacks that does not pass 7/20 | done 2026-11-28; could be made exhaustive on 4 hats (5^16 tables, with symmetries) | track 13 |
| 18 | **An upper bound for three players.** The published bounds are far apart: `0.2796 <= V_3 <= 89/256 = 0.3477` (Roche, in Buhler et al., by a hint to A with 2 candidates and a hint to B with 6, and all the plans of C). With a hint to B of 14 candidates (the affine functions on 3 bits) a search over C's plans finds no more than 0.3265, and 0.3289 with the 20 columns of weight 3 on 6 levels (`research/hats/hint3/hintc.c`; the program finds 267/768 again for the published case). These are lower estimates of what an exhaustive search would prove | **`V_3 <= about 0.33`**, a large step from 0.3477, if the search over C's plans (28 pairs of columns) can be made exhaustive: bound a plan by the average of its restrictions to 6 of B's columns (max of a sum is at most the sum of the max), table of the 4.2 million plans on 12 pairs, branch and bound as in `hint-search/hint4.c` | medium to large: one or two days of work and a long run | Kalai's post (comment of Roche); the proof in Buhler et al. |
| 19 | **Hints to all three players** (a finite game, solved by CP-SAT, `hint3/hint3.py`) | nothing: 0.3869 with hints of 2, 6 and 14 candidates, 5/12 with 6, 6, 6; a hint to everybody is too generous, as for two players | done 2026-11-28 | track 18 |
| 20 | **A table for each player**, or one table without symmetry, for three players (`research/hats/plans3/plans3.c`) | first runs: no gain (136 wins on 3 hats either way; 1126 on 4 hats with one table, 1123 with three; less on 5 hats in two minutes). Symmetric tables seem to lose nothing | small; could be settled on 3 hats by an exhaustive search | reading Theorem 12 of the paper, which does not ask for symmetry |
| 21 | **A machine with several states per player** (track 16, made precise): a player in state `q` reads the block seen and either points or goes up in state `q'`; the value is the solution of a linear system over the triples of states | larger than tables with "up"; the gains of "up" are in the fifth decimal, so the hope is modest | medium | track 13 |
| 22 | **Two players: does one strategy for both lose anything?** The paper's lower bounds and its reduction of the conjecture are for plans in which both players use the same strategy; no proof is known to us that the best value over such plans is `V_2` | either a proof (then the reduction is about `V_2` itself), or a pair of different strategies that beats the best single one on some number of hats (for 5 hats the hint bound says no: 358 either way) | small to try by program on 6 hats; unknown for a proof | the review of 2026-11-28 |

## Done on 2026-11-27 and 28

Substitution; the twisted double shift; resets for any number of
players; bounds for three and four players; white resets for biased
coins; the hint game read by lines; the literature check; the Lean
front. See the stock document.
