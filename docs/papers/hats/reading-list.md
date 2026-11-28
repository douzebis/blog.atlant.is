<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# The game of hats: papers to read

Harvested on 2026-11-28 by a search of the web. **Nothing here has been
read**: each line rests on the abstract page of arXiv or on a search
snippet, and the "why" is a guess. Angles: (a) the matrix `c` of
level-one coefficients and `tr(c^2) <= 2/5` (track 23); (b) monotone
level sets, influences (track 24); (c) hints as finite games, upper
bounds, three players (track 18); (d) self-similar strategies.

| # | Paper | What the abstract says | Why read it |
|---|---|---|---|
| 1 | S. Heilman, *On the Propeller Conjecture*, arXiv:2610.32158 (2026) | the sum of the squared lengths of the Gaussian first moments of the parts of a partition is at most 9/(8 pi); equality for three sectors of 120 degrees | (a): the Gaussian form of a bound on the sum of the level-one weights of the parts; the method more than the bound (on the cube that sum reaches 1/2) |
| 2 | S. Khot, A. Naor, *Approximate kernel clustering*, arXiv:0807.4626 (2008); and Heilman, Jagannath, Naor, arXiv:1112.2993 | a quadratic form in the first moments of the parts of a partition, with a matrix B; the propeller conjecture stated | (a): `tr(c^2)` has this shape, parts and coordinates crossed |
| 3 | F. Chang, H. Liu, M. Liu, *The sharp diagonal spectral correlation inequality on the discrete cube*, arXiv:2606.32024 (2026); F. Chang, arXiv:2606.08958 | for increasing f, g: Cov(f, g) is at least 4 times a sum of |S| fhat(S)^2 ghat(S)^2, sharp | (b): products of level-one coefficients of two monotone parts against covariances, which are known for the parts of a partition |
| 4 | F. Chang, Y. Chen, *Talagrand-type correlation inequalities for submodular and supermodular functions on the hypercube*, arXiv:2510.22307 | covariance at least a constant times the sum of products of influences, without logarithm, under modularity | (a), (b), if the level sets have the modularity asked |
| 5 | G. Kalai, N. Keller, E. Mossel, *On the correlation of increasing families*, arXiv:1511.04600 | Talagrand's bound on the correlation of increasing families, strengthened; noise decreases correlation for monotone events | (b): the entry to "products of influences against correlation" |
| 6 | S. Heilman, A. Tarter, *Three candidate plurality is stablest for small correlations*, arXiv:2011.05583 | the most noise-stable partitions of Gaussian space in m parts live in dimension m - 1 | (a): for small correlation, noise stability is the level-one weight |
| 7 | S. Heilman, E. Mossel, J. Neeman, *Standard simplices and pluralities are not the most noise stable*, arXiv:1403.0885 | with parts of unequal measures the standard simplex is not best | (a): a warning, our parts are very unequal |
| 8 | F. Brandao, A. Harrow, *Quantum de Finetti theorems under local measurements with applications*, arXiv:1210.6367 | the value of a free game (independent questions) by linear programming | (c): hint games are free games |
| 9 | S. Aaronson, R. Impagliazzo, D. Moshkovitz, *AM with multiple Merlins*, arXiv:1401.6848 | the value of a free game is close to that of a small random subgame | (c): why a hint with few candidates could be close to the game |
| 10 | D. Castro-Silva, F. de Oliveira Filho, L. Slot, F. Vallentin, *A recursive theta body for hypergraphs*, arXiv:2206.03929 | the theta number for hypergraphs; triangle-avoiding sets in the cube | upper bounds for three players through independent sets (Alon et al.) |
| 11 | Y. Filmus, K. Golubev, N. Lifshitz, *High dimensional Hoffman bound and applications in extremal combinatorics*, arXiv:1911.02297 | Hoffman's eigenvalue bound for hypergraphs, sharp on tensor powers | the same, by eigenvalues |
| 12 | Y. Fang, H. Huang, *Average pairwise Hamming distance of a subset in a hypercube*, arXiv:2610.40486 (2026) | sets of density 1/8: a sharp bound, equality for subcubes | (a): sharp level-one bounds at dyadic densities, for single parts |
| 13 | L. Yu, V. Tan, *Common information, noise stability, and their extensions*, arXiv:2211.01788 | a survey: non-interactive correlation distillation, stability conjectures | (a): one reference for agreement without communication |
| 14 | R. Baber, D. Christofides, A. Dang, S. Riis, E. Vaughan, *Graph guessing games and non-Shannon information inequalities*, arXiv:1410.8349 | guessing games where all must be right: entropy inequalities by linear programming, and their limits | (c): another relaxation for a game where all must be right |
| 15 | R. Eldan, G. Kindler, N. Lifshitz, D. Minzer, *Isoperimetric inequalities made simpler*, arXiv:2204.06686 | elementary proofs of the inequalities of Talagrand and of Eldan and Gross | (b): edge boundary, influences and variance, part by part |

Seen in passing: Kamath, Kumar, Manurangsi, arXiv:2604.06590 (when
majority fails, correlation distillation); De, Mossel, Neeman,
arXiv:1701.01485; Chang, Liu, Liu, arXiv:2609.19123 (a claimed proof of
Chvatal's conjecture by a correlation inequality; status not checked).

Searches that found nothing: functions `x -> x_{f(x)}` with crossed
roles; games with independent sources where each party chooses an
index; the level-one weight summed over the parts of a partition of the
cube (only the Gaussian line above); who cites Buhler et al. beyond the
papers we have (the citation service refused most requests).

## Added by our own searches (2026-11-28), on neighboring subjects

Again nothing read; search results only.

| # | Paper | What the search result says | Why read it |
|---|---|---|---|
| 16 | L. Babai, N. Nisan, M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs* (1992); lecture notes on the number-on-forehead model (Viola; Pitassi) | the discrepancy of cylinder intersections by repeated Cauchy-Schwarz | track 25: the hat game has exactly this information structure |
| 17 | Z. Kelley, S. Lovett, R. Meka, *Explicit separations between randomized and deterministic number-on-forehead communication*, arXiv:2308.12451 (number to confirm) | new bounds on cylinder intersections for three players | track 25 |
| 18 | C. Papadimitriou, M. Yannakakis, *On the value of information in distributed decision-making*, PODC 1991 | three agents, independent inputs, no communication: the optimal rule is intricate | track 27 |
| 19 | C. Georgiades, M. Mavronicolas, P. Spirakis, *Optimal, distributed decision-making: the case of no communication*, FCT 1999 | the same for n agents, by polynomial conditions | track 27 |
| 20 | H. Mignoty, A. Renard, M. Rigo, M. Whiteland, on combinatorial games and the prover Walnut (title to confirm) | statements about games tested automatically when the positions are recognized by a finite automaton | track 26 |
| 21 | *On the most discriminative Boolean functions for correlated sources*, arXiv:2607.28162 (authors to confirm) | not seen beyond the title | (a): which Boolean functions separate correlated sources best |
| 22 | S. Butler, M. Hajiaghayi, R. Kleinberg, T. Leighton, *Hat guessing games* (SIAM J. Discrete Math.) | hat guessing through the hypercube | background; techniques for "all must be right" |

