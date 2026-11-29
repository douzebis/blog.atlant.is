<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0011 — The rosary, second paper: shortest recitations and the onyx tree

**Status:** in-progress
**App:** arxiv/rosary-onyx
**Implemented in:** <!-- YYYY-MM-DD, fill after implementation -->

## Problem

Spec `docs/specs/0010-rosary-paper-reluctant.md` split the web article
*Jane's infinite rosary* into two compact papers. The first is the
reluctant recitation. This spec is the second: what the page says about
shortest recitations (its Part I) and about the onyx rosary (its Part
III). The author asked on 2026-11-29 that it be written right after the
first, without waiting for feedback.

## Goals

- A paper of about 12 to 15 pages, `arxiv/rosary-onyx/paper.tex`, built
  by Nix like the first, in the same format: results in the
  introduction, statements with sketches in the text, complete proofs in
  an appendix, a table of the Lean names with a list of where Lean's
  statements differ from the text, data and code, the declaration on AI
  tools, ORCID, CC BY 4.0.
- Content: the bounds on the height (Proposition 1 of the page), the
  commutation lemma, shortest recitations to white beads (Lemma 2) and to
  black beads (Corollary 1, Theorem 1), the algorithm in `O(log n)`, the
  onyx ordering (Proposition 2), Lemmas 6 to 8, Theorem 4 (every onyx has
  infinitely many covers), the address (Corollary 2), the foraging
  sequence (Corollary 3, which cites the first paper), and the open
  questions on heights and on the tree (D, E, F, H of the page).
- The bold notation for onyxes, which the author chose for the page, is
  kept.
- Three figures at most, taken from the page (the up-chains with
  heights, the onyx tree, the plot of heights).
- Every numbered statement is one that Lean has checked.

## Non-goals

- The reluctant recitation (first paper), except Corollary 3.
- Changing the web article, the frozen versions, or
  `arxiv/jane-s-rosary`.
- New mathematics, new Lean proofs.

## Specification

Numbering against the page: Lemma 1 is the page's Fact 1; Lemmas 2 and 3
are its Lemmas 1 and 2; Lemmas 4 to 6 are its Lemmas 6 to 8; Theorems 1
and 2 are its Theorems 1 and 4; Propositions 1 and 2 and Corollaries 1 to
3 keep their numbers. Conjectures 1 and 2 are the page's D and F;
Questions 1 and 2 are its E and H. The Lean names keep the page's
numbers.

The three proofs of the appendix were carried over from the long version
on 2026-11-29; from then on the two texts live apart.

## State on 2026-11-29

First draft, 14 pages, builds with no overfull line and no undefined
reference. Recomputed while writing: the first heights, the covers
quoted, `pi(10) = 9`, the foraging sequence, the nine common beads of the
chains of 256 and 22, the height statistics (`height_statistics.py`).

Later the same day: a literature check (the number system in rational
base 3/2 is the closest framework: Akiyama, Frougny, Sakarovitch 2008;
Eliahou, Verger-Gaugry 2025; Dubickas 2009; Stephan 2026; recorded in
`docs/papers/jane-s-rosary/literature.md`), and an independent review,
whose findings are applied. The review found no error in a theorem or in
a proof of the appendix. It found: a lower bound in the introduction
rounded the wrong way (false beyond `n` near `2^1651`); a wrong sentence
on the loop of the algorithm ("each pass multiplies n by at most 8/9":
a black pass alone can multiply by 4/3); a wrong word in the sketch of
Theorem 1 ("smaller" for "lower"); "the records" for five of 29 records;
means computed with the number of bits in place of `log_2 n` (3.269,
3.344, 3.362 are 3.292, 3.349, 3.363); three clauses that Lean does not
state, now declared; two cited names missing from the audit, now added.

The web page has the same numbers and wordings in four places (the
means of Conjecture D; "each line is a record" in Question H; the
constants 1.710 and 17.65 are fine there since it keeps the exact
formula). `research/jane-s-rosary/height_statistics.py` divides by the
number of bits: to correct with the page.

Owed before a deposit:

- The author's reading; the title; whether the upper bound is rightly
  credited ("suggested by Jianing Song", as on the page).
- The reference to the first paper, once it has an identifier.
- A tag of the repository, a HAL sheet.

## Second review, 2026-11-29 (evening)

After a full read-through and polish, a second independent review of the
text as it stood, by a reviewer who had not seen the first. No error in a
statement or a proof; every number recomputed agrees. Applied: the
statistics program now prints the paper's quantities
(`height_statistics.py`); Dubickas's conjecture and that of Eliahou and
Verger-Gaugry stated as they are; `xi (3/2)^k`; the 2022 post mentioned
with the earlier work; the list of differences with Lean completed
(clauses on how a shortest recitation ends; the canonical recitation;
`rank_pos`, now in the audit); the exception of bead 4 in the sketch;
letters of their own in Lemma 6; the complexity argument simplified;
Conjecture 1 stated precisely; the figures referred to in the text.

## Open questions

- Whether the two papers are deposited together.
