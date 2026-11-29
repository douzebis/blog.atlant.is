<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0010 — The rosary, first paper: the reluctant recitation

**Status:** in-progress
**App:** arxiv/rosary-reluctant
**Implemented in:** <!-- YYYY-MM-DD, fill after implementation -->

## Problem

The web article *Jane's infinite rosary* (20,000 words, 45 pages as a
PDF, four parts, 13 figures, epigraphs) is not shaped like a paper. Its
arXiv version (`arxiv/jane-s-rosary`, built from the page) inherits the
length and the order. The author wants, as for the hats
(`docs/specs/0009-hats-paper.md`), a compact paper fit for HAL, arXiv
and a journal.

The page holds two groups of results that do not depend on each other:

- the reluctant recitation (Parts II and IV): Theorems 2, 3, 5 and 6;
- shortest recitations and the onyx rosary (Parts I and III): Theorems 1
  and 4.

Decision of the author, 2026-11-29: two papers, written one after the
other; this spec is the first, without the onyxes.

## Goals

- A paper of about 12 to 15 pages, `arxiv/rosary-reluctant/paper.tex`,
  built by Nix like the hats paper, on the reluctant recitation alone:
  it never halts (Theorem 2 of the page), it is a permutation of the
  positive integers (Theorem 3), its up moves have frequency `log_3 2`
  (Theorem 5), every bead is told within a polynomial number of moves
  (Theorem 6), and the conjectures that concern this walk.
- The format of the hats paper: an introduction with the results and
  the earlier work; statements with sketches in the text; complete
  proofs in an appendix; a table of the Lean names; data and code; the
  declaration on AI tools; author block with ORCID; CC BY 4.0.
- Both proofs of the main theorem: by rotation in the text (Lean:
  `theorem3_by_rotation`, `formal/jane-s-rosary-real`), with integers
  only in a section of its own (Lean: `Rosary.theorem3`, no library).
- Two or three figures at most; no epigraph, or Bartleby's alone.
- A literature check before the draft is called ready
  (`docs/papers/jane-s-rosary/literature.md`).
- Every statement of the paper is one that Lean has checked, under the
  same hypotheses; the paper says which statements are conditional on an
  irrationality exponent of `log_2 3` and which published exponent they
  rest on.

## Non-goals

- Theorem 1 (shortest recitations), Theorem 4 and the onyx rosary: the
  second paper (a spec of its own, to be written when this one is done).
- Changing the web article, the frozen versions, or
  `arxiv/jane-s-rosary` (the long version built from the page).
- New mathematics.

## Specification

- From the page only what the four theorems need: beads, the moves up
  (`n -> ceil(3n/2)`) and down (`n -> floor(n/2)`), white and black
  beads, the inverse `lambda` of the up move, Fact 1, Lemma 1
  (commutation), Lemma 3 (down-closure), Lemmas 4 and 5 (prefixes,
  phases), Lemma 9 (covering time). Numbered afresh in the paper.
- Vocabulary kept: rosary, bead, up, down, reluctant recitation, told.
  The bold-and-bullet notation of black beads is not used.
- The polynomial bound is stated for any irrationality exponent of
  `log_2 3`, with three instances: Rhin 1987 (explicit constant), Wu and
  Wang 2014, and the bound of Jha, formalized in Lean. Decision of the
  author, 2026-11-29: the last one is a verified Lean proof like any
  other, since we rebuilt it and replayed it through Lean's kernel; where
  it comes from is its pedigree, to be acknowledged plainly (Jha's
  formalization, AI-assisted, built on the library of OpenAI's preprint),
  and does not make it less verified. So the paper states the exponent
  `5 + 2 epsilon` as checked by Lean from end to end, and says what Lean
  does not give (an effective constant, a review by specialists of the
  mathematics as mathematics).
- Checks before "implemented": the build passes with no overfull line
  and no undefined reference; every Lean name cited exists and is in an
  audit; an independent review of the paper against the Lean statements,
  as for the hats paper.

## State on 2026-11-29

Draft of 15 pages. Done: the literature check in three passes
(`docs/papers/jane-s-rosary/literature.md`); an independent review of
the paper against the Lean statements, the arithmetic and the proofs,
whose findings are applied (no error in a proof; three numerical claims
that held at the sampled points only; Lean coverage overstated in four
places; one wrong internal reference).

Owed before a deposit:

- (Done 2026-11-29.) The full checks of the three Lean projects were run
  again on the sources of that day, after the additions of the day
  (`Explicit.lean`, `Lemma4.lean`, `General.lean`, `Far.lean`, the first
  terms in `Examples.lean`): `nix-build formal/jane-s-rosary`: ok;
  `formal/check-real.sh`: ok, 35 of 35 modules replayed by the kernel;
  `formal/check-log23.sh`: ok, 952 of 952 modules replayed by the kernel,
  none failed, and the audit prints the three standard axioms for
  `theorem5_part2_log23`, `theorem5_part3_log23`, `theorem6_log23`. Run
  locally, eight checkers in parallel (twelve exhaust the 19 GB of the
  host when anything else runs).
- **The same corrections on the web page**, which has the wording that
  the review faulted: `F(t) log_2 t / t` "stays between 1.9 and 3.1"
  (true at the powers of two only); `max rho <= t^(3/2)` (same); the
  caption of Figure 10, "from move 3000 on she stays ... within 0.0011"
  (true of the twenty moves of the strip); "necessarily" for the sum of
  `r p_r`. The page is the author's to change or to have changed.
- The author's reading (the section on the pace), the title, a tag of
  the repository, a HAL sheet.
- To confirm with the author: "suggested by N. G. Tolunsky" (taken from
  the page; the OEIS entry shows him as the author of the table only).

## Second review, 2026-11-29 (evening)

After a full read-through and polish, a second independent review of the
text as it stood. No proof fails. Applied: a reversed sentence in a
parenthesis of the proof by rotation ("in the cone of" for "below"); a
typo left by the renaming of the moves; "seems to be about m log m" said
of one bead where the conjecture is about all beads up to m; "the errors
do not stay bounded" said as a fact; the differences with Lean that the
paper did not declare (the fork used to build the imported proof; what
replaces Baker's theorem in Lean; the numbering of the Lean names; how
"never stuck" is stated; the constant of the bound on the frontier;
"infinite" in the general theorem). Not changed: the legends inside
figure 10 say "up move" (the figure is the page's).

## Open questions

- The title.
- The journal (Integers, Journal of Integer Sequences).

## References

- `docs/specs/0009-hats-paper.md`, `arxiv/hats/` (the model).
- `content/posts/2022-12-02-jane-s-infinite-rosary/index.md` (the page).
- `arxiv/jane-s-rosary/` (the long version, `to-port.md`, `related.md`).
- `docs/specs/0004-rosary-formal-verification.md`.
