<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# The rosary, first paper: the reluctant recitation

`paper.tex` is written by hand (spec
`docs/specs/0010-rosary-paper-reluctant.md`). Its appendix of proofs was
carried over on 2026-11-29 from the long version built from the web page
(`arxiv/jane-s-rosary`), with the statements numbered afresh; from now on
the two texts live apart, and a change of a proof on the page has to be
made here by hand.

Build: `nix-build arxiv/rosary-reluctant -o result-rosary1`. The three
figures are taken from the page's images at build time.

Numbering against the page: Lemma 1 is the page's Fact 1; Lemmas 2 to 6
are its Lemmas 1, 3, 4, 5 and 9; Theorems 1 to 4 are its Theorems 2, 3,
5 and 6. The Lean names keep the page's numbers.
