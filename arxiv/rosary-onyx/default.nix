# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

# The second paper on the rosary, shortest recitations and the onyx tree:
# `nix-build arxiv/rosary-onyx`.
#
# The result holds paper.pdf, and arxiv-source.tar.gz with what arXiv and
# HAL need (paper.tex and its three figures).
#
# The build fails if a line is overfull or a reference is undefined.
{
  pkgs ? import ../../nix/nixpkgs.nix,
}:

pkgs.runCommand "rosary-onyx-arxiv"
  {
    nativeBuildInputs = [
      pkgs.librsvg
      pkgs.texlive.combined.scheme-medium
    ];
    paper = ./paper.tex;
    images = ../../content/posts/2022-12-02-jane-s-infinite-rosary/images;
  }
  ''
    export HOME=$TMPDIR
    mkdir src
    cp $paper src/paper.tex
    cp $images/figure-04.png $images/figure-05.png $images/figure-11.png src/
    cd src
    for pass in 1 2 3; do
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex > pdflatex.log \
        || { tail -40 pdflatex.log; exit 1; }
    done
    if grep -E "Overfull|undefined" pdflatex.log; then
      echo "paper: the lines above must be fixed"
      exit 1
    fi
    echo "paper: no overfull line, no undefined reference"
    mkdir $out
    cp paper.pdf $out/
    rm -f paper.aux paper.log paper.out pdflatex.log paper.pdf
    tar czf $out/arxiv-source.tar.gz .
  ''
