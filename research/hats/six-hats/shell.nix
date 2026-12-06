# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

# The solvers and tools of the six-hat proof, at the repository's nixpkgs
# revision (SCIP 10.0.2, HiGHS 1.14.0).
{
  pkgs ? import ../../../nix/nixpkgs.nix,
}:

pkgs.mkShell {
  packages = [
    pkgs.python3
    pkgs.scipopt-scip
    pkgs.highs
    pkgs.xz
    pkgs.pyright
    pkgs.ruff
    pkgs.reuse
  ];
}
