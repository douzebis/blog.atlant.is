<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0007 — A case is closed only on the solver's evidence

Component: case dispatcher (`research/hats/six-hats/hats_dispatch.py`, spec
`docs/specs/0012-case-dispatcher.md`).

## Invariant

A case is recorded as closed only if its log is the log of that case for
this manifest (first line), shows the manifest's objective limit being set,
and holds exactly one SCIP status, "problem is solved [infeasible]".

## Why

A closed entry is the statement "no strategy of this case scores more
than the limit". A log cut short, a run with another limit or of another
case must never count.

## How it is kept

`log_outcome` is the only place that decides it; the dispatcher and the
`verify` command both call it.

## Regression test

`research/hats/six-hats/tests/test_dispatch.py`: `OutcomeTest.test_invariant_7_closed_needs_the_infeasible_outcome`, `LiarTest.test_invariant_7_no_closed_entry_without_evidence`.
