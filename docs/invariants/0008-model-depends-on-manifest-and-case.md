<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0008 — The model of a case depends on the manifest and the case only

Component: case dispatcher (`research/hats/six-hats/hats_dispatch.py`, spec
`docs/specs/0012-case-dispatcher.md`).

## Invariant

Two runs from the same manifest generate byte-identical model files for
the same case, whatever the settings, the process or the machine.

## Why

The ledger holds the digest of each model; a closed case can be solved
again years later, with another solver, only if its model can be generated
again exactly.

## How it is kept

`case_model` takes the manifest and the fixed choices, nothing else. The
choices are sorted, and the writers iterate in a fixed order.

## Regression test

`research/hats/six-hats/tests/test_dispatch.py`: `ModelTest.test_invariant_8_model_depends_on_manifest_and_case_only`, `ModelTest.test_model_recorded_in_the_ledger_can_be_regenerated`.
