<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0010 — The report is a function of the ledger

Component: case dispatcher (`research/hats/six-hats/hats_dispatch.py`, spec
`docs/specs/0012-case-dispatcher.md`).

## Invariant

The progress report regenerated from the first N entries of a ledger
equals the one the dispatcher wrote when the ledger had N entries.

## Why

The report is not part of the checkpoint and holds nothing that could be
lost with it; an alert can be checked afterwards.

## How it is kept

`report` reads a `State` rebuilt from ledger entries, and no clock: its
date is the time recorded in the last entry.

## Regression test

`research/hats/six-hats/tests/test_dispatch.py`: `DispatcherTest.test_invariant_10_report_can_be_regenerated`.
