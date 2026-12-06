<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0005 — An entry is on disk before anything depends on it

Component: case dispatcher (`research/hats/six-hats/hats_dispatch.py`, spec
`docs/specs/0012-case-dispatcher.md`).

## Invariant

A ledger entry is written, flushed and synchronized to disk (`fsync`)
before the dispatcher takes any action that depends on it: queueing the
children of a split, counting a case as closed, starting under new
settings.

## Why

A crash can then lose only work that is not recorded; it can never leave
a run that acted on something the ledger does not hold.

## How it is kept

`Ledger.append` returns only after `fsync`. The dispatcher changes its
state through `Dispatcher.record` alone, which appends first and applies
the entry it got back.

## Regression test

`research/hats/six-hats/tests/test_dispatch.py`: `LedgerTest.test_invariant_5_entry_on_disk_before_use`.
