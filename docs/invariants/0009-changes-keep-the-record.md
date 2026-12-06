<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0009 — A change of settings or a reopen keeps the record

Component: case dispatcher (`research/hats/six-hats/hats_dispatch.py`, spec
`docs/specs/0012-case-dispatcher.md`).

## Invariant

A change of settings or the reopening of a case never removes or alters
an earlier ledger entry, and after it the closed and open cases still cover
the root.

## Why

The run can be steered for weeks without weakening what the ledger
proves, and every change remains visible in it.

## How it is kept

Both are entries appended to the ledger. A reopen makes the case open,
forgets the splits below it and keeps the closed cases, which are valid
whatever settings produced them.

## Regression test

`research/hats/six-hats/tests/test_dispatch.py`: `DispatcherTest.test_invariant_9_settings_change_and_reopen`.
