<!--
SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)

SPDX-License-Identifier: MIT
-->

# 0006 — After a kill, closed and open cases cover the root

Component: case dispatcher (`research/hats/six-hats/hats_dispatch.py`, spec
`docs/specs/0012-case-dispatcher.md`).

## Invariant

Whenever the dispatcher is killed, the ledger left on disk describes a
splitting tree in which every strategy of the model lies, up to renaming of
the positions, in a case that is closed or in a case that is open (and will
be run when the run is resumed).

## Why

This is what makes a resumed run a proof of the same claim: nothing is
lost between "split" and "children queued".

## How it is kept

The queue is never stored: it is rebuilt from the ledger (`State`), as the
cases reachable from the root that are neither closed nor split. A last
line cut short by the crash is removed on resume (`read_ledger` with
`repair`).

## Regression test

`research/hats/six-hats/tests/test_dispatch.py`: `DispatcherTest.test_invariant_6_resume_after_kill` (kill -9 at five points of a run, then completion and verification).
