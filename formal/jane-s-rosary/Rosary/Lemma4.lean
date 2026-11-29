-- SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
--
-- SPDX-License-Identifier: MIT

import Rosary.Basic

/-!
# Lemma 4 (binary prefixes)

The beads below a bead `n` are `n`, `nD`, `nDD`, and so on down to `1`:
the beads reached from `n` by down moves only.  The lemma says that they
are the numbers `⌊n / 2^k⌋` that are at least `1`; in binary, the prefixes
of `n`.

A down move is `n ↦ ⌊n/2⌋` (`down_eq`), and halving `k` times is dividing
by `2^k`: that is the whole proof.
-/

namespace Rosary

/-- `downPow n k` is `nD^k`: bead `n`, then `k` moves down (as `upPow` for
the moves up). -/
def downPow (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => down (downPow n k)

/-- `m` is one of the beads below `n` (`m ∈ ↓(n)` in the paper): `m` is a
bead, and `k` down moves lead from `n` to `m`, for some `k ≥ 0`. -/
def below (n m : Nat) : Prop := ∃ k, downPow n k = m ∧ 1 ≤ m

/-- `k` down moves from `n` lead to `⌊n / 2^k⌋`. -/
theorem downPow_eq (n k : Nat) : downPow n k = n / 2 ^ k := by
  induction k with
  | zero => simp [downPow]
  | succ k ih => rw [downPow, ih, down_eq, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- **Lemma 4 (binary prefixes).**  `m` is one of the beads below `n` if
and only if `m = ⌊n / 2^k⌋ ≥ 1` for some `k ≥ 0`. -/
theorem lemma4 (n m : Nat) : below n m ↔ ∃ k, n / 2 ^ k = m ∧ 1 ≤ m := by
  constructor
  · intro ⟨k, hk, hm⟩
    exact ⟨k, by rw [← downPow_eq]; exact hk, hm⟩
  · intro ⟨k, hk, hm⟩
    exact ⟨k, by rw [downPow_eq]; exact hk, hm⟩

end Rosary
