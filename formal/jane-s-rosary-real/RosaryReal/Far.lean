-- SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
--
-- SPDX-License-Identifier: MIT

import RosaryReal.Theorem5

/-!
# If Jane does not wander far, her moves up are counted to a logarithm

The paper conjectures that Jane's bead after `t` moves is at most `t^C`,
for some constant `C` and all `t ≥ 2`.  It says that the number `u(t)` of
her moves up would then be `t log₃ 2`, up to a multiple of `log t`.  This
file proves that this consequence does follow from the conjecture, by the
bookkeeping of the rounding errors (`theorem5_part1`).

The conjecture itself is not proved here: it is the hypothesis `h`.
-/

namespace Rosary

open Real

/-- **The consequence of "Jane does not wander far".**  If
`ρ(t) ≤ t^C` for all `t ≥ 2`, then `|u(t) - t log₃ 2| ≤ K ln t` for all
`t ≥ 2`, with `K = 3/2 + (3/2 + |C|) / ln 2`. -/
theorem ups_of_not_far (C : ℝ) (h : ∀ t : ℕ, 2 ≤ t → (rho t : ℝ) ≤ (t : ℝ) ^ C) :
    ∃ K : ℝ, ∀ t : ℕ, 2 ≤ t → |(ups t : ℝ) - t * Real.logb 3 2| ≤ K * Real.log t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 / 2 + (3 / 2 + |C|) / Real.log 2, fun t ht => ?_⟩
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
  -- `1 ≤ log₂ t`, as `t ≥ 2`
  have hone : 1 ≤ Real.log t / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; linarith
  -- `0 ≤ log₂ ρ(t) ≤ |C| log₂ t`
  have hr1 : (1 : ℝ) ≤ rho t := by exact_mod_cast rho_pos t
  have hlo : 0 ≤ logb 2 (rho t) := Real.logb_nonneg (by norm_num) hr1
  have hhi : logb 2 (rho t) ≤ |C| * (Real.log t / Real.log 2) := by
    have h1 : logb 2 (rho t) ≤ logb 2 ((t : ℝ) ^ C) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (h t ht)
    have h2 : logb 2 ((t : ℝ) ^ C) = C * (Real.log t / Real.log 2) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos ht0, Real.logb]
    have h3 : C * (Real.log t / Real.log 2) ≤ |C| * (Real.log t / Real.log 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    linarith
  -- the books of the rounding errors
  have h5 := theorem5_part1 t (by omega)
  rw [abs_le] at h5
  -- `log₃ 2` is the inverse of `log₂ 3`, which is larger than 1
  have hL : 1 < logb 2 3 := by
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (show (2 : ℝ) < 3 by norm_num)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hinv : Real.logb 3 2 = (logb 2 3)⁻¹ := (Real.inv_logb 2 3).symm
  have hinv0 : 0 ≤ (logb 2 3)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv1 : (logb 2 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL.le
  have e : (ups t : ℝ) - t * Real.logb 3 2 = (ups t * logb 2 3 - t) * (logb 2 3)⁻¹ := by
    rw [hinv]; field_simp
  -- the bound, before the division by `log₂ 3`
  have hK : (3 / 2 + (3 / 2 + |C|) / Real.log 2) * Real.log t
      = 3 / 2 * Real.log t + 3 / 2 * (Real.log t / Real.log 2)
        + |C| * (Real.log t / Real.log 2) := by
    field_simp
    ring
  have hmain : |(ups t : ℝ) * logb 2 3 - t|
      ≤ (3 / 2 + (3 / 2 + |C|) / Real.log 2) * Real.log t := by
    rw [hK, abs_le]
    constructor <;> linarith [h5.1, h5.2]
  rw [e, abs_mul, abs_of_nonneg hinv0]
  calc |(ups t : ℝ) * logb 2 3 - t| * (logb 2 3)⁻¹
      ≤ |(ups t : ℝ) * logb 2 3 - t| * 1 :=
        mul_le_mul_of_nonneg_left hinv1 (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hmain

end Rosary
