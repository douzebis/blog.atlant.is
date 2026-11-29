-- SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
--
-- SPDX-License-Identifier: MIT

import RosaryReal.Theorem6

/-!
# Theorem 6 with its constant, and the numbers that Rhin's bound gives

`RosaryReal/Theorem6.lean` proves that a constant `κ` exists.  This file
follows the proof of the paper with its numbers and names the constant:
if `‖q α‖ ≥ c q^(-ν)` for all `q ≥ 1`, every bead `m` is told within
`56 · 6^(2ν) / c² · m^(2ν+1)` moves (`theorem6_explicit`).

Then the paragraph "Which exponent" of the paper.  G. Rhin proved in 1987
that `|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(-13.3)` for integers `u₀`, `u₁`,
`u₂` with `H = max(|u₁|, |u₂|) ≥ 2`.  That inequality is not proved here:
it is the hypothesis `RhinBound` of two theorems.  From it,
`|log₂ 3 - p/q| ≥ 10⁻⁴ q^(-14.3)` for all `p` and `q ≥ 1`
(`exponent_of_rhin`), and every bead `m` is told within
`3 · 10³⁰ · m^27.6` moves (`theorem6_rhin`).
-/

namespace Rosary

open Real

/-! ## The arc of a bead -/

/-- The arc of `m` is longer than `1/m`, for `m ≥ 2`: `(1 + 1/m)^m > 2`.
(For `m = 1` the arc has length `1` exactly.) -/
theorem arc_lower_strict (m : ℕ) (hm : 2 ≤ m) :
    1 / (m : ℝ) < logb 2 ((m : ℝ) + 1) - logb 2 m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : logb 2 ((m : ℝ) + 1) - logb 2 m = Real.log (((m : ℝ) + 1) / m) / Real.log 2 := by
    rw [← Real.logb_div (by positivity) hm0.ne']; rfl
  -- Bernoulli's inequality, with one more term
  have hpow : (2 : ℝ) < (((m : ℝ) + 1) / m) ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have ex : (((k + 2 : ℕ) : ℝ) + 1) / ((k + 2 : ℕ) : ℝ) = 1 + 1 / ((k + 2 : ℕ) : ℝ) := by
      field_simp
    rw [ex]
    generalize hx : 1 / ((k + 2 : ℕ) : ℝ) = x
    have hx0 : 0 < x := by rw [← hx]; positivity
    have hkx : ((k : ℝ) + 2) * x = 1 := by
      rw [← hx]; push_cast; field_simp
    have hb : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
    have hsq : (0 : ℝ) < (1 + x) ^ 2 := by positivity
    calc (2 : ℝ) < (1 + (k : ℝ) * x) * (1 + x) ^ 2 := by
          have hk0 : (0 : ℝ) ≤ k := by positivity
          have hkx0 : 0 ≤ (k : ℝ) * x := by positivity
          nlinarith [mul_nonneg hkx0 hx0.le, mul_nonneg hkx0 (mul_nonneg hx0.le hx0.le),
            mul_pos hx0 hx0]
      _ ≤ (1 + x) ^ k * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right hb hsq.le
      _ = (1 + x) ^ (k + 2) := (pow_add _ _ _).symm
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow] at hlog
  rw [e, lt_div_iff₀ hl0, div_mul_eq_mul_div, div_lt_iff₀ hm0]
  linarith

/-! ## Theorem 6 with its constant -/

/-- **Theorem 6, with the constant of the paper.**  If `α` is badly
approximable to the order `ν` with constant `c`, that is
`‖q α‖ ≥ c q^(-ν)` for all `q ≥ 1`, then every bead `m` is told within
`56 · 6^(2ν) / c² · m^(2ν+1)` moves. -/
theorem theorem6_explicit (c ν : ℝ) (hν : 0 < ν) (H : BadlyApproximable c ν) :
    ∀ m i : ℕ, 1 ≤ m → rho i = m →
      (i : ℝ) ≤ 56 * 6 ^ (2 * ν) / c ^ 2 * (m : ℝ) ^ (2 * ν + 1) := by
  intro m i hm hi
  have hc := H.1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rcases Nat.lt_or_ge m 2 with hlt | h2
  · -- bead 1 is told at time 0
    have hm1 : m = 1 := by omega
    have hi0 : i = 0 := theorem2_injective i 0 (by rw [hi, hm1, rho_zero])
    rw [hi0, Nat.cast_zero]
    positivity
  -- the arc of `m`: `1/m < w ≤ 1`
  have hwl := arc_lower_strict m h2
  have hwle : logb 2 ((m : ℝ) + 1) - logb 2 m ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show (0 : ℝ) < (m : ℝ) + 1 by positivity) (show (m : ℝ) + 1 ≤ 2 * m by linarith)
    rw [Real.logb_mul (by norm_num) hm0.ne', Real.logb_self_eq_one (by norm_num)] at h
    linarith
  generalize hwdef : logb 2 ((m : ℝ) + 1) - logb 2 m = w at hwl hwle
  have hw : 0 < w := lt_trans (by positivity) hwl
  have hinv : 1 / w ≤ m := by
    rw [div_lt_iff₀ hm0] at hwl
    rw [div_le_iff₀ hw]
    linarith
  -- Lemma 9 for the middle third of the arc: `J ≤ (6m)^ν / c`
  obtain ⟨J, hJle, hJ⟩ := lemma9_three c ν hν H (w / 3) (by positivity) (by linarith)
  have hJ1 : 1 ≤ J := by
    obtain ⟨j, hj, -⟩ := hJ 0 0
    omega
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have h60 : (0 : ℝ) < 6 ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  have hX0 : (0 : ℝ) < (m : ℝ) ^ ν := Real.rpow_pos_of_pos hm0 _
  have hJA : (J : ℝ) ≤ 6 ^ ν * (m : ℝ) ^ ν / c := by
    have e : 2 / (w / 3) = 6 * (1 / w) := by field_simp; norm_num
    have h1 : (2 / (w / 3)) ^ ν ≤ (6 * (m : ℝ)) ^ ν := by
      rw [e]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hν.le
    rw [Real.mul_rpow (by norm_num) hm0.le] at h1
    exact le_trans hJle (div_le_div_of_nonneg_right h1 hc.le)
  -- the bound `N = 6 J m`: the errors of `J` steps above `N` stay below `w/3`
  have hNJ : (J : ℝ) * (2 / ((6 * J * m : ℕ) : ℝ)) < w / 3 := by
    have e : (J : ℝ) * (2 / ((6 * J * m : ℕ) : ℝ)) = 1 / (m : ℝ) / 3 := by
      push_cast; field_simp; norm_num
    rw [e]
    linarith
  have hNm : m ≤ 6 * J * m := Nat.le_mul_of_pos_left m (by omega)
  have S : Setup m (6 * J * m) J w :=
    ⟨hm, hNm, hwdef, fun θ => hJ θ (logb 2 m + w / 3), hNJ⟩
  -- the count: `i ≤ 4 (N + 1)(J + 1) ≤ 56 J² m`
  have hb := time_bound S i hi
  have hb2 : i ≤ 56 * (J * J * m) := by
    have hJm : 1 ≤ J * m := Nat.mul_le_mul hJ1 hm
    have h3 : 6 * J * m + 1 ≤ 7 * (J * m) := by
      rw [Nat.mul_assoc]; omega
    have h4 : J + 1 ≤ 2 * J := by omega
    calc i ≤ 4 * ((6 * J * m + 1) * (J + 1)) := hb
      _ ≤ 4 * (7 * (J * m) * (2 * J)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h4)
      _ = 56 * (J * J * m) := by ring
  have hb' : (i : ℝ) ≤ 56 * ((J : ℝ) * J * m) := by exact_mod_cast hb2
  -- the arithmetic
  have e : (m : ℝ) ^ (2 * ν + 1) = (m : ℝ) ^ ν * (m : ℝ) ^ ν * m := by
    rw [show 2 * ν + 1 = ν + ν + 1 by ring, Real.rpow_add hm0, Real.rpow_add hm0,
      Real.rpow_one]
  have e6 : (6 : ℝ) ^ (2 * ν) = 6 ^ ν * 6 ^ ν := by
    rw [two_mul, Real.rpow_add (by norm_num)]
  rw [e, e6]
  generalize (m : ℝ) ^ ν = X at hX0 hJA ⊢
  generalize (6 : ℝ) ^ ν = Y at h60 hJA ⊢
  have hJJ : (J : ℝ) * J ≤ Y * X / c * (Y * X / c) :=
    mul_le_mul hJA hJA hJ0.le (by positivity)
  calc (i : ℝ) ≤ 56 * ((J : ℝ) * J * m) := hb'
    _ ≤ 56 * (Y * X / c * (Y * X / c) * m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJJ hm0.le) (by norm_num)
    _ = 56 * (Y * Y) / c ^ 2 * (X * X * m) := by field_simp

/-- **Theorem 6 with its constant, in the paper's words.**  Let `μ₀ > 1`
be an irrationality exponent of `log₂ 3`, with constant `c`:
`|log₂ 3 - p/q| ≥ c q^(-μ₀)`.  Then every bead `m` is told within
`56 · 6^(2(μ₀-1)) / c² · m^(2μ₀-1)` moves. -/
theorem theorem6_explicit_exponent (c μ₀ : ℝ) (hμ : 1 < μ₀)
    (H : IrrationalityExponent c μ₀) :
    ∀ m i : ℕ, 1 ≤ m → rho i = m →
      (i : ℝ) ≤ 56 * 6 ^ (2 * (μ₀ - 1)) / c ^ 2 * (m : ℝ) ^ (2 * μ₀ - 1) := by
  intro m i hm hi
  have h := theorem6_explicit c (μ₀ - 1) (by linarith) (badly_of_exponent c μ₀ H) m i hm hi
  rwa [show 2 * (μ₀ - 1) + 1 = 2 * μ₀ - 1 by ring] at h

/-! ## Rhin's bound, as a hypothesis -/

/-- **The inequality of G. Rhin (1987)**, as a statement:
`|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(-13.3)` for all integers `u₀`, `u₁`,
`u₂` with `H = max(|u₁|, |u₂|) ≥ 2`.  It is not proved in Lean: the
theorems below take it as a hypothesis. -/
def RhinBound : Prop := ∀ u₀ u₁ u₂ : ℤ, 2 ≤ max |u₁| |u₂| →
    ((max |u₁| |u₂| : ℤ) : ℝ) ^ (-(13.3 : ℝ)) ≤
      |(u₀ : ℝ) + u₁ * Real.log 2 + u₂ * Real.log 3|

/-- `log₂ 3 > 3/2`, since `3² > 2³`. -/
theorem logb_two_three_gt : (1.5 : ℝ) < logb 2 3 := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  rw [Real.logb, lt_div_iff₀ hl0]
  linarith

/-- `log₂ 3 < 1.585`, since `3²⁰⁰ < 2³¹⁷`. -/
theorem logb_two_three_lt : logb 2 3 < (1.585 : ℝ) := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.log ((3 : ℝ) ^ 200) < Real.log ((2 : ℝ) ^ 317) :=
    Real.log_lt_log (by norm_num) (by
      rw [show (2 : ℝ) ^ 317 = 2 ^ 200 * 2 ^ 117 by rw [← pow_add]]
      norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  rw [Real.logb, div_lt_iff₀ hl0]
  linarith

/-- `2^13.3 ≤ 14000`, since `2¹³³ ≤ 14000¹⁰`. -/
theorem two_rpow_le : (2 : ℝ) ^ (13.3 : ℝ) ≤ 14000 := by
  have h : ((2 : ℝ) ^ (13.3 : ℝ)) ^ (10 : ℕ) = 2 ^ (133 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (13.3 : ℝ) * ((10 : ℕ) : ℝ) = ((133 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show (10 : ℕ) ≠ 0 by norm_num)).mp ?_
  rw [h]
  norm_num

/-- `6^26.6 ≤ 5.3 · 10²⁰`, since `6¹³³ ≤ (5.3 · 10²⁰)⁵`. -/
theorem six_rpow_le : (6 : ℝ) ^ (26.6 : ℝ) ≤ 53 * 10 ^ 19 := by
  have h : ((6 : ℝ) ^ (26.6 : ℝ)) ^ (5 : ℕ) = 6 ^ (133 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (26.6 : ℝ) * ((5 : ℕ) : ℝ) = ((133 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show (5 : ℕ) ≠ 0 by norm_num)).mp ?_
  rw [h]
  norm_num

/-- **From Rhin's bound to an irrationality exponent of `log₂ 3`.**  If
Rhin's inequality holds, then `|log₂ 3 - p/q| ≥ 10⁻⁴ q^(-14.3)` for all
integers `p` and `q ≥ 1`. -/
theorem exponent_of_rhin (R : RhinBound) : IrrationalityExponent (1 / 10000) (14.3) := by
  refine ⟨by norm_num, fun p q hq => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow1 : (q : ℝ) ^ (-(14.3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
  rcases le_or_gt (0.415 : ℝ) |logb 2 3 - (p : ℝ) / q| with hbig | hsmall
  · -- far from `log₂ 3`: nothing to prove
    linarith
  -- close to `log₂ 3`: then `q < p < 2q`
  rw [abs_lt] at hsmall
  have hlo := logb_two_three_gt
  have hhi := logb_two_three_lt
  have hp1 : (q : ℝ) < p := by
    have h : 1 < (p : ℝ) / q := by linarith [hsmall.2]
    rwa [one_lt_div hq0] at h
  have hp2 : (p : ℝ) < 2 * q := by
    have h : (p : ℝ) / q < 2 := by linarith [hsmall.1]
    rwa [div_lt_iff₀ hq0] at h
  have hp1' : (q : ℤ) < p := by exact_mod_cast hp1
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hmax : max |(-p)| |(q : ℤ)| = p := by
    rw [abs_neg, abs_of_pos (by omega), abs_of_nonneg (by omega)]
    exact max_eq_left (by omega)
  -- Rhin's bound for `q log 3 - p log 2`, of height `p`
  have hR := R 0 (-p) q (by rw [hmax]; omega)
  rw [hmax] at hR
  push_cast at hR
  have hlt : (2 * (q : ℝ)) ^ (-(13.3 : ℝ)) < (p : ℝ) ^ (-(13.3 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by linarith) hp2 (by norm_num)
  have e : logb 2 3 - (p : ℝ) / q
      = ((0 : ℝ) + -(p : ℝ) * Real.log 2 + q * Real.log 3) / (q * Real.log 2) := by
    rw [Real.logb]; field_simp; ring
  have hqL : 0 < (q : ℝ) * Real.log 2 := by positivity
  rw [e, abs_div, abs_of_pos hqL, le_div_iff₀ hqL]
  have e2 : (q : ℝ) ^ (-(14.3 : ℝ)) * q = (q : ℝ) ^ (-(13.3 : ℝ)) := by
    rw [show (-(13.3 : ℝ)) = -(14.3 : ℝ) + 1 by norm_num, Real.rpow_add hq0, Real.rpow_one]
  have e3 : (2 * (q : ℝ)) ^ (-(13.3 : ℝ)) = 2 ^ (-(13.3 : ℝ)) * (q : ℝ) ^ (-(13.3 : ℝ)) :=
    Real.mul_rpow (by norm_num) hq0.le
  -- the number: `log 2 / 10⁴ ≤ 2^(-13.3)`
  have hnum : Real.log 2 / 10000 ≤ (2 : ℝ) ^ (-(13.3 : ℝ)) := by
    have h2 := two_rpow_le
    have hpos : (0 : ℝ) < 2 ^ (13.3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    rw [Real.rpow_neg (by norm_num), ← one_div, le_div_iff₀ hpos]
    nlinarith
  calc 1 / 10000 * (q : ℝ) ^ (-(14.3 : ℝ)) * (q * Real.log 2)
      = Real.log 2 / 10000 * (q : ℝ) ^ (-(13.3 : ℝ)) := by rw [← e2]; ring
    _ ≤ 2 ^ (-(13.3 : ℝ)) * (q : ℝ) ^ (-(13.3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hq0.le _)
    _ = (2 * (q : ℝ)) ^ (-(13.3 : ℝ)) := e3.symm
    _ ≤ |(0 : ℝ) + -(p : ℝ) * Real.log 2 + q * Real.log 3| := le_trans hlt.le hR

/-- **Theorem 6, with Rhin's bound.**  If Rhin's inequality holds, every
bead `m` is told within `3 · 10³⁰ · m^27.6` moves. -/
theorem theorem6_rhin (R : RhinBound) :
    ∀ m i : ℕ, 1 ≤ m → rho i = m → (i : ℝ) ≤ 3 * 10 ^ 30 * (m : ℝ) ^ (27.6 : ℝ) := by
  intro m i hm hi
  have h := theorem6_explicit_exponent (1 / 10000) 14.3 (by norm_num) (exponent_of_rhin R)
    m i hm hi
  rw [show 2 * (14.3 : ℝ) - 1 = 27.6 by norm_num,
    show 2 * ((14.3 : ℝ) - 1) = 26.6 by norm_num] at h
  have h6 := six_rpow_le
  have hk : 56 * (6 : ℝ) ^ (26.6 : ℝ) / (1 / 10000) ^ 2 ≤ 3 * 10 ^ 30 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  exact le_trans h (mul_le_mul_of_nonneg_right hk (by positivity))

end Rosary
