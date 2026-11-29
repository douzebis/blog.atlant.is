-- SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
--
-- SPDX-License-Identifier: MIT

import RosaryReal.Theorem3

/-!
# The permutation theorem for any recitation that respects the beads below

The paper remarks, after the theorem that the reluctant recitation tells
every bead, that its proof by the rotation uses very little of the
reluctant rule.  This file proves the remark.

A *recitation* is here a walk `w` on the beads such that
* each move is up or down,
* no bead is told twice,
* the walk never moves up from a bead before the bead below it has been
  told (bead 1 has no bead below it, so moving up from bead 1 is always
  allowed).

Such a walk tells every bead (`theorem3_general`).  The walk may start at
any bead.  The reluctant recitation is such a walk (`rho_recitation`), so
the theorem for it follows (`theorem3_from_general`).

The proof is the one of `theorem3_by_rotation`, with one change.  There,
"every bead below a told bead is told" came from the reluctant rule.
Here it comes from this remark: when the walk leaves a bead, it moves
either down, to the bead below, or up, and then the bead below had been
told already (`Recitation.below_told`).
-/

namespace Rosary

open Real

/-- A recitation that respects the beads below: a walk `w` on the beads,
each move up or down, never twice on the same bead, and never up from a
bead before the bead below it has been told.  The start `w 0` is any
bead. -/
structure Recitation (w : ℕ → ℕ) : Prop where
  /-- The walk stays on the beads: the positive integers. -/
  pos : ∀ i, 1 ≤ w i
  /-- Each move is up or down. -/
  step : ∀ i, w (i + 1) = up (w i) ∨ w (i + 1) = down (w i)
  /-- No bead is told twice. -/
  inj : Function.Injective w
  /-- A move up from a bead other than bead 1 comes after the bead below
  has been told. -/
  rule : ∀ i, w (i + 1) = up (w i) → w i = 1 ∨ ∃ j, j ≤ i ∧ w j = down (w i)

/-- `upsOf w t`: the number of moves up among the first `t` moves of the
walk `w`. -/
def upsOf (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => upsOf w t + (if w (t + 1) = up (w t) then 1 else 0)

/-- For the reluctant recitation, `upsOf` is the count `ups`. -/
theorem upsOf_rho (t : ℕ) : upsOf rho t = ups t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [upsOf, ups, ih]

namespace Recitation

variable {w : ℕ → ℕ}

/-- The invariant that replaces the reluctant rule: at time `i`, every
bead told before time `i` is bead 1 or has its bead below told by time
`i`.  After telling the bead, the walk moved down, to the bead below, or
up, which is allowed only if the bead below had been told. -/
theorem below_told (R : Recitation w) (i j : ℕ) (hj : j < i) :
    w j = 1 ∨ ∃ j', j' ≤ i ∧ w j' = down (w j) := by
  rcases R.step j with hup | hd
  · rcases R.rule j hup with h | ⟨j', hj', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j', by omega, h⟩
  · exact Or.inr ⟨j + 1, hj, hd⟩

/-- **Step 1.**  If a bead is told, so is every bead below it:
`b, bD, bD², …`, down to bead 1. -/
theorem told_below (R : Recitation w) (p : ℕ) :
    ∀ j, 1 ≤ w j / 2 ^ p → ∃ i, w i = w j / 2 ^ p := by
  induction p with
  | zero => intro j _; exact ⟨j, by simp⟩
  | succ p ih =>
    intro j h1
    have hdiv : w j / 2 ^ (p + 1) = (w j / 2 ^ p) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv] at h1 ⊢
    obtain ⟨i, hi⟩ := ih j (by omega)
    rw [← hi] at h1 ⊢
    rcases R.below_told (i + 1) i (Nat.lt_succ_self i) with h | ⟨j', _, h⟩
    · omega
    · exact ⟨j', by rw [h, down_eq]⟩

/-- **Step 2: the walk drifts away.**  For every `N` there is a time
after which all the beads told are larger than `N`. -/
theorem eventually_large (R : Recitation w) (N : ℕ) : ∃ T, ∀ t, T ≤ t → N < w t := by
  induction N with
  | zero => exact ⟨0, fun t _ => R.pos t⟩
  | succ N ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases h : ∃ t0, w t0 = N + 1
    · obtain ⟨t0, ht0⟩ := h
      refine ⟨max T (t0 + 1), fun t ht => ?_⟩
      have h1 := hT t (le_trans (le_max_left _ _) ht)
      have h2 : w t ≠ N + 1 := fun e => by
        have := R.inj (e.trans ht0.symm)
        have := le_trans (le_max_right T (t0 + 1)) ht
        omega
      omega
    · refine ⟨T, fun t ht => ?_⟩
      have h1 := hT t ht
      have h2 : w t ≠ N + 1 := fun e => h ⟨t, e⟩
      omega

/-- **Step 3: the walk makes infinitely many moves up.**  A move down
halves the bead, and no bead is smaller than 1. -/
theorem exists_up (R : Recitation w) (t : ℕ) : ∃ t', t ≤ t' ∧ w (t' + 1) = up (w t') := by
  by_contra hno
  have hdown : ∀ s, w (t + s) + s ≤ w t := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rcases R.step (t + s) with hup | hd
      · exact absurd ⟨t + s, Nat.le_add_right t s, hup⟩ hno
      · have hp := R.pos (t + s)
        have : w (t + (s + 1)) = down (w (t + s)) := hd
        rw [this, down_eq]
        omega
  have := hdown (w t)
  have := R.pos (t + w t)
  omega

theorem upsOf_succ_up (t : ℕ) (h : w (t + 1) = up (w t)) :
    upsOf w (t + 1) = upsOf w t + 1 := by
  simp [upsOf, h]

theorem upsOf_succ_down (R : Recitation w) (t : ℕ) (h : w (t + 1) = down (w t)) :
    upsOf w (t + 1) = upsOf w t := by
  have hp := R.pos t
  have : w (t + 1) ≠ up (w t) := by
    rw [h]; simp only [up, down, label]; omega
  simp [upsOf, this]

/-- The number of moves up takes every value. -/
theorem exists_upsOf (R : Recitation w) (T j : ℕ) :
    ∃ t, T ≤ t ∧ upsOf w t = upsOf w T + j := by
  induction j with
  | zero => exact ⟨T, le_refl T, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht, hu⟩ := ih
    -- the first move up at or after time `t`
    have hex : ∃ s, w (t + s + 1) = up (w (t + s)) := by
      obtain ⟨t', ht', h⟩ := R.exists_up t
      exact ⟨t' - t, by rw [show t + (t' - t) = t' by omega]; exact h⟩
    have hmin : ∀ s, s ≤ Nat.find hex → upsOf w (t + s) = upsOf w t := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ih' =>
        intro hs
        have hnot := Nat.find_min hex (show s < Nat.find hex by omega)
        rcases R.step (t + s) with hup | hd
        · exact absurd hup hnot
        · rw [show t + (s + 1) = t + s + 1 by ring, R.upsOf_succ_down _ hd]
          exact ih' (by omega)
    refine ⟨t + Nat.find hex + 1, by omega, ?_⟩
    rw [upsOf_succ_up _ (Nat.find_spec hex), hmin _ (le_refl _), hu]
    ring

/-- **Step 4, the bookkeeping.**  From time `T` to time `t` all the beads
the walk leaves are larger than `N`.  At time `t`, the bead of the walk
lies below a told bead `w j` (the bead reached by the last move up):
`w t = (w j) D^k`.  If the walk has made `u` moves up since `T`, then
`log₂ (w j)` is `log₂ (w T) + u α`, up to an integer and an error of at
most `2u/N`. -/
theorem phase_track (R : Recitation w) (N T : ℕ) (hN : 1 ≤ N) :
    ∀ t, T ≤ t → (∀ s, T ≤ s → s < t → N < w s) → ∃ j k u : ℕ, ∃ z : ℤ,
      j ≤ t ∧ w t = w j / 2 ^ k ∧ upsOf w t = upsOf w T + u ∧
      |logb 2 (w j) - logb 2 (w T) - u * alpha - z| ≤ u * (2 / N) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; exact ⟨T, 0, 0, 0, le_refl T, by simp, rfl, by simp⟩
  | succ t ht ih =>
    intro hT
    obtain ⟨j, k, u, z, hj, hrho, hu, herr⟩ := ih fun s h1 h2 => hT s h1 (by omega)
    rcases R.step t with hup | hd
    · -- a move up: the new bead is the new anchor
      have hm : N < w t := hT t ht (Nat.lt_succ_self t)
      have hpos : 1 ≤ w t := R.pos t
      have l1 := lemma5_up (w t) hpos
      have l2 := lemma5_down (w j) k (w t) hpos hrho.symm
      rw [← hup] at l1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hmr : (N : ℝ) < w t := by exact_mod_cast hm
      have hm0 : (0 : ℝ) < w t := by linarith
      have e1 : (1 : ℝ) / (2 * w t) ≤ 2 / N := by
        rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith
      have e2 : (3 : ℝ) / (2 * w t) ≤ 2 / N := by
        rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith
      refine ⟨t + 1, 0, u + 1, z - k, le_refl _, by simp,
        by rw [upsOf_succ_up t hup, hu]; ring, ?_⟩
      rw [abs_le] at herr ⊢
      push_cast
      constructor <;> nlinarith [herr.1, herr.2, l1.1, l1.2, l2.1, l2.2]
    · -- a move down: same anchor, one level lower
      refine ⟨j, k + 1, u, z, by omega, ?_,
        by rw [R.upsOf_succ_down t hd, hu], herr⟩
      rw [hd, down_eq, hrho, pow_succ, Nat.div_div_eq_div_mul]

end Recitation

/-- **The permutation theorem, general form.**  A recitation that never
moves up from a bead before the bead below it has been told, and never
tells a bead twice, tells every bead. -/
theorem theorem3_general (w : ℕ → ℕ) (R : Recitation w) : ∀ m, 1 ≤ m → ∃ i, w i = m := by
  intro m hm
  by_contra hno
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- the arc of `m`: from `log₂ m` to `log₂ (m + 1)`, of length `l`
  have hl : 0 < logb 2 ((m : ℝ) + 1) - logb 2 m := by
    have := Real.logb_lt_logb (b := 2) (by norm_num) hm0 (show (m : ℝ) < m + 1 by linarith)
    linarith
  generalize hldef : logb 2 ((m : ℝ) + 1) - logb 2 m = l at hl
  -- `J` steps of the rotation reach its middle third
  obtain ⟨J, hJ⟩ := rotation_cover (logb 2 m + l / 3) (l / 3) (by positivity)
  -- `N` so large that the errors of `J` steps stay below `l/3`
  obtain ⟨N, hN1, hNm, hNJ⟩ : ∃ N : ℕ, 1 ≤ N ∧ m ≤ N ∧ (J : ℝ) * (2 / N) < l / 3 := by
    refine ⟨m + ⌈6 * J / l⌉₊ + 1, by omega, by omega, ?_⟩
    have h1 : 6 * J / l ≤ (⌈6 * J / l⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 6 * (J : ℝ) ≤ ⌈6 * J / l⌉₊ * l := by rwa [div_le_iff₀ hl] at h1
    have hpos : (0 : ℝ) < ((m + ⌈6 * J / l⌉₊ + 1 : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    push_cast
    nlinarith
  -- Step 2: after time `T`, all beads are larger than `N`
  obtain ⟨T, hT⟩ := R.eventually_large N
  -- Step 4: some `j < J` brings the phase into the middle third
  obtain ⟨j, hj, z1, hz1, hz2⟩ := hJ (logb 2 (w T))
  -- Step 3: a time `t` at which the walk has made `j` moves up since `T`
  obtain ⟨t, ht, hups⟩ := R.exists_upsOf T j
  obtain ⟨a, k, u, z, -, hrho, hu, herr⟩ :=
    R.phase_track N T hN1 t ht fun s h1 _ => hT s h1
  have huj : u = j := by omega
  subst huj
  have herr' : |logb 2 (w a) - logb 2 (w T) - u * alpha - z| < l / 3 := by
    refine lt_of_le_of_lt herr (lt_of_le_of_lt ?_ hNJ)
    have : (u : ℝ) ≤ J := by exact_mod_cast hj.le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [abs_lt] at herr'
  -- so the told bead `w a` has its phase in the arc of `m`
  have hlo : logb 2 m < logb 2 (w a) - ((z + z1 : ℤ) : ℝ) := by
    push_cast; linarith [herr'.1]
  have hhi : logb 2 (w a) - ((z + z1 : ℤ) : ℝ) < logb 2 ((m : ℝ) + 1) := by
    push_cast; linarith [herr'.2]
  have hbN : N < w a := lt_of_lt_of_le (hT t ht) (by rw [hrho]; exact Nat.div_le_self _ _)
  obtain ⟨p, hdiv⟩ := cone_of_phase m N (w a) hm hNm hbN _ hlo hhi
  -- Step 1: then `m` is told
  obtain ⟨i, hi⟩ := R.told_below p a (by rw [hdiv]; exact hm)
  exact hno ⟨i, hi.trans hdiv⟩

/-- The reluctant recitation is a recitation in the sense above: it
moves up only from bead 1 or when the bead below has been told. -/
theorem rho_recitation : Recitation rho where
  pos := rho_pos
  step := fun i => (rho_move i).imp id And.right
  inj := fun i j h => theorem2_injective i j h
  rule := by
    intro i hup
    have hp := rho_pos i
    by_cases h2 : 2 ≤ rho i
    · right
      by_cases hmem : down (rho i) ∈ told i
      · exact (mem_told i _).mp hmem
      · rw [rho_succ] at hup
        split at hup
        · simp only [up, down, label] at hup
          omega
        · next hn => exact absurd ⟨h2, hmem⟩ hn
    · left; omega

/-- **Theorem 3 again**, as a case of the general form: the reluctant
recitation tells every bead. -/
theorem theorem3_from_general : ∀ m, 1 ≤ m → ∃ i, rho i = m :=
  theorem3_general rho rho_recitation

end Rosary
