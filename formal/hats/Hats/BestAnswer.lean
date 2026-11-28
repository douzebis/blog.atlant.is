-- SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
--
-- SPDX-License-Identifier: MIT

import Hats.CarterCut
import Hats.Substitute

/-!
# The Carter strategies are best answers to themselves

Both players play the Carter strategy on `n` hats.  One of them sees the
stack `t` of the partner and wonders whether to point somewhere else
than the strategy says.  Whatever position `j` they choose, they count
the stacks `u` of their own for which the pair wins: the partner, who
sees `u`, points at a black hat of `t`, and position `j` of `u` is black.
This count is `answer n s t j`.

The theorem `carter_best_answer` says that no position does better than
the one of the Carter strategy.  So no change of the strategy at one
stack gains a hit: the strategy is a best answer to itself.

The proof follows `docs/papers/hats/best-answer.md`:

* formulas for the counts after a right shift (`rs_answer_low`,
  `rs_answer_top`) and after a double shift (`ds_answer_low`,
  `ds_answer_mid`, `ds_answer_top`, `ds_seen`), for any proper strategy;
* an induction on the odd numbers of hats (`ds_step`), which carries a
  second statement: on a stack that is not of a single color, the answer
  of the strategy beats a fresh hat with a margin (`Margin`);
* the even numbers of hats, by one right shift (`rs_step`).
-/

namespace Hats

open Finset

/-- The partner plays `s` on `n` hats and wears the stack `t`.  The number
of stacks `u` for which the pair wins when the player who sees `t` points
at position `j`: the partner points at a black hat of `t`, and hat `j` of
`u` is black. -/
def answer (n : ℕ) (s : ℕ → ℤ) (t : ℕ) (j : ℤ) : ℕ :=
  ∑ u ∈ range (2 ^ n), hat t (s u) * hat u j

/-- The number of stacks `u` for which the partner, who plays `s` and
sees `u`, points at a black hat of `t`. -/
def seen (n : ℕ) (s : ℕ → ℤ) (t : ℕ) : ℕ := ∑ u ∈ range (2 ^ n), hat t (s u)

/-- Seeing any stack, no answer is better than the one of `s`, the
partner playing `s`. -/
def BestAnswer (n : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ t, t < 2 ^ n → ∀ j, answer n s t j ≤ answer n s t (s t)

/-- Seeing a stack that is not of a single color, the answer of `s` wins
for more than half of the stacks for which the partner points at a black
hat. -/
def Margin (n : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ t, t < 2 ^ n → t ≠ 0 → t ≠ 2 ^ n - 1 → seen n s t + 1 ≤ 2 * answer n s t (s t)

/-! ## Hats -/

theorem hat_le_one (t : ℕ) (p : ℤ) : hat t p ≤ 1 := by
  unfold hat
  split_ifs <;> simp

/-- A stack of `n` hats has no black hat outside the positions `0` to
`n - 1`. -/
theorem hat_out {n u : ℕ} (hu : u < 2 ^ n) {j : ℤ} (hj : ¬ (0 ≤ j ∧ j < n)) : hat u j = 0 := by
  unfold hat
  split_ifs with h
  · obtain ⟨h0, hb⟩ := h
    have h1 : n ≤ j.toNat := by omega
    have h2 : u < 2 ^ j.toNat := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) h1)
    rw [Nat.testBit_lt_two_pow h2] at hb
    exact absurd hb Bool.false_ne_true
  · rfl

/-- Below position `n`, a stack shows its `n` lowest hats. -/
theorem hat_mod (t : ℕ) {n : ℕ} {p : ℤ} (hp : 0 ≤ p) (hpn : p < n) :
    hat t p = hat (t % 2 ^ n) p := by
  conv_lhs => rw [← Nat.div_add_mod t (2 ^ n)]
  exact hat_low _ (Nat.mod_lt _ (Nat.two_pow_pos n)) hp hpn

theorem two_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  simpa using this

/-! ## The counts in simple cases -/

/-- Pointing outside the stack never wins. -/
theorem answer_out {n : ℕ} (s : ℕ → ℤ) (t : ℕ) {j : ℤ} (hj : ¬ (0 ≤ j ∧ j < n)) :
    answer n s t j = 0 := by
  unfold answer
  refine sum_eq_zero fun u hu => ?_
  rw [hat_out (mem_range.mp hu) hj, mul_zero]

theorem answer_white (n : ℕ) (s : ℕ → ℤ) (j : ℤ) : answer n s 0 j = 0 := by
  simp [answer, hat_zero]

theorem seen_white (n : ℕ) (s : ℕ → ℤ) : seen n s 0 = 0 := by
  simp [seen, hat_zero]

theorem seen_black {n : ℕ} {s : ℕ → ℤ} (hs : Proper n s) : seen n s (2 ^ n - 1) = 2 ^ n := by
  unfold seen
  rw [sum_congr rfl fun u hu => hat_ones (hs u (mem_range.mp hu)).1 (hs u (mem_range.mp hu)).2]
  simp

theorem answer_black {n : ℕ} {s : ℕ → ℤ} (hs : Proper n s) {j : ℤ} (hj0 : 0 ≤ j) (hjn : j < n) :
    answer n s (2 ^ n - 1) j = 2 ^ (n - 1) := by
  unfold answer
  rw [sum_congr rfl fun u hu => by
    rw [hat_ones (hs u (mem_range.mp hu)).1 (hs u (mem_range.mp hu)).2, one_mul]]
  exact sum_hat hj0 hjn

theorem answer_black_le {n : ℕ} {s : ℕ → ℤ} (hs : Proper n s) (j : ℤ) :
    answer n s (2 ^ n - 1) j ≤ 2 ^ (n - 1) := by
  by_cases hj : 0 ≤ j ∧ j < n
  · exact (answer_black hs hj.1 hj.2).le
  · rw [answer_out s _ hj]; exact Nat.zero_le _

/-! ## Sorting the stacks of the partner by their lowest hats -/

section
variable {n : ℕ} {s : ℕ → ℤ}

/-- A row of the count: the stacks `u` with given hats above the `n`
lowest, the strategy `v` on them being `s` except on the all-white and
the all-black lowest hats. -/
theorem row_ends (hs : Proper n s) (t : ℕ) (c : ℕ → ℕ) (v : ℕ → ℤ)
    (hv : ∀ m, 0 < m → m < 2 ^ n - 1 → v m = s m) :
    ∑ m ∈ range (2 ^ n), hat t (v m) * c m
        + hat (t % 2 ^ n) (s 0) * c 0 + hat (t % 2 ^ n) (s (2 ^ n - 1)) * c (2 ^ n - 1)
      = ∑ m ∈ range (2 ^ n), hat (t % 2 ^ n) (s m) * c m
        + hat t (v 0) * c 0 + hat t (v (2 ^ n - 1)) * c (2 ^ n - 1) := by
  have hP := two_le_two_pow hs.pos
  rw [sum_ends hP, sum_ends hP]
  have mid : ∑ m ∈ Ico 1 (2 ^ n - 1), hat t (v m) * c m
      = ∑ m ∈ Ico 1 (2 ^ n - 1), hat (t % 2 ^ n) (s m) * c m := by
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_Ico.mp hm
    have := hs m (by omega)
    rw [hv m (by omega) hm'.2, hat_mod t this.1 this.2]
  rw [mid]
  ring

/-- The right shift, on the stack with lowest hats `m` and top hat `y`. -/
theorem rs_val {y m : ℕ} (hy : y < 2) (hm : m < 2 ^ n) :
    rs n s (2 ^ n * y + m) = if m = 2 ^ n - 1 ∧ y = 0 then (n : ℤ) else s m := by
  have hmod : (2 ^ n * y + m) % 2 ^ n = m := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  unfold rs
  rw [hmod]
  interval_cases y <;> split_ifs <;> first | rfl | omega | (exfalso; tauto)

/-- The double shift, on the stack with lowest hats `m` and the two hats
`y` above. -/
theorem ds_val (hn : 1 ≤ n) {y m : ℕ} (hy : y < 4) (hm : m < 2 ^ n) :
    ds n s (2 ^ n * y + m)
      = if m = 0 ∧ 2 ≤ y then (n : ℤ) + 1
        else if m = 2 ^ n - 1 ∧ y % 2 = 0 then (n : ℤ) else s m := by
  have hP := two_le_two_pow hn
  have hQ : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hmod : (2 ^ n * y + m) % 2 ^ (n + 1) = 2 ^ n * (y % 2) + m := by
    have e : 2 ^ n * y + m = 2 ^ (n + 1) * (y / 2) + (2 ^ n * (y % 2) + m) := by
      rw [hQ]; interval_cases y <;> omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt]
    rw [hQ]; interval_cases y <;> omega
  have hmod2 : (2 ^ n * (y % 2) + m) % 2 ^ n = m := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  unfold ds ls rs
  simp only [hmod, hmod2]
  interval_cases y <;> split_ifs <;> first | rfl | omega | (exfalso; tauto)

/-- A row of the count after a right shift. -/
theorem rs_row (hs : Proper n s) (t : ℕ) (c : ℕ → ℕ) {y : ℕ} (hy : y < 2) :
    ∑ m ∈ range (2 ^ n), hat t (rs n s (2 ^ n * y + m)) * c m
        + hat (t % 2 ^ n) (s (2 ^ n - 1)) * c (2 ^ n - 1)
      = ∑ m ∈ range (2 ^ n), hat (t % 2 ^ n) (s m) * c m
        + (if y = 0 then hat t n else hat (t % 2 ^ n) (s (2 ^ n - 1))) * c (2 ^ n - 1) := by
  have hP := two_le_two_pow hs.pos
  have h := row_ends hs t c (fun m => rs n s (2 ^ n * y + m)) (fun m _ h2 => by
    have b : m ≠ 2 ^ n - 1 := by omega
    rw [rs_val hy (by omega)]; simp [b])
  have v0 : rs n s (2 ^ n * y + 0) = s 0 := by
    have b : (0 : ℕ) ≠ 2 ^ n - 1 := by omega
    rw [rs_val hy (by omega)]; simp [b]
  have vB : rs n s (2 ^ n * y + (2 ^ n - 1)) = if y = 0 then (n : ℤ) else s (2 ^ n - 1) := by
    rw [rs_val hy (by omega)]; simp
  have s0 := hs 0 (by omega)
  have sB := hs (2 ^ n - 1) (by omega)
  simp only [v0, vB, hat_mod t s0.1 s0.2] at h
  have h' : ∑ m ∈ range (2 ^ n), hat t (rs n s (2 ^ n * y + m)) * c m
        + hat (t % 2 ^ n) (s (2 ^ n - 1)) * c (2 ^ n - 1)
      = ∑ m ∈ range (2 ^ n), hat (t % 2 ^ n) (s m) * c m
        + hat t (if y = 0 then (n : ℤ) else s (2 ^ n - 1)) * c (2 ^ n - 1) := by omega
  rw [h']
  split_ifs <;> simp only [hat_mod t sB.1 sB.2]

/-- A row of the count after a double shift. -/
theorem ds_row (hs : Proper n s) (t : ℕ) (c : ℕ → ℕ) {y : ℕ} (hy : y < 4) :
    ∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * y + m)) * c m
        + hat (t % 2 ^ n) (s 0) * c 0 + hat (t % 2 ^ n) (s (2 ^ n - 1)) * c (2 ^ n - 1)
      = ∑ m ∈ range (2 ^ n), hat (t % 2 ^ n) (s m) * c m
        + (if 2 ≤ y then hat t ((n : ℤ) + 1) else hat (t % 2 ^ n) (s 0)) * c 0
        + (if y % 2 = 0 then hat t n else hat (t % 2 ^ n) (s (2 ^ n - 1))) * c (2 ^ n - 1) := by
  have hn := hs.pos
  have hP := two_le_two_pow hn
  have h := row_ends hs t c (fun m => ds n s (2 ^ n * y + m)) (fun m h1 h2 => by
    have a : m ≠ 0 := by omega
    have b : m ≠ 2 ^ n - 1 := by omega
    rw [ds_val hn hy (by omega)]; simp [a, b])
  have v0 : ds n s (2 ^ n * y + 0) = if 2 ≤ y then (n : ℤ) + 1 else s 0 := by
    have b : (0 : ℕ) ≠ 2 ^ n - 1 := by omega
    rw [ds_val hn hy (by omega)]; simp [b]
  have vB : ds n s (2 ^ n * y + (2 ^ n - 1))
      = if y % 2 = 0 then (n : ℤ) else s (2 ^ n - 1) := by
    have a : 2 ^ n - 1 ≠ 0 := by omega
    rw [ds_val hn hy (by omega)]; simp [a]
  have s0 := hs 0 (by omega)
  have sB := hs (2 ^ n - 1) (by omega)
  simp only [v0, vB] at h
  rw [h]
  split_ifs <;> simp only [hat_mod t s0.1 s0.2, hat_mod t sB.1 sB.2]

/-! ## The counts after a shift -/

theorem hat_small : hat 1 0 = 1 ∧ hat 2 0 = 0 ∧ hat 3 0 = 1
    ∧ hat 1 1 = 0 ∧ hat 2 1 = 1 ∧ hat 3 1 = 1 := by decide

/-- **Right shift, an old position.**  With `l` the `n` lowest hats of
`t`: `G'(t, j) = 2 G(l, j) - b + [n]`. -/
theorem rs_answer_low (hs : Proper n s) (t : ℕ) {j : ℤ} (hj0 : 0 ≤ j) (hjn : j < n) :
    answer (n + 1) (rs n s) t j + hat (t % 2 ^ n) (s (2 ^ n - 1))
      = 2 * answer n s (t % 2 ^ n) j + hat t n := by
  have e : answer (n + 1) (rs n s) t j
      = ∑ y ∈ range 2, ∑ m ∈ range (2 ^ n), hat t (rs n s (2 ^ n * y + m)) * hat m j := by
    unfold answer
    rw [show 2 ^ (n + 1) = 2 ^ n * 2 by ring, sum_range_mul]
    refine sum_congr rfl fun y _ => sum_congr rfl fun m hm => ?_
    rw [hat_low y (mem_range.mp hm) hj0 hjn]
  have r0 := rs_row hs t (fun m => hat m j) (y := 0) (by norm_num)
  have r1 := rs_row hs t (fun m => hat m j) (y := 1) (by norm_num)
  rw [e]
  unfold answer
  simp only [sum_range_succ, sum_range_zero, zero_add, hat_ones hj0 hjn, mul_one,
    one_ne_zero, ↓reduceIte] at r0 r1 ⊢
  omega

/-- **Right shift, the new position.**  `G'(t, n) = A(l)`. -/
theorem rs_answer_top (hs : Proper n s) (t : ℕ) :
    answer (n + 1) (rs n s) t n = seen n s (t % 2 ^ n) := by
  have e : answer (n + 1) (rs n s) t n
      = ∑ y ∈ range 2, (∑ m ∈ range (2 ^ n), hat t (rs n s (2 ^ n * y + m)) * 1) * hat y 0 := by
    unfold answer
    rw [show 2 ^ (n + 1) = 2 ^ n * 2 by ring, sum_range_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have := hat_above (m := n) y (mem_range.mp hm) (p := 0) le_rfl
    rw [add_zero] at this
    rw [this, mul_one]
  have r1 := rs_row hs t (fun _ => 1) (y := 1) (by norm_num)
  rw [e]
  unfold seen
  simp only [sum_range_succ, sum_range_zero, zero_add, hat_zero, hat_small.1, mul_one, mul_zero,
    one_ne_zero, ↓reduceIte] at r1 ⊢
  omega

/-- **Double shift, an old position.**
`G'(t, j) = 4 G(l, j) - 2 b + 2 [n]`. -/
theorem ds_answer_low (hs : Proper n s) (t : ℕ) {j : ℤ} (hj0 : 0 ≤ j) (hjn : j < n) :
    answer (n + 2) (ds n s) t j + 2 * hat (t % 2 ^ n) (s (2 ^ n - 1))
      = 4 * answer n s (t % 2 ^ n) j + 2 * hat t n := by
  have e : answer (n + 2) (ds n s) t j
      = ∑ y ∈ range 4, ∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * y + m)) * hat m j := by
    unfold answer
    rw [show 2 ^ (n + 2) = 2 ^ n * 4 by ring, sum_range_mul]
    refine sum_congr rfl fun y _ => sum_congr rfl fun m hm => ?_
    rw [hat_low y (mem_range.mp hm) hj0 hjn]
  have r0 := ds_row hs t (fun m => hat m j) (y := 0) (by norm_num)
  have r1 := ds_row hs t (fun m => hat m j) (y := 1) (by norm_num)
  have r2 := ds_row hs t (fun m => hat m j) (y := 2) (by norm_num)
  have r3 := ds_row hs t (fun m => hat m j) (y := 3) (by norm_num)
  rw [e]
  unfold answer
  simp only [sum_range_succ, sum_range_zero, zero_add, hat_zero, hat_ones hj0 hjn, mul_one,
    mul_zero, add_zero] at r0 r1 r2 r3 ⊢
  norm_num at r0 r1 r2 r3
  omega

/-- The stacks of the partner with given two top hats `y`, after a double
shift, all counted. -/
theorem ds_rows (hs : Proper n s) (t : ℕ) :
    (∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * 0 + m)) * 1) + hat (t % 2 ^ n) (s (2 ^ n - 1))
        = seen n s (t % 2 ^ n) + hat t n
    ∧ (∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * 1 + m)) * 1) = seen n s (t % 2 ^ n)
    ∧ (∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * 2 + m)) * 1) + hat (t % 2 ^ n) (s 0)
          + hat (t % 2 ^ n) (s (2 ^ n - 1))
        = seen n s (t % 2 ^ n) + hat t ((n : ℤ) + 1) + hat t n
    ∧ (∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * 3 + m)) * 1) + hat (t % 2 ^ n) (s 0)
        = seen n s (t % 2 ^ n) + hat t ((n : ℤ) + 1) := by
  have r0 := ds_row hs t (fun _ => 1) (y := 0) (by norm_num)
  have r1 := ds_row hs t (fun _ => 1) (y := 1) (by norm_num)
  have r2 := ds_row hs t (fun _ => 1) (y := 2) (by norm_num)
  have r3 := ds_row hs t (fun _ => 1) (y := 3) (by norm_num)
  have hseen : seen n s (t % 2 ^ n) = ∑ m ∈ range (2 ^ n), hat (t % 2 ^ n) (s m) * 1 := by
    simp [seen]
  rw [hseen]
  simp only [Nat.reduceLeDiff, Nat.reduceMod, le_refl, one_ne_zero,
    ↓reduceIte, mul_one] at r0 r1 r2 r3 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **Double shift, the first new position.**
`G'(t, n) = 2 A(l) - w + [n + 1]`. -/
theorem ds_answer_mid (hs : Proper n s) (t : ℕ) :
    answer (n + 2) (ds n s) t n + hat (t % 2 ^ n) (s 0)
      = 2 * seen n s (t % 2 ^ n) + hat t ((n : ℤ) + 1) := by
  have e : answer (n + 2) (ds n s) t n
      = ∑ y ∈ range 4, (∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * y + m)) * 1) * hat y 0 := by
    unfold answer
    rw [show 2 ^ (n + 2) = 2 ^ n * 4 by ring, sum_range_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have := hat_above (m := n) y (mem_range.mp hm) (p := 0) le_rfl
    rw [add_zero] at this
    rw [this, mul_one]
  obtain ⟨-, r1, -, r3⟩ := ds_rows hs t
  obtain ⟨h10, h20, h30, -, -, -⟩ := hat_small
  rw [e]
  simp only [sum_range_succ, sum_range_zero, zero_add, hat_zero, h10, h20, h30, mul_zero,
    add_zero]
  omega

/-- **Double shift, the second new position.**
`G'(t, n + 1) = 2 A(l) - b - 2 w + [n] + 2 [n + 1]`. -/
theorem ds_answer_top (hs : Proper n s) (t : ℕ) :
    answer (n + 2) (ds n s) t ((n : ℤ) + 1) + hat (t % 2 ^ n) (s (2 ^ n - 1))
        + 2 * hat (t % 2 ^ n) (s 0)
      = 2 * seen n s (t % 2 ^ n) + hat t n + 2 * hat t ((n : ℤ) + 1) := by
  have e : answer (n + 2) (ds n s) t ((n : ℤ) + 1)
      = ∑ y ∈ range 4, (∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * y + m)) * 1) * hat y 1 := by
    unfold answer
    rw [show 2 ^ (n + 2) = 2 ^ n * 4 by ring, sum_range_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [hat_above (m := n) y (mem_range.mp hm) (p := 1) (by norm_num), mul_one]
  obtain ⟨-, -, r2, r3⟩ := ds_rows hs t
  obtain ⟨-, -, -, h11, h21, h31⟩ := hat_small
  rw [e]
  simp only [sum_range_succ, sum_range_zero, zero_add, hat_zero, h11, h21, h31, mul_zero,
    add_zero]
  omega

/-- **Double shift, all positions together.**
`A'(t) = 4 A(l) - 2 b - 2 w + 2 [n] + 2 [n + 1]`. -/
theorem ds_seen (hs : Proper n s) (t : ℕ) :
    seen (n + 2) (ds n s) t + 2 * hat (t % 2 ^ n) (s (2 ^ n - 1)) + 2 * hat (t % 2 ^ n) (s 0)
      = 4 * seen n s (t % 2 ^ n) + 2 * hat t n + 2 * hat t ((n : ℤ) + 1) := by
  have e : seen (n + 2) (ds n s) t
      = ∑ y ∈ range 4, (∑ m ∈ range (2 ^ n), hat t (ds n s (2 ^ n * y + m)) * 1) := by
    unfold seen
    rw [show 2 ^ (n + 2) = 2 ^ n * 4 by ring, sum_range_mul]
    simp only [mul_one]
  obtain ⟨r0, r1, r2, r3⟩ := ds_rows hs t
  rw [e]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  omega

/-! ## The induction -/

/-- A stack of `n + a` hats, cut into its `n` lowest hats and the hats
above. -/
theorem stack_cut (n : ℕ) {a t : ℕ} (ht : t < 2 ^ n * a) :
    ∃ x l, x < a ∧ l < 2 ^ n ∧ t = 2 ^ n * x + l :=
  ⟨t / 2 ^ n, t % 2 ^ n, Nat.div_lt_of_lt_mul ht, Nat.mod_lt _ (Nat.two_pow_pos n),
    (Nat.div_add_mod t (2 ^ n)).symm⟩

/-- **From `n` to `n + 2` hats.**  A proper strategy that points at the
bottom hat when it sees a stack of a single color, that is a best answer
to itself, with the margin: its double shift is a best answer to itself,
with the margin. -/
theorem ds_step (hs : Proper n s) (h0 : s 0 = 0) (hB : s (2 ^ n - 1) = 0)
    (ha : BestAnswer n s) (hm : Margin n s) :
    BestAnswer (n + 2) (ds n s) ∧ Margin (n + 2) (ds n s) := by
  have hn := hs.pos
  have hP := two_le_two_pow hn
  have hQ : 2 ^ (n + 2) = 2 ^ n * 4 := by ring
  have hM : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have key : ∀ t, t < 2 ^ (n + 2) →
      (∀ j, answer (n + 2) (ds n s) t j ≤ answer (n + 2) (ds n s) t (ds n s t))
      ∧ (t ≠ 0 → t ≠ 2 ^ (n + 2) - 1 →
          seen (n + 2) (ds n s) t + 1 ≤ 2 * answer (n + 2) (ds n s) t (ds n s t)) := by
    intro t ht
    obtain ⟨x, l, hx, hl, rfl⟩ := stack_cut n (hQ ▸ ht)
    have hmod : (2 ^ n * x + l) % 2 ^ n = l := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
    have hh : hat (2 ^ n * x + l) n = x % 2 := by
      have := hat_above (m := n) x hl (p := 0) le_rfl
      rw [add_zero] at this
      rw [this]; interval_cases x <;> decide
    have hh1 : hat (2 ^ n * x + l) ((n : ℤ) + 1) = x / 2 := by
      rw [hat_above x hl (by norm_num)]; interval_cases x <;> decide
    have he : hat l 0 ≤ 1 := hat_le_one _ _
    have F1 := fun j => ds_answer_low hs (2 ^ n * x + l) (j := j)
    have F2 := ds_answer_mid hs (2 ^ n * x + l)
    have F3 := ds_answer_top hs (2 ^ n * x + l)
    have F4 := ds_seen hs (2 ^ n * x + l)
    simp only [hmod, h0, hB] at F1 F2 F3 F4
    have hval := ds_val (s := s) hn hx hl
    have hsl := hs l hl
    have F10 := F1 0 le_rfl hn'
    have F1s := F1 (s l) hsl.1 hsl.2
    have IHa := ha l hl
    have cases_j : ∀ j : ℤ,
        answer (n + 2) (ds n s) (2 ^ n * x + l) j + 2 * hat l 0
            = 4 * answer n s l j + 2 * hat (2 ^ n * x + l) n
        ∨ answer (n + 2) (ds n s) (2 ^ n * x + l) j = answer (n + 2) (ds n s) (2 ^ n * x + l) n
        ∨ answer (n + 2) (ds n s) (2 ^ n * x + l) j
            = answer (n + 2) (ds n s) (2 ^ n * x + l) ((n : ℤ) + 1)
        ∨ answer (n + 2) (ds n s) (2 ^ n * x + l) j = 0 := by
      intro j
      by_cases h1 : 0 ≤ j ∧ j < n
      · left; exact F1 j h1.1 h1.2
      · by_cases h2 : j = n
        · right; left; rw [h2]
        · by_cases h3 : j = (n : ℤ) + 1
          · right; right; left; rw [h3]
          · right; right; right
            exact answer_out _ _ (by push_cast; omega)
    by_cases hl0 : l = 0
    · -- the lowest hats are all white
      have G0 : ∀ j, answer n s l j = 0 := fun j => by rw [hl0]; exact answer_white n s j
      have A0 : seen n s l = 0 := by rw [hl0]; exact seen_white n s
      have e0 : hat l 0 = 0 := by rw [hl0]; exact hat_zero 0
      have G00 := G0 0
      by_cases hx2 : 2 ≤ x
      · have hv : ds n s (2 ^ n * x + l) = (n : ℤ) + 1 := by rw [hval]; simp [hl0, hx2]
        rw [hv]
        refine ⟨fun j => ?_, fun _ _ => ?_⟩
        · have cj := cases_j j
          have := G0 j
          omega
        · omega
      · have hv : ds n s (2 ^ n * x + l) = 0 := by
          have b : (0 : ℕ) ≠ 2 ^ n - 1 := by omega
          rw [hval]; simp [hl0, hx2, b, h0]
        rw [hv]
        refine ⟨fun j => ?_, fun hT0 _ => ?_⟩
        · have cj := cases_j j
          have := G0 j
          omega
        · have : x ≠ 0 := by
            rintro rfl
            exact hT0 (by simp [hl0])
          omega
    · by_cases hlB : l = 2 ^ n - 1
      · -- the lowest hats are all black
        have GB : ∀ j, answer n s l j ≤ 2 ^ (n - 1) := fun j => by
          rw [hlB]; exact answer_black_le hs j
        have GB0 : answer n s l 0 = 2 ^ (n - 1) := by
          rw [hlB]; exact answer_black hs le_rfl hn'
        have AB : seen n s l = 2 ^ n := by rw [hlB]; exact seen_black hs
        have e1 : hat l 0 = 1 := by rw [hlB]; exact hat_ones le_rfl hn'
        have a : 2 ^ n - 1 ≠ 0 := by omega
        by_cases hx2 : x % 2 = 0
        · have hv : ds n s (2 ^ n * x + l) = (n : ℤ) := by rw [hval, hlB]; simp [a, hx2]
          rw [hv]
          refine ⟨fun j => ?_, fun _ _ => ?_⟩
          · have cj := cases_j j
            have := GB j
            omega
          · omega
        · have hv : ds n s (2 ^ n * x + l) = 0 := by
            rw [hval, hlB]; simp [a, hx2, hB]
          rw [hv]
          refine ⟨fun j => ?_, fun _ hTB => ?_⟩
          · have cj := cases_j j
            have := GB j
            omega
          · have : x ≠ 3 := by
              rintro rfl
              apply hTB
              omega
            omega
      · -- the lowest hats are of two colors
        have IHb := hm l hl hl0 hlB
        have hv : ds n s (2 ^ n * x + l) = s l := by
          rw [hval]; simp [hl0, hlB]
        rw [hv]
        refine ⟨fun j => ?_, fun _ _ => ?_⟩
        · have cj := cases_j j
          have := IHa j
          omega
        · omega
  exact ⟨fun t ht => (key t ht).1, fun t ht => (key t ht).2⟩

/-- **From `n` to `n + 1` hats.**  Under the same hypotheses, the right
shift is a best answer to itself. -/
theorem rs_step (hs : Proper n s) (h0 : s 0 = 0) (hB : s (2 ^ n - 1) = 0)
    (ha : BestAnswer n s) (hm : Margin n s) : BestAnswer (n + 1) (rs n s) := by
  have hn := hs.pos
  have hP := two_le_two_pow hn
  have hQ : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
  have hM : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  intro t ht j
  obtain ⟨x, l, hx, hl, rfl⟩ := stack_cut n (hQ ▸ ht)
  have hmod : (2 ^ n * x + l) % 2 ^ n = l := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  have hh : hat (2 ^ n * x + l) n = x := by
    have := hat_above (m := n) x hl (p := 0) le_rfl
    rw [add_zero] at this
    rw [this]; interval_cases x <;> decide
  have he : hat l 0 ≤ 1 := hat_le_one _ _
  have F1 := fun j => rs_answer_low hs (2 ^ n * x + l) (j := j)
  have F2 := rs_answer_top hs (2 ^ n * x + l)
  simp only [hmod, hB] at F1 F2
  have hval := rs_val (s := s) hx hl
  have hsl := hs l hl
  have F10 := F1 0 le_rfl hn'
  have F1s := F1 (s l) hsl.1 hsl.2
  have IHj := ha l hl j
  have cj : answer (n + 1) (rs n s) (2 ^ n * x + l) j + hat l 0
          = 2 * answer n s l j + hat (2 ^ n * x + l) n
      ∨ answer (n + 1) (rs n s) (2 ^ n * x + l) j = answer (n + 1) (rs n s) (2 ^ n * x + l) n
      ∨ answer (n + 1) (rs n s) (2 ^ n * x + l) j = 0 := by
    by_cases h1 : 0 ≤ j ∧ j < n
    · left; exact F1 j h1.1 h1.2
    · by_cases h2 : j = n
      · right; left; rw [h2]
      · right; right
        exact answer_out _ _ (by push_cast; omega)
  by_cases hl0 : l = 0
  · have G0 : answer n s l j = 0 := by rw [hl0]; exact answer_white n s j
    have G00 : answer n s l 0 = 0 := by rw [hl0]; exact answer_white n s 0
    have A0 : seen n s l = 0 := by rw [hl0]; exact seen_white n s
    have e0 : hat l 0 = 0 := by rw [hl0]; exact hat_zero 0
    have hv : rs n s (2 ^ n * x + l) = 0 := by
      have b : (0 : ℕ) ≠ 2 ^ n - 1 := by omega
      rw [hval]; simp [hl0, b, h0]
    rw [hv]
    omega
  · by_cases hlB : l = 2 ^ n - 1
    · have GB : answer n s l j ≤ 2 ^ (n - 1) := by rw [hlB]; exact answer_black_le hs j
      have GB0 : answer n s l 0 = 2 ^ (n - 1) := by
        rw [hlB]; exact answer_black hs le_rfl hn'
      have AB : seen n s l = 2 ^ n := by rw [hlB]; exact seen_black hs
      have e1 : hat l 0 = 1 := by rw [hlB]; exact hat_ones le_rfl hn'
      by_cases hx0 : x = 0
      · have hv : rs n s (2 ^ n * x + l) = (n : ℤ) := by rw [hval]; simp [hlB, hx0]
        rw [hv]
        omega
      · have hv : rs n s (2 ^ n * x + l) = 0 := by
          rw [hval, hlB]; simp [hx0, hB]
        rw [hv]
        omega
    · have IHb := hm l hl hl0 hlB
      have hv : rs n s (2 ^ n * x + l) = s l := by
        rw [hval]; simp [hlB]
      rw [hv]
      omega

end

/-! ## The Carter strategies -/

theorem carterOdd_white (k : ℕ) : carterOdd k 0 = 0 := by
  rw [carterOdd_words k 0 (Nat.two_pow_pos _)]
  exact carterWords_all_white (by omega)

theorem carterOdd_black (k : ℕ) : carterOdd k (2 ^ (2 * k + 1) - 1) = 0 := by
  rw [carterOdd_words k _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos)]
  exact carterWords_all_black (by omega)

/-- On an odd number of hats, the Carter strategy is a best answer to
itself, with the margin. -/
theorem carterOdd_best (k : ℕ) :
    BestAnswer (2 * k + 1) (carterOdd k) ∧ Margin (2 * k + 1) (carterOdd k) := by
  induction k with
  | zero =>
    constructor
    · intro t _ j
      by_cases hj : 0 ≤ j ∧ j < ((2 * 0 + 1 : ℕ) : ℤ)
      · obtain rfl : j = 0 := by omega
        exact le_rfl
      · rw [answer_out _ _ hj]; exact Nat.zero_le _
    · intro t ht h1 h2
      norm_num at ht h2
      omega
  | succ k ih =>
    exact ds_step (carterOdd_proper k) (carterOdd_white k) (carterOdd_black k) ih.1 ih.2

/-- On an even number of hats, the Carter strategy is a best answer to
itself. -/
theorem carterEven_best (k : ℕ) : BestAnswer (2 * k + 2) (carterEven k) :=
  rs_step (carterOdd_proper k) (carterOdd_white k) (carterOdd_black k)
    (carterOdd_best k).1 (carterOdd_best k).2

/-- **The Carter strategy is a best answer to itself.**  Both players
play the Carter strategy on `n` hats.  Seeing the stack `t`, no position
`j` wins for more stacks of one's own than the position the strategy
gives. -/
theorem carter_best_answer {n : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht : t < 2 ^ n) (j : ℤ) :
    answer n (carter n) t j ≤ answer n (carter n) t (carter n t) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 :=
    ⟨(n - 1) / 2, by omega⟩
  · have e : carter (2 * k + 1) = carterOdd k := by
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [carter, h1, h2]
    rw [e]
    exact (carterOdd_best k).1 t ht j
  · have e : carter (2 * k + 2) = carterEven k := by
      simp [carter]
    rw [e]
    exact carterEven_best k t ht j

end Hats
