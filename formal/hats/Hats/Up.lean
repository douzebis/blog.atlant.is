-- SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
--
-- SPDX-License-Identifier: MIT

import Hats.PlayersLimit

/-!
# Tables with the symbol "up"

Any number of players, as in `Hats/Players.lean`.  A *table with up* on
`T` hats gives the player `i`, for the `T` lowest hats `l` of everybody, a
position `g i l` below `T`, or the value `T`, which means *up*: forget the
`T` lowest hats of all the stacks and play the same table on the hats
above.  Each player decides alone.

`upN T g d` is the strategy on `T * (d + 1)` hats that plays the table on
`d + 1` blocks of `T` hats; a player who would go up from the top block
points at the bottom hat of that block.  It is proper and blind
(`upN_proper`, `upN_blind`): an honest strategy of the game.

For a set `S` of players, `winsS N s S` counts the placements in which all
the players of `S` point at a black hat, the others being ignored.

* `winsS_up`: the count on one more block, by sorting the placements by
  the lowest block `l`: the players of `S` who stay must hit, and those
  who go up are a smaller problem on the blocks above.
* `tendsto_rateS`: if numbers `q S` satisfy the same equations, `q ∅ = 1`,
  and no nonempty set of players goes up together for all the lowest
  blocks, then the rates of the strategies `upN T g d` tend to `q S`.  For
  `S` the set of all players this is the win rate.
-/

namespace Hats

open Finset Filter Topology Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The placements in which all the players of `S` point at a black
hat. -/
def winsS (N : ℕ) (s : ι → (ι → ℕ) → ℤ) (S : Finset ι) : ℕ :=
  ∑ a : ι → Fin N, ∏ i ∈ S, hat (a i) (s i fun j => (a j : ℕ))

theorem winsS_univ (N : ℕ) (s : ι → (ι → ℕ) → ℤ) : winsS N s univ = winsN N s := rfl

theorem winsS_empty (N : ℕ) (s : ι → (ι → ℕ) → ℤ) :
    winsS N s ∅ = N ^ Fintype.card ι := by
  simp [winsS]

/-- A table with up on `T` hats: positions from `0` to `T`, the value `T`
meaning up. -/
def UpProper (T : ℕ) (g : ι → (ι → ℕ) → ℤ) : Prop :=
  ∀ i (l : ι → ℕ), (∀ j, l j < 2 ^ T) → 0 ≤ g i l ∧ g i l ≤ T

/-- The table played on `d + 1` blocks of `T` hats. -/
def upN (T : ℕ) (g : ι → (ι → ℕ) → ℤ) : ℕ → ι → (ι → ℕ) → ℤ
  | 0 => fun i a => if g i a = T then 0 else g i a
  | d + 1 => fun i a =>
      if g i (fun j => a j % 2 ^ T) = T then T + upN T g d i (fun j => a j / 2 ^ T)
      else g i (fun j => a j % 2 ^ T)

section

variable {T : ℕ} {g : ι → (ι → ℕ) → ℤ}

omit [Fintype ι] [DecidableEq ι] in
theorem upN_proper (hT : 1 ≤ T) (hg : UpProper T g) :
    ∀ d, ProperN (T * (d + 1)) (upN T g d)
  | 0 => by
    intro i a ha
    have h := hg i a (by simpa using ha)
    simp only [upN]
    split_ifs with hu
    · constructor <;> omega
    · constructor
      · exact h.1
      · have : g i a < T := lt_of_le_of_ne h.2 hu
        push_cast; omega
  | d + 1 => by
    intro i a ha
    have hl : ∀ j, a j % 2 ^ T < 2 ^ T := fun j => Nat.mod_lt _ (Nat.two_pow_pos T)
    have hx : ∀ j, a j / 2 ^ T < 2 ^ (T * (d + 1)) := by
      intro j
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos T), ← pow_add]
      have := ha j
      rwa [show T * (d + 1 + 1) = T * (d + 1) + T by ring] at this
    have h := hg i _ hl
    have ih := upN_proper hT hg d i _ hx
    simp only [upN]
    split_ifs with hu
    · constructor
      · omega
      · push_cast at ih ⊢; nlinarith [ih.2]
    · constructor
      · exact h.1
      · have h1 : g i (fun j => a j % 2 ^ T) < T := lt_of_le_of_ne h.2 hu
        have h2 : (T : ℤ) ≤ T * (d + 1 + 1) := by nlinarith
        push_cast; omega

omit [Fintype ι] [DecidableEq ι] in
theorem upN_blind (hg : Blind g) : ∀ d, Blind (upN T g d)
  | 0 => by
    intro i a b h
    simp only [upN]
    rw [hg i a b h]
  | d + 1 => by
    intro i a b h
    simp only [upN]
    have h1 : g i (fun j => a j % 2 ^ T) = g i (fun j => b j % 2 ^ T) :=
      hg i _ _ fun j hj => by
        show a j % 2 ^ T = b j % 2 ^ T
        rw [h j hj]
    have h2 : upN T g d i (fun j => a j / 2 ^ T) = upN T g d i (fun j => b j / 2 ^ T) :=
      upN_blind hg d i _ _ fun j hj => by
        show a j / 2 ^ T = b j / 2 ^ T
        rw [h j hj]
    rw [h1, h2]

end

/-- A sum over the stacks of `T + k` hats, sorted by the `T` lowest hats
of everybody. -/
theorem sum_split_low (T k : ℕ) (F : (ι → ℕ) → ℕ) :
    ∑ a : ι → Fin (2 ^ (T + k)), F (fun i => (a i : ℕ))
      = ∑ l : ι → Fin (2 ^ T), ∑ x : ι → Fin (2 ^ k),
          F (fun i => 2 ^ T * (x i : ℕ) + (l i : ℕ)) := by
  have e0 : 2 ^ (T + k) = 2 ^ k * 2 ^ T := by ring
  rw [e0]
  let e : ((ι → Fin (2 ^ k)) × (ι → Fin (2 ^ T))) ≃ (ι → Fin (2 ^ k * 2 ^ T)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
      (Equiv.piCongrRight fun _ => finProdFinEquiv)
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun x _ => ?_
  congr 1
  funext i
  simp [e, finProdFinEquiv]
  ring

section

variable {T : ℕ} {g : ι → (ι → ℕ) → ℤ}

/-- The players of `S` who go up for the lowest block `l`. -/
def upSet (T : ℕ) (g : ι → (ι → ℕ) → ℤ) (S : Finset ι) (l : ι → ℕ) : Finset ι :=
  S.filter fun i => g i l = T

/-- What the lowest block `l` asks of the players of `S` who stay. -/
def stayHit (T : ℕ) (g : ι → (ι → ℕ) → ℤ) (S : Finset ι) (l : ι → ℕ) : ℕ :=
  ∏ i ∈ S.filter (fun i => ¬ g i l = T), hat (l i) (g i l)

/-- **The count on one more block.** -/
theorem winsS_up (hT : 1 ≤ T) (hg : UpProper T g) (d : ℕ) (S : Finset ι) :
    winsS (2 ^ (T + T * (d + 1))) (upN T g (d + 1)) S
      = ∑ l : ι → Fin (2 ^ T),
          stayHit T g S (fun i => (l i : ℕ))
            * winsS (2 ^ (T * (d + 1))) (upN T g d) (upSet T g S fun i => (l i : ℕ)) := by
  unfold winsS
  rw [sum_split_low T (T * (d + 1))
    (fun a => ∏ i ∈ S, hat (a i) (upN T g (d + 1) i a))]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hl : ∀ j, (l j : ℕ) < 2 ^ T := fun j => (l j).isLt
  have lo : (fun j => (2 ^ T * (x j : ℕ) + (l j : ℕ)) % 2 ^ T) = fun j => (l j : ℕ) :=
    lower_eq hl _
  have hi : (fun j => (2 ^ T * (x j : ℕ) + (l j : ℕ)) / 2 ^ T) = fun j => (x j : ℕ) :=
    upper_eq hl _
  have key : ∀ i, hat (2 ^ T * (x i : ℕ) + (l i : ℕ))
        (upN T g (d + 1) i fun j => 2 ^ T * (x j : ℕ) + (l j : ℕ))
      = if g i (fun j => (l j : ℕ)) = T then hat (x i) (upN T g d i fun j => (x j : ℕ))
        else hat (l i) (g i fun j => (l j : ℕ)) := by
    intro i
    simp only [upN, lo, hi]
    have h := hg i _ hl
    split_ifs with hu
    · exact hat_above _ (hl i) (upN_proper hT hg d i _ fun j => (x j).isLt).1
    · exact hat_low _ (hl i) h.1 (lt_of_le_of_ne h.2 hu)
  rw [prod_congr rfl fun i _ => key i, prod_ite, mul_comm]
  rfl

/-- The share of the placements on `d + 1` blocks in which the players of
`S` all point at a black hat. -/
noncomputable def rateS (T : ℕ) (g : ι → (ι → ℕ) → ℤ) (d : ℕ) (S : Finset ι) : ℝ :=
  (winsS (2 ^ (T * (d + 1))) (upN T g d) S : ℝ)
    / ((2 : ℝ) ^ (T * (d + 1))) ^ Fintype.card ι

/-- The equations on one more block, for the rates. -/
theorem rateS_succ (hT : 1 ≤ T) (hg : UpProper T g) (d : ℕ) (S : Finset ι) :
    rateS T g (d + 1) S
      = (∑ l : ι → Fin (2 ^ T),
          (stayHit T g S (fun i => (l i : ℕ)) : ℝ)
            * rateS T g d (upSet T g S fun i => (l i : ℕ)))
        / ((2 : ℝ) ^ T) ^ Fintype.card ι := by
  unfold rateS
  rw [show T * (d + 1 + 1) = T + T * (d + 1) by ring, winsS_up hT hg d S]
  push_cast
  rw [pow_add, mul_pow, div_mul_eq_div_div_swap]
  congr 1
  rw [sum_div]
  exact sum_congr rfl fun l _ => by rw [mul_div_assoc]

end

/-- A sequence that is contracted at each step, up to a term that tends
to zero, tends to zero. -/
theorem tendsto_zero_of_contract {e y : ℕ → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (he : ∀ d, e (d + 1) = b * e d + y d) (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * (1 - b) / 2 := by
    have : 0 < 1 - b := by linarith
    positivity
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.1 hy) _ hδ
  have step : ∀ k, |e (D + k)| ≤ b ^ k * |e D| + ε / 2 := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hyk : |y (D + k)| < ε * (1 - b) / 2 := by
        have := hD (D + k) (by omega)
        simpa [Real.dist_eq] using this
      rw [show D + (k + 1) = D + k + 1 by ring, he]
      calc |b * e (D + k) + y (D + k)| ≤ |b * e (D + k)| + |y (D + k)| := abs_add_le _ _
        _ = b * |e (D + k)| + |y (D + k)| := by rw [abs_mul, abs_of_nonneg hb0]
        _ ≤ b * (b ^ k * |e D| + ε / 2) + ε * (1 - b) / 2 := by
          have := mul_le_mul_of_nonneg_left ih hb0
          linarith
        _ = b ^ (k + 1) * |e D| + ε / 2 := by ring
  have hpow : Tendsto (fun k : ℕ => b ^ k * |e D|) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).mul_const |e D|
    simpa using this
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hpow) (ε / 2) (by positivity)
  refine ⟨D + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = D + k := ⟨n - D, by omega⟩
  have h1 := step k
  have h2 := hK k (by omega)
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  have h3 : b ^ k * (|e D|) ≤ |b ^ k * (|e D|)| := le_abs_self _
  linarith

section

variable {T : ℕ} {g : ι → (ι → ℕ) → ℤ}

/-- **The win rates of a table with up tend to the solution of its
equations.** -/
theorem tendsto_rateS (hT : 1 ≤ T) (hg : UpProper T g) (q : Finset ι → ℝ)
    (h0 : q ∅ = 1)
    (hq : ∀ S : Finset ι, q S
      = (∑ l : ι → Fin (2 ^ T),
          (stayHit T g S (fun i => (l i : ℕ)) : ℝ) * q (upSet T g S fun i => (l i : ℕ)))
        / ((2 : ℝ) ^ T) ^ Fintype.card ι)
    (hlt : ∀ S : Finset ι, S.Nonempty →
      ((univ.filter fun l : ι → Fin (2 ^ T) =>
          upSet T g S (fun i => (l i : ℕ)) = S).card : ℝ)
        < ((2 : ℝ) ^ T) ^ Fintype.card ι) :
    ∀ S : Finset ι, Tendsto (fun d => rateS T g d S) atTop (𝓝 (q S)) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have : ∀ d, rateS T g d ∅ = 1 := by
        intro d
        unfold rateS
        rw [winsS_empty]
        push_cast
        exact div_self (by positivity)
      simp only [this, h0]
      exact tendsto_const_nhds
    · set P : ℝ := ((2 : ℝ) ^ T) ^ Fintype.card ι with hP
      have hPpos : 0 < P := by positivity
      set same : Finset (ι → Fin (2 ^ T)) :=
        univ.filter fun l => upSet T g S (fun i => (l i : ℕ)) = S with hsame
      have hb0 : 0 ≤ (same.card : ℝ) / P := div_nonneg (Nat.cast_nonneg _) hPpos.le
      have hb1 : (same.card : ℝ) / P < 1 := by
        rw [div_lt_one hPpos]
        exact hlt S hne
      -- the stayers of `S` are none when the players of `S` all go up
      have stay1 : ∀ l ∈ same, stayHit T g S (fun i => (l i : ℕ)) = 1 := by
        intro l hl
        have hl' : upSet T g S (fun i => (l i : ℕ)) = S := (mem_filter.1 hl).2
        unfold stayHit
        have : S.filter (fun i => ¬ g i (fun j => (l j : ℕ)) = T) = ∅ := by
          rw [filter_eq_empty_iff]
          intro i hi
          have : i ∈ upSet T g S (fun j => (l j : ℕ)) := by rw [hl']; exact hi
          simpa using (mem_filter.1 this).2
        rw [this, prod_empty]
      have hrec : ∀ d, rateS T g (d + 1) S - q S
          = (same.card : ℝ) / P * (rateS T g d S - q S)
            + (∑ l ∈ univ.filter (fun l : ι → Fin (2 ^ T) => l ∉ same),
                (stayHit T g S (fun i => (l i : ℕ)) : ℝ)
                  * (rateS T g d (upSet T g S fun i => (l i : ℕ))
                      - q (upSet T g S fun i => (l i : ℕ)))) / P := by
        intro d
        conv_lhs => rw [rateS_succ hT hg d S, hq S]
        rw [← hP, ← sub_div, ← sum_sub_distrib]
        rw [← sum_filter_add_sum_filter_not univ (fun l => l ∈ same)]
        have e1 : ∑ l ∈ univ.filter (fun l => l ∈ same),
            ((stayHit T g S (fun i => (l i : ℕ)) : ℝ)
                * rateS T g d (upSet T g S fun i => (l i : ℕ))
              - (stayHit T g S (fun i => (l i : ℕ)) : ℝ)
                * q (upSet T g S fun i => (l i : ℕ)))
            = (same.card : ℝ) * (rateS T g d S - q S) := by
          rw [filter_mem_eq_inter, univ_inter]
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun l hl => ?_
          have hl' : upSet T g S (fun i => (l i : ℕ)) = S := (mem_filter.1 hl).2
          rw [stay1 l hl, hl']
          simp
        rw [e1]
        have e2 : ∀ l : ι → Fin (2 ^ T),
            (stayHit T g S (fun i => (l i : ℕ)) : ℝ)
                * rateS T g d (upSet T g S fun i => (l i : ℕ))
              - (stayHit T g S (fun i => (l i : ℕ)) : ℝ)
                * q (upSet T g S fun i => (l i : ℕ))
            = (stayHit T g S (fun i => (l i : ℕ)) : ℝ)
                * (rateS T g d (upSet T g S fun i => (l i : ℕ))
                    - q (upSet T g S fun i => (l i : ℕ))) := fun l => by ring
        simp only [e2]
        ring
      have ytend : Tendsto (fun d =>
          (∑ l ∈ univ.filter (fun l : ι → Fin (2 ^ T) => l ∉ same),
            (stayHit T g S (fun i => (l i : ℕ)) : ℝ)
              * (rateS T g d (upSet T g S fun i => (l i : ℕ))
                  - q (upSet T g S fun i => (l i : ℕ)))) / P) atTop (𝓝 0) := by
        have : Tendsto (fun d => ∑ l ∈ univ.filter (fun l : ι → Fin (2 ^ T) => l ∉ same),
            (stayHit T g S (fun i => (l i : ℕ)) : ℝ)
              * (rateS T g d (upSet T g S fun i => (l i : ℕ))
                  - q (upSet T g S fun i => (l i : ℕ)))) atTop
            (𝓝 (∑ l ∈ univ.filter (fun l : ι → Fin (2 ^ T) => l ∉ same),
              (stayHit T g S (fun i => (l i : ℕ)) : ℝ) * 0)) := by
          refine tendsto_finsetSum _ fun l hl => ?_
          have hl' : upSet T g S (fun i => (l i : ℕ)) ≠ S := by
            have := (mem_filter.1 hl).2
            simpa [hsame] using this
          have hss : upSet T g S (fun i => (l i : ℕ)) ⊂ S :=
            (filter_subset _ _).ssubset_of_ne hl'
          have := ih _ hss
          exact Tendsto.const_mul _
            (by simpa using this.sub_const (q (upSet T g S fun i => (l i : ℕ))))
        have h2 := this.div_const P
        simpa using h2
      have := tendsto_zero_of_contract (e := fun d => rateS T g d S - q S) hb0 hb1 hrec ytend
      have h3 := this.add_const (q S)
      simpa using h3

end

end Hats
