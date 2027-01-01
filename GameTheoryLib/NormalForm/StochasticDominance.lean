module

public import GameTheoryLib.NormalForm.ExpectedUtility
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Risk and stochastic dominance

The outcomes are amounts of money. A player avoids risk if the mean of a lottery for sure is at
least as good as the lottery. For an expected utility, this means that the utility of money is
concave (`isRiskAverse_iff_concaveOn`).

Some lotteries can be compared without knowing the utility function:

* All players who like money prefer `p` to `q` if and only if, for each amount `t`, the probability
  to get at most `t` is not larger for `p` (`forall_monotone_iff`).
* All players who like money and avoid risk prefer `p` to `q` if and only if, for each `t`, the mean
  of the missing amount below `t` is not larger for `p` (`forall_monotone_concave_iff`).

In both cases, each utility function is a sum of simple functions with one step, or with one kink.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §4; Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §2.7.
-/

namespace GameTheoryLib

public section

open Finset

/-- The player does not like a lottery with finitely many amounts in `I` better than its mean for
sure. The utility of the amount `x` is `U x`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §2.7. -/
@[expose] def IsRiskAverse (I : Set ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (p : Fin n → ℝ), (∀ k, x k ∈ I) → p ∈ lotteries (Fin n) →
    ∑ k, p k * U (x k) ≤ U (∑ k, p k * x k)

/-- A player avoids risk if and only if the utility of money is concave.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 2.27. -/
theorem isRiskAverse_iff_concaveOn {I : Set ℝ} (hI : Convex ℝ I) {U : ℝ → ℝ} :
    IsRiskAverse I U ↔ ConcaveOn ℝ I U := by
  constructor
  · refine fun h => ⟨hI, fun x hx y hy a b ha hb hab => ?_⟩
    have h₁ := h 2 ![x, y] ![a, b] (by simp [Fin.forall_fin_two, hx, hy])
      ⟨by simp [Fin.forall_fin_two, ha, hb], by simpa using hab⟩
    simpa using h₁
  · intro h n x p hx hp
    simpa using h.le_map_sum (t := univ) (fun k _ => hp.1 k) hp.2 fun k _ => hx k

/-! ### Simple functions -/

/-- On finitely many points, an increasing function is a sum of steps. -/
private theorem exists_eq_sum_steps {U : ℝ → ℝ} (hU : Monotone U) (T : Finset ℝ) :
    ∃ (c : ℝ) (a : ℝ → ℝ), (∀ t, 0 ≤ a t) ∧
      ∀ x ∈ T, U x = c + ∑ t ∈ T, a t * if t < x then 1 else 0 := by
  induction T using Finset.induction_on_max with
  | empty => exact ⟨0, 0, fun _ => le_rfl, by simp⟩
  | insert m T hm ih =>
    have hmT : m ∉ T := fun h => (hm m h).false
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨U m, 0, fun _ => le_rfl, by simp⟩
    obtain ⟨c, a, ha, h⟩ := ih
    -- The step at the last point `l` does not matter before.
    set l := T.max' hne
    have hl : l ∈ T := T.max'_mem hne
    have hlm : l < m := hm l hl
    refine ⟨c, Function.update a l (U m - U l), fun t => ?_, fun x hx => ?_⟩
    · rcases eq_or_ne t l with rfl | ht
      · simpa using hU hlm.le
      · rw [Function.update_of_ne ht]
        exact ha t
    rw [sum_insert hmT]
    have hsplit (x : ℝ) (b : ℝ → ℝ) : ∑ t ∈ T, b t * (if t < x then 1 else 0) =
        b l * (if l < x then 1 else 0) + ∑ t ∈ T.erase l, b t * if t < x then 1 else 0 :=
      (add_sum_erase T (fun t => b t * if t < x then 1 else 0) hl).symm
    have herase (x : ℝ) : ∑ t ∈ T.erase l, Function.update a l (U m - U l) t *
        (if t < x then 1 else 0) = ∑ t ∈ T.erase l, a t * if t < x then 1 else 0 :=
      sum_congr rfl fun t ht => by rw [Function.update_of_ne (ne_of_mem_erase ht)]
    rcases mem_insert.1 hx with rfl | hx
    · have h₁ := h l hl
      rw [hsplit] at h₁ ⊢
      have h₂ : ∑ t ∈ T.erase l, a t * (if t < l then 1 else 0) =
          ∑ t ∈ T.erase l, a t * if t < x then 1 else 0 :=
        sum_congr rfl fun t ht => by
          have h₃ := mem_erase.1 ht
          have h₄ : t < l := (T.le_max' t h₃.2).lt_of_ne h₃.1
          simp [h₄, h₄.trans hlm]
      rw [herase, ← h₂]
      simp only [lt_irrefl, ite_false, mul_zero, zero_add, hlm, ite_true, mul_one,
        Function.update_self] at h₁ ⊢
      linarith
    · have hxl : ¬ l < x := (T.le_max' x hx).not_gt
      have h₁ := h x hx
      rw [hsplit] at h₁ ⊢
      rw [herase]
      simpa [hxl, (hm x hx).not_gt] using h₁

/-- On finitely many points, an increasing and concave function is a constant minus a sum of
functions with one kink. -/
private theorem exists_eq_sub_sum_kinks {I : Set ℝ} {U : ℝ → ℝ} (hU : Monotone U)
    (hU' : ConcaveOn ℝ I U) (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ I) :
    ∃ (c : ℝ) (a : ℝ → ℝ), (∀ t, 0 ≤ a t) ∧
      ∀ x ∈ T, U x = c - ∑ t ∈ T, a t * max (t - x) 0 := by
  induction T using Finset.induction_on_min with
  | empty => exact ⟨0, 0, fun _ => le_rfl, by simp⟩
  | insert m T hm ih =>
    have hmT : m ∉ T := fun h => (hm m h).false
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨U m, 0, fun _ => le_rfl, by simp⟩
    obtain ⟨c, a, ha, h⟩ := ih fun x hx => hT x (mem_insert_of_mem hx)
    -- The kink at the first point `l` does not matter after it.
    set l := T.min' hne
    have hl : l ∈ T := T.min'_mem hne
    have hml : m < l := hm l hl
    let G (x : ℝ) : ℝ := c - ∑ t ∈ T.erase l, a t * max (t - x) 0
    have hG (x : ℝ) (hx : x ∈ T) : U x = G x := by
      rw [h x hx, ← add_sum_erase T _ hl, max_eq_right (sub_nonpos.2 (T.min'_le x hx))]
      simp [G]
    have key : U m ≤ G m := by
      rcases (T.erase l).eq_empty_or_nonempty with h₀ | h₁
      · have h₂ := hG l hl
        simp only [G, h₀, sum_empty, sub_zero] at h₂ ⊢
        exact (hU hml.le).trans h₂.le
      · -- Before the second point, `G` is a line, and `U` is below it.
        set r := (T.erase l).min' h₁
        have hr := (T.erase l).min'_mem h₁
        have hrT : r ∈ T := mem_of_mem_erase hr
        have hlr : l < r := (T.min'_le r hrT).lt_of_ne (ne_of_mem_erase hr).symm
        let A := ∑ t ∈ T.erase l, a t
        have hline (x : ℝ) (hx : x ≤ r) : G x = G r - A * (r - x) := by
          have h₂ : ∑ t ∈ T.erase l, a t * max (t - x) 0 =
              ∑ t ∈ T.erase l, a t * max (t - r) 0 + A * (r - x) := by
            rw [sum_mul, ← sum_add_distrib]
            refine sum_congr rfl fun t ht => ?_
            have h₃ : r ≤ t := (T.erase l).min'_le t ht
            rw [max_eq_left (sub_nonneg.2 h₃), max_eq_left (sub_nonneg.2 (hx.trans h₃))]
            ring
          simp only [G, h₂]
          ring
        have h₂ := hU'.slope_anti_adjacent (hT m (mem_insert_self m T))
          (hT r (mem_insert_of_mem hrT)) hml hlr
        rw [div_le_div_iff₀ (sub_pos.2 hlr) (sub_pos.2 hml), hG r hrT, hG l hl,
          hline l hlr.le] at h₂
        rw [hline m (hml.trans hlr).le]
        have h₃ : 0 < r - l := sub_pos.2 hlr
        have h₄ : (G r - A * (r - m) - U m) * (r - l) ≥ 0 := by linarith
        linarith [nonneg_of_mul_nonneg_left h₄ h₃]
    have hlm : 0 < l - m := sub_pos.2 hml
    refine ⟨c, Function.update a l ((G m - U m) / (l - m)), fun t => ?_, fun x hx => ?_⟩
    · rcases eq_or_ne t l with rfl | ht
      · rw [Function.update_self]
        exact div_nonneg (sub_nonneg.2 key) hlm.le
      · rw [Function.update_of_ne ht]
        exact ha t
    have herase : ∑ t ∈ T.erase l, Function.update a l ((G m - U m) / (l - m)) t *
        max (t - x) 0 = ∑ t ∈ T.erase l, a t * max (t - x) 0 :=
      sum_congr rfl fun t ht => by rw [Function.update_of_ne (ne_of_mem_erase ht)]
    rw [sum_insert hmT, ← add_sum_erase T _ hl, herase, Function.update_self]
    rcases mem_insert.1 hx with rfl | hx
    · rw [sub_self, max_self, mul_zero, zero_add, max_eq_left hlm.le, div_mul_cancel₀ _ hlm.ne']
      simp only [G]
      ring
    · rw [max_eq_right (sub_nonpos.2 (T.min'_le x hx)),
        max_eq_right (sub_nonpos.2 (hm x hx).le), hG x hx]
      simp [G]

/-! ### Two kinds of dominance -/

variable {O : Type*} [Fintype O] {p q : O → ℝ}

/-- **Dominance of first degree.** All players who like money find `p` at least as good as `q` if
and only if small amounts are not more likely for `p`. The amount for the outcome `o` is `x o`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 4.2, in the version with
weak inequalities. -/
theorem forall_monotone_iff (hp : p ∈ lotteries O) (hq : q ∈ lotteries O) (x : O → ℝ) :
    (∀ U : ℝ → ℝ, Monotone U → ∑ o, q o * U (x o) ≤ ∑ o, p o * U (x o)) ↔
      ∀ t, ∑ o with x o ≤ t, p o ≤ ∑ o with x o ≤ t, q o := by
  classical
  have hstep {r : O → ℝ} (hr : r ∈ lotteries O) (t : ℝ) :
      ∑ o, r o * (if t < x o then 1 else 0) = 1 - ∑ o with x o ≤ t, r o := by
    have h₁ := sum_filter_add_sum_filter_not univ (fun o => x o ≤ t) r
    have h₂ : ∑ o, r o * (if t < x o then 1 else 0) = ∑ o with ¬ x o ≤ t, r o := by
      simp [not_le, sum_filter]
    rw [hr.2] at h₁
    linarith
  constructor
  · intro h t
    have h₁ := h (fun y => if t < y then 1 else 0) fun y z hyz => by
      dsimp only
      split_ifs with h₁ h₂
      exacts [le_rfl, absurd (h₁.trans_le hyz) h₂, zero_le_one, le_rfl]
    rw [hstep hp, hstep hq] at h₁
    linarith
  · intro h U hU
    obtain ⟨c, a, ha, hUa⟩ := exists_eq_sum_steps hU (univ.image x)
    have hval {r : O → ℝ} (hr : r ∈ lotteries O) : ∑ o, r o * U (x o) =
        c + ∑ t ∈ univ.image x, a t * (1 - ∑ o with x o ≤ t, r o) := by
      calc ∑ o, r o * U (x o) = ∑ o, (r o * c +
            ∑ t ∈ univ.image x, a t * (r o * if t < x o then 1 else 0)) :=
            sum_congr rfl fun o _ => by
              rw [hUa _ (mem_image_of_mem x (mem_univ o)), mul_add, mul_sum]
              exact congrArg _ (sum_congr rfl fun t _ => by ring)
        _ = _ := by
            rw [sum_add_distrib, ← sum_mul, hr.2, one_mul, sum_comm]
            exact congrArg _ (sum_congr rfl fun t _ => by rw [← mul_sum, hstep hr])
    rw [hval hp, hval hq]
    exact add_le_add_right (sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_left (h t) 1) (ha t)) c

/-- **Dominance of second degree.** All players who like money and avoid risk find `p` at least as
good as `q` if and only if, for each `t`, the mean of the missing amount below `t` is not larger for
`p`. The amount for the outcome `o` is `x o`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 4.2, in the version with
weak inequalities. The mean of the missing amount is the integral of the probabilities there. -/
theorem forall_monotone_concave_iff (hp : p ∈ lotteries O) (hq : q ∈ lotteries O) (x : O → ℝ) :
    (∀ U : ℝ → ℝ, Monotone U → ConcaveOn ℝ Set.univ U →
      ∑ o, q o * U (x o) ≤ ∑ o, p o * U (x o)) ↔
      ∀ t, ∑ o, p o * max (t - x o) 0 ≤ ∑ o, q o * max (t - x o) 0 := by
  classical
  constructor
  · intro h t
    have h₁ := h (fun y => min (y - t) 0) (fun y z hyz => min_le_min_right 0 (by linarith))
      (((concaveOn_id convex_univ).sub (convexOn_const t convex_univ)).inf
        (concaveOn_const 0 convex_univ))
    have h₂ (o : O) : min (x o - t) 0 = -max (t - x o) 0 := by
      rw [← min_neg_neg, neg_sub, neg_zero]
    simp only [h₂, mul_neg, sum_neg_distrib] at h₁
    linarith
  · intro h U hU hU'
    obtain ⟨c, a, ha, hUa⟩ := exists_eq_sub_sum_kinks hU hU' (univ.image x)
      fun _ _ => Set.mem_univ _
    have hval {r : O → ℝ} (hr : r ∈ lotteries O) : ∑ o, r o * U (x o) =
        c - ∑ t ∈ univ.image x, a t * ∑ o, r o * max (t - x o) 0 := by
      calc ∑ o, r o * U (x o) = ∑ o, (r o * c -
            ∑ t ∈ univ.image x, a t * (r o * max (t - x o) 0)) :=
            sum_congr rfl fun o _ => by
              rw [hUa _ (mem_image_of_mem x (mem_univ o)), mul_sub, mul_sum]
              exact congrArg _ (sum_congr rfl fun t _ => by ring)
        _ = _ := by
            rw [sum_sub_distrib, ← sum_mul, hr.2, one_mul, sum_comm]
            exact congrArg _ (sum_congr rfl fun t _ => by rw [← mul_sum])
    rw [hval hp, hval hq]
    exact sub_le_sub_left (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (ha t)) c

end

end GameTheoryLib
