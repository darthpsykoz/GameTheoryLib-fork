module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# The reservation value of a search

A searcher pays the cost `k` and sees an offer from the law `ν`. Then the searcher can accept the
offer or search again. Offers come one period after the payment, and payoffs of the next period
count with the factor `δ`.

The *reservation value* `x` is the fixed point of `x = δ * E[max(y, x)] - k`. If a searcher holds an
offer that is worth `x`, then one more search is worth exactly as much as to stop. We prove that
there is exactly one reservation value if time or search is costly
(`existsUnique_isReservationValue`), and how it changes with the cost, the discount factor and the
law of the offers.

`GameTheoryLib.Information.Search.StoppingRule` proves that it is optimal to accept the first offer
that is at least `x`.

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, §2.
-/

namespace GameTheoryLib.Search

public section

open Filter MeasureTheory
open scoped Topology

variable {ν ν' : Measure ℝ} {δ δ' k k' x x' : ℝ}

/-- The expected gain from one more offer if the searcher can keep the value `x`. -/
@[expose] noncomputable def expectedGain (ν : Measure ℝ) (x : ℝ) : ℝ := ∫ y, max (y - x) 0 ∂ν

/-- The gain from an offer is integrable. -/
theorem integrable_gain [IsFiniteMeasure ν] (hν : Integrable id ν) (x : ℝ) :
    Integrable (fun y => max (y - x) 0) ν :=
  (hν.sub (integrable_const x)).pos_part

/-- The expected gain is not negative. -/
theorem expectedGain_nonneg (ν : Measure ℝ) (x : ℝ) : 0 ≤ expectedGain ν x :=
  integral_nonneg fun _ => le_max_right _ _

/-- A searcher with a better alternative gains less from one more offer. -/
theorem expectedGain_antitone [IsFiniteMeasure ν] (hν : Integrable id ν) :
    Antitone (expectedGain ν) := fun x x' h =>
  integral_mono (integrable_gain hν x') (integrable_gain hν x) fun y =>
    max_le_max (by linarith) le_rfl

/-- The expected gain falls strictly until it is zero. -/
theorem expectedGain_lt [IsFiniteMeasure ν] (hν : Integrable id ν) (h : x < x')
    (hpos : 0 < expectedGain ν x') : expectedGain ν x' < expectedGain ν x := by
  refine (expectedGain_antitone hν h.le).lt_of_ne fun heq => hpos.ne' ?_
  have hle : (fun y : ℝ => max (y - x') 0) ≤ fun y => max (y - x) 0 := fun y =>
    max_le_max (by linarith) le_rfl
  have hae := (integral_eq_iff_of_ae_le (integrable_gain hν x') (integrable_gain hν x)
    (Eventually.of_forall hle)).1 heq
  refine integral_eq_zero_of_ae (hae.mono fun y hy => ?_)
  dsimp only at hy ⊢
  rcases le_total y x' with hy' | hy'
  · exact max_eq_right (by linarith)
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hy
    linarith

/-- The value of the better one of an offer and the alternative `x`. -/
theorem integral_max [IsProbabilityMeasure ν] (hν : Integrable id ν) (x : ℝ) :
    ∫ y, max y x ∂ν = x + expectedGain ν x := by
  have h : (fun y => max y x) = fun y : ℝ => x + max (y - x) 0 := by
    funext y
    rw [← max_add_add_left, add_sub_cancel, add_zero]
  rw [h, integral_add (integrable_const x) (integrable_gain hν x)]
  simp [expectedGain]

/-- The expected value of the better one of an offer and `x` rises with `x`, but not faster. -/
theorem add_expectedGain_le [IsProbabilityMeasure ν] (hν : Integrable id ν) (h : x ≤ x') :
    x + expectedGain ν x ≤ x' + expectedGain ν x' := by
  have hmax (x : ℝ) : Integrable (fun y => max y x) ν := hν.sup (integrable_const x)
  rw [← integral_max hν, ← integral_max hν]
  exact integral_mono (hmax x) (hmax x') fun y => max_le_max le_rfl h

/-- The expected gain is a continuous function of the alternative. -/
theorem continuous_expectedGain [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    Continuous (expectedGain ν) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_le_add fun x y => ?_)
  rcases le_total x y with h | h
  · have := add_expectedGain_le hν h
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith
  · exact (expectedGain_antitone hν h).trans (le_add_of_nonneg_right dist_nonneg)

/-- If the alternative is very good, then the expected gain is almost zero. -/
theorem tendsto_expectedGain_atTop [IsFiniteMeasure ν] (hν : Integrable id ν) :
    Tendsto (expectedGain ν) atTop (𝓝 0) := by
  have h : Tendsto (expectedGain ν) atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => max (y - 0) 0)
      (Eventually.of_forall fun x => (integrable_gain hν x).aestronglyMeasurable) ?_
      (integrable_gain hν 0) (Eventually.of_forall fun y => ?_)
    · filter_upwards [eventually_ge_atTop 0] with x hx
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith) le_rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop y] with x hx
      exact (max_eq_right (by linarith)).symm
  simpa using h

/-- The number `x` is a *reservation value*: a searcher who can keep `x` is indifferent between
stopping now and searching exactly once more.

Reference: McMillan & Rothschild, *Search* (1994), equation (5). -/
@[expose] def IsReservationValue (ν : Measure ℝ) (δ k x : ℝ) : Prop :=
  x = δ * (x + expectedGain ν x) - k

/-- The reservation value solves the equation for the value of an optimal search.

Reference: McMillan & Rothschild, *Search* (1994), equation (1). -/
theorem isReservationValue_iff_integral_max [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    IsReservationValue ν δ k x ↔ x = δ * ∫ y, max y x ∂ν - k := by
  rw [IsReservationValue, integral_max hν]

/-- Without discounting, the expected gain from one more search is equal to the cost. -/
theorem isReservationValue_one_iff : IsReservationValue ν 1 k x ↔ expectedGain ν x = k := by
  rw [IsReservationValue, one_mul]
  constructor <;> intro h <;> linarith

/-- If one more search is worth it for a searcher who can keep `x`, then the reservation value is
at least `x`. -/
theorem IsReservationValue.le_of_le [IsProbabilityMeasure ν] (h : IsReservationValue ν δ k x')
    (hν : Integrable id ν) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδk : δ < 1 ∨ 0 < k)
    (hx : x ≤ δ * (x + expectedGain ν x) - k) : x ≤ x' := by
  by_contra! hlt
  rw [IsReservationValue] at h
  have h₁ := add_expectedGain_le hν hlt.le
  rcases hδ₁.lt_or_eq with hδ | rfl
  · nlinarith [expectedGain_antitone hν hlt.le]
  · have hk : 0 < k := hδk.resolve_left (lt_irrefl _)
    linarith [expectedGain_lt hν hlt (by linarith)]

/-- **The reservation value exists and is unique**, if the payoffs are discounted or the search has
a positive cost.

Reference: McMillan & Rothschild, *Search* (1994), equation (5). -/
theorem existsUnique_isReservationValue [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδk : δ < 1 ∨ 0 < k) : ∃! x, IsReservationValue ν δ k x := by
  have hcont : Continuous fun x => δ * (x + expectedGain ν x) - k - x :=
    ((continuous_const.mul (continuous_id.add (continuous_expectedGain hν))).sub
      continuous_const).sub continuous_id
  obtain ⟨b, hb⟩ : ∃ b, δ * (b + expectedGain ν b) - k - b ≤ 0 := by
    rcases hδ₁.lt_or_eq with hδ | rfl
    · refine ⟨max 0 ((δ * expectedGain ν 0 - k) / (1 - δ)), ?_⟩
      set b := max 0 ((δ * expectedGain ν 0 - k) / (1 - δ))
      have h₁ : (δ * expectedGain ν 0 - k) / (1 - δ) ≤ b := le_max_right _ _
      rw [div_le_iff₀ (by linarith)] at h₁
      nlinarith [mul_le_mul_of_nonneg_left
        (expectedGain_antitone hν (le_max_left 0 _ : 0 ≤ b)) hδ₀]
    · have hk : 0 < k := hδk.resolve_left (lt_irrefl _)
      obtain ⟨b, hb⟩ := ((tendsto_expectedGain_atTop hν).eventually_lt_const hk).exists
      exact ⟨b, by linarith⟩
  obtain ⟨a, ha⟩ : ∃ a, 0 ≤ δ * (a + expectedGain ν a) - k - a := by
    refine ⟨δ * ∫ y, y ∂ν - k, ?_⟩
    rw [← integral_max hν]
    have := mul_le_mul_of_nonneg_left (integral_mono hν (hν.sup (integrable_const _))
      fun y => le_max_left y (δ * ∫ y, y ∂ν - k)) hδ₀
    simp only [id, Pi.sup_apply] at this
    linarith
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨b, hb⟩ ⟨a, ha⟩
  have hx' : IsReservationValue ν δ k x := by
    rw [IsReservationValue]
    linarith
  refine ⟨x, hx', fun y hy => le_antisymm ?_ ?_⟩
  · exact hx'.le_of_le hν hδ₀ hδ₁ hδk hy.le
  · exact IsReservationValue.le_of_le hy hν hδ₀ hδ₁ hδk hx'.le

/-- **A searcher with higher costs is less picky.**

Reference: McMillan & Rothschild, *Search* (1994), page 910. -/
theorem IsReservationValue.lt_of_cost_lt [IsProbabilityMeasure ν] (h : IsReservationValue ν δ k x)
    (h' : IsReservationValue ν δ k' x') (hν : Integrable id ν) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hδk : δ < 1 ∨ 0 < k') (hk : k' < k) : x < x' := by
  refine lt_of_le_of_ne (h'.le_of_le hν hδ₀ hδ₁ hδk ?_) fun heq => ?_
  · rw [IsReservationValue] at h
    linarith
  · subst heq
    rw [IsReservationValue] at h h'
    linarith

/-- **A more patient searcher is pickier**, if the search is worth at least the cost of the first
offer, `x + k ≥ 0`. Without this condition the result can fail: if all offers are bad, then a more
patient searcher values the future losses more.

Reference: McMillan & Rothschild, *Search* (1994), page 910, without the condition. -/
theorem IsReservationValue.le_of_discount_le [IsProbabilityMeasure ν]
    (h : IsReservationValue ν δ k x) (h' : IsReservationValue ν δ' k x') (hν : Integrable id ν)
    (hδ₀ : 0 < δ) (hδ : δ ≤ δ') (hδ₁ : δ' ≤ 1) (hδk : δ' < 1 ∨ 0 < k) (hx : 0 ≤ x + k) :
    x ≤ x' := by
  refine h'.le_of_le hν (hδ₀.le.trans hδ) hδ₁ hδk ?_
  rw [IsReservationValue] at h
  have h₁ : 0 ≤ x + expectedGain ν x := by
    by_contra! hneg
    linarith [mul_neg_of_pos_of_neg hδ₀ hneg]
  linarith [mul_le_mul_of_nonneg_right hδ h₁]

/-- **More dispersed offers are better for the searcher.** Suppose that the expected gain is higher
under the law `ν'` for each alternative. This is the case if `ν'` is a mean-preserving spread of
`ν`, because the gain is a convex function of the offer. Then the reservation value is also
higher.

Reference: McMillan & Rothschild, *Search* (1994), pages 910–911. -/
theorem IsReservationValue.le_of_expectedGain_le [IsProbabilityMeasure ν']
    (h : IsReservationValue ν δ k x) (h' : IsReservationValue ν' δ k x') (hν' : Integrable id ν')
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδk : δ < 1 ∨ 0 < k)
    (hgain : ∀ c, expectedGain ν c ≤ expectedGain ν' c) : x ≤ x' := by
  refine h'.le_of_le hν' hδ₀ hδ₁ hδk ?_
  rw [IsReservationValue] at h
  linarith [mul_le_mul_of_nonneg_left (hgain x) hδ₀]

end

end GameTheoryLib.Search
