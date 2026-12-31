module

public import GameTheoryLib.Information.Search.ReservationValue
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Who is a picky searcher?

* Each offer is worth `0` or `1` with the same probability. Without discounting, the reservation
  value is `1 - 2 * k` if the cost `k` is at most one half (`isReservationValue_coin`).
* Now all offers are very bad, and each search costs `1`. Then the best plan is to search forever,
  and the value is `-1 / (1 - δ)`. So a more patient searcher has a *lower* reservation value
  (`patience_lowers_value`). This shows that `IsReservationValue.le_of_discount_le` needs a
  condition.

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, §2, for the
model. The numbers here are our own.
-/

namespace GameTheoryLib.Examples.PickySearcher

open GameTheoryLib.Search MeasureTheory

public section

/-- The offers `0` and `1` have the same probability. -/
@[expose] noncomputable def coin : Measure ℝ :=
  (2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac 1

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The offers have a finite mean. -/
theorem integrable_coin : Integrable id coin :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- The reservation value for a search with two possible offers. -/
theorem isReservationValue_coin {k : ℝ} (hk₀ : 0 ≤ k) (hk : k ≤ 1 / 2) :
    IsReservationValue coin 1 k (1 - 2 * k) := by
  have hint (y : ℝ) : Integrable (fun y : ℝ => max (y - (1 - 2 * k)) 0)
      ((2⁻¹ : ENNReal) • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [isReservationValue_one_iff, expectedGain, coin, integral_add_measure (hint 0) (hint 1),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    max_eq_right (by linarith), max_eq_left (by linarith)]
  norm_num
  ring

/-- **A more patient searcher can have a lower reservation value.** All offers are worth `-10`, and
each search costs `1`. For the discount factors `1 / 2` and `2 / 3`, the reservation values are `-2`
and `-3`. -/
theorem patience_lowers_value : IsReservationValue (Measure.dirac (-10)) (1 / 2) 1 (-2) ∧
    IsReservationValue (Measure.dirac (-10)) (2 / 3) 1 (-3) := by
  simp only [IsReservationValue, expectedGain, integral_dirac]
  norm_num

end

end GameTheoryLib.Examples.PickySearcher
