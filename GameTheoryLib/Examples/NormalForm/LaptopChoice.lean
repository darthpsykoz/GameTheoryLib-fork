module

public import GameTheoryLib.NormalForm.ComparisonUtility
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three laptops that go in a circle

There are three laptops. A test ranks them by speed, by weight and by price:

| Place | Speed | Weight | Price |
| ----- | ----- | ------ | ----- |
| 1     | 0     | 1      | 2     |
| 2     | 1     | 2      | 0     |
| 3     | 2     | 0      | 1     |

A buyer likes the laptop better that wins in more of the three features. Laptop `0` is better than
laptop `1`, which is better than laptop `2`, which is better than laptop `0` (`circle`). So no
payoff function describes these preferences (`not_isLotteryPreference`).

For lotteries, the buyer uses the mean number of wins minus losses. Now there is exactly one lottery
that is at least as good as all others: each laptop has the probability `1/3`
(`forall_nonneg_iff`).

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §5, for the theory. The numbers are our own.
-/

namespace GameTheoryLib.Examples.LaptopChoice

public section

/-- The place of the laptop `x` in the test for the feature `k`. -/
@[expose] def place (k x : Fin 3) : ℤ :=
  ![![1, 2, 3], ![3, 1, 2], ![2, 3, 1]] k x

/-- The number of features for which `x` wins, minus the number of features for which `y` wins. -/
@[expose] def wins (x y : Fin 3) : ℤ :=
  ∑ k, ((if place k x < place k y then 1 else 0) - if place k y < place k x then 1 else 0)

/-- The mean number of wins minus losses, if the laptops are drawn independently. -/
@[expose] noncomputable def value (p q : Fin 3 → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * q y * wins x y

/-- The value is a comparison utility. -/
theorem isComparisonUtility : IsComparisonUtility (lotteries (Fin 3)) value :=
  isComparisonUtility_lotteries_iff.2 ⟨fun x y => wins x y, fun x y => by
    have : wins y x = -wins x y := by revert x y; decide
    simp [this], fun _ _ _ _ => rfl⟩

/-- Each laptop is better than the next one, in a circle. -/
theorem circle (x : Fin 3) : 0 < value (Pi.single x 1) (Pi.single (x + 1) 1) := by
  have h : wins x (x + 1) = 1 := by revert x; decide
  simp [value, Pi.single_apply, h]

/-- No payoff function describes the preferences of the buyer. -/
theorem not_isLotteryPreference :
    ¬ IsLotteryPreference (lotteries (Fin 3)) fun p q => 0 ≤ value p q := by
  rw [isLotteryPreference_lotteries_iff]
  rintro ⟨U, hU⟩
  have key (x : Fin 3) : U (x + 1) < U x := by
    have h := hU _ (single_mem_lotteries (x + 1)) _ (single_mem_lotteries x)
    rw [isComparisonUtility.skew _ (single_mem_lotteries x) _ (single_mem_lotteries (x + 1))] at h
    have h₁ : ¬ 0 ≤ -value (Pi.single x 1) (Pi.single (x + 1) 1) := by linarith [circle x]
    simpa [Pi.single_apply] using mt h.2 h₁
  have h₀ := key 0
  have h₁ := key 1
  have h₂ := key 2
  simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h₀ h₁ h₂
  linarith

/-- The value in terms of the probabilities. -/
theorem value_eq (p q : Fin 3 → ℝ) : value p q =
    q 0 * (p 2 - p 1) + q 1 * (p 0 - p 2) + q 2 * (p 1 - p 0) := by
  have h (x y : Fin 3) : wins x y = ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] x y := by
    revert x y
    decide
  simp only [value, h, Fin.sum_univ_three]
  simp
  ring

/-- A lottery is at least as good as all others if and only if it gives each laptop the same
probability. -/
theorem forall_nonneg_iff {p : Fin 3 → ℝ} (hp : p ∈ lotteries (Fin 3)) :
    (∀ q ∈ lotteries (Fin 3), 0 ≤ value p q) ↔ p = fun _ => 1 / 3 := by
  constructor
  · intro h
    have h₀ := h _ (single_mem_lotteries 0)
    have h₁ := h _ (single_mem_lotteries 1)
    have h₂ := h _ (single_mem_lotteries 2)
    have hs := hp.2
    simp [value_eq, Fin.sum_univ_three] at h₀ h₁ h₂ hs
    ext x
    fin_cases x <;> simp <;> linarith
  · rintro rfl q -
    simp [value_eq]

end

end GameTheoryLib.Examples.LaptopChoice
