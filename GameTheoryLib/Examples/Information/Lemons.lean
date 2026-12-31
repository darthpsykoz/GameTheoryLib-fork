module

public import GameTheoryLib.Examples.Information.DoubleAuction
public import GameTheoryLib.Information.Trade.AdverseSelection

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A market for used cars

A seller knows the quality `s` of a car, and the buyer only knows that `s` is uniform on `[0, 1]`.
The car is worth `s` to the seller and `β * s` to the buyer. For `β > 1`, trade is always good.

- For `β < 2`, the market breaks down (`eq_zero_of_lt_two`). In each possible mechanism, no car with
  a positive quality is ever sold.
- For `β ≥ 2`, all cars can be sold for the price `1` (`exists_alwaysSell_iff`).

## References

* `[ACD02]`, §2, the example after Theorem 2
-/

namespace GameTheoryLib.Examples.Lemons

public section

open MeasureTheory Set UniformAuction DoubleAuction

private theorem integral_uniform_Iic (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in Iic t, g s ∂uniform = ∫ s in (0 : ℝ)..t, g s := by
  rw [uniform, Measure.restrict_restrict measurableSet_Iic, intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc]
  congr 2
  ext s
  simp only [mem_inter_iff, mem_Icc, mem_Iic]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩

private theorem integral_mul_sub (β t z : ℝ) :
    ∫ s in (0 : ℝ)..z, (β * s - t) = β * z ^ 2 / 2 - t * z := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- For the price `t`, only the qualities up to `t` are offered, and their mean is `t / 2`. -/
theorem priceGain_eq (β : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    priceGain uniform (fun s => β * s) t = (β / 2 - 1) * t ^ 2 := by
  rw [priceGain, integral_uniform_Iic _ ht, integral_mul_sub]
  ring

private theorem integrable_value (β : ℝ) : Integrable (fun s => β * s) uniform :=
  (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc

/-- **The market breaks down.** Let the buyer value the car less than twice as much as the seller.
Then no mechanism sells a car with a positive quality.

Reference: Ausubel, Cramton & Deneckere (2002), §2. -/
theorem eq_zero_of_lt_two {β : ℝ} (hβ : β < 2) {p x : ℝ → ℝ}
    (h : IsPossibleSale uniform 0 1 (fun s => β * s) p x) : ∀ s ∈ Ioc (0 : ℝ) 1, p s = 0 := by
  refine h.eq_zero hasPositiveDensity_uniform (integrable_value β) fun t ht => ?_
  rw [priceGain_eq β ⟨ht.1.le, ht.2⟩]
  exact mul_neg_of_neg_of_pos (by linarith) (pow_pos ht.1 2)

/-- All cars can be sold with certainty if and only if the buyer values them at least twice as much
as the seller. -/
theorem exists_alwaysSell_iff {β : ℝ} :
    (∃ x, IsPossibleSale uniform 0 1 (fun s => β * s) (fun _ => 1) x) ↔ 2 ≤ β := by
  have h₁ : ∫ s, β * s ∂uniform = β / 2 := by
    have h₂ := integral_mul_sub β 0 1
    simp only [sub_zero, one_pow, mul_one] at h₂
    rw [uniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, h₂]
  rw [GameTheoryLib.exists_alwaysSell_iff zero_le_one hasPositiveDensity_uniform.ae_mem
    (integrable_value β), h₁]
  constructor <;> intro h <;> linarith

end

end GameTheoryLib.Examples.Lemons
