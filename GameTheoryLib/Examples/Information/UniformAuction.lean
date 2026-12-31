module

public import GameTheoryLib.Information.Auctions.Symmetric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Two buyers with uniform values

Two buyers draw their values from the uniform law on `[0, 1]`. In the first-price auction, a buyer
with value `v` bids `v / 2`. In the all-pay auction, she bids `v ^ 2 / 2`. In the second-price
auction, she bids `v`. The seller earns `1 / 3` on average in each auction.

## References

* `[MSZ20]`, Example 12.15
-/

namespace GameTheoryLib.Examples.UniformAuction

public section

open MeasureTheory SealedBidAuction Set

/-- The uniform law on `[0, 1]`. -/
@[expose]
noncomputable def uniform : Measure ℝ :=
  volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform :=
  ⟨by simp [uniform]⟩

instance : NullSingletonClass uniform :=
  inferInstanceAs (NullSingletonClass (volume.restrict (Icc (0 : ℝ) 1)))

/-- The possible values form the interval `[0, 1]`. -/
theorem isValueSpace : IsValueSpace (fun _ : Fin 2 => uniform) (Icc 0 1) where
  ordConnected := ordConnected_Icc
  zero_mem := by simp
  nonneg _ hv := hv.1
  ae_mem _ := ae_restrict_mem measurableSet_Icc

/-- Every interval of values has a positive probability. -/
theorem uniform_Ioo_pos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x < y →
    0 < uniform (Ioo x y) := by
  intro x hx y hy hxy
  rw [uniform, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2)), Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hxy)

/-- With two buyers, the highest value of the others is the value of the other one. -/
theorem rivalLaw_eq (i : Fin 2) : rivalLaw (fun _ => uniform) i = uniform :=
  Measure.ext_of_Iic _ _ fun c => by simp [rivalLaw_const_Iic]

private theorem Iic_inter_unit {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Iic v ∩ Icc 0 1 = Icc 0 v := by
  ext y
  simp only [mem_inter_iff, mem_Iic, mem_Icc]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hv.2⟩⟩

/-- The all-pay bid is `v ^ 2 / 2`. -/
theorem allPayBid_eq (i : Fin 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    allPayBid (fun _ => uniform) i v = v ^ 2 / 2 := by
  rw [allPayBid, rivalLaw_eq, uniform, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_unit hv, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hv.1, integral_id]
  ring

/-- A value is at most `v` with probability `v`. -/
theorem uniform_real_Iic {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : uniform.real (Iic v) = v := by
  rw [uniform, measureReal_def, Measure.restrict_apply measurableSet_Iic, Iic_inter_unit hv,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hv.1]

/-- The first-price bid is `v / 2`. -/
theorem firstPriceBid_eq (i : Fin 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    firstPriceBid (fun _ => uniform) i v = v / 2 := by
  have h := measureReal_mul_firstPriceBid (μ := fun _ : Fin 2 => uniform) i v
  have hreal := uniform_real_Iic hv
  rw [allPayBid_eq i hv, rivalLaw_eq, hreal] at h
  rcases hv.1.eq_or_lt with rfl | h0
  · rw [firstPriceBid, setAverage_eq, rivalLaw_eq, hreal, inv_zero, zero_smul, zero_div]
  · exact mul_left_cancel₀ h0.ne' (by rw [h]; ring)

/-- The values have a finite mean. -/
theorem integrable_id_uniform : Integrable (fun v => v) uniform :=
  continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)

/-- The seller earns `1 / 3` on average in the first-price auction.

Reference: `[MSZ20]`, Example 12.15. -/
theorem revenue_firstPrice_eq_third {win : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hwin : IsHighestBidRule win) :
    (firstPrice win).revenue (fun _ => uniform) (firstPriceBid fun _ => uniform) = 1 / 3 := by
  rw [revenue_firstPrice hwin isValueSpace uniform_Ioo_pos integrable_id_uniform]
  have (i : Fin 2) : ∫ v, allPayBid (fun _ : Fin 2 => uniform) i v ∂uniform = 1 / 6 := by
    have h₁ : ∫ v, allPayBid (fun _ : Fin 2 => uniform) i v ∂uniform =
        ∫ v in Icc (0 : ℝ) 1, v ^ 2 / 2 :=
      setIntegral_congr_fun measurableSet_Icc fun v hv => allPayBid_eq i hv
    rw [h₁, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div, integral_pow]
    norm_num
  simp only [this, Fin.sum_univ_two]
  norm_num

/-- The seller also earns `1 / 3` in the second-price auction and in the all-pay auction. -/
theorem revenue_eq_third {win : (Fin 2 → ℝ) → Fin 2 → ℝ} (hwin : IsHighestBidRule win) :
    (secondPrice win).revenue (fun _ => uniform) (fun _ v => v) = 1 / 3 ∧
      (allPay win).revenue (fun _ => uniform) (allPayBid fun _ => uniform) = 1 / 3 := by
  obtain ⟨h₁, h₂⟩ :=
    revenue_firstPrice_eq hwin isValueSpace uniform_Ioo_pos integrable_id_uniform
  rw [← h₁, ← h₂, revenue_firstPrice_eq_third hwin]
  exact ⟨rfl, rfl⟩

end

end GameTheoryLib.Examples.UniformAuction
