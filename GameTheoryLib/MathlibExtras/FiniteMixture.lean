module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Averages of finitely many measures

Let `c a` be numbers that are not negative, and let `ν a` be finitely many measures. This file has
the basic facts about the measure `∑ a, c a • ν a`: its integrals, and what holds almost surely.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E] {c : ι → ℝ} {ν : ι → Measure E}

/-- An average of probability measures is a probability measure. -/
theorem isProbabilityMeasure_sum_smul [∀ a, IsProbabilityMeasure (ν a)] (hc : ∀ a, 0 ≤ c a)
    (hc₁ : ∑ a, c a = 1) : IsProbabilityMeasure (∑ a, ENNReal.ofReal (c a) • ν a) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hc a, hc₁, ENNReal.ofReal_one]

/-- The integral for an average of measures is the average of the integrals. -/
theorem integral_sum_smul (hc : ∀ a, 0 ≤ c a) {f : E → ℝ} (hf : ∀ a, Integrable f (ν a)) :
    ∫ x, f x ∂(∑ a, ENNReal.ofReal (c a) • ν a) = ∑ a, c a * ∫ x, f x ∂ν a := by
  rw [integral_finsetSum_measure fun a _ => (hf a).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hc a), smul_eq_mul]

/-- A property holds almost surely for an average of measures if and only if it holds almost surely
for each measure with a positive weight. -/
theorem ae_sum_smul_iff {p : E → Prop} :
    (∀ᵐ x ∂(∑ a, ENNReal.ofReal (c a) • ν a), p x) ↔ ∀ a, 0 < c a → ∀ᵐ x ∂ν a, p x := by
  simp only [ae_iff, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, mul_eq_zero, ENNReal.ofReal_eq_zero]
  exact forall_congr' fun a => by rw [← not_lt, or_iff_not_imp_left, not_not]

/-- A probability measure that almost surely gives the point `x` is the point mass at `x`. -/
theorem eq_dirac_of_ae_eq {μ : Measure E} [IsProbabilityMeasure μ] {x : E}
    (h : ∀ᵐ y ∂μ, y = x) : μ = Measure.dirac x := by
  have h₁ : μ.map id = μ.map fun _ => x := Measure.map_congr h
  rwa [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h₁

end

end GameTheoryLib.MathlibExtras
