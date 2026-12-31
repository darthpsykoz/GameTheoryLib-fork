module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightLim

/-!
# Measures on the line without atoms

Let `μ` be a finite measure on the real line in which each point has the measure zero. Then
`μ (Iic x)` is a continuous function of `x`. So below each point with some mass below it, we find
typical points of `μ` that are close in the sense of `μ`.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Without atoms, the measure of the points up to `x` is a continuous function of `x`. -/
theorem continuous_measureReal_Iic (h₀ : ∀ x, μ.real {x} = 0) :
    Continuous fun x => μ.real (Iic x) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa using continuous_const
  have : NeZero μ := ⟨hμ⟩
  set ν := (μ univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := inferInstance
  have hν (s : Set ℝ) : ν.real s = (μ.real univ)⁻¹ * μ.real s := by
    simp [ν, measureReal_def]
  have hcont : Continuous (cdf ν) := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have h₁ := (cdf ν).measure_singleton a
    rw [measure_cdf] at h₁
    have h₂ : ν.real {a} = 0 := by rw [hν, h₀, mul_zero]
    rw [measureReal_def, h₁, ENNReal.toReal_ofReal
      (sub_nonneg.2 ((monotone_cdf ν).leftLim_le le_rfl))] at h₂
    linarith
  have huniv : μ.real univ ≠ 0 := (measureReal_ne_zero_iff).2 (NeZero.ne _)
  have h : (fun x => μ.real (Iic x)) = fun x => μ.real univ * cdf ν x := by
    funext x
    rw [cdf_eq_real, hν, mul_inv_cancel_left₀ huniv]
  rw [h]
  exact continuous_const.mul hcont

/-- Let almost all points have the property `A`, and let there be some mass up to `x`. Then for each
`ε > 0`, there is a point `y ≤ x` with the property `A` such that the points between `y` and `x`
have a measure below `ε`. -/
theorem exists_measureReal_Ioc_lt (h₀ : ∀ x, μ.real {x} = 0) {A : ℝ → Prop} (hA : ∀ᵐ x ∂μ, A x)
    {x : ℝ} (hx : 0 < μ.real (Iic x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ≤ x, A y ∧ μ.real (Ioc y x) < ε := by
  set d := min ε (μ.real (Iic x)) / 2
  have hd : 0 < d := half_pos (lt_min hε hx)
  have hdε : d < ε := (half_lt_self (lt_min hε hx)).trans_le (min_le_left _ _)
  have hdx : d < μ.real (Iic x) := (half_lt_self (lt_min hε hx)).trans_le (min_le_right _ _)
  have hbot : Tendsto (fun x => μ.real (Iic x)) atBot (𝓝 0) := by
    have h := tendsto_measure_iInter_atBot (μ := μ) (s := fun x : ℝ => Iic x)
      (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h)
      ⟨x, measure_ne_top _ _⟩
    rw [iInter_Iic_eq_empty_iff.2 (by simp), measure_empty] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨t, ht⟩ : μ.real (Iic x) - d ∈ range fun x => μ.real (Iic x) := by
    refine mem_range_of_exists_le_of_exists_ge (continuous_measureReal_Iic h₀) ?_ ⟨x, by linarith⟩
    exact (hbot.eventually_le_const (show 0 < μ.real (Iic x) - d by linarith)).exists
  dsimp only at ht
  have htx : t ≤ x := by
    by_contra! hlt
    linarith [measureReal_mono (μ := μ) (Iic_subset_Iic.2 hlt.le)]
  have hmass : μ.real (Ioc t x) = d := by
    rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 htx) measurableSet_Iic, ht]
    ring
  have hfreq : ∃ᵐ y ∂μ, y ∈ Ioc t x := by
    rw [frequently_ae_mem_iff]
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hmass
    exact hd.ne hmass
  obtain ⟨y, hy, hAy⟩ := (hfreq.and_eventually hA).exists
  exact ⟨y, hy.2, hAy, (measureReal_mono (Ioc_subset_Ioc_left hy.1.le)).trans_lt
    (hmass.trans_lt hdε)⟩

end

end GameTheoryLib.MathlibExtras
