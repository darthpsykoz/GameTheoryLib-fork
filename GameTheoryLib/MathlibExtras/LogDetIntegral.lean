module

public import GameTheoryLib.MathlibExtras.LogDet
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The average logarithm of a determinant

The rate of a link with fading is the average of the logarithm of a determinant over all states of
the channel. If all matrices are at least the identity and the traces have a finite average, then
the average rate is finite. Its slope is the average of the slopes.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Matrix MeasureTheory RCLike Set Topology
open scoped ComplexOrder

variable {𝕜 n Ω : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
  {ν : Measure Ω} {X P Q : Ω → Matrix n n 𝕜}

/-- The logarithm of the determinant of a measurable matrix is measurable. -/
theorem aestronglyMeasurable_logDet (hX : AEStronglyMeasurable X ν) :
    AEStronglyMeasurable (fun ω => logDet (X ω)) ν := by
  have h : AEStronglyMeasurable (fun ω => re (X ω).det) ν :=
    (RCLike.continuous_re.comp continuous_id.matrix_det).comp_aestronglyMeasurable hX
  exact (Real.measurable_log.comp_aemeasurable h.aemeasurable).aestronglyMeasurable

/-- The slope is measurable. -/
theorem aestronglyMeasurable_slope (hX : AEStronglyMeasurable X ν)
    (hP : AEStronglyMeasurable P ν) :
    AEStronglyMeasurable (fun ω => re ((X ω)⁻¹ * P ω).trace) ν := by
  have h₀ : AEStronglyMeasurable (fun ω => (X ω).det) ν :=
    continuous_id.matrix_det.comp_aestronglyMeasurable hX
  have h₁ : AEStronglyMeasurable (fun ω => ((X ω).det)⁻¹) ν :=
    h₀.aemeasurable.inv.aestronglyMeasurable
  have hc : Continuous fun y : Matrix n n 𝕜 × Matrix n n 𝕜 => (y.1.adjugate * y.2).trace :=
    (continuous_fst.matrix_adjugate.matrix_mul continuous_snd).matrix_trace
  have h₂ : AEStronglyMeasurable (fun ω => ((X ω).adjugate * P ω).trace) ν :=
    hc.comp_aestronglyMeasurable (f := fun ω => (X ω, P ω)) (hX.prodMk hP)
  have h₃ := RCLike.continuous_re.comp_aestronglyMeasurable (h₁.mul h₂)
  refine h₃.congr (.of_forall fun ω => ?_)
  change re (((X ω).det)⁻¹ * ((X ω).adjugate * P ω).trace) = re ((X ω)⁻¹ * P ω).trace
  rw [Matrix.inv_def, Matrix.smul_mul, trace_smul, Ring.inverse_eq_inv', smul_eq_mul]

/-- The average rate is finite. -/
theorem integrable_logDet (hX : AEStronglyMeasurable X ν) (h₁ : ∀ ω, (X ω - 1).PosSemidef)
    (hi : Integrable (fun ω => re (X ω - 1).trace) ν) : Integrable (fun ω => logDet (X ω)) ν := by
  refine hi.mono' (aestronglyMeasurable_logDet hX) (.of_forall fun ω => ?_)
  have h := logDet_mem_Icc (h₁ ω)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- The average slope is finite. -/
theorem integrable_slope (hX : AEStronglyMeasurable X ν) (hP : AEStronglyMeasurable P ν)
    (hQ : AEStronglyMeasurable Q ν) (h₁ : ∀ ω, (X ω - 1).PosSemidef)
    (h₂ : ∀ ω, (P ω).PosSemidef) (h₃ : ∀ ω, (Q ω).PosSemidef)
    (hPi : Integrable (fun ω => re (P ω).trace) ν) (hQi : Integrable (fun ω => re (Q ω).trace) ν) :
    Integrable (fun ω => re ((X ω)⁻¹ * (P ω - Q ω)).trace) ν :=
  (hPi.add hQi).mono' (aestronglyMeasurable_slope hX (hP.sub hQ)) (.of_forall fun ω =>
    abs_re_trace_inv_mul_sub_le (h₁ ω) (h₂ ω) (h₃ ω))

/-- **The slope of the average rate is the average of the slopes.** The matrices go from `X` in the
direction `P - Q`, where `P` and `Q` are positive semidefinite, and `X + (P - Q)` is still at least
the identity. -/
theorem hasDerivWithinAt_integral_logDet (hX : AEStronglyMeasurable X ν)
    (hP : AEStronglyMeasurable P ν) (hQ : AEStronglyMeasurable Q ν)
    (h₁ : ∀ ω, (X ω - 1).PosSemidef) (h₂ : ∀ ω, (P ω).PosSemidef) (h₃ : ∀ ω, (Q ω).PosSemidef)
    (h₄ : ∀ ω, (X ω + (P ω - Q ω) - 1).PosSemidef)
    (hXi : Integrable (fun ω => re (X ω - 1).trace) ν)
    (hPi : Integrable (fun ω => re (P ω).trace) ν) (hQi : Integrable (fun ω => re (Q ω).trace) ν) :
    HasDerivWithinAt (fun t : ℝ => ∫ ω, logDet (X ω + t • (P ω - Q ω)) ∂ν)
      (∫ ω, re ((X ω)⁻¹ * (P ω - Q ω)).trace ∂ν) (Ici 0) 0 := by
  have hpos {Y : Matrix n n 𝕜} (hY : (Y - 1).PosSemidef) : Y.PosDef := by
    simpa using PosDef.one.add_posSemidef hY
  have hseg (ω : Ω) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
      (X ω + t • (P ω - Q ω) - 1).PosSemidef := by
    have h : X ω + t • (P ω - Q ω) - 1 =
        (1 - t) • (X ω - 1) + t • (X ω + (P ω - Q ω) - 1) := by module
    rw [h]
    exact ((h₁ ω).smul (sub_nonneg.2 ht.2)).add ((h₄ ω).smul ht.1.le)
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hlim : Tendsto (fun t : ℝ => ∫ ω, t⁻¹ * (logDet (X ω + t • (P ω - Q ω)) - logDet (X ω)) ∂ν)
      (𝓝[>] 0) (𝓝 (∫ ω, re ((X ω)⁻¹ * (P ω - Q ω)).trace ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => re (P ω).trace + re (Q ω).trace) (.of_forall fun t => ?_) ?_ (hPi.add hQi)
      (.of_forall fun ω => tendsto_slope_logDet (hpos (h₁ ω)) (hpos (h₄ ω)))
    · exact ((aestronglyMeasurable_logDet (hX.add ((hP.sub hQ).const_smul t))).sub
        (aestronglyMeasurable_logDet hX)).const_mul _
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      exact .of_forall fun ω =>
        abs_logDet_add_smul_sub_le (h₁ ω) ht.1 (hseg ω ht) (h₂ ω) (h₃ ω)
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  have hi : Integrable (fun ω => logDet (X ω + t • (P ω - Q ω))) ν := by
    refine integrable_logDet (hX.add ((hP.sub hQ).const_smul t)) (fun ω => hseg ω ht) ?_
    refine (hXi.add ((hPi.sub hQi).const_mul t)).congr (.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [add_sub_right_comm, trace_add, map_add, trace_smul, RCLike.smul_re, trace_sub (P ω),
      map_sub re (P ω).trace]
  rw [slope_def_field, sub_zero, integral_const_mul, integral_sub hi (integrable_logDet hX h₁ hXi),
    inv_mul_eq_div]
  simp

end

end GameTheoryLib.MathlibExtras
