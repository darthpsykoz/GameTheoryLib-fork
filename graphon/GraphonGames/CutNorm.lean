module

public import GraphonGames.Spectrum

import Mathlib.Tactic.Linarith

/-!
# The cut norm bounds the norm of a graphon operator

If a symmetric kernel has values in `[-1, 1]` and all its integrals over measurable rectangles are
at most `c`, then the norm of its operator is at most the cube root of `4 c`. So convergence of
graphons in the cut norm implies convergence of their operators.

The proof avoids interpolation. It uses the eigenfunction of the squared operator, which is
bounded. The better bound with a square root in place of the cube root is not proved here.
-/

namespace GraphonGames

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {K : Lp ℝ 2 (μ.prod μ)} {c : ℝ}

/-- The indicator of a measurable set as a square-integrable function. -/
private noncomputable def ind {S : Set α} (hS : MeasurableSet S) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℝ)

private theorem inner_ind {S : Set α} (hS : MeasurableSet S) (φ : Lp ℝ 2 μ) :
    ⟪φ, ind hS⟫_ℝ = ∫ x in S, φ x ∂μ := by
  rw [real_inner_comm]
  exact L2.inner_indicatorConstLp_one hS _ φ

private theorem inner_le_of_sets {φ : Lp ℝ 2 μ}
    (h : ∀ S : Set α, ∀ hS : MeasurableSet S, |⟪φ, ind hS⟫_ℝ| ≤ c) {f : Lp ℝ 2 μ}
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) : ⟪φ, f⟫_ℝ ≤ c := by
  have hm : MeasurableSet {x | 0 < φ x} :=
    (Lp.stronglyMeasurable φ).measurable measurableSet_Ioi
  refine le_trans ?_ ((le_abs_self _).trans (h _ hm))
  rw [inner_ind, L2.inner_def, ← integral_indicator hm]
  refine integral_mono_ae (L2.integrable_inner φ f)
    (((Lp.memLp φ).integrable one_le_two).indicator hm) ?_
  filter_upwards [hf] with x hx
  change f x * φ x ≤ _
  by_cases hφ : 0 < φ x
  · rw [indicator_of_mem (by exact hφ)]
    nlinarith
  · rw [indicator_of_notMem (by exact hφ)]
    exact mul_nonpos_of_nonneg_of_nonpos hx.1 (not_lt.mp hφ)

private theorem abs_inner_le_of_sets {φ : Lp ℝ 2 μ}
    (h : ∀ S : Set α, ∀ hS : MeasurableSet S, |⟪φ, ind hS⟫_ℝ| ≤ c) {f : Lp ℝ 2 μ}
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) : |⟪φ, f⟫_ℝ| ≤ c := by
  refine abs_le.mpr ⟨?_, inner_le_of_sets h hf⟩
  have := inner_le_of_sets (φ := -φ) (fun S hS => by rw [inner_neg_left, abs_neg]; exact h S hS) hf
  rw [inner_neg_left] at this
  linarith

section

variable (hsymm : ∀ᵐ p ∂μ.prod μ, K p.swap = K p)
  (hc : ∀ S T : Set α, MeasurableSet S → MeasurableSet T →
    |∫ p in S ×ˢ T, K p ∂μ.prod μ| ≤ c)

include hsymm hc

private theorem abs_inner_kernelOp_le {f g : Lp ℝ 2 μ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ 1) : |⟪kernelOp K f, g⟫_ℝ| ≤ c := by
  have hsy := isSymmetric_kernelOp (E := ℝ) hsymm
  refine abs_inner_le_of_sets (fun S hS => ?_) hg
  rw [show ⟪kernelOp K f, ind hS⟫_ℝ = ⟪f, kernelOp K (ind hS)⟫_ℝ from hsy _ _, real_inner_comm]
  refine abs_inner_le_of_sets (fun T hT => ?_) hf
  rw [inner_ind]
  convert hc T S hT hS using 2
  rw [setIntegral_prod _ ((Lp.memLp K).integrable one_le_two).integrableOn]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [coeFn_kernelOp K (ind (μ := μ) hS)] with x hx
  rw [hx, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := measure_ne_top μ S)
    (c := (1 : ℝ))] with y hy
  rw [ind, hy]
  by_cases h : y ∈ S <;> simp [h]

private theorem abs_inner_kernelOp_le_four {f g : Lp ℝ 2 μ} (hf : ∀ᵐ x ∂μ, |f x| ≤ 1)
    (hg : ∀ᵐ x ∂μ, |g x| ≤ 1) : |⟪kernelOp K f, g⟫_ℝ| ≤ 4 * c := by
  have hpos {u : Lp ℝ 2 μ} (hu : ∀ᵐ x ∂μ, |u x| ≤ 1) : ∀ᵐ x ∂μ, 0 ≤ (u⁺) x ∧ (u⁺) x ≤ 1 := by
    filter_upwards [hu, Lp.coeFn_sup u 0, Lp.coeFn_zero ℝ 2 μ] with x h₁ h₂ h₃
    rw [show u⁺ = u ⊔ 0 from rfl, h₂, Pi.sup_apply, h₃]
    exact ⟨le_sup_right, sup_le (le_of_abs_le h₁) zero_le_one⟩
  have hneg {u : Lp ℝ 2 μ} (hu : ∀ᵐ x ∂μ, |u x| ≤ 1) : ∀ᵐ x ∂μ, 0 ≤ (u⁻) x ∧ (u⁻) x ≤ 1 := by
    have h : ∀ᵐ x ∂μ, |(-u : Lp ℝ 2 μ) x| ≤ 1 := by
      filter_upwards [hu, Lp.coeFn_neg u] with x h₁ h₂
      rwa [h₂, Pi.neg_apply, abs_neg]
    simpa using hpos h
  have e (u : Lp ℝ 2 μ) : u = u⁺ - u⁻ := (posPart_sub_negPart u).symm
  have h₁ := abs_le.mp (abs_inner_kernelOp_le hsymm hc (hpos hf) (hpos hg))
  have h₂ := abs_le.mp (abs_inner_kernelOp_le hsymm hc (hpos hf) (hneg hg))
  have h₃ := abs_le.mp (abs_inner_kernelOp_le hsymm hc (hneg hf) (hpos hg))
  have h₄ := abs_le.mp (abs_inner_kernelOp_le hsymm hc (hneg hf) (hneg hg))
  rw [e f, e g, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

omit hsymm hc in
private theorem ae_abs_kernelOp_le (hK : ∀ᵐ p ∂μ.prod μ, |K p| ≤ 1) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, |kernelOp K f x| ≤ ‖f‖ := by
  have hint : ∫ y, |f y| ∂μ ≤ ‖f‖ := by
    have h : (eLpNorm f 1 μ).toReal ≤ (eLpNorm f 2 μ).toReal :=
      ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)] at h
    simpa [Lp.norm_def] using h
  filter_upwards [coeFn_kernelOp K f, Measure.ae_ae_of_ae_prod hK] with x h₁ h₂
  rw [h₁, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun y => |f y|)
    ((Lp.memLp f).integrable one_le_two).norm ?_).trans hint
  filter_upwards [h₂] with y hy
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hy

/-- **The cut norm bounds the operator norm.** The number `c` bounds the integrals of the kernel
over rectangles. -/
theorem norm_kernelOp_pow_three_le (hK : ∀ᵐ p ∂μ.prod μ, |K p| ≤ 1) :
    ‖(kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ^ 3 ≤ 4 * c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc ∅ ∅ .empty .empty)
  set T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := kernelOp K
  by_cases h0 : T = 0
  · rw [h0, norm_zero]
    simpa using hc0
  have hsy : (T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).IsSymmetric := isSymmetric_kernelOp hsymm
  obtain ⟨g, hg0, hg⟩ := exists_apply_apply_eq_sq_norm_smul (isCompactOperator_kernelOp K) hsy h0
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr h0
  obtain ⟨f, hf1, hf⟩ : ∃ f, ‖f‖ = 1 ∧ T (T f) = ‖T‖ ^ 2 • f := by
    refine ⟨‖g‖⁻¹ • g, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
    · rw [map_smul, map_smul, hg, smul_comm]
  have h₁ : ∀ᵐ x ∂μ, |T f x| ≤ 1 := by simpa only [hf1] using ae_abs_kernelOp_le hK f
  have hTf : ‖T f‖ ≤ ‖T‖ := by simpa [hf1] using T.le_opNorm f
  have h₂ : ∀ᵐ x ∂μ, |(‖T‖ • f : Lp ℝ 2 μ) x| ≤ 1 := by
    have h := ae_abs_kernelOp_le hK (T f)
    rw [show kernelOp K (T f) = T (T f) from rfl, hf] at h
    filter_upwards [h, Lp.coeFn_smul (‖T‖ ^ 2) f, Lp.coeFn_smul ‖T‖ f] with x h₁ h₂ h₃
    rw [h₂, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)] at h₁
    rw [h₃, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos]
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  have h₃ := (le_abs_self _).trans (abs_inner_kernelOp_le_four hsymm hc h₂ h₁)
  have h₄ : ⟪T f, T f⟫_ℝ = ‖T‖ ^ 2 := by
    rw [show ⟪T f, T f⟫_ℝ = ⟪T (T f), f⟫_ℝ from (hsy (T f) f).symm, hf, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hf1]
    ring
  rw [show kernelOp K (‖T‖ • f) = ‖T‖ • T f from map_smul T _ _, real_inner_smul_left, h₄] at h₃
  linarith

end

end

end GraphonGames
