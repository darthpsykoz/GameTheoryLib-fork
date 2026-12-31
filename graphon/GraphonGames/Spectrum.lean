module

public import GraphonGames.KernelOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The largest eigenvalue of a graphon operator

The integral operator of a symmetric kernel is self-adjoint. If the kernel is also nonnegative,
as for a graphon, then the operator norm is its largest eigenvalue.
-/

namespace GraphonGames

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A compact self-adjoint operator `T ≠ 0` on a real inner product space has a nonzero vector `f`
with `T (T f) = ‖T‖² f`. -/
theorem exists_apply_apply_eq_sq_norm_smul [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsCompactOperator T) (hs : (T : H →ₗ[ℝ] H).IsSymmetric) (h0 : T ≠ 0) :
    ∃ f ≠ 0, T (T f) = ‖T‖ ^ 2 • f := by
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr h0
  have hex (n : ℕ) : ∃ f : H, ‖f‖ = 1 ∧ ‖T‖ - 1 / ((n : ℝ) + 1) < ‖T f‖ := by
    have hlt : ‖T‖ - 1 / ((n : ℝ) + 1) < ‖T‖ := sub_lt_self _ (by positivity)
    obtain ⟨g, hg⟩ : ∃ g : H, max 0 (‖T‖ - 1 / ((n : ℝ) + 1)) * ‖g‖ < ‖T g‖ := by
      by_contra! h
      exact (max_lt hpos hlt).not_ge (T.opNorm_le_bound (le_max_left _ _) h)
    have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr fun h => by simp [h] at hg
    refine ⟨‖g‖⁻¹ • g, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg0.ne'], ?_⟩
    rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, lt_div_iff₀ hg0]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hg0.le).trans_lt hg
  choose f hf1 hf using hex
  have hlim : Tendsto (fun n => ‖T (f n)‖) atTop (𝓝 ‖T‖) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub ‖T‖)
      tendsto_const_nhds (fun n => (hf n).le) fun n => ?_
    simpa [hf1] using T.le_opNorm (f n)
  have hsq (n : ℕ) : ‖T (T (f n)) - ‖T‖ ^ 2 • f n‖ ^ 2 ≤
      2 * ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T (f n)‖ ^ 2) := by
    have h₁ : ‖T (T (f n))‖ ≤ ‖T‖ * ‖T (f n)‖ := T.le_opNorm _
    have h₂ : ‖T (f n)‖ ≤ ‖T‖ := by simpa [hf1] using T.le_opNorm (f n)
    have h₃ : ⟪T (T (f n)), f n⟫_ℝ = ‖T (f n)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hs (T (f n)) (f n)
    rw [norm_sub_sq_real, inner_smul_right, h₃, norm_smul, hf1, mul_one, Real.norm_eq_abs, sq_abs]
    have h₄ : ‖T (T (f n))‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖T‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h₁.trans (by gcongr)) 2
    nlinarith
  have hdiff : Tendsto (fun n => T (T (f n)) - ‖T‖ ^ 2 • f n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto (fun n => ‖T (T (f n)) - ‖T‖ ^ 2 • f n‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hsq (by
        have h := ((hlim.pow 2).const_sub (‖T‖ ^ 2)).const_mul (2 * ‖T‖ ^ 2)
        rwa [sub_self, mul_zero] at h)
    have h' := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at h'
    exact h'.congr fun n => Real.sqrt_sq (norm_nonneg _)
  obtain ⟨C, hC, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (T : H →ₗ[ℝ] H)) hT 1
  obtain ⟨g, -, φ, hφ, hg⟩ := hC.tendsto_subseq
    (x := fun n => T (f n)) fun n => hsub ⟨f n, by simp [hf1], rfl⟩
  have hTg : Tendsto (fun n => T (T (f (φ n)))) atTop (𝓝 (T g)) := (T.continuous.tendsto g).comp hg
  have hfφ : Tendsto (fun n => f (φ n)) atTop (𝓝 ((‖T‖ ^ 2)⁻¹ • T g)) := by
    have h := (hTg.sub (hdiff.comp hφ.tendsto_atTop)).const_smul (‖T‖ ^ 2)⁻¹
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, sub_sub_cancel]
    rw [inv_smul_smul₀ (by positivity)]
  set u := (‖T‖ ^ 2)⁻¹ • T g with hu
  have hu1 : ‖u‖ = 1 := tendsto_nhds_unique hfφ.norm (by simp [hf1])
  refine ⟨u, fun h => by simp [h] at hu1, ?_⟩
  have h₁ : Tendsto (fun n => T (T (f (φ n)))) atTop (𝓝 (T (T u))) :=
    ((T.comp T).continuous.tendsto u).comp hfφ
  rw [tendsto_nhds_unique h₁ hTg, hu, smul_inv_smul₀ (by positivity)]

end Abstract

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}

section Symmetric

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integrable_kernel_inner [SFinite μ] (K : Lp ℝ 2 (μ.prod μ)) (f g : Lp E 2 μ) :
    Integrable (fun p : α × α => K p * ⟪f p.2, g p.1⟫_ℝ) (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : α × α => ⟪f p.2, g p.1⟫_ℝ) (μ.prod μ) :=
    (Lp.aestronglyMeasurable f).comp_snd.inner (Lp.aestronglyMeasurable g).comp_fst
  have h : MemLp (fun p : α × α => ⟪f p.2, g p.1⟫_ℝ) 2 (μ.prod μ) := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine Integrable.mono' (((Lp.memLp g).integrable_norm_pow two_ne_zero).mul_prod
      ((Lp.memLp f).integrable_norm_pow two_ne_zero)) (hm.norm.pow 2) (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow, mul_comm]
    gcongr
    exact norm_inner_le_norm _ _
  exact (Lp.memLp K).integrable_mul h

/-- The integral operator of a symmetric kernel is symmetric. -/
theorem isSymmetric_kernelOp [IsFiniteMeasure μ] [CompleteSpace E] {K : Lp ℝ 2 (μ.prod μ)}
    (hK : ∀ᵐ p ∂μ.prod μ, K p.swap = K p) :
    (kernelOp K : Lp E 2 μ →L[ℝ] Lp E 2 μ).toLinearMap.IsSymmetric := by
  have key (f g : Lp E 2 μ) :
      ⟪kernelOp K f, g⟫_ℝ = ∫ p : α × α, K p * ⟪f p.2, g p.1⟫_ℝ ∂μ.prod μ := by
    rw [L2.inner_def, integral_prod _ (integrable_kernel_inner K f g)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kernelOp K f, ae_integrable_kernel_smul K f] with x hx hi
    rw [hx, real_inner_comm, ← integral_inner hi]
    exact integral_congr_ae (.of_forall fun y => by
      simp only [real_inner_smul_right, real_inner_comm])
  intro f g
  change ⟪kernelOp K f, g⟫_ℝ = ⟪f, kernelOp K g⟫_ℝ
  rw [key, real_inner_comm, key, ← integral_prod_swap]
  refine integral_congr_ae ?_
  filter_upwards [hK] with p hp
  rw [hp, Prod.fst_swap, Prod.snd_swap, real_inner_comm]

end Symmetric

/-! ### Nonnegative kernels -/

section Nonneg

variable [IsFiniteMeasure μ]

theorem abs_kernelOp_le {K : Lp ℝ 2 (μ.prod μ)} (hK : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p) (f : Lp ℝ 2 μ) :
    |kernelOp K f| ≤ kernelOp K |f| := by
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_abs (kernelOp K f), coeFn_kernelOp K f, coeFn_kernelOp K |f|,
    Measure.ae_ae_of_ae_prod hK] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae ?_)
  filter_upwards [h₄, Lp.coeFn_abs f] with y hy hf
  rw [hf, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg hy]

/-- **The norm of a graphon operator is an eigenvalue.** It holds for every symmetric nonnegative
square-integrable kernel that is not zero, with a nonnegative eigenfunction. The norm bounds every
other eigenvalue, so it is the largest one.

Reference: Parise & Ozdaglar, *Graphon Games: A Statistical Framework for Network Games and
Interventions* (2023), who use the largest eigenvalue in this role. -/
theorem exists_nonneg_kernelOp_eq_norm_smul {K : Lp ℝ 2 (μ.prod μ)}
    (hsymm : ∀ᵐ p ∂μ.prod μ, K p.swap = K p) (hK : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p)
    (h0 : (kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) ≠ 0) :
    ∃ f : Lp ℝ 2 μ, 0 ≤ f ∧ f ≠ 0 ∧
      kernelOp K f = ‖(kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ • f := by
  set T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := kernelOp K
  obtain ⟨f, hf0, hf⟩ := exists_apply_apply_eq_sq_norm_smul (isCompactOperator_kernelOp K)
    (isSymmetric_kernelOp hsymm) h0
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr h0
  have habs (c : ℝ) (g : Lp ℝ 2 μ) (hc : 0 ≤ c) : |c • g| = c • |g| := by
    ext1
    filter_upwards [Lp.coeFn_abs g, Lp.coeFn_abs (c • g), Lp.coeFn_smul c g, Lp.coeFn_smul c |g|]
      with x h₁ h₂ h₃ h₄
    rw [h₂, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₁, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_nonneg hc]
  obtain ⟨v, hv0, hv⟩ : ∃ v ≠ 0, |T v| = ‖T‖ • |v| := by
    by_cases h : T f + ‖T‖ • f = 0
    · exact ⟨f, hf0, by rw [eq_neg_of_add_eq_zero_left h, abs_neg, habs _ _ hpos.le]⟩
    · refine ⟨_, h, ?_⟩
      rw [← habs _ _ hpos.le, map_add, map_smul, hf]
      congr 1
      module
  have hle : 0 ≤ T |v| - ‖T‖ • |v| := by
    rw [sub_nonneg, ← hv]
    exact abs_kernelOp_le hK v
  have hv' : |v| ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_abs_eq_norm]
    exact norm_ne_zero_iff.mpr hv0
  refine ⟨|v|, abs_nonneg v, hv', sub_eq_zero.mp ?_⟩
  have hin : 0 ≤ ⟪T |v| - ‖T‖ • |v|, |v|⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(Lp.coeFn_nonneg _).mpr hle, (Lp.coeFn_nonneg _).mpr (abs_nonneg v)]
      with x h₁ h₂
    exact mul_nonneg h₂ h₁
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hin
  have hn : ‖T |v|‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖|v|‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  have hz : ‖T |v| - ‖T‖ • |v|‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_norm, mul_pow]
    nlinarith
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hz (sq_nonneg _)))

/-- The norm of an operator bounds its eigenvalues. -/
theorem abs_le_norm_of_apply_eq_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : H →L[ℝ] H} {f : H} {c : ℝ} (hf : f ≠ 0) (h : T f = c • f) : |c| ≤ ‖T‖ := by
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hf)
  rw [← Real.norm_eq_abs, ← norm_smul, ← h]
  exact T.le_opNorm f

end Nonneg

end

end GraphonGames
