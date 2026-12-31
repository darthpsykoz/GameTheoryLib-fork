module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Integral operators with a square-integrable kernel

A kernel `K` in `L²(μ × μ)` acts on square-integrable functions with values in a real normed
space by `(K f)(x) = ∫ K(x, y) f(y) dμ(y)`.
-/

namespace GraphonGames

public section

open MeasureTheory
open scoped ENNReal

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lintegral_sq_eq {β F : Type*} [MeasurableSpace β] {ν : Measure β}
    [NormedAddCommGroup F] {f : β → F} (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν = eLpNorm f 2 ν ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_mul]
  simp

theorem integrable_kernel_smul (K : Lp ℝ 2 (μ.prod μ)) (f : Lp E 2 μ) :
    Integrable (fun p : α × α => K p • f p.2) (μ.prod μ) := by
  rw [← memLp_one_iff_integrable]
  exact (Lp.memLp K).smul ((Lp.memLp f).comp_snd μ)

theorem ae_integrable_kernel_smul (K : Lp ℝ 2 (μ.prod μ)) (f : Lp E 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) • f y) μ :=
  (integrable_kernel_smul K f).prod_right_ae

theorem eLpNorm_integral_kernel_le (K : Lp ℝ 2 (μ.prod μ)) (f : Lp E 2 μ) :
    eLpNorm (fun x => ∫ y, K (x, y) • f y ∂μ) 2 μ ≤
      eLpNorm K 2 (μ.prod μ) * eLpNorm f 2 μ := by
  rw [← ENNReal.rpow_le_rpow_iff (two_pos (α := ℝ)), ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ← lintegral_sq_eq (integrable_kernel_smul K f).1.integral_prod_right',
    ← lintegral_sq_eq (Lp.aestronglyMeasurable K), ← lintegral_sq_eq (Lp.aestronglyMeasurable f),
    lintegral_prod _ ((Lp.aestronglyMeasurable K).eNorm.pow_const _),
    ← lintegral_mul_const'' _ ((Lp.aestronglyMeasurable K).eNorm.pow_const _).lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [(Lp.aestronglyMeasurable K).prodMk_left] with x hx
  calc ‖∫ y, K (x, y) • f y ∂μ‖ₑ ^ (2 : ℝ)
      ≤ (∫⁻ y, ‖K (x, y)‖ₑ * ‖f y‖ₑ ∂μ) ^ (2 : ℝ) := by
        gcongr
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
        rw [eNorm_smul]
    _ ≤ ((∫⁻ y, ‖K (x, y)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
        gcongr
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hx.eNorm
          (Lp.aestronglyMeasurable f).eNorm
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        simp

theorem memLp_integral_kernel (K : Lp ℝ 2 (μ.prod μ)) (f : Lp E 2 μ) :
    MemLp (fun x => ∫ y, K (x, y) • f y ∂μ) 2 μ :=
  (eLpNorm_integral_kernel_le K f).trans_lt
    (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top K) (Lp.eLpNorm_lt_top f))

/-- The integral operator `(K f)(x) = ∫ K(x, y) f(y) dμ(y)`, as a bounded bilinear map in the
kernel `K` and the function `f`. -/
noncomputable def kernelOp : Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun K f => (memLp_integral_kernel K f).toLp _)
      (fun K L f => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_integrable_kernel_smul K f, ae_integrable_kernel_smul L f,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add K L)] with x hK hL h
        rw [Pi.add_apply, ← integral_add hK hL]
        refine integral_congr_ae ?_
        filter_upwards [h] with y hy
        rw [hy, Pi.add_apply, add_smul])
      (fun c K f => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c K)] with x h
        rw [Pi.smul_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [h] with y hy
        rw [hy, Pi.smul_apply, smul_assoc])
      (fun K f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_integrable_kernel_smul K f, ae_integrable_kernel_smul K g] with x hf hg
        rw [Pi.add_apply, ← integral_add hf hg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, smul_add])
      (fun c K f => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
        rw [Pi.smul_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_comm])) 1 fun K f => by
    rw [LinearMap.mk₂_apply, one_mul, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top K) (Lp.eLpNorm_ne_top f))
      (eLpNorm_integral_kernel_le K f)

theorem coeFn_kernelOp (K : Lp ℝ 2 (μ.prod μ)) (f : Lp E 2 μ) :
    kernelOp K f =ᵐ[μ] fun x => ∫ y, K (x, y) • f y ∂μ :=
  (memLp_integral_kernel K f).coeFn_toLp

theorem norm_kernelOp_le (K : Lp ℝ 2 (μ.prod μ)) :
    ‖(kernelOp K : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ ≤ ‖K‖ := by
  simpa using (kernelOp (E := E) (μ := μ)).le_of_opNorm_le
    (LinearMap.mkContinuous₂_norm_le _ zero_le_one _) K

/-! ### Compactness -/

section Compact

variable [FiniteDimensional ℝ E]

private theorem isCompactOperator_indicator_prod {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    IsCompactOperator (kernelOp (E := E) (μ := μ)
      (indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ))) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let R : E →ₗ[ℝ] Lp E 2 μ :=
    { toFun := fun c => indicatorConstLp 2 hA (measure_ne_top _ _) c
      map_add' := fun _ _ => indicatorConstLp_add.symm
      map_smul' := fun r c => by
        ext1
        grw [Lp.coeFn_smul, RingHom.id_apply, indicatorConstLp_coeFn, indicatorConstLp_coeFn]
        exact .of_forall fun x => by simp [Set.indicator_const_smul_apply] }
  have hint (f : Lp E 2 μ) : Integrable f μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)
  let L : Lp E 2 μ →ₗ[ℝ] E :=
    { toFun := fun f => ∫ y in B, f y ∂μ
      map_add' := fun f g => by
        rw [← integral_add (hint f).integrableOn (hint g).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
      map_smul' := fun r f => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul r f)) }
  let L' : Lp E 2 μ →L[ℝ] E := L.mkContinuous (μ Set.univ ^ (1 / 2 : ℝ)).toReal fun f => by
    calc ‖∫ y in B, f y ∂μ‖ ≤ ∫ y in B, ‖f y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖f y‖ ∂μ := setIntegral_le_integral (hint f).norm (.of_forall fun _ => norm_nonneg _)
      _ = (eLpNorm f 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm (hint f).1, eLpNorm_one_eq_lintegral_eNorm (hint f).1]
      _ ≤ (eLpNorm f 2 μ * μ Set.univ ^ (1 / 2 : ℝ)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))) ?_
        convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (hint f).1 using 3
        norm_num
      _ = _ := by rw [ENNReal.toReal_mul, mul_comm, Lp.norm_def]
  have h : ⇑(kernelOp (E := E) (μ := μ)
      (indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ))) =
      ⇑(LinearMap.toContinuousLinearMap R) ∘ ⇑L' := by
    funext f
    ext1
    change _ =ᵐ[μ] ⇑(indicatorConstLp 2 hA (measure_ne_top _ _) (∫ y in B, f y ∂μ))
    grw [coeFn_kernelOp, indicatorConstLp_coeFn]
    filter_upwards [Measure.ae_ae_of_ae_prod (indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ)
      (hs := hA.prod hB) (hμs := measure_ne_top _ _) (c := (1 : ℝ)))] with x hx
    rw [integral_congr_ae (hx.mono fun y hy => by rw [hy])]
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, ← integral_indicator hB]
      refine integral_congr_ae (.of_forall fun y => ?_)
      by_cases hy : y ∈ B <;> simp [hxA, hy]
    · simp [hxA]
  rw [h]
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (LinearMap.toContinuousLinearMap R)).comp_clm L'

private theorem isCompactOperator_indicator {S : Set (α × α)} (hS : MeasurableSet S) :
    IsCompactOperator (kernelOp (E := E) (μ := μ)
      (indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℝ))) := by
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm
    isPiSystem_prod with
  | empty =>
    rw [indicatorConstLp_empty, map_zero]
    exact isCompactOperator_zero
  | basic S h =>
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    exact isCompactOperator_indicator_prod hA hB
  | compl S hS ih =>
    have h := indicatorConstLp_disjoint_union (p := 2) (μ := μ.prod μ) hS hS.compl
      (measure_ne_top _ _) (measure_ne_top _ _) disjoint_compl_right (1 : ℝ)
    have hu : IsCompactOperator (kernelOp (E := E) (μ := μ) (indicatorConstLp 2 (hS.union hS.compl)
        (measure_ne_top _ _) (1 : ℝ))) := by
      convert isCompactOperator_indicator_prod (E := E) (μ := μ) MeasurableSet.univ
        MeasurableSet.univ using 4
      simp
    rw [eq_sub_of_add_eq' h.symm, map_sub]
    exact hu.sub ih
  | iUnion f hd hf ih =>
    have hac (n : ℕ) : MeasurableSet (Set.accumulate f n) :=
      .biUnion (Set.to_countable _) fun i _ => hf i
    have hn (n : ℕ) : IsCompactOperator (kernelOp (E := E) (μ := μ)
        (indicatorConstLp 2 (hac n) (measure_ne_top _ _) (1 : ℝ))) := by
      induction n with
      | zero =>
        convert ih 0 using 4
        simp
      | succ n hn =>
        have h := indicatorConstLp_disjoint_union (p := 2) (μ := μ.prod μ) (hac n) (hf (n + 1))
          (measure_ne_top _ _) (measure_ne_top _ _) (Set.disjoint_accumulate hd n.lt_succ_self)
          (1 : ℝ)
        convert hn.add (ih (n + 1)) using 1
        rw [← FunLike.coe_add, ← map_add, ← h]
        congr! 4
        exact Set.accumulate_succ f n
    refine isCompactOperator_of_tendsto (l := Filter.atTop)
      (((kernelOp (E := E) (μ := μ)).continuous.tendsto _).comp
        (tendsto_indicatorConstLp_set (ht := hac) (hμt := fun _ => measure_ne_top _ _)
          ENNReal.ofNat_ne_top ?_)) (.of_forall hn)
    have hsub (n : ℕ) : Set.accumulate f n ⊆ ⋃ i, f i := Set.accumulate_subset_iUnion n
    have h0 (n : ℕ) : (μ.prod μ) (symmDiff (Set.accumulate f n) (⋃ i, f i)) =
        (μ.prod μ) (⋃ i, f i) - (μ.prod μ) (Set.accumulate f n) := by
      rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr (hsub n), Set.empty_union,
        measure_sdiff (hsub n) (hac n).nullMeasurableSet (measure_ne_top _ _)]
    simp only [h0]
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (μ.prod μ) (⋃ i, f i)))
      (tendsto_measure_iUnion_accumulate (μ := μ.prod μ) (s := f)) (.inl (measure_ne_top _ _))
    rwa [tsub_self] at h1

/-- The integral operator of a square-integrable kernel is compact on functions with values in a
finite-dimensional space. -/
theorem isCompactOperator_kernelOp (K : Lp ℝ 2 (μ.prod μ)) :
    IsCompactOperator (kernelOp K : Lp E 2 μ →L[ℝ] Lp E 2 μ) := by
  induction K using Lp.induction (p := 2) ENNReal.ofNat_ne_top with
  | indicatorConst c hs hμs =>
    have h := (isCompactOperator_indicator (E := E) (μ := μ) hs).smul c
    convert h using 1
    rw [← FunLike.coe_smul, ← map_smul]
    congr 2
    ext1
    rw [Lp.simpleFunc.coe_indicatorConst]
    grw [Lp.coeFn_smul, indicatorConstLp_coeFn, indicatorConstLp_coeFn]
    exact .of_forall fun x => by simp [← Set.indicator_const_mul]
  | add hf hg _ h₁ h₂ =>
    rw [map_add]
    exact h₁.add h₂
  | isClosed => exact isClosed_setOfPred_isCompactOperator.preimage (kernelOp (E := E)).continuous

end Compact

end

end GraphonGames
