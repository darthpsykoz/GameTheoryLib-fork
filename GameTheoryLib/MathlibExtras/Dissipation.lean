module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Functions that lose energy

Let `V` be a function on `[0, ∞)` that is never negative, and let it fall with the rate `g ≥ 0`. If
`g` is uniformly continuous, then `g` tends to zero. This is a form of Barbalat's lemma. It shows
where a path goes if there is a function that never grows along it.

If a path in a product of simplices has a bounded speed, then every continuous function of the path
is uniformly continuous in time.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter MeasureTheory Set
open scoped NNReal Topology

/-- **Barbalat's lemma.** Let `V` be a nonnegative function on `[0, ∞)` with the derivative `-g`. If
`g` is nonnegative and uniformly continuous, then `g` tends to zero. -/
theorem tendsto_zero_of_hasDerivWithinAt_neg {V g : ℝ → ℝ}
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (-g t) (Ici 0) t) (hV₀ : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hg₀ : ∀ t, 0 ≤ t → 0 ≤ g t) (hg : UniformContinuousOn g (Ici 0)) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  by_contra! h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨d, hd, hgd⟩ := Metric.uniformContinuousOn_iff.1 hg (e / 2) (half_pos he)
  have hbdd : BddBelow (V '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hV₀ t ht⟩
  -- After the time `T`, the function `V` cannot fall by `e * d / 4`.
  obtain ⟨_, ⟨T, hT, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ((nonempty_Ici (a := (0 : ℝ))).image V)
    (lt_add_of_pos_right (sInf (V '' Ici 0)) (show 0 < e / 2 * (d / 2) by positivity))
  obtain ⟨t, ht, hge⟩ := h (max T 0)
  have ht₀ : 0 ≤ t := (le_max_right _ _).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg₀ t ht₀)] at hge
  have hanti {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : ∀ s ∈ Icc a b, c ≤ g s) :
      V b + c * b ≤ V a + c * a := by
    have hder (s : ℝ) (hs : s ∈ Icc a b) :
        HasDerivWithinAt (fun s => V s + c * s) (-g s + c * 1) (Icc a b) s :=
      ((hV s (ha.trans hs.1)).mono fun r (hr : r ∈ Icc a b) => mem_Ici.2 (ha.trans hr.1)).add
        ((hasDerivAt_id s).const_mul c).hasDerivWithinAt
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (f' := fun s => -g s + c * 1)
      (fun s hs => (hder s hs).continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).mono interior_subset)
      (fun s hs => by linarith [hc s (interior_subset hs)]) (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab) hab
  have h₁ := hanti (c := 0) hT ((le_max_left _ _).trans ht) fun s hs => hg₀ s (le_trans hT hs.1)
  have h₂ := hanti (a := t) (b := t + d / 2) (c := e / 2) ht₀ (by linarith) fun s hs => by
    have := hgd s (ht₀.trans hs.1) t ht₀ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  have h₃ : sInf (V '' Ici 0) ≤ V (t + d / 2) :=
    csInf_le hbdd ⟨t + d / 2, add_nonneg ht₀ (by linarith), rfl⟩
  linarith

/-- **Barbalat's lemma for derivatives to the right.** Let `V` be a continuous nonnegative function
on `[0, ∞)` that falls at least at the rate `g`. If `g` is nonnegative and uniformly continuous,
then `g` tends to zero. Here `V` only needs a derivative to the right. -/
theorem tendsto_zero_of_hasDerivWithinAt_right_le {V r g : ℝ → ℝ} (hVc : ContinuousOn V (Ici 0))
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (r t) (Ici t) t) (hr : ∀ t, 0 ≤ t → r t ≤ -g t)
    (hV₀ : ∀ t, 0 ≤ t → 0 ≤ V t) (hg₀ : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hg : UniformContinuousOn g (Ici 0)) : Tendsto g atTop (𝓝 0) := by
  have hg' : Continuous fun s => g (max s 0) :=
    hg.continuousOn.comp_continuous (continuous_id.max continuous_const) fun s =>
      le_max_right _ _
  -- The function `W` falls exactly at the rate `g`, and it is never below `V`.
  let W (t : ℝ) : ℝ := V 0 - ∫ s in 0..t, g (max s 0)
  have hW (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt W (-g t) (Ici 0) t := by
    have h := ((hg'.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub (V 0)).hasDerivWithinAt
      (s := Ici 0)
    rwa [max_eq_left ht] at h
  refine tendsto_zero_of_hasDerivWithinAt_neg hW (fun t ht => ?_) hg₀ hg
  have h := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := fun t => V t - W t)
    (f' := fun t => r t - -g t) (B := fun _ => 0) (B' := 0)
    ((hVc.sub fun t ht => (hW t ht).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun t ht => (hV t ht.1).fun_sub ((hW t ht.1).mono (Ici_subset_Ici.2 ht.1)))
    (by simp [W]) continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun t ht => by
      change r t - -g t ≤ 0
      linarith [hr t ht.1]) (right_mem_Icc.2 ht)
  linarith [hV₀ t ht]

/-- **Barbalat's lemma with a bound.** Let `V` be a nonnegative function on `[0, ∞)` that falls at
least at the rate `g`. If `g` is nonnegative and uniformly continuous, then `g` tends to zero. -/
theorem tendsto_zero_of_hasDerivWithinAt_le {V r g : ℝ → ℝ}
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (r t) (Ici 0) t) (hr : ∀ t, 0 ≤ t → r t ≤ -g t)
    (hV₀ : ∀ t, 0 ≤ t → 0 ≤ V t) (hg₀ : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hg : UniformContinuousOn g (Ici 0)) : Tendsto g atTop (𝓝 0) :=
  tendsto_zero_of_hasDerivWithinAt_right_le (fun t ht => (hV t ht).continuousWithinAt)
    (fun t ht => (hV t ht).mono (Ici_subset_Ici.2 ht)) hr hV₀ hg₀ hg

/-- Let the weights of a path in a product of simplices be Lipschitz in time. Then every continuous
function of the path is uniformly continuous in time. -/
theorem uniformContinuousOn_comp_of_abs_sub_le {Θ : Type*} {A : Θ → Type*} [Finite Θ]
    [∀ θ, Finite (A θ)] {φ : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hφ : Continuous φ)
    {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} {C : ℝ}
    (hy : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → ∀ θ a,
      |(y s θ).weights a - (y t θ).weights a| ≤ C * |s - t|) :
    UniformContinuousOn (fun t => φ (y t)) (Ici 0) := by
  have := Fintype.ofFinite Θ
  have := fun θ => Fintype.ofFinite (A θ)
  let f (x : ∀ θ, StdSimplex ℝ (A θ)) : (Σ θ, A θ) → ℝ := fun p => (x p.1).weights p.2
  have hf : Continuous f := continuous_pi fun p =>
    (StdSimplex.continuous_weights_apply ℝ p.2).comp (continuous_apply p.1)
  have hinj : Function.Injective f := fun x z h => funext fun θ =>
    StdSimplex.weights_inj.1 (Finsupp.ext fun a => congrFun h ⟨θ, a⟩)
  have hemb := hf.isClosedEmbedding hinj
  have : Nonempty (∀ θ, StdSimplex ℝ (A θ)) := ⟨y 0⟩
  have hinv (x : ∀ θ, StdSimplex ℝ (A θ)) : Function.invFun f (f x) = x :=
    Function.leftInverse_invFun hinj x
  have hcont : ContinuousOn (fun u => φ (Function.invFun f u)) (range f) := by
    rw [continuousOn_iff_continuous_domRestrict,
      hemb.isEmbedding.toHomeomorph.isQuotientMap.continuous_iff]
    refine hφ.congr fun x => ?_
    exact congrArg φ (hinv x).symm
  have huni := (isCompact_range hf).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huni ⊢
  intro e he
  obtain ⟨d, hd, h⟩ := huni e he
  have hC₁ : 0 < |C| + 1 := by positivity
  refine ⟨d / (|C| + 1), div_pos hd hC₁, fun s hs t ht hst => ?_⟩
  have := h (f (y s)) ⟨_, rfl⟩ (f (y t)) ⟨_, rfl⟩ ?_
  · simpa only [hinv] using this
  rw [lt_div_iff₀ hC₁] at hst
  refine (dist_pi_le_iff (by positivity)).2 (fun p => ?_) |>.trans_lt hst
  rw [mul_comm]
  exact (hy s hs t ht p.1 p.2).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (abs_nonneg _))

/-- Let a path in a product of simplices have a bounded speed. Then every continuous function of the
path is uniformly continuous in time. -/
theorem uniformContinuousOn_comp_path {Θ : Type*} {A : Θ → Type*} [Finite Θ] [∀ θ, Finite (A θ)]
    {φ : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hφ : Continuous φ) {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)}
    {v : ℝ → ∀ θ, A θ → ℝ} {C : ℝ}
    (hy : ∀ t, 0 ≤ t → ∀ θ a, HasDerivWithinAt (fun s => (y s θ).weights a) (v t θ a) (Ici 0) t)
    (hC : ∀ t, 0 ≤ t → ∀ θ a, |v t θ a| ≤ C) :
    UniformContinuousOn (fun t => φ (y t)) (Ici 0) :=
  uniformContinuousOn_comp_of_abs_sub_le hφ fun _ hs _ ht θ a =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun s => (y s θ).weights a) (fun r hr => hy r hr θ a) (fun r hr => hC r hr θ a)
      (convex_Ici 0) ht hs

/-- Let `f` be Lipschitz on `[0, ∞)`, and let `f` have the derivative `g` at almost all times. If
`g` is continuous, then `f` has the derivative `g` at all times. -/
theorem hasDerivWithinAt_of_ae {f g : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) (hfg : ∀ᵐ t, 0 < t → HasDerivAt f (g t) t) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt f (g t) (Ici 0) t := by
  have hg' : Continuous fun s => g (max s 0) :=
    hg.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right _ _
  have h₁ (s : ℝ) (hs : 0 ≤ s) : f s = f 0 + ∫ r in 0..s, g (max r 0) := by
    have h₂ : AbsolutelyContinuousOnInterval f 0 s :=
      (hf.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
    rw [← sub_eq_iff_eq_add', ← h₂.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hfg] with r hr hrs
    rw [uIoc_of_le hs] at hrs
    rw [(hr hrs.1).deriv, max_eq_left hrs.1.le]
  have h₂ := ((hg'.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (f 0)).hasDerivWithinAt
    (s := Ici 0)
  rw [max_eq_left ht] at h₂
  exact h₂.congr h₁ (h₁ t ht)

/-- **Exponential decay.** Let `f` be Lipschitz on `[0, ∞)`. If `f' ≤ -f` at almost all times, then
`exp t * f t` never grows. -/
theorem exp_mul_le_of_ae {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f (Ici 0))
    (hd : ∀ᵐ t, 0 < t → ∃ r, HasDerivAt f r t ∧ r ≤ -f t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp t * f t ≤ Real.exp s * f s := by
  have h₁ : AbsolutelyContinuousOnInterval f s t :=
    (hf.mono (by
      rw [uIcc_of_le hst]
      exact fun r hr => hs.trans hr.1)).absolutelyContinuousOnInterval
  have h₂ : AbsolutelyContinuousOnInterval Real.exp s t :=
    (Real.contDiff_exp (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have h₃ := (h₂.fun_mul h₁).integral_deriv_eq_sub
  have h₄ : 0 ≤ ∫ r in s..t, -deriv (fun r => Real.exp r * f r) r := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hst
      ((ae_restrict_iff' measurableSet_Icc).2 ?_)
    filter_upwards [hd, compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with r hr hr₀ hrs
    obtain ⟨r', hr', hle⟩ := hr ((hs.trans hrs.1).lt_of_ne' hr₀)
    rw [((Real.hasDerivAt_exp r).fun_mul hr').deriv, ← mul_add]
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos r).le (by linarith))
  rw [intervalIntegral.integral_neg] at h₄
  linarith

/-- Let `f` be Lipschitz on each interval `[0, T]`. If `|f'| ≤ C` at almost all times, then `f` is
Lipschitz on `[0, ∞)` with the constant `C`. -/
theorem abs_sub_le_of_ae {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ T, ∃ K, LipschitzOnWith K f (Icc 0 T))
    (hd : ∀ᵐ t, 0 < t → ∃ r, HasDerivAt f r t ∧ |r| ≤ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |f s - f t| ≤ C * |s - t| := by
  obtain ⟨K, hK⟩ := hf (max s t)
  have h₁ : AbsolutelyContinuousOnInterval f t s :=
    (hK.mono (show uIcc t s ⊆ Icc 0 (max s t) from fun r hr =>
      ⟨(le_min ht hs).trans hr.1, hr.2.trans_eq (max_comm t s)⟩)).absolutelyContinuousOnInterval
  rw [← h₁.integral_deriv_eq_sub]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae (f := deriv f) ?_
  filter_upwards [hd] with r hr (hrs : r ∈ Ioc _ _)
  obtain ⟨r', hr', hC⟩ := hr ((le_min ht hs).trans_lt hrs.1)
  rwa [hr'.deriv]

end

end GameTheoryLib.MathlibExtras
