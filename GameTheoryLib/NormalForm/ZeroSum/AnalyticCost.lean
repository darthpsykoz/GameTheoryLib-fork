module

public import GameTheoryLib.NormalForm.ZeroSum.MeasureExtension
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Metrizable.Basic

import GameTheoryLib.MathlibExtras.AnalyticIntegral
import GameTheoryLib.NormalForm.ContinuousGames
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Costs that depend on the distance

Every zero-sum game with compact sets of actions and a continuous cost has a saddle point in random
actions (Ville).

Let the actions be real numbers, and let the cost `φ (u - w)` only depend on the difference. Let `φ`
be analytic and positive, with the limit zero, for example a Gaussian bell. Then all optimal random
choices of both players only use finitely many actions, although the sets of actions are infinite.
The reason is that the average cost is an analytic function of the own action. If it has the same
value at infinitely many places, then it is constant, but far away it is close to zero.
-/

namespace GameTheoryLib.ZeroSumGame

public section

open Filter MeasureTheory Set
open scoped Topology

universe u

/-- The average of a function of one coordinate. -/
private theorem integral_pi_eval {N : Type*} [Fintype N] {X : N → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, ProbabilityMeasure (X i)) (i : N) {f : X i → ℝ}
    (hf : Measurable f) :
    ∫ a, f (a i) ∂(ProbabilityMeasure.pi μ : Measure (∀ i, X i)) =
      ∫ x, f x ∂(μ i : Measure (X i)) := by
  rw [ProbabilityMeasure.toMeasure_pi]
  exact integral_comp_eval hf.aestronglyMeasurable

/-- **Ville's theorem.** A zero-sum game with compact metrizable sets of actions and a continuous
cost has a saddle point in probability measures.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994),
pp. 749–750. -/
theorem exists_isSaddlePoint_measureExtension_of_continuous {U W : Type u}
    [TopologicalSpace U] [CompactSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U]
    [BorelSpace U] [Nonempty U] [TopologicalSpace W] [CompactSpace W]
    [TopologicalSpace.MetrizableSpace W] [MeasurableSpace W] [BorelSpace W] [Nonempty W]
    {G : ZeroSumGame U W ℝ} (hG : Continuous (Function.uncurry G.cost)) :
    ∃ μ ν, G.measureExtension.IsSaddlePoint μ ν := by
  let : ∀ i, TopologicalSpace (TwoPlayerGame.action U W i) := fun
    | .row => ‹TopologicalSpace U›
    | .col => ‹TopologicalSpace W›
  let : ∀ i, MeasurableSpace (TwoPlayerGame.action U W i) := fun
    | .row => ‹MeasurableSpace U›
    | .col => ‹MeasurableSpace W›
  have : ∀ i, CompactSpace (TwoPlayerGame.action U W i) := fun
    | .row => ‹CompactSpace U›
    | .col => ‹CompactSpace W›
  have : ∀ i, TopologicalSpace.MetrizableSpace (TwoPlayerGame.action U W i) := fun
    | .row => ‹TopologicalSpace.MetrizableSpace U›
    | .col => ‹TopologicalSpace.MetrizableSpace W›
  have : ∀ i, BorelSpace (TwoPlayerGame.action U W i) := fun
    | .row => ‹BorelSpace U›
    | .col => ‹BorelSpace W›
  have : ∀ i, Nonempty (TwoPlayerGame.action U W i) := fun
    | .row => ‹Nonempty U›
    | .col => ‹Nonempty W›
  let H : StrategicGame TwoPlayer ℝ :=
    { strategy := TwoPlayerGame.action U W
      payoff := G.toStrategicGame.payoff }
  have hH (i) : Continuous fun a : (∀ i, H.strategy i) => H.payoff a i := by
    have h₁ : @Continuous (∀ i, H.strategy i) U _ _ fun a => a .row :=
      continuous_apply TwoPlayer.row
    have h₂ : @Continuous (∀ i, H.strategy i) W _ _ fun a => a .col :=
      continuous_apply TwoPlayer.col
    have h : Continuous fun a : (∀ i, H.strategy i) => G.cost (a .row) (a .col) :=
      hG.comp (h₁.prodMk h₂)
    cases i
    exacts [h.neg, h]
  obtain ⟨μ, hμ⟩ := H.exists_isNashEquilibrium_measureExtension hH
  have hbdd (i) : ∃ C, ∀ a, |H.payoff a i| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range (hH i)).isBounded.exists_norm_le
    exact ⟨C, fun a => hC _ ⟨a, rfl⟩⟩
  rw [H.isNashEquilibrium_measureExtension_iff (fun i => (hH i).measurable) hbdd] at hμ
  obtain ⟨C, hC⟩ := (isCompact_range hG).isBounded.exists_norm_le
  let V := ∫ a : (∀ i, H.strategy i), G.cost (a .row) (a .col)
    ∂(ProbabilityMeasure.pi μ : Measure _)
  let μ₁ : ProbabilityMeasure U := μ .row
  let μ₂ : ProbabilityMeasure W := μ .col
  have hrow (u : U) : ∫ a : (∀ i, H.strategy i), G.cost u (a .col)
      ∂(ProbabilityMeasure.pi μ : Measure _) = ∫ w, G.cost u w ∂(μ₂ : Measure W) := by
    exact integral_pi_eval (X := H.strategy) μ .col (f := fun w : W => G.cost u w)
      (hG.comp (by fun_prop : Continuous fun w => (u, w))).measurable
  have hcol (w : W) : ∫ a : (∀ i, H.strategy i), G.cost (a .row) w
      ∂(ProbabilityMeasure.pi μ : Measure _) = ∫ u, G.cost u w ∂(μ₁ : Measure U) := by
    exact integral_pi_eval (X := H.strategy) μ .row (f := fun u : U => G.cost u w)
      (hG.comp (by fun_prop : Continuous fun u => (u, w))).measurable
  refine ⟨μ₁, μ₂, ((isSaddlePoint_measureExtension_iff (v := V) hG.measurable
    fun u w => hC _ ⟨(u, w), rfl⟩).2 ⟨fun w => ?_, fun u => ?_⟩).1⟩
  · rw [← hcol]
    exact hμ .col w
  · have h : ∫ a : (∀ i, H.strategy i), -G.cost u (a .col) ∂(ProbabilityMeasure.pi μ : Measure _) ≤
      ∫ a : (∀ i, H.strategy i), -G.cost (a .row) (a .col)
        ∂(ProbabilityMeasure.pi μ : Measure _) := hμ .row u
    rw [integral_neg, integral_neg, hrow] at h
    exact neg_le_neg_iff.1 h

/-- The analytic function `x ↦ ∫ y, φ (x - y) ∂ρ` has the value `v` only finitely often on a compact
set. -/
private theorem finite_setOf_integral_eq {φ : ℝ → ℝ} (hφ : AnalyticOnNhd ℝ φ univ) {c v : ℝ}
    (hc : Tendsto φ atTop (𝓝 c)) (hv : v ≠ c) {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {L : Set ℝ}
    (hL : IsCompact L) (hρ : ∀ᵐ y ∂ρ, y ∈ L) {K : Set ℝ} (hK : IsCompact K) :
    {x | x ∈ K ∧ ∫ y, φ (x - y) ∂ρ = v}.Finite := by
  have hres : ρ.restrict L = ρ := Measure.restrict_eq_self_of_ae_mem hρ
  have hg := MathlibExtras.analyticOnNhd_setIntegral_comp_sub hφ hL ρ
  rw [hres] at hg
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun _ h => h.1
  rw [accPt_iff_frequently_nhdsNE] at hx
  have hconst := hg.eq_of_frequently_eq (g := fun _ => v) (fun _ _ => analyticAt_const)
    (hx.mono fun _ h => h.2)
  -- Far away, the average is close to `c`.
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 hc (|v - c| / 2) (by
    have := abs_pos.2 (sub_ne_zero.2 hv)
    positivity)
  obtain ⟨B, hB⟩ := hL.bddAbove
  have h₁ : ∫ y, φ (R + B - y) ∂ρ = v := congrFun hconst (R + B)
  have hint : Integrable (fun y => φ (R + B - y)) ρ := by
    rw [← hres]
    exact (hφ.continuousOn.comp (by fun_prop) fun _ _ => mem_univ _).integrableOn_compact hL
  have h₂ : ‖∫ y, (φ (R + B - y) - c) ∂ρ‖ ≤ |v - c| / 2 * ρ.real univ :=
    norm_integral_le_of_norm_le_const (hρ.mono fun y hy => by
      have := hB hy
      have := hR (R + B - y) (by linarith)
      rw [Real.dist_eq] at this
      exact this.le)
  rw [integral_sub hint (integrable_const _), h₁, integral_const, probReal_univ, one_smul, mul_one,
    Real.norm_eq_abs] at h₂
  have := abs_pos.2 (sub_ne_zero.2 hv)
  linarith

/-- The players choose numbers `u` in `K` and `w` in `L`. The cost `φ (u - w)` only depends on the
difference. -/
@[expose]
def difference (φ : ℝ → ℝ) (K L : Set ℝ) : ZeroSumGame K L ℝ where
  cost u w := φ (u - w)

variable {φ : ℝ → ℝ} {K L : Set ℝ}

private theorem continuous_difference (hφ : Continuous φ) :
    Continuous (Function.uncurry (difference φ K L).cost) := by
  simp only [Function.uncurry_def, difference]
  fun_prop

private theorem exists_bound (hφ : Continuous φ) (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C, ∀ u w, |(difference φ K L).cost u w| ≤ C := by
  have := isCompact_iff_compactSpace.1 hK
  have := isCompact_iff_compactSpace.1 hL
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_difference (K := K) (L := L)
    hφ)).isBounded.exists_norm_le
  exact ⟨C, fun u w => hC _ ⟨(u, w), rfl⟩⟩

/-- A nonnegative function with the average zero is zero almost everywhere. -/
private theorem exists_finset {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ) (h₀ : ∫ x, f x ∂μ = 0) (hfin : {x | f x = 0}.Finite) :
    ∃ s : Finset X, μ (s : Set X)ᶜ = 0 := by
  refine ⟨hfin.toFinset, ?_⟩
  have := (integral_eq_zero_iff_of_nonneg hf hi).1 h₀
  rw [Finite.coe_toFinset]
  exact this

/-- **Finitely many actions.** Let the cost be an analytic function `φ` of the difference, let `c`
be the limit of `φ` at infinity, and let the value of the game be another number. Then every
optimal random choice only uses finitely many actions.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 757, for
bell-shaped kernels. -/
theorem exists_finset_of_isSaddlePoint_difference (hφ : AnalyticOnNhd ℝ φ univ) {c : ℝ}
    (hc : Tendsto φ atTop (𝓝 c)) (hK : IsCompact K) (hL : IsCompact L) {μ : ProbabilityMeasure K}
    {ν : ProbabilityMeasure L} (h : (difference φ K L).measureExtension.IsSaddlePoint μ ν)
    (hv : (difference φ K L).measureExtension.cost μ ν ≠ c) :
    (∃ s : Finset K, (μ : Measure K) (↑s : Set K)ᶜ = 0) ∧
      ∃ s : Finset L, (ν : Measure L) (↑s : Set L)ᶜ = 0 := by
  have hφc : Continuous φ := continuousOn_univ.1 hφ.continuousOn
  have hm := (continuous_difference (K := K) (L := L) hφc).measurable
  obtain ⟨C, hC⟩ := exists_bound hφc hK hL
  obtain ⟨h₁, h₂⟩ := (isSaddlePoint_measureExtension_iff hm hC).1 ⟨h, rfl⟩
  set v := (difference φ K L).measureExtension.cost μ ν with hvdef
  have hint : Integrable (fun z : K × L => φ (z.1 - z.2)) ((μ : Measure K).prod (ν : Measure L)) :=
    .of_bound hm.aestronglyMeasurable C (.of_forall fun z => hC z.1 z.2)
  constructor
  · have hmap (x : ℝ) : ∫ y, φ (x - y) ∂((ν : Measure L).map Subtype.val) =
        ∫ w : L, φ (x - w) ∂(ν : Measure L) :=
      integral_map measurable_subtype_coe.aemeasurable
        (by fun_prop : Continuous fun y => φ (x - y)).measurable.aestronglyMeasurable
    have := (Measure.isProbabilityMeasure_map_iff (μ := (ν : Measure L)) (f := Subtype.val)
      measurable_subtype_coe.aemeasurable).2 inferInstance
    have hfin := finite_setOf_integral_eq hφ hc hv (ρ := (ν : Measure L).map Subtype.val) hL
      ((ae_map_iff measurable_subtype_coe.aemeasurable hL.measurableSet).2
        (.of_forall fun w => w.2)) hK
    refine exists_finset (f := fun u : K => ∫ w : L, φ (u - w) ∂(ν : Measure L) - v)
      (fun u => sub_nonneg.2 (h₂ u)) (hint.integral_prod_left.sub (integrable_const v)) ?_ ?_
    · rw [integral_sub hint.integral_prod_left (integrable_const v), integral_const, probReal_univ,
        one_smul, sub_eq_zero]
      exact (measureExtension_cost_eq hm hC μ ν).symm
    · refine (hfin.preimage Subtype.val_injective.injOn).subset fun u hu => ⟨u.2, ?_⟩
      rw [hmap]
      exact sub_eq_zero.1 hu
  · have hm' : Measurable fun u : K => -(u : ℝ) := measurable_subtype_coe.neg
    have hmap (x : ℝ) : ∫ y, φ (x - y) ∂((μ : Measure K).map fun u : K => -(u : ℝ)) =
        ∫ u : K, φ (x + u) ∂(μ : Measure K) := by
      rw [integral_map hm'.aemeasurable
        (by fun_prop : Continuous fun y => φ (x - y)).measurable.aestronglyMeasurable]
      simp only [sub_neg_eq_add]
    have := (Measure.isProbabilityMeasure_map_iff (μ := (μ : Measure K))
      hm'.aemeasurable).2 inferInstance
    have hfin := finite_setOf_integral_eq hφ hc hv (ρ := (μ : Measure K).map fun u : K => -(u : ℝ))
      (hK.image continuous_neg) ((ae_map_iff hm'.aemeasurable
        (hK.image continuous_neg).measurableSet).2 (.of_forall fun u => ⟨u, u.2, rfl⟩))
      (hL.image continuous_neg)
    refine exists_finset (f := fun w : L => v - ∫ u : K, φ (u - w) ∂(μ : Measure K))
      (fun w => sub_nonneg.2 (h₁ w)) ((integrable_const v).sub hint.integral_prod_right) ?_ ?_
    · rw [integral_sub (integrable_const v) hint.integral_prod_right, integral_const, probReal_univ,
        one_smul, sub_eq_zero]
      exact measureExtension_cost_eq_symm hm hC μ ν
    · refine (hfin.preimage (f := fun w : L => -(w : ℝ))
        (neg_injective.comp Subtype.val_injective).injOn).subset fun w hw => ⟨⟨w, w.2, rfl⟩, ?_⟩
      rw [hmap]
      simp only [neg_add_eq_sub]
      exact (sub_eq_zero.1 hw).symm

/-- **Bells.** Let the cost be a positive analytic function `φ` of the difference, with the limit
zero at infinity. Then there is a saddle point in random actions, the value is positive, and every
optimal random choice only uses finitely many actions.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 757. -/
theorem exists_isSaddlePoint_difference (hφ : AnalyticOnNhd ℝ φ univ) (hpos : ∀ x, 0 < φ x)
    (hc : Tendsto φ atTop (𝓝 0)) (hK : IsCompact K) (hL : IsCompact L) (hK₀ : K.Nonempty)
    (hL₀ : L.Nonempty) :
    (∃ μ ν, (difference φ K L).measureExtension.IsSaddlePoint μ ν) ∧
      ∀ μ ν, (difference φ K L).measureExtension.IsSaddlePoint μ ν →
        0 < (difference φ K L).measureExtension.cost μ ν ∧
        (∃ s : Finset K, (μ : Measure K) (↑s : Set K)ᶜ = 0) ∧
          ∃ s : Finset L, (ν : Measure L) (↑s : Set L)ᶜ = 0 := by
  have hφc : Continuous φ := continuousOn_univ.1 hφ.continuousOn
  have hm := (continuous_difference (K := K) (L := L) hφc).measurable
  obtain ⟨C, hC⟩ := exists_bound hφc hK hL
  have := isCompact_iff_compactSpace.1 hK
  have := isCompact_iff_compactSpace.1 hL
  have := hK₀.to_subtype
  have := hL₀.to_subtype
  refine ⟨exists_isSaddlePoint_measureExtension_of_continuous (continuous_difference hφc),
    fun μ ν h => ?_⟩
  have hv : 0 < (difference φ K L).measureExtension.cost μ ν := by
    refine (integral_pos_iff_support_of_nonneg (fun z => (hpos _).le)
      (.of_bound hm.aestronglyMeasurable C (.of_forall fun z => hC z.1 z.2))).2 ?_
    have : Function.support (fun z : K × L => φ (z.1 - z.2)) = univ :=
      eq_univ_of_forall fun z => (hpos _).ne'
    exact (one_pos.trans_eq (measure_univ (μ := (μ : Measure K).prod
      (ν : Measure L))).symm).trans_eq (congrArg _ this.symm)
  exact ⟨hv, exists_finset_of_isSaddlePoint_difference hφ hc hK hL h hv.ne'⟩

end

end GameTheoryLib.ZeroSumGame
