module

public import GameTheoryLib.NormalForm.ZeroSum.MeasureExtension
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Connected.Basic

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import GameTheoryLib.MathlibExtras.ConnectedHull
import GameTheoryLib.NormalForm.ZeroSum.FewActions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Costs that depend on a few numbers

For each action `w` of the maximizer, the cost is an affine function of `n` numbers `φ u`. These
numbers depend on the action `u` of the minimizer. Examples are polynomials in `u` of degree `n`,
with coefficients that depend on `w`. The sets of actions are compact, and they can be infinite.

Then both players have optimal mixtures of `n + 1` actions. A mixture of actions `u` gives a point
in the convex hull of the vectors `φ u`, and the cost is convex on this set.

If the sets of actions are connected and the cost is a sum of `n` products, then `n` actions are
enough.
-/

namespace GameTheoryLib.ZeroSumGame

public section

open Module

variable {U W E : Type*} [TopologicalSpace U] [CompactSpace U] [Nonempty U] [TopologicalSpace W]
  [CompactSpace W] [Nonempty W] [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  {G : ZeroSumGame U W ℝ}

/-- An affine function of a mixture is the mixture of its values. -/
private theorem map_mixture {ι F : Type*} [Fintype ι] [AddCommGroup F] [Module ℝ F]
    (L : F →ᵃ[ℝ] ℝ) (x : ι → F) {q : ι → ℝ} (hq : ∑ i, q i = 1) :
    L (∑ i, q i • x i) = ∑ i, q i * L (x i) := by
  have h (y : F) : L y = L.linear y + L 0 := congrFun L.decomp y
  have hr : ∑ i, q i * L (x i) = ∑ i, q i * L.linear (x i) + L 0 := by
    rw [← one_mul (L 0), ← hq, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [h (x i), mul_add]
  rw [hr, h, map_sum]
  simp only [map_smul, smul_eq_mul]

omit [TopologicalSpace U] [CompactSpace U] [Nonempty U] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- Carathéodory's theorem for the values of `φ`. -/
private theorem exists_mixture {φ : U → E} {x : E} (hx : x ∈ convexHull ℝ (Set.range φ)) :
    ∃ (b : Fin (finrank ℝ E + 1) → U) (p : Fin (finrank ℝ E + 1) → ℝ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • φ (b i) = x := by
  obtain ⟨p, f, hf, h⟩ := MathlibExtras.exists_fin_simplex_of_mem_convexHull hx le_rfl
  choose b hb using hf
  exact ⟨b, fun i => p.weights i, p.weights_nonneg, by simp, by simpa only [hb] using h⟩

/-- **Optimal mixtures of a few actions.** Let the cost be an affine function of the vector `φ u`
for each action `w`. Then there are a number `v` and mixtures of `n + 1` actions for both players,
where `n` is the dimension of the vectors. The mixture of the minimizer costs at most `v` against
each action, and the mixture of the maximizer costs at least `v` against each action.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 755. -/
theorem exists_optimal_mixtures {φ : U → E} (hφ : Continuous φ) (L : W → E →ᵃ[ℝ] ℝ)
    (hG : ∀ u w, G.cost u w = L w (φ u)) (hW : ∀ u, Continuous (G.cost u)) :
    ∃ (v : ℝ) (b : Fin (finrank ℝ E + 1) → U) (p : Fin (finrank ℝ E + 1) → ℝ)
      (a : Fin (finrank ℝ E + 1) → W) (q : Fin (finrank ℝ E + 1) → ℝ),
      ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) ∧ ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧
      (∀ w, ∑ i, p i * G.cost (b i) w ≤ v) ∧ ∀ u, v ≤ ∑ i, q i * G.cost u (a i) := by
  let H : ZeroSumGame E W ℝ := ⟨fun x w => L w x⟩
  obtain ⟨v, x, a, q, hx, hq, hq₁, hle, hge, -⟩ := H.exists_optimal_mixture
    (C := convexHull ℝ (Set.range φ)) (MathlibExtras.isCompact_convexHull (isCompact_range hφ))
    (Set.range_nonempty φ).convexHull
    (fun w => ⟨convex_convexHull ℝ _, fun x _ y _ s t _ _ hst =>
      (Convex.combo_affine_apply hst).le⟩)
    (fun w => by
      change ContinuousOn (fun x => L w x) _
      rw [(L w).decomp]
      exact ((L w).linear.continuous_of_finiteDimensional.add continuous_const).continuousOn)
    (fun x hx => by
      obtain ⟨b, p, -, hp₁, rfl⟩ := exists_mixture hx
      change Continuous fun w => L w _
      simp only [map_mixture _ _ hp₁, ← hG]
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (hW (b i)))
  obtain ⟨b, p, hp, hp₁, rfl⟩ := exists_mixture hx
  refine ⟨v, b, p, a, q, ⟨hp, hp₁⟩, ⟨hq, hq₁⟩, fun w => ?_, fun u => ?_⟩
  · simpa only [H, map_mixture _ _ hp₁, ← hG] using hle w
  · simpa only [H, ← hG] using hge (φ u) (subset_convexHull ℝ _ ⟨u, rfl⟩)

/-- In a connected space, `n` points are enough for an average of vectors in dimension `n`. -/
private theorem exists_reduced {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {m n : ℕ}
    (hn : 0 < n) {h : X → Fin n → ℝ} (hh : Continuous h) (b : Fin m → X) {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    ∃ (b' : Fin n → X) (p' : Fin n → ℝ), (∀ i, 0 ≤ p' i) ∧ ∑ i, p' i = 1 ∧
      ∑ i, p' i • h (b' i) = ∑ i, p i • h (b i) := by
  obtain ⟨z, p', hz, hp', hp₁', hsum⟩ := MathlibExtras.exists_fin_of_isPreconnected
    (isPreconnected_range hh) ((convex_convexHull ℝ (Set.range h)).sum_mem (fun i _ => hp i) hp₁
      fun i _ => subset_convexHull ℝ _ ⟨b i, rfl⟩) hn (by simp)
  choose b' hb' using hz
  exact ⟨b', p', hp', hp₁', by simpa only [hb'] using hsum⟩

private theorem sum_products {X : Type*} {m n : ℕ} (h : X → Fin n → ℝ) (b : Fin m → X)
    (p : Fin m → ℝ) (y : Fin n → ℝ) :
    ∑ i, p i * ∑ k, h (b i) k * y k = ∑ k, (∑ i, p i • h (b i)) k * y k := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

omit [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] in
/-- **One action less for connected sets.** Let the cost be a sum of `n` products of a function of
`u` and a function of `w`. If the sets of actions are connected, for example intervals, then both
players have optimal mixtures of `n` actions.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 755. -/
theorem exists_optimal_mixtures_of_connected [ConnectedSpace U] [ConnectedSpace W] {n : ℕ}
    (hn : 0 < n) {f : U → Fin n → ℝ} {g : W → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hG : ∀ u w, G.cost u w = ∑ i, f u i * g w i) :
    ∃ (v : ℝ) (b : Fin n → U) (p : Fin n → ℝ) (a : Fin n → W) (q : Fin n → ℝ),
      ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) ∧ ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧
      (∀ w, ∑ i, p i * G.cost (b i) w ≤ v) ∧ ∀ u, v ≤ ∑ i, q i * G.cost u (a i) := by
  obtain ⟨v, b, p, a, q, ⟨hp, hp₁⟩, ⟨hq, hq₁⟩, hle, hge⟩ := G.exists_optimal_mixtures hf
    (fun w => (∑ i, g w i • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toAffineMap)
    (fun u w => by simp [hG, mul_comm]) (fun u => by
      rw [show G.cost u = fun w => ∑ i, f u i * g w i from funext (hG u)]
      fun_prop)
  obtain ⟨b', p', hp', hp₁', hb⟩ := exists_reduced hn hf b hp hp₁
  obtain ⟨a', q', hq', hq₁', ha⟩ := exists_reduced hn hg a hq hq₁
  refine ⟨v, b', p', a', q', ⟨hp', hp₁'⟩, ⟨hq', hq₁'⟩, fun w => ?_, fun u => ?_⟩
  · refine le_of_eq_of_le ?_ (hle w)
    simp only [hG, sum_products, hb]
  · refine (hge u).trans_eq ?_
    simp only [hG, mul_comm (f u _), sum_products, ha]

open MeasureTheory

omit [TopologicalSpace U] [CompactSpace U] [Nonempty U] in
/-- The law of a mixture of a few actions, and its averages. -/
private theorem exists_law [MeasurableSpace U] {n : ℕ} (b : Fin n → U) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    ∃ μ : ProbabilityMeasure U,
      (μ : Measure U) = ∑ i, ENNReal.ofReal (p i) • Measure.dirac (b i) ∧
      ∀ f : U → ℝ, Measurable f → ∫ u, f u ∂(μ : Measure U) = ∑ i, p i * f (b i) := by
  refine ⟨⟨∑ i, ENNReal.ofReal (p i) • Measure.dirac (b i), ⟨?_⟩⟩, rfl, fun f hf => ?_⟩
  · simp [← ENNReal.ofReal_sum_of_nonneg fun i _ => hp i, hp₁]
  · change ∫ u, f u ∂(∑ i, ENNReal.ofReal (p i) • Measure.dirac (b i)) = _
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
        ENNReal.toReal_ofReal (hp i), smul_eq_mul]
    · intro i _
      exact (integrable_dirac' hf.stronglyMeasurable eNorm_lt_top).smul_measure
        ENNReal.ofReal_ne_top

/-- **A saddle point with a few actions.** Under the same conditions, the game with all random
choices has a saddle point in which each player uses at most `n + 1` actions. The cost has to be
measurable and bounded.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 755. -/
theorem exists_isSaddlePoint_measureExtension [MeasurableSpace U] [MeasurableSpace W] {φ : U → E}
    (hφ : Continuous φ) (L : W → E →ᵃ[ℝ] ℝ) (hG : ∀ u w, G.cost u w = L w (φ u))
    (hW : ∀ u, Continuous (G.cost u)) (hm : Measurable (Function.uncurry G.cost)) {C : ℝ}
    (hC : ∀ u w, |G.cost u w| ≤ C) :
    ∃ (μ : ProbabilityMeasure U) (ν : ProbabilityMeasure W)
      (b : Fin (finrank ℝ E + 1) → U) (p : Fin (finrank ℝ E + 1) → ℝ)
      (a : Fin (finrank ℝ E + 1) → W) (q : Fin (finrank ℝ E + 1) → ℝ),
      G.measureExtension.IsSaddlePoint μ ν ∧
      (μ : Measure U) = ∑ i, ENNReal.ofReal (p i) • Measure.dirac (b i) ∧
      (ν : Measure W) = ∑ i, ENNReal.ofReal (q i) • Measure.dirac (a i) := by
  obtain ⟨v, b, p, a, q, ⟨hp, hp₁⟩, ⟨hq, hq₁⟩, hle, hge⟩ := exists_optimal_mixtures hφ L hG hW
  obtain ⟨μ, hμ, hμ'⟩ := exists_law b hp hp₁
  obtain ⟨ν, hν, hν'⟩ := exists_law a hq hq₁
  refine ⟨μ, ν, b, p, a, q, ((isSaddlePoint_measureExtension_iff (v := v) hm hC).2
    ⟨fun w => ?_, fun u => ?_⟩).1, hμ, hν⟩
  · exact (hμ' _ (hm.comp measurable_prodMk_right)).trans_le (hle w)
  · exact (hge u).trans_eq (hν' _ (hm.comp measurable_prodMk_left)).symm

end

end GameTheoryLib.ZeroSumGame
