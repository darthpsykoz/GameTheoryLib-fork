module

public import GameTheoryLib.NormalForm.ZeroSum.MixedStrategy
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Basic

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Games in which only one player has finitely many actions

The maximizer has `m` actions, and the minimizer can have infinitely many. For example, the
maximizer chooses one of `m` states of a channel, and the minimizer chooses a signal. Then only the
vectors of the `m` costs matter.

- If the costs are bounded below, then the game has a value. The maximizer has an optimal random
  choice, and the minimizer can come arbitrarily close.
- If the convex hull of the cost vectors is closed, then the minimizer also has an optimal random
  choice, and it uses at most `m` actions.
- If the set of the cost vectors is closed and convex, then the minimizer needs no random choice.
  The same is true for convex costs on a compact convex set.
-/

namespace GameTheoryLib.ZeroSumGame

public section

open Convexity MathlibExtras

variable {Y I : Type*} [Finite I] {G : ZeroSumGame Y I ℝ}

/-- **Weights for a convex set.** If each vector in a convex set has some coordinate that is at
least `v`, then some weighted average of the coordinates is at least `v` for all these vectors. -/
theorem exists_forall_le_iConvexComb [Nonempty I] {T : Set (I → ℝ)} (hT : Convex ℝ T) {v : ℝ}
    (h : ∀ t ∈ T, ∃ i, v ≤ t i) : ∃ p : StdSimplex ℝ I, ∀ t ∈ T, v ≤ p.iConvexComb t := by
  classical
  have := Fintype.ofFinite I
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨.single (Classical.arbitrary I), by simp⟩
  let B : Set (I → ℝ) := Set.univ.pi fun _ => Set.Iio v
  have hB : Convex ℝ B := convex_pi fun _ _ => convex_Iio v
  have hBo : IsOpen B := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio
  have hdisj : Disjoint B T := Set.disjoint_left.2 fun t ht ht' => by
    obtain ⟨i, hi⟩ := h t ht'
    exact (ht i (Set.mem_univ i)).not_ge hi
  obtain ⟨f, r, hf, hf'⟩ := geometric_hahn_banach_open hB hBo hT hdisj
  let c : I → ℝ := fun i => f (Pi.single i 1)
  have hfc (x : I → ℝ) : f x = ∑ i, x i * c i := by
    have := f.toLinearMap.pi_apply_eq_sum_univ x
    simp only [smul_eq_mul] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    have hi : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    simp only [c, ← hi]
    rfl
  have hconst (δ : ℝ) (hδ : 0 < δ) : (v - δ) * ∑ i, c i < r := by
    have := hf (fun _ => v - δ) fun i _ => by simpa using hδ
    rwa [hfc, ← Finset.mul_sum] at this
  have hc (i : I) : 0 ≤ c i := by
    by_contra! hneg
    let s := (|r| + |(v - 1) * ∑ i, c i|) / -c i
    have hs : 0 ≤ s := div_nonneg (by positivity) (by linarith)
    have := hf (fun j => v - 1 - s * if j = i then 1 else 0) fun j _ => by
      rw [Set.mem_Iio]
      beta_reduce
      split_ifs <;> linarith
    rw [hfc] at this
    simp only [sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum] at this
    have hsc : s * c i = -(|r| + |(v - 1) * ∑ i, c i|) := by
      simp only [s]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    have h1 := neg_abs_le ((v - 1) * ∑ i, c i)
    have h2 := le_abs_self r
    simp only [sub_mul] at h1 hsc
    linarith
  have hsum : 0 < ∑ i, c i := by
    refine (Finset.sum_nonneg fun i _ => hc i).lt_of_ne' fun h0 => ?_
    have hzero i : c i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i).1 h0 i (Finset.mem_univ i)
    have h1 := hconst 1 one_pos
    have h2 := hf' t₀ ht₀
    simp only [hfc, hzero, mul_zero, Finset.sum_const_zero] at h1 h2
    linarith
  have hr : v * ∑ i, c i ≤ r := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hconst (ε / ∑ i, c i) (div_pos hε hsum)
    rw [sub_mul, div_mul_cancel₀ _ hsum.ne'] at this
    linarith
  refine ⟨⟨Finsupp.equivFunOnFinite.symm fun i => c i / ∑ i, c i, fun i =>
    div_nonneg (hc i) hsum.le, ?_⟩, fun t ht => ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← Finset.sum_div, div_self hsum.ne']
  · rw [iConvexComb_eq_univ_sum]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    have h1 := hr.trans (hf' t ht)
    rw [hfc] at h1
    calc v ≤ (∑ i, t i * c i) / ∑ i, c i := (le_div_iff₀ hsum).2 h1
      _ = ∑ i, c i / (∑ i, c i) * t i := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

omit [Finite I] in
/-- The costs of a random action are in the convex hull of the cost vectors. -/
private theorem iConvexComb_mem_convexHull (q : MixedStrategy Y) :
    (fun i => q.iConvexComb fun y => G.cost y i) ∈ convexHull ℝ (Set.range G.cost) := by
  have h : (fun i => q.iConvexComb fun y => G.cost y i) =
      ∑ y ∈ q.weights.support, q.weights y • G.cost y := by
    ext i
    simp [Finsupp.sum, Finset.sum_apply]
  rw [h]
  exact (convex_convexHull ℝ _).sum_mem (fun y _ => q.weights_nonneg y) q.total
    fun y _ => subset_convexHull ℝ _ ⟨y, rfl⟩

omit [Finite I] in
/-- Finitely many actions with given weights are a random action. -/
private theorem exists_mixture {κ : Type*} [Fintype κ] (y : κ → Y) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw' : ∑ k, w k = 1) : ∃ q : MixedStrategy Y, q.weights.support.card ≤ Fintype.card κ ∧
      ∀ i, (q.iConvexComb fun y => G.cost y i) = ∑ k, w k * G.cost (y k) i := by
  classical
  let p : StdSimplex ℝ κ := ⟨Finsupp.equivFunOnFinite.symm w, hw, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hw'⟩
  refine ⟨p.map y, ?_, fun i => ?_⟩
  · calc (p.map y).weights.support.card ≤ (p.weights.support.image y).card :=
          Finset.card_le_card Finsupp.mapDomain_support
      _ ≤ p.weights.support.card := Finset.card_image_le
      _ ≤ Fintype.card κ := Finset.card_le_univ _
  · rw [iConvexComb_map, iConvexComb_eq_univ_sum]
    rfl

omit [Finite I] in
/-- Each point of the convex hull of the cost vectors is the cost vector of a random action. -/
private theorem exists_mixture_of_mem {t : I → ℝ} (ht : t ∈ convexHull ℝ (Set.range G.cost)) :
    ∃ q : MixedStrategy Y, ∀ i, (q.iConvexComb fun y => G.cost y i) = t i := by
  obtain ⟨κ, _, z, w, hz, -, hw, hw', rfl⟩ := eq_pos_convex_span_of_mem_convexHull ht
  choose y hy using fun k => hz ⟨k, rfl⟩
  obtain ⟨q, -, hq⟩ := exists_mixture (G := G) y (fun k => (hw k).le) hw'
  exact ⟨q, fun i => by rw [hq]; simp [hy]⟩

/-- **The value of a game with finitely many actions on one side.** Let the maximizer have finitely
many actions, and let the costs be bounded below for one of them. Then the game has a value `v`. The
maximizer has an optimal random choice, and the minimizer has a random choice that costs at most
`v + ε`, for each `ε > 0`.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 747
(Blackwell and Girshick). -/
theorem exists_value_of_bddBelow [Nonempty Y] {i₀ : I}
    (hb : BddBelow (Set.range fun y => G.cost y i₀)) :
    ∃ (v : ℝ) (p : MixedStrategy I), (∀ q, v ≤ G.expectedCost q p) ∧
      ∀ ε > 0, ∃ q, ∀ p', G.expectedCost q p' ≤ v + ε := by
  have : Nonempty I := ⟨i₀⟩
  let T := convexHull ℝ (Set.range G.cost)
  let V : Set ℝ := {r | ∃ t ∈ T, ∀ i, t i ≤ r}
  obtain ⟨b, hb⟩ := hb
  have hT (t : I → ℝ) (ht : t ∈ T) : b ≤ t i₀ := by
    refine convexHull_min (t := {t : I → ℝ | b ≤ t i₀}) ?_ ?_ ht
    · rintro _ ⟨y, rfl⟩
      exact hb ⟨y, rfl⟩
    · exact convex_halfSpace_ge (LinearMap.proj i₀ : (I → ℝ) →ₗ[ℝ] ℝ).isLinear b
  have hV : BddBelow V := ⟨b, fun r ⟨t, ht, hr⟩ => (hT t ht).trans (hr i₀)⟩
  have hVn : V.Nonempty := by
    let y₀ := Classical.arbitrary Y
    obtain ⟨M, hM⟩ := (Set.finite_range (G.cost y₀)).bddAbove
    exact ⟨M, _, subset_convexHull ℝ _ ⟨y₀, rfl⟩, fun i => hM ⟨i, rfl⟩⟩
  obtain ⟨p, hp⟩ := exists_forall_le_iConvexComb (convex_convexHull ℝ (Set.range G.cost))
    (v := sInf V) fun t ht => by
      obtain ⟨i, hi⟩ := Finite.exists_max t
      exact ⟨i, csInf_le hV ⟨t, ht, hi⟩⟩
  refine ⟨sInf V, p, fun q => ?_, fun ε hε => ?_⟩
  · rw [expectedCost_eq_iConvexComb_right]
    exact hp _ (iConvexComb_mem_convexHull q)
  · obtain ⟨r, ⟨t, ht, hr⟩, hrε⟩ := exists_lt_of_csInf_lt hVn (lt_add_of_pos_right (sInf V) hε)
    obtain ⟨q, hq⟩ := exists_mixture_of_mem ht
    refine ⟨q, fun p' => ?_⟩
    rw [expectedCost_eq_iConvexComb_right, ← iConvexComb_const p' (sInf V + ε)]
    exact iConvexComb_mono fun i _ => by
      rw [hq]
      exact (hr i).trans hrε.le

/-- **At most as many random actions as the other player has.** Let the maximizer have `m` actions,
let the costs be bounded below, and let the convex hull of the cost vectors be closed. Then the game
has a saddle point in random choices, and the minimizer uses at most `m` actions.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 747
(Blackwell and Girshick). -/
theorem exists_isSaddlePoint_card_support_le {I : Type*} [Fintype I] {G : ZeroSumGame Y I ℝ}
    [Nonempty Y] [Nonempty I]
    (hb : ∀ i, BddBelow (Set.range fun y => G.cost y i))
    (hclosed : IsClosed (convexHull ℝ (Set.range G.cost))) :
    ∃ q p, G.mixedExtension.IsSaddlePoint q p ∧ q.weights.support.card ≤ Fintype.card I := by
  classical
  obtain ⟨v, p, hp, hv⟩ := exists_value_of_bddBelow (hb (Classical.arbitrary I))
  choose b hb using hb
  let T := convexHull ℝ (Set.range G.cost)
  have hT (t : I → ℝ) (ht : t ∈ T) (i : I) : b i ≤ t i := by
    refine convexHull_min (t := {t : I → ℝ | b i ≤ t i}) ?_ ?_ ht
    · rintro _ ⟨y, rfl⟩
      exact hb i ⟨y, rfl⟩
    · exact convex_halfSpace_ge (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ).isLinear (b i)
  have hnear (ε : ℝ) (hε : 0 < ε) : ∃ t ∈ T, ∀ i, t i ≤ v + ε := by
    obtain ⟨q, hq⟩ := hv ε hε
    refine ⟨_, iConvexComb_mem_convexHull q, fun i => ?_⟩
    simpa [expectedCost_eq_iConvexComb_right] using hq (.single i)
  -- The best cost vector exists because the good ones form a compact set.
  obtain ⟨t, ht, htv⟩ : ∃ t ∈ T, ∀ i, t i ≤ v := by
    let K : Set (I → ℝ) := T ∩ Set.univ.pi fun i => Set.Icc (b i) (v + 1)
    have hK : IsCompact K := (isCompact_univ_pi fun i => isCompact_Icc).inter_left hclosed
    obtain ⟨t₁, ht₁, ht₁'⟩ := hnear 1 one_pos
    obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn
      ⟨t₁, ht₁, fun i _ => ⟨hT t₁ ht₁ i, ht₁' i⟩⟩
      (f := fun t => Finset.univ.sup' Finset.univ_nonempty t)
      (Continuous.finset_sup'_apply _ fun i _ => continuous_apply i).continuousOn
    refine ⟨t, ht.1, fun i => le_of_forall_pos_le_add fun ε hε => ?_⟩
    obtain ⟨s, hs, hs'⟩ := hnear (min ε 1) (lt_min hε one_pos)
    have hsK : s ∈ K := ⟨hs, fun i _ => ⟨hT s hs i, (hs' i).trans (by
      gcongr
      exact min_le_right _ _)⟩⟩
    calc t i ≤ Finset.univ.sup' Finset.univ_nonempty t := Finset.le_sup' t (Finset.mem_univ i)
      _ ≤ Finset.univ.sup' Finset.univ_nonempty s := hmin hsK
      _ ≤ v + ε := Finset.sup'_le _ _ fun i _ => (hs' i).trans (by
        gcongr
        exact min_le_left _ _)
  obtain ⟨κ, _, z, w, hz, hind, hw, hw', hwt⟩ := eq_pos_convex_span_of_mem_convexHull ht
  choose y hy using fun k => hz ⟨k, rfl⟩
  obtain ⟨q, hq, hq'⟩ := exists_mixture (G := G) y (fun k => (hw k).le) hw'
  have hqt (i : I) : (q.iConvexComb fun y => G.cost y i) = t i := by
    rw [hq', ← hwt]
    simp [hy]
  -- All vectors with a positive weight are on one hyperplane.
  let f : (I → ℝ) →ₗ[ℝ] ℝ := ∑ i, p.weights i • LinearMap.proj i
  have hf (x : I → ℝ) : f x = p.iConvexComb x := by
    rw [iConvexComb_eq_univ_sum]
    simp [f]
  have hfz (k : κ) : v ≤ f (z k) := by
    have := hp (.single (y k))
    rwa [expectedCost_eq_iConvexComb_right, ← hf, show
      (fun i => (StdSimplex.single (y k)).iConvexComb fun y => G.cost y i) = z k by
        ext i
        simp [hy]] at this
  have hfz' (k : κ) : f (z k) = v := by
    have hft : f t ≤ v := by
      rw [hf, ← iConvexComb_const p v]
      exact iConvexComb_mono fun i _ => htv i
    rw [← hwt, map_sum] at hft
    simp only [map_smul, smul_eq_mul] at hft
    have hsum : ∑ k, w k * (f (z k) - v) ≤ 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw', one_mul]
      linarith
    have hnn (k : κ) (_ : k ∈ Finset.univ) : 0 ≤ w k * (f (z k) - v) :=
      mul_nonneg (hw k).le (sub_nonneg.2 (hfz k))
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (hsum.antisymm (Finset.sum_nonneg hnn)) k (Finset.mem_univ k)
    linarith [(mul_eq_zero.1 h0).resolve_left (hw k).ne']
  refine ⟨q, p, fun q' p' => ?_, hq.trans ?_⟩
  · refine le_trans (b := v) ?_ (hp q')
    rw [mixedExtension_cost, expectedCost_eq_iConvexComb_right, ← iConvexComb_const p' v]
    exact iConvexComb_mono fun i _ => (hqt i).trans_le (htv i)
  · have : Nonempty κ := by
      by_contra hκ
      rw [not_nonempty_iff] at hκ
      simp at hw'
    have hle : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker f := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
      simp [hfz']
    have hker : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.2 fun htop => by
      have h1 : f (fun _ => 1) = 1 := by
        rw [hf]
        exact iConvexComb_const p 1
      rw [LinearMap.ker_eq_top.1 htop] at h1
      simp at h1
    have h1 := hind.finrank_vectorSpan_add_one
    have h2 := Submodule.finrank_mono hle
    have h3 := Submodule.finrank_lt hker.ne
    rw [Module.finrank_fintype_fun_eq_card] at h3
    omega

/-- **No random choice is necessary.** Let the maximizer have finitely many actions, let the costs
be bounded below, and let the set of the cost vectors be closed and convex. Then the minimizer has
an optimal action.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 747
(Blackwell and Girshick). -/
theorem exists_isSaddlePoint_single [Nonempty Y] [Nonempty I]
    (hb : ∀ i, BddBelow (Set.range fun y => G.cost y i)) (hclosed : IsClosed (Set.range G.cost))
    (hconv : Convex ℝ (Set.range G.cost)) :
    ∃ y p, G.mixedExtension.IsSaddlePoint (.single y) p := by
  have := Fintype.ofFinite I
  obtain ⟨q, p, h, -⟩ := exists_isSaddlePoint_card_support_le hb (by rwa [hconv.convexHull_eq])
  obtain ⟨y, hy⟩ := hconv.convexHull_eq ▸ iConvexComb_mem_convexHull (G := G) q
  refine ⟨y, p, fun q' p' => ?_⟩
  have := h q' p'
  rw [mixedExtension_cost, expectedCost_eq_iConvexComb_right] at this ⊢
  simpa only [iConvexComb_single, hy] using this

/-- **Convex costs and finitely many actions of the maximizer.** Let the minimizer choose a point of
a compact convex set, and let the costs be convex and lower semicontinuous. Then the minimizer has
an optimal point `x`, and the maximizer has an optimal random choice `p`. The space can have
infinitely many dimensions. -/
theorem exists_optimal_point {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [Nonempty I] {G : ZeroSumGame E I ℝ} {X : Set E} (hX : IsCompact X) (hne : X.Nonempty)
    (hconv : ∀ i, ConvexOn ℝ X fun x => G.cost x i)
    (hcont : ∀ i, LowerSemicontinuousOn (fun x => G.cost x i) X) :
    ∃ (v : ℝ) (x : E) (p : MixedStrategy I), x ∈ X ∧ (∀ i, G.cost x i ≤ v) ∧
      ∀ y ∈ X, v ≤ p.iConvexComb (G.cost y) := by
  have hbdd (x : E) : BddAbove (Set.range (G.cost x)) := (Set.finite_range _).bddAbove
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hX
    (f := fun x => ⨆ i, G.cost x i) (lowerSemicontinuousOn_ciSup (fun x _ => hbdd x) hcont)
  obtain ⟨p, hp⟩ := exists_forall_le_iConvexComb (T := {t | ∃ y ∈ X, ∀ i, G.cost y i ≤ t i})
    (v := ⨆ i, G.cost x i) (by
      rintro s ⟨y, hy, hs⟩ t ⟨z, hz, ht⟩ a b ha hb hab
      refine ⟨a • y + b • z, (hconv (Classical.arbitrary I)).1 hy hz ha hb hab, fun i => ?_⟩
      refine ((hconv i).2 hy hz ha hb hab).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (hs i) ha) (mul_le_mul_of_nonneg_left (ht i) hb))
    (by
      rintro t ⟨y, hy, ht⟩
      obtain ⟨i, hi⟩ := Finite.exists_max (G.cost y)
      exact ⟨i, (hmin hy).trans ((ciSup_le hi).trans (ht i))⟩)
  exact ⟨_, x, p, hx, fun i => le_ciSup (hbdd x) i, fun y hy => hp _ ⟨y, hy, fun _ => le_rfl⟩⟩

end

end GameTheoryLib.ZeroSumGame
