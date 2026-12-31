module

public import GameTheoryLib.NormalForm.ZeroSum.SemiInfinite
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# Common points of convex sets, from a game

There are finitely many compact convex sets. If we leave out any one of them, then the others have a
common point. One player chooses a point, and the other player chooses one of the sets. The cost is
the distance between them.

- If the union of the sets is convex, then all sets have a common point. This is Berge's theorem.
- If the sets have no common point, then some point has the same positive distance to all of them.
  Each other point is at least this far away from one of the sets.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Metric

variable {ι E : Type*} [Finite ι] [Nontrivial ι]

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {S : ι → Set E}

/-- The distance to a compact convex set is convex. -/
private theorem convexOn_infDist {S X : Set E} (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : Convex ℝ S) (hX : Convex ℝ X) : ConvexOn ℝ X fun x => infDist x S := by
  refine ⟨hX, fun x _ y _ a b ha hb hab => ?_⟩
  obtain ⟨s, hs, hxs⟩ := hS.exists_infDist_eq_dist hne x
  obtain ⟨t, ht, hyt⟩ := hS.exists_infDist_eq_dist hne y
  refine (infDist_le_dist_of_mem (hconv hs ht ha hb hab)).trans ?_
  dsimp only
  rw [hxs, hyt]
  calc dist (a • x + b • y) (a • s + b • t) ≤ dist (a • x) (a • s) + dist (b • y) (b • t) :=
        dist_add_add_le _ _ _ _
    _ = a • dist x s + b • dist y t := by
      rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul,
        smul_eq_mul]

/-- **A point with the same distance to all sets.** Let the compact convex sets `S i` be inside a
compact convex set `X`. If we leave out any one of the sets, let the others have a common point.
Then some point of `X` has the same distance `v` to all of them. Each other point of `X` has at
least the distance `v` to one of them. -/
theorem exists_forall_infDist_eq (hS : ∀ i, IsCompact (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (h : ∀ i, (⋂ j, ⋂ (_ : j ≠ i), S j).Nonempty) {X : Set E} (hX : IsCompact X)
    (hX' : Convex ℝ X) (hSX : ∀ i, S i ⊆ X) :
    ∃ (v : ℝ) (x : E), x ∈ X ∧ (∀ i, infDist x (S i) = v) ∧
      ∀ y ∈ X, ∃ i, v ≤ infDist y (S i) := by
  have := Fintype.ofFinite ι
  have hne (i : ι) : (S i).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨x, hx⟩ := h j
    simp only [Set.mem_iInter] at hx
    exact ⟨x, hx i hj.symm⟩
  let G : ZeroSumGame E ι ℝ := ⟨fun x i => infDist x (S i)⟩
  let i₀ := Classical.arbitrary ι
  obtain ⟨v, x, p, hx, hv, hp⟩ := G.exists_optimal_point hX ((hne i₀).mono (hSX i₀))
    (fun i => convexOn_infDist (hS i) (hne i) (hconv i) hX')
    fun i => (continuous_infDist_pt (S i)).continuousOn.lowerSemicontinuousOn
  refine ⟨v, x, hx, fun i => (hv i).antisymm ?_, fun y hy => ?_⟩
  · by_contra! hlt
    -- The set `i` has weight zero, because all other distances cannot make up for it.
    have hpi : p.weights i = 0 := by
      by_contra hpi
      refine (hp x hx).not_gt ?_
      rw [iConvexComb_eq_univ_sum]
      calc ∑ j, p.weights j * G.cost x j < ∑ j, p.weights j * v :=
            Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j) (p.weights_nonneg j))
              ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt
                ((p.weights_nonneg i).lt_of_ne' hpi)⟩
        _ = v := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
    obtain ⟨y, hy⟩ := h i
    simp only [Set.mem_iInter] at hy
    obtain ⟨j, hj⟩ := exists_ne i
    have hle := hp y (hSX j (hy j hj))
    rw [iConvexComb_eq_univ_sum, Finset.sum_eq_zero fun k _ => ?_] at hle
    · exact (hlt.trans_le hle).not_ge infDist_nonneg
    · by_cases hk : k = i
      · rw [hk, hpi, zero_mul]
      · rw [show G.cost y k = 0 from infDist_zero_of_mem (hy k hk), mul_zero]
  · by_contra! hall
    refine (hp y hy).not_gt ?_
    obtain ⟨j, hj⟩ := Finite.exists_max (G.cost y)
    refine lt_of_le_of_lt ?_ (hall j)
    rw [← iConvexComb_const p (infDist y (S j))]
    exact iConvexComb_mono fun k _ => hj k

/-- **Berge's intersection theorem.** Let the sets `S i` be compact and convex, and let their union
be convex. If we leave out any one of them, let the others have a common point. Then all sets have a
common point.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 747. -/
theorem nonempty_iInter_of_convex_iUnion (hS : ∀ i, IsCompact (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (h : ∀ i, (⋂ j, ⋂ (_ : j ≠ i), S j).Nonempty)
    (hunion : Convex ℝ (⋃ i, S i)) : (⋂ i, S i).Nonempty := by
  obtain ⟨v, x, hx, hv, -⟩ := exists_forall_infDist_eq hS hconv h (isCompact_iUnion hS) hunion
    (Set.subset_iUnion S)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  have hv0 : v = 0 := by rw [← hv i, infDist_zero_of_mem hi]
  refine ⟨x, Set.mem_iInter.2 fun j => ?_⟩
  obtain ⟨k, hk⟩ := exists_ne j
  obtain ⟨y, hy⟩ := h k
  simp only [Set.mem_iInter] at hy
  exact ((hS j).isClosed.mem_iff_infDist_zero ⟨y, hy j hk.symm⟩).2 ((hv j).trans hv0)

end Normed

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {S : ι → Set E}

/-- **The smallest sphere that touches all sets.** Let the sets `S i` be compact and convex in a
Hilbert space, without a common point. If we leave out any one of them, let the others have a common
point. Then there is exactly one `v > 0` with these properties: some point has the distance `v` to
all sets, and each point has at least the distance `v` to one of the sets.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 748. -/
theorem existsUnique_infDist_eq (hS : ∀ i, IsCompact (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (h : ∀ i, (⋂ j, ⋂ (_ : j ≠ i), S j).Nonempty) (hempty : ⋂ i, S i = ∅) :
    ∃! v : ℝ, 0 < v ∧ (∃ x, ∀ i, infDist x (S i) = v) ∧ ∀ y, ∃ i, v ≤ infDist y (S i) := by
  let X := closure (convexHull ℝ (⋃ i, S i))
  have hXc : Convex ℝ X := (convex_convexHull ℝ _).closure
  have hX : IsCompact X := isCompact_iff_totallyBounded_isComplete.2
    ⟨(isCompact_iUnion hS).totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩
  have hSX (i : ι) : S i ⊆ X :=
    (Set.subset_iUnion S i).trans ((subset_convexHull ℝ _).trans subset_closure)
  have hne (i : ι) : (S i).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨x, hx⟩ := h j
    simp only [Set.mem_iInter] at hx
    exact ⟨x, hx i hj.symm⟩
  obtain ⟨v, x, -, hv, hmin⟩ := exists_forall_infDist_eq hS hconv h hX hXc hSX
  have hall (y : E) : ∃ i, v ≤ infDist y (S i) := by
    -- The nearest point of `X` is not farther away from any of the sets.
    obtain ⟨z, hz, hyz⟩ := exists_norm_eq_iInf_of_complete_convex
      ((hne (Classical.arbitrary ι)).mono (hSX _)) hX.isComplete hXc y
    rw [norm_eq_iInf_iff_real_inner_le_zero hXc hz] at hyz
    obtain ⟨i, hi⟩ := hmin z hz
    refine ⟨i, hi.trans ((le_infDist (hne i)).2 fun s hs => (infDist_le_dist_of_mem hs).trans ?_)⟩
    have h1 := hyz s (hSX i hs)
    have h2 := norm_sub_sq_real (y - z) (s - z)
    rw [sub_sub_sub_cancel_right] at h2
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev z s]
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖y - z‖]) (norm_nonneg _)
  refine ⟨v, ⟨?_, ⟨x, hv⟩, hall⟩, ?_⟩
  · let i₀ := Classical.arbitrary ι
    refine (hv i₀ ▸ infDist_nonneg).lt_of_ne' fun h0 => ?_
    have : x ∈ ⋂ i, S i := Set.mem_iInter.2 fun i =>
      ((hS i).isClosed.mem_iff_infDist_zero (hne i)).2 ((hv i).trans h0)
    rw [hempty] at this
    exact this
  · rintro w ⟨-, ⟨x', hx'⟩, hw⟩
    obtain ⟨i, hi⟩ := hw x
    obtain ⟨j, hj⟩ := hall x'
    exact (hi.trans_eq (hv i)).antisymm (hj.trans_eq (hx' j))

end

end GameTheoryLib
