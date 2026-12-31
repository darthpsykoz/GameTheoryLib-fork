module

public import GameTheoryLib.Coalitional.Nakamura
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Votes in a space

The options are the points of a space. For example, a budget has one coordinate for each purpose.
Each voter has an ideal point and likes an option better if it is closer to this point. An option is
stable if no other option defeats it.

An option is stable if and only if it is in the convex hull of the ideal points of each winning
coalition. In other words, no winning coalition lies strictly on one side of a hyperplane through
the option.

If two complementary coalitions never lose at the same time, then there is at most one stable
option, and it is the ideal point of some voter. So a stable option is an exception.

There is always a stable option if there are few dimensions: in dimension `d`, this holds for all
ideal points if and only if the Nakamura number is larger than `d + 1`. If `n` members vote and `q`
votes are needed, then the condition is `(d + 1) * (n - q) < n`.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open scoped InnerProductSpace

variable {N E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Voter `i` has the ideal point `v i`. An option is better if it is closer to this point.

Reference: Straffin, *Power and stability in politics*, in *Handbook of Game Theory* 2 (1994),
§6. -/
@[expose]
def spatialValue (v : N → E) (i : N) (x : E) : ℝ := -dist x (v i)

/-- To move by `u` brings an option closer to `z` if and only if `u` points towards `z` and is not
too long. -/
theorem dist_add_lt_dist_iff (x u z : E) :
    dist (x + u) z < dist x z ↔ ‖u‖ ^ 2 < 2 * ⟪u, z - x⟫_ℝ := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_comm x, dist_eq_norm z,
    show x + u - z = u - (z - x) by abel, norm_sub_sq_real]
  constructor <;> intro h <;> linarith

variable [Zero K] [One K] {G : CoalitionalGame N K} {v : N → E}

/-- An option is stable if no option defeats it. These options are the core of the vote.

Reference: Straffin, *Power and stability in politics*, in *Handbook of Game Theory* 2 (1994),
§6. -/
@[expose]
def IsStableOption (G : CoalitionalGame N K) (v : N → E) (x : E) : Prop :=
  ∀ y, ¬ G.Defeats (spatialValue v) y x

/-- An option is defeated if and only if the ideal points of some winning coalition lie strictly on
one side of a hyperplane through it.

Reference: Straffin, *Power and stability in politics*, in *Handbook of Game Theory* 2 (1994),
Theorem 6.1a, for majorities in the plane. -/
theorem exists_defeats_iff {x : E} : (∃ y, G.Defeats (spatialValue v) y x) ↔
    ∃ S, G.worth S = 1 ∧ ∃ u : E, ∀ i ∈ S, 0 < ⟪u, v i - x⟫_ℝ := by
  constructor
  · rintro ⟨y, S, hS, h⟩
    refine ⟨S, hS, y - x, fun i hi => ?_⟩
    have := h i hi
    rw [spatialValue, spatialValue, neg_lt_neg_iff, ← add_sub_cancel x y,
      dist_add_lt_dist_iff] at this
    nlinarith [sq_nonneg ‖y - x‖]
  · rintro ⟨S, hS, u, hu⟩
    obtain ⟨c, hc, hcu⟩ : ∃ c > 0, ∀ i ∈ S, c * ‖u‖ ^ 2 < 2 * ⟪u, v i - x⟫_ℝ := by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun i => ⟪u, v i - x⟫_ℝ) hne
      refine ⟨⟪u, v j - x⟫_ℝ / (‖u‖ ^ 2 + 1), div_pos (hu j hj) (by positivity), fun i hi => ?_⟩
      have h₁ : ⟪u, v j - x⟫_ℝ / (‖u‖ ^ 2 + 1) * ‖u‖ ^ 2 ≤ ⟪u, v j - x⟫_ℝ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hu j hj]
      linarith [hmin i hi, hu j hj]
    refine ⟨x + c • u, S, hS, fun i hi => ?_⟩
    rw [spatialValue, spatialValue, neg_lt_neg_iff, dist_add_lt_dist_iff, norm_smul,
      real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [hcu i hi]

/-- **Stable options.** An option is stable if and only if it is in the convex hull of the ideal
points of each winning coalition. -/
theorem isStableOption_iff [CompleteSpace E] {x : E} :
    G.IsStableOption v x ↔ ∀ S, G.worth S = 1 → x ∈ convexHull ℝ (v '' S) := by
  rw [IsStableOption, ← not_exists, exists_defeats_iff]
  push Not
  refine forall₂_congr fun S hS => ⟨fun h => ?_, fun hx u => ?_⟩
  · by_contra hx
    obtain ⟨f, c, hf, hc⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (v '' S))
      ((S.finite_toSet.image v).isClosed_convexHull ℝ) hx
    obtain ⟨i, hi, hle⟩ := h ((InnerProductSpace.toDual ℝ E).symm f)
    rw [InnerProductSpace.toDual_symm_apply, map_sub] at hle
    linarith [hc _ (subset_convexHull ℝ _ (Set.mem_image_of_mem v hi))]
  · by_contra! hu
    have hsub : convexHull ℝ (v '' S) ⊆ {z | ⟪u, x⟫_ℝ < ⟪u, z⟫_ℝ} := by
      refine convexHull_min ?_ (convex_halfSpace_gt (innerSL ℝ u).isLinear _)
      rintro _ ⟨i, hi, rfl⟩
      have := hu i hi
      rw [inner_sub_right] at this
      simpa using this
    exact lt_irrefl ⟪u, x⟫_ℝ (hsub hx)

/-- If a coalition or its complement always wins, then there is at most one stable option.

Reference: Straffin, *Power and stability in politics*, in *Handbook of Game Theory* 2 (1994),
Theorem 6.1a. -/
theorem IsStableOption.eq [Fintype N] [DecidableEq N]
    (hG : ∀ S, G.worth S = 1 ∨ G.worth Sᶜ = 1) {x y : E} (hx : G.IsStableOption v x)
    (hy : G.IsStableOption v y) : x = y := by
  classical
  by_contra hne
  have hpos : 0 < ‖y - x‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    positivity
  rcases hG ({i | ‖y - x‖ ^ 2 < 2 * ⟪y - x, v i - x⟫_ℝ} : Finset N) with h | h
  · refine hx (x + (y - x)) ⟨_, h, fun i hi => ?_⟩
    rw [spatialValue, spatialValue, neg_lt_neg_iff, dist_add_lt_dist_iff]
    simpa using hi
  · refine not_exists.2 hy (exists_defeats_iff.2 ⟨_, h, x - y, fun i hi => ?_⟩)
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have h₁ : ⟪x - y, v i - y⟫_ℝ = ‖y - x‖ ^ 2 - ⟪y - x, v i - x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right, ← neg_sub y x, inner_neg_left,
        ← inner_neg_right]
      congr 1
      abel
    linarith

/-- If a coalition or its complement always wins, then a stable option is the ideal point of some
voter.

Reference: Straffin, *Power and stability in politics*, in *Handbook of Game Theory* 2 (1994),
Theorem 6.1a. -/
theorem IsStableOption.exists_eq [Fintype N] [DecidableEq N]
    (hG : ∀ S, G.worth S = 1 ∨ G.worth Sᶜ = 1) {x : E} (hx : G.IsStableOption v x) :
    ∃ i, v i = x := by
  classical
  by_contra! hne
  obtain ⟨u, hu⟩ : ∃ u : E, ∀ i, ⟪u, v i - x⟫_ℝ ≠ 0 := by
    obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun i => (ℝ ∙ (v i - x))ᗮ) fun i h => by
        rw [Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot] at h
        exact hne i (sub_eq_zero.1 h)
    exact ⟨u, fun i h => hu i (Submodule.mem_orthogonal_singleton_iff_inner_left.2 h)⟩
  have hx := not_exists.2 hx
  rcases hG ({i | 0 < ⟪u, v i - x⟫_ℝ} : Finset N) with h | h
  · exact hx (exists_defeats_iff.2 ⟨_, h, u, fun i hi => by simpa using hi⟩)
  · refine hx (exists_defeats_iff.2 ⟨_, h, -u, fun i hi => ?_⟩)
    have : ⟪u, v i - x⟫_ℝ ≤ 0 := by simpa using hi
    rw [inner_neg_left]
    exact neg_pos.2 (lt_of_le_of_ne this (hu i))

section Dimension

variable [FiniteDimensional ℝ E]

/-- **Few dimensions are safe.** If the Nakamura number is larger than the dimension plus one, then
there is always a stable option. -/
theorem exists_isStableOption [Finite N]
    (h : ((Module.finrank ℝ E + 1 : ℕ) : ℕ∞) < G.nakamuraNumber) (v : N → E) :
    ∃ x, G.IsStableOption v x := by
  classical
  have := Fintype.ofFinite N
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨x, hx⟩ := Convex.helly_theorem' (𝕜 := ℝ)
    (F := fun S : Finset N => convexHull ℝ (v '' S)) (s := {S | G.worth S = 1})
    (fun S _ => convex_convexHull ℝ _) fun 𝒯 h𝒯 hcard => by
      obtain ⟨i, hi⟩ : ∃ i, ∀ T ∈ 𝒯, i ∈ T := by
        by_contra! hno
        refine h.not_ge ((nakamuraNumber_le (fun T hT => ?_) hno).trans (Nat.cast_le.2 hcard))
        simpa using h𝒯 hT
      exact ⟨v i, Set.mem_iInter₂.2 fun T hT =>
        subset_convexHull ℝ _ (Set.mem_image_of_mem v (hi T hT))⟩
  refine ⟨x, isStableOption_iff.2 fun S hS => ?_⟩
  exact Set.mem_iInter₂.1 hx S (by simpa using hS)

/-- **Many dimensions are not safe.** If the Nakamura number is at most the dimension plus one, then
for some ideal points there is no stable option. -/
theorem exists_forall_not_isStableOption [Nonempty N]
    (h : G.nakamuraNumber ≤ ((Module.finrank ℝ E + 1 : ℕ) : ℕ∞)) :
    ∃ v : N → E, ∀ x, ¬ G.IsStableOption v x := by
  classical
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨𝒯, hcard, hwin, hno⟩ := exists_of_nakamuraNumber_le h
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin (Module.finrank ℝ E + 1)) (k := ℝ) (P := E) (by simp)
  obtain ⟨e⟩ : Nonempty (𝒯 ↪ Fin (Module.finrank ℝ E + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  choose T hT hiT using hno
  -- Each voter lives at the corner that belongs to a coalition without this voter.
  refine ⟨fun i => b (e ⟨T i, hT i⟩), fun x hx => ?_⟩
  rw [isStableOption_iff] at hx
  have key (S : Finset N) (hS : G.worth S = 1) (j) (hj : ∀ i ∈ S, e ⟨T i, hT i⟩ ≠ j) :
      b.coord j x = 0 := by
    have hsub : convexHull ℝ ((fun i => b (e ⟨T i, hT i⟩)) '' S) ⊆ b.coord j ⁻¹' {0} := by
      refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage (b.coord j))
      rintro _ ⟨i, hi, rfl⟩
      simp [b.coord_apply, (hj i hi).symm]
    exact hsub (hx S hS)
  have hzero (j) : b.coord j x = 0 := by
    by_cases hj : ∃ S, e S = j
    · obtain ⟨⟨S, hS⟩, rfl⟩ := hj
      refine key S (hwin S hS) _ fun i hi h => hiT i ?_
      have hTS : T i = S := congrArg Subtype.val (e.injective h)
      rwa [hTS]
    · exact key _ (hwin _ (hT (Classical.arbitrary N))) j fun i _ h => hj ⟨_, h⟩
  have := b.sum_coord_apply_eq_one x
  simp [hzero] at this

/-- **The dimension and the Nakamura number.** There is a stable option for all ideal points if and
only if the Nakamura number is larger than the dimension plus one. -/
theorem forall_exists_isStableOption_iff [Finite N] [Nonempty N] :
    (∀ v : N → E, ∃ x, G.IsStableOption v x) ↔
      ((Module.finrank ℝ E + 1 : ℕ) : ℕ∞) < G.nakamuraNumber := by
  refine ⟨fun h => ?_, exists_isStableOption⟩
  by_contra hle
  obtain ⟨v, hv⟩ := exists_forall_not_isStableOption (E := E) (not_lt.1 hle)
  obtain ⟨x, hx⟩ := h v
  exact hv x hx

/-- **Votes with a quota.** Let `n` members vote, and let `q` votes be needed. In dimension `d`,
there is a stable option for all ideal points if and only if `(d + 1) * (n - q) < n`. -/
theorem forall_exists_isStableOption_majorityGame_iff [Fintype N] {q : ℕ} (hq : 0 < q)
    (hn : q ≤ Fintype.card N) :
    (∀ v : N → E, ∃ x, (majorityGame q hq fun _ : N => 1).IsStableOption v x) ↔
      (Module.finrank ℝ E + 1) * (Fintype.card N - q) < Fintype.card N := by
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  have h₁ := forall_exists_not_defeats_majorityGame_iff hq hn
    (A := Fin (Module.finrank ℝ E + 1))
  rw [forall_exists_not_defeats_iff, Fintype.card_fin] at h₁
  rw [forall_exists_isStableOption_iff, h₁]

end Dimension

end

end GameTheoryLib.CoalitionalGame
