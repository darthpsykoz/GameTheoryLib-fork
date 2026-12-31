module

public import GameTheoryLib.NormalForm.ZeroSum.FewActions
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# One antenna for all users

An antenna has to reach all users in a compact set, and its range should be as small as possible.
Think of a game: one player chooses the place of the antenna, and the other one chooses a user far
away from it. In dimension `n`, a random choice between `n + 1` users is optimal. So these `n + 1`
users already need the same range as all users together. In the plane, three users are enough.
-/

namespace GameTheoryLib.Examples.OneAntenna

public section

open Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cost is the distance between the antenna and the user. -/
@[expose]
def game (K : Set E) : ZeroSumGame E K ℝ where
  cost u w := dist u w

/-- There is a best place `z` for the antenna with the range `r`. Some `n + 1` users need the same
range, wherever the antenna is. -/
theorem exists_place [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ (z : E) (r : ℝ) (a : Fin (finrank ℝ E + 1) → K), K ⊆ closedBall z r ∧
      ∀ z' r', (∀ i, (a i : E) ∈ closedBall z' r') → r ≤ r' := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hne.to_subtype
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall w₀
  have hD₀ : 0 ≤ D := by simpa using hD hw₀
  obtain ⟨r, z, a, q, -, hq, hq₁, hle, hopt, -⟩ := (game K).exists_optimal_mixture
    (C := closedBall w₀ (2 * D)) (isCompact_closedBall _ _)
    ⟨w₀, mem_closedBall_self (by positivity)⟩
    (fun w => (convexOn_dist (w : E) convex_univ).subset (Set.subset_univ _)
      (convex_closedBall _ _))
    (fun w => (continuous_id.dist continuous_const).continuousOn)
    (fun u _ => continuous_const.dist continuous_subtype_val)
  -- The average distance to the chosen users is at most their largest distance.
  have hbound {z' : E} (hz' : z' ∈ closedBall w₀ (2 * D)) {r' : ℝ}
      (h : ∀ i, (a i : E) ∈ closedBall z' r') : r ≤ r' :=
    calc r ≤ ∑ i, q i * dist z' (a i) := hopt z' hz'
      _ ≤ ∑ i, q i * r' := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by simpa [dist_comm] using h i) (hq i)
      _ = r' := by rw [← Finset.sum_mul, hq₁, one_mul]
  refine ⟨z, r, a, fun w hw => by
    simpa [game, dist_comm] using hle ⟨w, hw⟩, fun z' r' h => ?_⟩
  by_cases hz' : z' ∈ closedBall w₀ (2 * D)
  · exact hbound hz' h
  · have h₁ : r ≤ D := hbound (mem_closedBall_self (by positivity)) fun i => hD (a i).2
    have h₂ := hD (a 0).2
    have h₃ := h 0
    have h₄ := dist_triangle_left z' w₀ (a 0 : E)
    rw [mem_closedBall, not_le] at hz'
    rw [mem_closedBall] at h₂ h₃
    linarith

end

end GameTheoryLib.Examples.OneAntenna
