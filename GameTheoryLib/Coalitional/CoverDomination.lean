module

public import GameTheoryLib.Coalitional.BalancedCover
public import GameTheoryLib.Coalitional.Domination

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Covers of a game and domination

A cover of a game gives each coalition at least the same worth. The superadditive cover lets a
coalition split into parts. The totally balanced cover also lets its members divide their time.

A coalition that can only reach a payoff vector in this way has a part that can already reach it in
the original game. So the covers have the same domination between payoff vectors. If the worth of
all players does not change, then the imputations are also the same. In this case, the game and its
cover have the same stable sets and the same undominated imputations.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ}

omit [Fintype N] in
/-- If a coalition can reach a payoff vector in the totally balanced cover, then some part of it can
already reach it in the original game. -/
theorem exists_sum_le_worth {S : Finset N} (hS : S.Nonempty) {x : N → ℝ}
    (hx : ∑ i ∈ S, x i ≤ G.totallyBalancedCover.worth S) :
    ∃ T ⊆ S, T.Nonempty ∧ ∑ i ∈ T, x i ≤ G.worth T := by
  by_contra! h
  obtain ⟨j, hj⟩ := hS
  -- Player `j` can get a little less, and the payoffs still cover all worths.
  obtain ⟨e, he, he'⟩ : ∃ e > 0, ∀ T ⊆ S, T.Nonempty → e ≤ ∑ i ∈ T, x i - G.worth T := by
    have hne : (S.powerset.filter Finset.Nonempty).Nonempty :=
      ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset_self S, j, hj⟩⟩
    obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image _ (fun T => ∑ i ∈ T, x i - G.worth T) hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact ⟨_, sub_pos.2 (h T hT.1 hT.2), fun R hR hR' =>
      hmin R (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hR, hR'⟩)⟩
  let y (i : N) := x i - if i = j then e else 0
  have hy (T : Finset N) : ∑ i ∈ T, y i = ∑ i ∈ T, x i - if j ∈ T then e else 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have h₁ : G.totallyBalancedCover.worth S ≤ ∑ i ∈ S, y i :=
    (isLeast_worth_totallyBalancedCover G S).2 ⟨y, fun T hT => by
      rw [hy]
      rcases T.eq_empty_or_nonempty with rfl | hT'
      · simp [G.worth_empty]
      · have := he' T hT hT'
        split_ifs <;> linarith, rfl⟩
  rw [hy, ite_eq_left hj] at h₁
  linarith

omit [Fintype N] in
/-- **Domination in a cover.** Let `H` be a game between `G` and its totally balanced cover. Then
both games have the same domination.

Reference: Weber, *Games in Coalitional Form* (1994), §8. -/
theorem dominates_iff_of_le {H : CoalitionalGame N ℝ} (hGH : ∀ S, G.worth S ≤ H.worth S)
    (hH : ∀ S, H.worth S ≤ G.totallyBalancedCover.worth S) {x y : N → ℝ} :
    H.Dominates x y ↔ G.Dominates x y := by
  constructor
  · rintro ⟨S, hS, hx, hxy⟩
    obtain ⟨T, hTS, hT, hT'⟩ := exists_sum_le_worth hS (hx.trans (hH S))
    exact ⟨T, hT, hT', fun i hi => hxy i (hTS hi)⟩
  · rintro ⟨S, hS, hx, hxy⟩
    exact ⟨S, hS, hx.trans (hGH S), hxy⟩

/-- If a game is between `G` and its totally balanced cover, and all players together are worth the
same, then both games have the same imputations. -/
theorem imputations_eq_of_le {H : CoalitionalGame N ℝ} (hGH : ∀ S, G.worth S ≤ H.worth S)
    (hH : ∀ S, H.worth S ≤ G.totallyBalancedCover.worth S)
    (hN : H.worth Finset.univ = G.worth Finset.univ) : H.imputations = G.imputations := by
  have h (i : N) : H.worth {i} = G.worth {i} := by
    refine le_antisymm ((hH {i}).trans ?_) (hGH {i})
    refine (isLeast_worth_totallyBalancedCover G {i}).2 ⟨fun _ => G.worth {i}, fun R hR => ?_,
      by simp⟩
    rcases Finset.subset_singleton_iff.1 hR with rfl | rfl
    · simp [G.worth_empty]
    · simp
  ext x
  simp only [imputations, Set.mem_ofPred_eq, hN, h]

/-- **The superadditive cover.** It has the same domination as the game. If all players together are
worth the same in both, then the imputations are also the same.

Reference: Weber, *Games in Coalitional Form* (1994), §8, theorem, (a). -/
theorem domination_superadditiveCover (G : CoalitionalGame N ℝ) :
    (∀ x y, G.superadditiveCover.Dominates x y ↔ G.Dominates x y) ∧
      (G.superadditiveCover.worth Finset.univ = G.worth Finset.univ →
        G.superadditiveCover.imputations = G.imputations) :=
  ⟨fun _ _ => dominates_iff_of_le worth_le_worth_superadditiveCover
    worth_superadditiveCover_le_worth_totallyBalancedCover,
    imputations_eq_of_le worth_le_worth_superadditiveCover
      worth_superadditiveCover_le_worth_totallyBalancedCover⟩

/-- **The totally balanced cover.** It has the same domination as the game. If all players together
are worth the same in both, then the imputations are also the same.

Reference: Weber, *Games in Coalitional Form* (1994), §8, theorem, (b). -/
theorem domination_totallyBalancedCover (G : CoalitionalGame N ℝ) :
    (∀ x y, G.totallyBalancedCover.Dominates x y ↔ G.Dominates x y) ∧
      (G.totallyBalancedCover.worth Finset.univ = G.worth Finset.univ →
        G.totallyBalancedCover.imputations = G.imputations) :=
  ⟨fun _ _ => dominates_iff_of_le worth_le_worth_totallyBalancedCover fun _ => le_rfl,
    imputations_eq_of_le worth_le_worth_totallyBalancedCover fun _ => le_rfl⟩

end

end GameTheoryLib.CoalitionalGame
