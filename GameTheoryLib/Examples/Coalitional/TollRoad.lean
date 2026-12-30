module

public import GameTheoryLib.Coalitional.Flow
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Toll roads

A road for `2` units of traffic leads from a town to a bridge and belongs to player `0`. From the
bridge, two roads lead to the city, for `3` units of player `1` and for `1` unit of player `2`.

The first road is the smallest cut, so a payment of everything to player `0` is in the core. But the
core also contains other payments, because no traffic is possible without players `1` and `2`.
-/

namespace GameTheoryLib.Examples.TollRoad

open MathlibExtras

public section

/-- The three roads. The vertices are the town `0`, the bridge `1` and the city `2`. -/
@[expose]
def roads : FlowProblem (Fin 3) (Fin 3) (Fin 3) where
  src := ![0, 1, 1]
  tgt := ![1, 2, 2]
  source := 0
  sink := 2
  source_ne_sink := by decide
  capacity := ![2, 3, 1]
  capacity_nonneg i := by fin_cases i <;> norm_num
  owner := id

/-- The traffic is limited by the road to the bridge and by the roads after it. -/
theorem worth_eq (S : Finset (Fin 3)) : roads.game.worth S =
    min (if 0 ∈ S then 2 else 0) ((if 1 ∈ S then 3 else 0) + if 2 ∈ S then 1 else 0) := by
  have h (X : Finset (Fin 3)) (h₀ : 0 ∈ X) (h₂ : 2 ∉ X) :
      ∑ e ∈ roads.cutEdges X, roads.capacityOf S e = if 1 ∈ X then
        (if 1 ∈ S then 3 else 0) + if 2 ∈ S then 1 else 0 else if 0 ∈ S then 2 else 0 := by
    rw [FlowNetwork.cutEdges, Finset.sum_filter, Fin.sum_univ_three]
    by_cases h₁ : 1 ∈ X <;> simp [roads, FlowProblem.capacityOf, h₀, h₁, h₂] <;> rfl
  refine (roads.isGreatest_worth_game_and_isLeast S).2.unique ⟨?_, ?_⟩
  · rcases min_choice (if 0 ∈ S then (2 : ℝ) else 0)
      ((if 1 ∈ S then 3 else 0) + if 2 ∈ S then 1 else 0) with hm | hm
    · exact ⟨{0}, by simp [roads], by simp [roads], by rw [h _ (by simp) (by simp), hm]; simp⟩
    · exact ⟨{0, 1}, by simp [roads], by simp [roads], by
        rw [h _ (by simp) (by decide), hm]; simp⟩
  · rintro _ ⟨X, hs, ht, rfl⟩
    rw [h X hs ht]
    by_cases h₁ : 1 ∈ X
    · rw [ite_eq_left h₁]
      exact min_le_right _ _
    · rw [ite_eq_right h₁]
      exact min_le_left _ _

/-- In the core, player `2` gets nothing. Players `0` and `1` share the two units, and player `0`
gets at least one of them. -/
theorem mem_core_iff {x : Fin 3 → ℝ} :
    x ∈ roads.game.core ↔ x 2 = 0 ∧ x 0 + x 1 = 2 ∧ 1 ≤ x 0 ∧ 0 ≤ x 1 := by
  constructor
  · rintro ⟨hx, hS⟩
    have h₁ := hS {1}
    have h₂ := hS {2}
    have h₀₁ := hS {0, 1}
    have h₀₂ := hS {0, 2}
    simp only [worth_eq, Fin.sum_univ_three] at hx h₁ h₂ h₀₁ h₀₂
    norm_num at hx h₁ h₂ h₀₁ h₀₂
    refine ⟨?_, ?_, ?_, h₁⟩ <;> linarith
  · rintro ⟨h₂, h₀₁, h₀, h₁⟩
    refine ⟨by rw [worth_eq, Fin.sum_univ_three]; norm_num; linarith, fun S => ?_⟩
    have hsum : ∑ i ∈ S, x i = (if 0 ∈ S then x 0 else 0) + (if 1 ∈ S then x 1 else 0) +
        if 2 ∈ S then x 2 else 0 := by
      rw [← Fin.sum_univ_three fun i => if i ∈ S then x i else 0, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [worth_eq, hsum]
    by_cases s₀ : 0 ∈ S <;> by_cases s₁ : 1 ∈ S <;> by_cases s₂ : 2 ∈ S <;>
      norm_num [s₀, s₁, s₂] <;> linarith

end

end GameTheoryLib.Examples.TollRoad
