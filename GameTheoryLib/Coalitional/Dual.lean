module

public import GameTheoryLib.Coalitional.Convex

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Dual games

In the dual game, a coalition is worth what the whole group loses if the coalition leaves. The
Shapley value is the same in both games.

The dual game is useful for costs. Let the worth of a coalition be a cost. Then the core of the dual
game consists of the ways to share the total cost in which no coalition pays more than its own cost.

## References

* `[MSZ20]`, Exercises 18.15 and 19.17
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N U K : Type*} [Fintype N] [DecidableEq N]

/-- In the dual game, a coalition is worth what the others miss without it.

Reference: `[MSZ20]`, equation (19.135). -/
@[expose]
def dual [AddGroup U] (G : CoalitionalGame N U) : CoalitionalGame N U where
  worth S := G.worth Finset.univ - G.worth Sᶜ
  worth_empty := by simp

/-- The worths of the dual game. -/
theorem dual_worth [AddGroup U] (G : CoalitionalGame N U) (S : Finset N) :
    G.dual.worth S = G.worth Finset.univ - G.worth Sᶜ := rfl

/-- The group of all players has the same worth in the dual game. -/
@[simp]
theorem dual_worth_univ [AddGroup U] (G : CoalitionalGame N U) :
    G.dual.worth Finset.univ = G.worth Finset.univ := by
  rw [dual_worth, Finset.compl_univ, worth_empty, sub_zero]

/-- The dual of the dual game is the game itself.

Reference: `[MSZ20]`, Exercise 19.17 (a). -/
@[simp]
theorem dual_dual [AddCommGroup U] (G : CoalitionalGame N U) : G.dual.dual = G := by
  ext S
  rw [dual_worth, dual_worth_univ, dual_worth, compl_compl, sub_sub_cancel]

/-- **The Shapley value of the dual game** is the Shapley value of the game.

Reference: `[MSZ20]`, Exercise 19.17 (b). -/
@[simp]
theorem shapleyValue_dual [Field K] (G : CoalitionalGame N K) :
    G.dual.shapleyValue = G.shapleyValue := by
  funext i
  set B := (Finset.univ : Finset N).erase i
  have hi : i ∉ B := Finset.notMem_erase i _
  have huniv : insert i B = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  rw [shapleyValue, shapleyValue, ← huniv, shapleyValueOn_insert _ hi, shapleyValueOn_insert _ hi]
  refine Finset.sum_nbij' (fun S => B \ S) (fun S => B \ S) (fun S _ => ?_) (fun S _ => ?_)
    (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
  · exact Finset.mem_powerset.2 Finset.sdiff_subset
  · exact Finset.mem_powerset.2 Finset.sdiff_subset
  · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
  · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
  · have hSB := Finset.mem_powerset.1 hS
    have h₁ : (insert i S)ᶜ = B \ S := by
      ext j
      simp only [B, Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ, and_true, not_or]
    have h₂ : Sᶜ = insert i (B \ S) := by
      rw [← h₁, Finset.compl_insert, Finset.insert_erase (Finset.mem_compl.2 fun h => hi (hSB h))]
    rw [dual_worth, dual_worth, sub_sub_sub_cancel_left, h₁, h₂, Finset.card_sdiff_of_subset hSB,
      Nat.sub_sub_self (Finset.card_le_card hSB), mul_comm (S.card.factorial : K)]

section Order

variable [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U] {G : CoalitionalGame N U}

/-- The core of the dual game contains the ways to share the worth of all players in which no
coalition gets more than its worth. If worths are costs, then no coalition can save by leaving. -/
theorem mem_core_dual_iff {x : N → U} : x ∈ G.dual.core ↔
    ∑ i, x i = G.worth Finset.univ ∧ ∀ S, ∑ i ∈ S, x i ≤ G.worth S := by
  rw [mem_core, dual_worth_univ]
  refine and_congr_right fun hx => ⟨fun h S => ?_, fun h S => ?_⟩
  · have := h Sᶜ
    rw [dual_worth, compl_compl, ← hx, ← Finset.sum_add_sum_compl S x, sub_le_iff_le_add,
      add_comm] at this
    exact (add_le_add_iff_left _).1 this
  · rw [dual_worth, ← hx, ← Finset.sum_add_sum_compl S x, sub_le_iff_le_add]
    exact add_le_add_right (h Sᶜ) _

/-- The dual game is convex if and only if two coalitions are together worth at least as much as
their union and their intersection. A cost with this property is called convex in the source.

Reference: `[MSZ20]`, Exercise 19.30. -/
theorem isConvex_dual_iff : G.dual.IsConvex ↔
    ∀ S T, G.worth (S ∪ T) + G.worth (S ∩ T) ≤ G.worth S + G.worth T := by
  have key (S T : Finset N) : G.dual.worth S + G.dual.worth T ≤
      G.dual.worth (S ∪ T) + G.dual.worth (S ∩ T) ↔
        G.worth (Sᶜ ∪ Tᶜ) + G.worth (Sᶜ ∩ Tᶜ) ≤ G.worth Sᶜ + G.worth Tᶜ := by
    simp only [dual_worth, Finset.compl_union, Finset.compl_inter]
    rw [sub_add_sub_comm, sub_add_sub_comm, sub_le_sub_iff_left, add_comm (G.worth (Sᶜ ∩ Tᶜ))]
  exact ⟨fun h S T => by simpa using (key Sᶜ Tᶜ).1 (h _ _), fun h S T => (key S T).2 (h _ _)⟩

end Order

end

end GameTheoryLib.CoalitionalGame
