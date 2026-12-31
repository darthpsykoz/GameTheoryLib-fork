module

public import GameTheoryLib.Coalitional.MyersonValue
public import GameTheoryLib.Examples.Coalitional.Majority

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A player in the middle

Three players share one unit, and any two of them can obtain it. But the players `0` and `2` do not
know each other. They only have a link to player `1`. With all three links, each player receives one
third. Without the link between `0` and `2`, player `1` receives two thirds, because no pair can
work together without this player.

The proof only uses that the value is fair and efficient. It adds one link after the other.
-/

namespace GameTheoryLib.Examples.Middleman

@[expose] public section

open CoalitionalGame SimpleGraph

/-- There is a link between the players `0` and `1`. -/
def oneLink : SimpleGraph (Fin 3) := ⊥ ⊔ edge 0 1

/-- Player `1` has a link to both other players. -/
def twoLinks : SimpleGraph (Fin 3) := oneLink ⊔ edge 1 2

/-- The payoffs with one link and with two links. -/
theorem fair_eq {φ : SimpleGraph (Fin 3) → Fin 3 → ℝ}
    (h : (Majority.game (U := ℝ)).IsFairAllocation φ) :
    φ oneLink = ![1 / 2, 1 / 2, 0] ∧ φ twoLinks = ![1 / 6, 2 / 3, 1 / 6] := by
  classical
  have hsum (g : SimpleGraph (Fin 3)) (i : Fin 3) (S : Finset (Fin 3))
      (hin : ∀ j ∈ S, j = i ∨ g.Adj i j ∨ ∃ k, g.Adj i k ∧ g.Adj k j) (hi : i ∈ S)
      (hout : ∀ j ∈ S, ∀ k, g.Adj j k → k ∈ S) :
      ∑ j ∈ S, φ g j = (Majority.game (U := ℝ)).worth S := by
    have hS (j : Fin 3) : g.Reachable i j ↔ j ∈ S := by
      constructor
      · intro hj
        rw [reachable_iff_reflTransGen] at hj
        induction hj with
        | refl => exact hi
        | tail _ h ih => exact hout _ ih _ h
      · intro hj
        rcases hin j hj with rfl | h | ⟨k, h, h'⟩
        · exact Reachable.refl j
        · exact h.reachable
        · exact h.reachable.trans h'.reachable
    have hS' : ({j | g.Reachable i j} : Finset (Fin 3)) = S := by
      ext j
      simp [hS]
    have := h.sum_eq g i
    rw [← hS']
    convert this
  -- Without links, nobody receives anything.
  have h₀ (i : Fin 3) : φ ⊥ i = 0 := by
    have := hsum ⊥ i {i} (by simp) (by simp) (by simp)
    simpa [Majority.game] using this
  have h₁ := hsum oneLink 0 {0, 1} (by simp only [oneLink, sup_adj, edge_adj, bot_adj]; decide)
    (by decide) (by simp only [oneLink, sup_adj, edge_adj, bot_adj]; decide)
  have h₂ := hsum oneLink 2 {2} (by simp only [oneLink, sup_adj, edge_adj, bot_adj]; decide)
    (by decide) (by simp only [oneLink, sup_adj, edge_adj, bot_adj]; decide)
  have h₃ := hsum twoLinks 0 {0, 1, 2}
    (by simp only [twoLinks, oneLink, sup_adj, edge_adj, bot_adj]; decide) (by decide)
    (by simp only [twoLinks, oneLink, sup_adj, edge_adj, bot_adj]; decide)
  have f₁ : φ oneLink 0 - φ ⊥ 0 = φ oneLink 1 - φ ⊥ 1 := h.sub_eq ⊥ 0 1 (by decide)
  have f₂ : φ twoLinks 1 - φ oneLink 1 = φ twoLinks 2 - φ oneLink 2 :=
    h.sub_eq oneLink 1 2 (by decide)
  -- The two links can also be added in the other order.
  have h₄ := hsum (⊥ ⊔ edge 1 2) 0 {0} (by simp only [sup_adj, edge_adj, bot_adj]; decide)
    (by decide) (by simp only [sup_adj, edge_adj, bot_adj]; decide)
  have h₅ := hsum (⊥ ⊔ edge 1 2) 1 {1, 2} (by simp only [sup_adj, edge_adj, bot_adj]; decide)
    (by decide) (by simp only [sup_adj, edge_adj, bot_adj]; decide)
  have f₃ := h.sub_eq ⊥ 1 2 (by decide)
  have hcomm : ⊥ ⊔ edge 1 2 ⊔ edge 0 1 = twoLinks := by
    rw [twoLinks, oneLink, sup_right_comm]
  have f₄ := h.sub_eq (⊥ ⊔ edge 1 2) 0 1 (by decide)
  rw [hcomm] at f₄
  simp [Majority.game] at h₁ h₂ h₃
  simp [Majority.game] at h₄ h₅
  simp only [h₀, bot_sup_eq] at f₁ f₃ f₄ h₄ h₅
  constructor <;> ext i <;> fin_cases i <;> norm_num <;> linarith

/-- The player in the middle receives two thirds. -/
theorem myersonValue_twoLinks :
    (Majority.game (U := ℝ)).myersonValue twoLinks = ![1 / 6, 2 / 3, 1 / 6] :=
  (fair_eq ((isFairAllocation_iff _).2 rfl)).2

end

end GameTheoryLib.Examples.Middleman
