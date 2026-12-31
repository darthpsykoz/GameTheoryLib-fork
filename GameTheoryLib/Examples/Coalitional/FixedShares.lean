module

public import GameTheoryLib.Coalitional.NTU

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A stable agreement in a game that is not balanced

The first two of three players can earn one unit together, and can share it in any way. If all three
work together, then the shares are fixed: the first two get one half each, and the third gets
nothing. All other coalitions earn nothing.

One half for each of the first two players is stable, and it is the only stable outcome. But the
game is not balanced. The first two players can give everything to the first player, and the third
can stay alone. All three together cannot reach this. So Scarf's condition is not necessary.
-/

namespace GameTheoryLib.Examples.FixedShares

public section

open Finset

/-- What the coalitions can reach.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
Example 5.1. -/
@[expose]
def game : NTUGame (Fin 3) where
  feasible S :=
    if S = univ then {x | x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2 ∧ x 2 ≤ 0}
    else if S = {0, 1} then {x | x 0 + x 1 ≤ 1}
    else {x | ∀ i ∈ S, x i ≤ 0}
  isClosed_feasible S := by
    split_ifs
    · exact (isClosed_le (continuous_apply _) continuous_const).inter
        ((isClosed_le (continuous_apply _) continuous_const).inter
          (isClosed_le (continuous_apply _) continuous_const))
    · exact isClosed_le (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) continuous_const
  mem_of_le S x hx y h := by
    split_ifs at hx ⊢ with h₁ h₂
    · subst h₁
      exact ⟨(h 0 (mem_univ _)).trans hx.1, (h 1 (mem_univ _)).trans hx.2.1,
        (h 2 (mem_univ _)).trans hx.2.2⟩
    · subst h₂
      exact (add_le_add (h 0 (by simp)) (h 1 (by simp))).trans hx
    · exact fun i hi => (h i hi).trans (hx i hi)

private theorem mem_univ_iff {x : Fin 3 → ℝ} :
    x ∈ game.feasible univ ↔ x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2 ∧ x 2 ≤ 0 := by
  simp [game]

private theorem mem_pair_iff {x : Fin 3 → ℝ} : x ∈ game.feasible {0, 1} ↔ x 0 + x 1 ≤ 1 := by
  have h : ({0, 1} : Finset (Fin 3)) ≠ univ := by decide
  simp [game, h]

private theorem mem_iff {S : Finset (Fin 3)} (h₁ : S ≠ univ) (h₂ : S ≠ {0, 1}) {x : Fin 3 → ℝ} :
    x ∈ game.feasible S ↔ ∀ i ∈ S, x i ≤ 0 := by
  simp [game, h₁, h₂]

/-- The only stable outcome is one half for each of the first two players.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
Example 5.1. -/
theorem core_game : game.core = {![1 / 2, 1 / 2, 0]} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨h₀, h₁, h₂⟩ := mem_univ_iff.1 hx
    -- Otherwise, the first two players share the rest.
    have h₃ : 1 ≤ x 0 + x 1 := by
      by_contra! hlt
      obtain ⟨i, hi, hle⟩ := h {0, 1} (by simp) (fun i => x i + (1 - x 0 - x 1) / 2)
        (mem_pair_iff.2 (by linarith))
      linarith
    have h₄ : 0 ≤ x 2 := by
      obtain ⟨i, hi, hle⟩ := h {2} (by simp) 0
        ((mem_iff (by decide) (by decide)).2 fun _ _ => le_rfl)
      obtain rfl := mem_singleton.1 hi
      exact hle
    refine Set.mem_singleton_iff.2 (funext fun i => ?_)
    fin_cases i
    · change x 0 = 1 / 2
      linarith
    · change x 1 = 1 / 2
      linarith
    · change x 2 = 0
      linarith
  · rintro rfl
    refine ⟨mem_univ_iff.2 ⟨le_rfl, le_rfl, le_rfl⟩, fun S hS z hz => ?_⟩
    by_cases h₁ : S = univ
    · subst h₁
      exact ⟨0, mem_univ _, (mem_univ_iff.1 hz).1⟩
    by_cases h₂ : S = {0, 1}
    · subst h₂
      have h := mem_pair_iff.1 hz
      by_contra! hlt
      have h₃ : 1 / 2 < z 0 := hlt 0 (by simp)
      have h₄ : 1 / 2 < z 1 := hlt 1 (by simp)
      linarith
    · obtain ⟨i, hi⟩ := hS
      refine ⟨i, hi, ((mem_iff h₁ h₂).1 hz i hi).trans ?_⟩
      fin_cases i <;> norm_num

/-- The game is not balanced.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
Example 5.1. -/
theorem not_isBalanced_game : ¬game.IsBalanced := by
  intro h
  have hx := h (fun S => if S = {0, 1} ∨ S = {2} then 1 else 0)
    ⟨fun S => by split_ifs <;> norm_num, fun i => ?_⟩ ![1, 0, 0] fun S _ hS => ?_
  · have h₁ : (1 : ℝ) ≤ 1 / 2 := (mem_univ_iff.1 hx).1
    norm_num at h₁
  · rw [sum_boole, Nat.cast_eq_one]
    fin_cases i <;> decide
  · rcases (ite_ne_right_iff.1 hS).1 with rfl | rfl
    · exact mem_pair_iff.2 (by norm_num)
    · refine (mem_iff (by decide) (by decide)).2 fun i hi => ?_
      obtain rfl := mem_singleton.1 hi
      exact le_rfl

end

end GameTheoryLib.Examples.FixedShares
