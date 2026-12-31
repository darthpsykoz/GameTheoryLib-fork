module

public import GameTheoryLib.Coalitional.ProbabilisticValue
public import GameTheoryLib.Examples.Coalitional.Glove
public import GameTheoryLib.Examples.Coalitional.Majority

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Random orders of three players

In the glove game, let the players enter in one of the orders `0, 1, 2` or `1, 2, 0` or `2, 0, 1`,
each with probability one third. Then every player has every place in the order equally often. In
the first order, player `1` completes a pair of gloves, and in the other two orders player `0` does.
So player `1` receives one third and player `2` nothing, although both own a right glove.

In the majority game, the Banzhaf value gives one half to each of the three players. This is more
than the players have together. So the Banzhaf value does not come from a random order.
-/

namespace GameTheoryLib.Examples.RandomOrders

public section

open CoalitionalGame

/-- The marginal vectors for the three orders. The entry of a player is the place in the order. -/
theorem marginalVector_eq : (Glove.game (U := ℝ)).marginalVector ![0, 1, 2] = ![0, 1, 0] ∧
    (Glove.game (U := ℝ)).marginalVector ![2, 0, 1] = ![1, 0, 0] ∧
    (Glove.game (U := ℝ)).marginalVector ![1, 2, 0] = ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp +decide [marginalVector, Glove.game]

/-- The average over the three orders gives nothing to player `2`, who owns the same as
player `1`. -/
theorem average_marginalVector_eq (i : Fin 3) :
    ((Glove.game (U := ℝ)).marginalVector ![0, 1, 2] i +
    (Glove.game (U := ℝ)).marginalVector ![2, 0, 1] i +
      (Glove.game (U := ℝ)).marginalVector ![1, 2, 0] i) / 3 =
        (![2 / 3, 1 / 3, 0] : Fin 3 → ℝ) i := by
  obtain ⟨h₁, h₂, h₃⟩ := marginalVector_eq
  rw [h₁, h₂, h₃]
  fin_cases i <;> norm_num

/-- The average over the three orders belongs to the Weber set of the glove game. -/
theorem average_mem_weberSet : ![2 / 3, 1 / 3, 0] ∈ (Glove.game (U := ℝ)).weberSet := by
  obtain ⟨h₁, h₂, -⟩ := marginalVector_eq
  have hmem (e : Fin 3 → ℕ) (he : Function.Injective e) :
      (Glove.game (U := ℝ)).marginalVector e ∈ (Glove.game (U := ℝ)).weberSet :=
    marginalVector_mem_weberSet_of_injective _ he
  have m₁ := hmem ![0, 1, 2] (by decide)
  have m₂ := hmem ![2, 0, 1] (by decide)
  rw [h₁] at m₁
  rw [h₂] at m₂
  convert convex_weberSet _ m₁ m₂ (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num) using 1
  ext i
  fin_cases i <;> norm_num

/-- In the majority game, each player has the Banzhaf value one half. -/
theorem banzhafValue_majority (i : Fin 3) :
    (Majority.game (U := ℝ)).banzhafValue i = 1 / 2 := by
  have h₁ : {S ∈ (Finset.univ.erase i).powerset | 2 ≤ (insert i S).card}.card = 3 := by
    revert i
    decide
  have h₂ : {S ∈ (Finset.univ.erase i).powerset | 2 ≤ S.card}.card = 1 := by
    revert i
    decide
  simp only [banzhafValue, Majority.game, Finset.sum_sub_distrib, Finset.sum_boole, h₁, h₂,
    Fintype.card_fin]
  norm_num

/-- The Banzhaf value of the majority game is not in its Weber set. -/
theorem banzhafValue_notMem_weberSet :
    (Majority.game (U := ℝ)).banzhafValue ∉ (Majority.game (U := ℝ)).weberSet := by
  intro h
  have := sum_eq_of_mem_weberSet h
  simp only [banzhafValue_majority] at this
  norm_num [Majority.game] at this

end

end GameTheoryLib.Examples.RandomOrders
