module

public import GameTheoryLib.Coalitional.WeberSet
public import GameTheoryLib.Coalitional.WeightedShapley
public import GameTheoryLib.Examples.Coalitional.Glove

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weights in the glove game

Player `0` owns a left glove, and players `1` and `2` own a right glove each. The core of this game
has one vector, but the Weber set is larger, because it contains the Shapley value.

Now give player `2` twice the weight of the others. Then player `2` receives less than player `1`,
although their roles in the game are the same. The two pairs of gloves add one unit each, and
player `2` receives a larger part of the second unit. But all three players together lose one unit,
and player `2` also pays a larger part of this loss.
-/

namespace GameTheoryLib.Examples.Glove

public section

open CoalitionalGame

/-- The Weber set of the glove game is strictly larger than the core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.52, which asks for a game
with this property. -/
theorem core_ssubset_weberSet : (game (U := ℝ)).core ⊂ (game (U := ℝ)).weberSet :=
  (game (U := ℝ)).core_subset_weberSet.ssubset_of_mem_notMem
    (game (U := ℝ)).shapleyValue_mem_weberSet shapleyValue_notMem_core

/-- The glove game is not convex. -/
theorem not_isConvex : ¬ (game (U := ℝ)).IsConvex := fun h =>
  core_ssubset_weberSet.ne h.core_eq_weberSet

/-- The random coalition has a pair of gloves if player `0` joins and one of the others joins. -/
theorem multilinearExtension_eq (q : Fin 3 → ℝ) :
    (game (U := ℝ)).multilinearExtension q = q 0 * (1 - (1 - q 1) * (1 - q 2)) := by
  rw [game_eq, multilinearExtension_add, multilinearExtension_add, multilinearExtension_smul,
    multilinearExtension_unanimityGame (by simp), multilinearExtension_unanimityGame (by simp),
    multilinearExtension_unanimityGame (by simp)]
  simp
  ring

/-- The weighted Shapley value of the glove game. -/
theorem weightedShapleyValue_eq (w : Fin 3 → ℝ) : weightedShapleyValue w game =
    ![w 0 / (w 0 + w 1) + w 0 / (w 0 + w 2) - w 0 / (w 0 + w 1 + w 2),
      w 1 / (w 0 + w 1) - w 1 / (w 0 + w 1 + w 2),
      w 2 / (w 0 + w 2) - w 2 / (w 0 + w 1 + w 2)] := by
  rw [game_eq, weightedShapleyValue_add, weightedShapleyValue_add, weightedShapleyValue_smul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, weightedShapleyValue_unanimityGame, smul_eq_mul]
  fin_cases i <;> simp [add_assoc] <;> ring

/-- With the weights `1`, `1` and `2`, player `2` has a larger weight than player `1` but receives
less. -/
theorem weightedShapleyValue_one_one_two :
    weightedShapleyValue ![1, 1, 2] game = (![7 / 12, 1 / 4, 1 / 6] : Fin 3 → ℝ) := by
  rw [weightedShapleyValue_eq]
  ext i
  fin_cases i <;> norm_num

end

end GameTheoryLib.Examples.Glove
