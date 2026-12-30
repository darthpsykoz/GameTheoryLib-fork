module

public import GameTheoryLib.Coalitional.Bargaining.Nash
public import GameTheoryLib.Coalitional.Bargaining.Proportional

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One player cannot gain more than one unit

The first player can gain at most `1`, and the second player at most `2`, independently of each
other. If both must gain the same, then both get `1`, and one unit of the second player is wasted.
So a proportional solution need not be efficient. The Nash solution gives `2` to the second player.
-/

open Set

namespace GameTheoryLib

namespace Examples

namespace LimitedGain

open BargainingGame

@[expose] public section

/-- The payoff vectors between `(0, 0)` and `(1, 2)`. -/
noncomputable def game : BargainingGame (Fin 2) where
  alternatives := Icc 0 ![1, 2]
  disagreement := 0
  isCompact := isCompact_Icc
  convex := fun x hx y hy a b ha hb hab => by
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun i => ?_⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
      (mul_le_mul_of_nonneg_left (hy.2 i) hb)).trans_eq ?_
    rw [← add_mul, hab, one_mul]
  disagreement_mem := ⟨le_rfl, fun i => by fin_cases i <;> simp⟩
  exists_lt := ⟨![1, 2], ⟨fun i => by fin_cases i <;> simp, le_rfl⟩, fun i => by
    fin_cases i <;> simp⟩

theorem isComprehensive : game.IsComprehensive :=
  fun _ hx => ⟨hx.1, fun _ hy hyx => ⟨hy, hyx.trans hx.2⟩⟩

theorem best_mem : ![1, 2] ∈ game.alternatives :=
  ⟨fun i => by fin_cases i <;> simp, le_rfl⟩

/-- With equal gains, both players get `1`. -/
theorem proportional_eq : game.proportional 1 = 1 := by
  have : game.maxGain 1 = 1 := by
    refine maxGain_eq (fun _ => one_pos) ⟨fun i => ?_, fun i => ?_⟩ fun s hs => ?_
    · simp [game]
    · fin_cases i <;> simp [game]
    · simpa [game] using hs.2 0
  rw [proportional, this]
  simp [game]

/-- Equal gains are not efficient here. -/
theorem not_isEfficient_proportional : ¬ game.IsEfficient (game.proportional 1) := by
  intro h
  rw [proportional_eq] at h
  have := congrFun (h _ best_mem fun i => by fin_cases i <;> simp) 1
  norm_num at this

/-- At the Nash solution, both players get as much as they can. -/
theorem nashSolution_eq : game.nashSolution = ![1, 2] :=
  (game.isEfficient_nashSolution _ best_mem game.isNashSolution_nashSolution.1.2).symm

end

end LimitedGain

end Examples

end GameTheoryLib
