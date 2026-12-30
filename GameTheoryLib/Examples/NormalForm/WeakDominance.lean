module

public import GameTheoryLib.NormalForm.EliminationOrder
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Int.Order.Basic

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.FinCases

/-!
# The order matters for weak dominance

In this game, two orders of the elimination of weakly dominated actions leave one profile each, but
not the same one. In one order both players get `2`. In the other order the first player gets `3`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 4.16. The rows `T`, `M`, `B`
and the columns `L`, `C`, `R` have the numbers `0`, `1` and `2`.
-/

namespace GameTheoryLib.Examples.WeakDominance

open StrategicGame

public section

/-- Player `0` chooses a row, and player `1` chooses a column. -/
@[expose]
def game : StrategicGame (Fin 2) ℤ where
  strategy _ := Fin 3
  payoff σ := ![![![1, 2, 0], ![2, 2, 3], ![2, 0, 1]] (σ 0) (σ 1),
    ![![2, 3, 3], ![2, 1, 2], ![1, 0, 0]] (σ 0) (σ 1)]

/-- The rows in `A` and the columns in `B`. -/
@[expose]
def left (A B : Finset (Fin 3)) (i : Fin 2) : Set (game.strategy i) :=
  {a : Fin 3 | a ∈ ![A, B] i}

private instance (i : Fin 2) : Fintype (game.strategy i) := inferInstanceAs (Fintype (Fin 3))

private instance (A B : Finset (Fin 3)) (i : Fin 2) (a : game.strategy i) :
    Decidable (a ∈ left A B i) := (inferInstance : ∀ a : Fin 3, Decidable (a ∈ ![A, B] i)) a

private instance (A B : Finset (Fin 3)) (i : Fin 2) (b a : game.strategy i) :
    Decidable (game.WeaklyDominates (left A B) i b a) := by
  unfold WeaklyDominates
  infer_instance

private theorem left_univ : left Finset.univ Finset.univ = fun _ => Set.univ := by
  funext i
  fin_cases i <;> exact Set.eq_univ_of_forall fun a => Finset.mem_univ (a : Fin 3)

private theorem eliminates (A B A' B' : Finset (Fin 3))
    (h : (∀ i, ∀ a : game.strategy i, a ∈ left A' B' i → a ∈ left A B i) ∧
      ∀ i, ∀ a : game.strategy i, a ∈ left A B i → a ∉ left A' B' i →
        ∃ b, b ∈ left A B i ∧ game.WeaklyDominates (left A B) i b a) :
    game.EliminatesWeakly (left A B) (left A' B') :=
  ⟨fun i a => h.1 i a, h.2⟩

/-- Remove the row `T`, the column `R`, the row `B` and the column `C`. The profile `(M, L)` is
left. -/
theorem isWeakEliminationResult_ML : game.IsWeakEliminationResult (left {1} {0}) := by
  refine ⟨?_, by decide⟩
  rw [← left_univ]
  exact .head (eliminates _ _ {1, 2} Finset.univ (by decide)) <|
    .head (eliminates _ _ {1, 2} {0, 1} (by decide)) <|
    .head (eliminates _ _ {1} {0, 1} (by decide)) <|
    .single (eliminates _ _ {1} {0} (by decide))

/-- Remove the row `B`, the column `L`, the column `C` and the row `T`. The profile `(M, R)` is
left. -/
theorem isWeakEliminationResult_MR : game.IsWeakEliminationResult (left {1} {2}) := by
  refine ⟨?_, by decide⟩
  rw [← left_univ]
  exact .head (eliminates _ _ {0, 1} Finset.univ (by decide)) <|
    .head (eliminates _ _ {0, 1} {1, 2} (by decide)) <|
    .head (eliminates _ _ {0, 1} {2} (by decide)) <|
    .single (eliminates _ _ {1} {2} (by decide))

/-- The two orders have different results. -/
theorem not_unique_weakEliminationResult : ∃ D E, game.IsWeakEliminationResult D ∧
    game.IsWeakEliminationResult E ∧ D ≠ E := by
  refine ⟨_, _, isWeakEliminationResult_ML, isWeakEliminationResult_MR, fun h => ?_⟩
  have h' := (Set.ext_iff.1 (congrFun h 1) (0 : Fin 3)).1 (Finset.mem_singleton_self (0 : Fin 3))
  exact absurd (Finset.mem_singleton.1 h') (by decide : (0 : Fin 3) ≠ 2)

end

end GameTheoryLib.Examples.WeakDominance
