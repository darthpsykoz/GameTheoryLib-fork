module

public import GameTheoryLib.Coalitional.CostSharing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Eight planes share a runway

A runway has four segments, which cost `2000`, `1200`, `900` and `1000`. Eight planes use it, and
some of them need only the first segments. With the Shapley value, the planes that use a segment pay
for it in equal parts.

The second example has one segment and two planes. The core of this game is empty, but the core of
the dual game is not. So the two cores can behave in different ways.

## References

* `[MSZ20]`, Exercises 18.15 and 19.18
-/

namespace GameTheoryLib.Examples.Runway

public section

open CoalitionalGame

/-- The cost of each segment. -/
@[expose]
def cost : Fin 4 → ℝ :=
  ![2000, 1200, 900, 1000]

/-- The last segment that each plane needs. -/
@[expose]
def last : Fin 8 → Fin 4 :=
  ![0, 0, 1, 1, 1, 2, 3, 3]

/-- The planes that need a segment. -/
@[expose]
def users (e : Fin 4) : Finset (Fin 8) :=
  {i | e ≤ last i}

/-- The payments of the eight planes.

Reference: `[MSZ20]`, equations (19.136) and (19.137), for the planes `0` and `5`. -/
theorem shapleyValue_eq :
    (costGame cost users).shapleyValue = ![250, 250, 450, 450, 450, 750, 1250, 1250] := by
  have hcard : (users 0).card = 8 ∧ (users 1).card = 6 ∧ (users 2).card = 3 ∧
      (users 3).card = 2 := by decide
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hcard
  funext i
  rw [shapleyValue_costGame, Finset.sum_filter, Fin.sum_univ_four, h₀, h₁, h₂, h₃]
  simp only [users, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> norm_num [last, cost, Fin.le_def]

/-- Two planes share a runway with one segment of cost `1`. -/
@[expose]
def shared : CoalitionalGame (Fin 2) ℝ :=
  costGame (fun _ : Fin 1 => 1) fun _ => Finset.univ

/-- The core of the game is empty, but the core of its dual is not.

Reference: `[MSZ20]`, Exercise 18.15. -/
theorem core_shared_eq_empty_and_dual_nonempty :
    shared.core = ∅ ∧ shared.dual.core.Nonempty := by
  refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_,
    (isConvex_dual_costGame fun _ => zero_le_one).core_nonempty⟩
  have h₁ := hx.1
  have h₂ := hx.2 {0}
  have h₃ := hx.2 {1}
  simp [shared, costGame_worth] at h₁ h₂ h₃
  linarith

end

end GameTheoryLib.Examples.Runway
