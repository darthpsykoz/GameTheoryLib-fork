module

public import GameTheoryLib.Coalitional.OwenValue
public import GameTheoryLib.Examples.Coalitional.Majority

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two allies

Three players share one unit, and the players `0` and `1` form a union. In the majority game, two
players are enough. Then the union takes everything, and each member receives one half instead of
one third. If the unit needs all three players, then the union counts as only one of two parties.
Its members receive one quarter each, which is less than the third that they would get alone. So a
union can help its members or hurt them.
-/

namespace GameTheoryLib.Examples.TwoAllies

@[expose] public section

open CoalitionalGame

/-- The players `0` and `1` are in one union, and player `2` is alone. -/
def union : Fin 3 → Fin 2 := ![0, 0, 1]

/-- Each pair adds one unit, but all three players together have only one unit. -/
theorem majority_eq : (Majority.game : CoalitionalGame (Fin 3) ℚ) =
    unanimityGame {0, 1} + unanimityGame {0, 2} + unanimityGame {1, 2} +
      (-2 : ℚ) • unanimityGame {0, 1, 2} := by
  ext S
  revert S
  decide +kernel

/-- In the majority game, the two allies share the whole unit. -/
theorem owenValue_majority :
    owenValue union (Majority.game : CoalitionalGame (Fin 3) ℚ) = ![1 / 2, 1 / 2, 0] := by
  have h := (satisfiesOwenAxioms_iff (K := ℚ) (u := union)).2 rfl
  have hR (R : Finset (Fin 3)) (i : Fin 3) := by
    simpa only [one_smul] using h.smul_unanimityGame 1 R i
  ext i
  rw [majority_eq, h.map_add, h.map_add, h.map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, hR,
    hR, hR, h.smul_unanimityGame]
  revert i
  decide +kernel

/-- If the unit needs all three players, then the two allies receive one quarter each. -/
theorem owenValue_unanimityGame :
    owenValue union (unanimityGame Finset.univ : CoalitionalGame (Fin 3) ℚ) =
      ![1 / 4, 1 / 4, 1 / 2] := by
  have h := (satisfiesOwenAxioms_iff (K := ℚ) (u := union)).2 rfl
  ext i
  rw [← one_smul ℚ (unanimityGame Finset.univ), h.smul_unanimityGame]
  revert i
  decide +kernel

end

end GameTheoryLib.Examples.TwoAllies
