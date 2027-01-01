module

public import GameTheoryLib.NormalForm.FreeEntry
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Powerset

/-!
# Parties for eight voters

Parties can choose between four positions on a line, at the points `0`, `1`, `3` and `6`. Eight
voters live at the points `0`, `0`, `0`, `1`, `1`, `3`, `6` and `8`, and they like close positions.

If a party needs `3` votes to survive, then the parties at `0` and `3` are an entry equilibrium
(`isEntryEquilibrium`). But for a parliament with two seats, each pair of parties leaves a place for
a third party that gets more votes than one of them (`not_isSeatEquilibrium`).

With preferences that are not single-peaked, free entry can also fail (`not_isEntryEquilibrium`).
Here each of three voters has another favorite, and the preferences go around in a circle.

Reference: Greenberg, *Coalition Structures*, in: *Handbook of Game Theory* 2 (1994), ch. 37, §7.
The numbers are our own. By a theorem of Weber (Theorem 7.6), eight is the smallest possible number
of voters for two seats.
-/

namespace GameTheoryLib.Examples.EightVoters

public section

/-- The points of the four positions. -/
@[expose] def position : Fin 4 → ℤ := ![0, 1, 3, 6]

/-- The homes of the voters. -/
@[expose] def home : Fin 8 → ℤ := ![0, 0, 0, 1, 1, 3, 6, 8]

/-- Voters like close positions. -/
@[expose] def payoff (i : Fin 8) (a : Fin 4) : ℤ := -|home i - position a|

private theorem ncard_partySupport {n k : ℕ} (u : Fin n → Fin k → ℤ) (X : Finset (Fin k))
    (a : Fin k) : (partySupport u X a).ncard =
      (Finset.univ.filter fun i => ∀ b ∈ X, b ≠ a → u i b < u i a).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [partySupport]

/-- All preferences are single-peaked. -/
theorem isSinglePeaked (i : Fin 8) :
    IsSinglePeaked (payoff i) ((![0, 0, 0, 1, 1, 2, 3, 3] : Fin 8 → Fin 4) i) := by
  constructor <;> revert i <;> decide

/-- If a party needs three votes, then the parties at `0` and `3` survive, and no other party can
enter. -/
theorem isEntryEquilibrium : IsEntryEquilibrium (fun S => 3 ≤ S.ncard) payoff {0, 2} := by
  intro a
  change 3 ≤ _ ↔ _
  rw [ncard_partySupport]
  revert a
  decide

/-- For a parliament with two seats, there is no equilibrium. -/
theorem not_isSeatEquilibrium (X : Finset (Fin 4)) : ¬ IsSeatEquilibrium 2 payoff X := by
  simp only [IsSeatEquilibrium, ncard_partySupport]
  revert X
  decide

/-- Three voters whose preferences go around in a circle. -/
@[expose] def circle (i a : Fin 3) : ℤ := (i + a : Fin 3).val

/-- If a party needs two of the three votes in the circle, then there is no entry equilibrium. -/
theorem not_isEntryEquilibrium (X : Finset (Fin 3)) :
    ¬ IsEntryEquilibrium (fun S => 2 ≤ S.ncard) circle X := by
  simp only [IsEntryEquilibrium, ncard_partySupport]
  revert X
  decide

end

end GameTheoryLib.Examples.EightVoters
