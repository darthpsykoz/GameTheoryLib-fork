module

public import GameTheoryLib.Information.Knowledge.Consistency

import Mathlib.Data.Fin.VecNotation

/-!
# Two mistaken players

It rains, it snows, or it is dry. If it is dry, then the first player is sure that it rains, and is
sure that this is common belief. The second player is sure of the same about snow. Both are wrong.

No common prior gives a positive probability to this state. But it is common belief that the true
state could come from a common prior. The players do not even agree on the states that matter.
-/

namespace GameTheoryLib.Examples.SharedMistake

open Convexity BeliefSpace

@[expose] public section

/-- The states of the world. -/
inductive Weather where
  | rain | dry | snow
  deriving DecidableEq

/-- What a player is sure of. The first player is `true`. -/
def guess : Bool → Weather → Weather
  | _, .rain => .rain
  | true, .dry => .rain
  | false, .dry => .snow
  | _, .snow => .snow

/-- In each state, each player is sure of one state.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 10.27, where the states
are `ω₁`, `ω₂` and `ω₃`. -/
noncomputable def space : BeliefSpace Bool Weather where
  belief i ω := .single (guess i ω)
  coherent i ω ω' h := by
    have : guess i ω = ω' := by
      by_contra h'
      exact h (by simp [h'])
    subst this
    cases i <;> cases ω <;> rfl

theorem mem_possible_iff {i : Bool} {ω ω' : Weather} :
    ω' ∈ space.possible i ω ↔ ω' = guess i ω := by
  change (StdSimplex.single (R := ℝ) (guess i ω)).weights ω' ≠ 0 ↔ _
  rcases eq_or_ne ω' (guess i ω) with h | h
  · simp [h]
  · simp [h]

/-- Rain is a belief subspace, and so is snow. -/
theorem isSubspace_singleton {ω : Weather} (h : ω ≠ .dry) : space.IsSubspace {ω} := by
  intro _ hω i ω' hω'
  obtain rfl := hω
  rw [mem_possible_iff.mp hω']
  revert h
  rename_i x
  cases i <;> cases x <;> first | exact fun _ => rfl | exact fun h => absurd rfl h

/-- Rain and snow are consistent, but the dry state is not. -/
theorem consistentStates_eq : space.consistentStates = {.dry}ᶜ := by
  ext ω
  constructor
  · rintro ⟨p, hp, hω⟩ rfl
    exact absurd (mem_possible_iff.mp (hp.mem_possible hω true)) (by decide)
  · intro h
    refine ⟨.single ω, fun i => ?_, by simp⟩
    refine (iConvexComb_single (R := ℝ) ω (space.belief i)).trans ?_
    cases i <;> cases ω <;> first | rfl | exact absurd rfl h

/-- If it is dry, then the state is inconsistent, but it is common belief that it is consistent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 10.80. -/
theorem isCommonBelief_consistentStates_dry : Weather.dry ∉ space.consistentStates ∧
    space.IsCommonBelief space.consistentStates .dry := by
  rw [consistentStates_eq]
  refine ⟨fun h => h rfl, space.isCommonBelief_iff.mpr fun ω h => ?_⟩
  obtain ⟨ω', -, i, hi⟩ := Relation.TransGen.tail'_iff.mp h
  rw [mem_possible_iff.mp hi]
  cases i <;> cases ω' <;> exact fun h => absurd h (by decide)

/-- If it is dry, then only rain matters for the first player, and only snow for the second.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 10.27. -/
theorem minimalFor_dry (i : Bool) : space.minimalFor i .dry = {guess i .dry} := by
  have h : space.IsSubspace {guess i .dry} := isSubspace_singleton (by cases i <;> decide)
  refine Set.Subset.antisymm ((space.isLeast_minimalFor i .dry).2
    ⟨h, fun ω hω => mem_possible_iff.mp hω⟩) (Set.singleton_subset_iff.mpr ?_)
  exact (space.isLeast_minimalFor i .dry).1.2 (mem_possible_iff.mpr rfl)

end

end GameTheoryLib.Examples.SharedMistake
