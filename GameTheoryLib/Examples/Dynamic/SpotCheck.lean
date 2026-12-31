module

public import GameTheoryLib.Dynamic.AnnouncedInspection

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-!
# One inspection in two weeks

A restaurant can skip the cleaning of its kitchen in one of two weeks. The food inspector has time
for one visit. If nobody notices, then the restaurant gains one unit and the inspector loses one. If
the inspector notices, then the restaurant loses one unit and the inspector loses `1 / 2`.

In the equilibrium, the inspector comes in the first week with the probability `1 / 3`, and the
restaurant skips the cleaning in that week with the probability `2 / 3`. The inspector expects
`-2 / 3`. If the inspector publishes this plan at the start, then the restaurant can just as well
clean the kitchen until the visit. Now the inspector expects `-1 / 3`. The restaurant expects
`1 / 3` in both cases.
-/

namespace GameTheoryLib.Examples.SpotCheck

open SequentialInspection

public section

/-- The game at the start of the first week. -/
@[expose]
noncomputable def game : TwoPlayerGame LegalStrategy LegalStrategy ℝ :=
  continuation (1 / 2) 1 2 1 []

private theorem value_restaurant : value 1 2 1 1 = 1 / 3 := by
  norm_num [value, weight, Finset.sum_range_succ, Nat.choose]

private theorem value_inspector : value (-(1 / 2)) 2 1 1 = 2 / 3 := by
  norm_num [value, weight, Finset.sum_range_succ, Nat.choose]

variable {σ τ : LegalStrategy}

/-- The probabilities for the first week. -/
theorem first_week (h : IsSubgamePerfect (1 / 2) 1 2 1 σ τ) :
    (σ [] : ℝ) = 1 / 3 ∧ (τ [] : ℝ) = 2 / 3 := by
  obtain ⟨h₁, h₂⟩ := (isSubgamePerfect_iff (by norm_num) one_pos).1 h [] (by simp) (by simp)
  rw [h₁, h₂]
  constructor <;>
    norm_num [inspectProb, violateProb, value, weight, Finset.sum_range_succ, Nat.choose]

/-- The payoffs in the equilibrium. -/
theorem payoff_equilibrium (h : IsSubgamePerfect (1 / 2) 1 2 1 σ τ) :
    game.payoff₁ σ τ = -(2 / 3) ∧ game.payoff₂ σ τ = 1 / 3 := by
  have := h.payoff_eq (by norm_num) one_pos
  rwa [value_inspector, value_restaurant] at this

/-- The payoffs if the inspector publishes the plan. -/
theorem payoff_published : game.payoff₁ (announcement 1 2 1) legal = -(1 / 3) ∧
    game.payoff₂ (announcement 1 2 1) legal = 1 / 3 := by
  have := payoff_announcement (1 / 2) one_pos 2 1
  rwa [value_restaurant] at this

/-- No other published plan is better for the inspector. -/
theorem isStackelbergEquilibrium_published :
    game.IsStackelbergEquilibrium .optimistic (announcement 1 2 1) legal :=
  isStackelbergEquilibrium_announcement one_half_pos one_pos 2 1

end

end GameTheoryLib.Examples.SpotCheck
