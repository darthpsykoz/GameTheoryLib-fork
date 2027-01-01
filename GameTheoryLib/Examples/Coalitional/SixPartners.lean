module

public import GameTheoryLib.Coalitional.Seeing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Six partners

The players 3, 4 and 5 have one key each. A team consists of two keys and the right other player:
the teams are `{0, 3, 4}`, `{1, 3, 5}` and `{2, 4, 5}`. A coalition with a team is worth two, and
all players together are worth four. The three keys alone are worth one, and with another player
two. All other coalitions are worth nothing.

Each coalition sees the empty coalition and the coalition of all players. But the game is not exact.
The three teams together contain each key two times and each other player one time. So in the core,
the keys get at least `3 * 2 - 4 = 2`, and never only their worth one. This is a counterexample to a
claim in the source.

Reference: Weber, *Games in Coalitional Form* (1994), §9, p. 1296.
-/

namespace GameTheoryLib.Examples.SixPartners

open CoalitionalGame

public section

/-- The worth of a coalition as a natural number. -/
@[expose]
def worth (U : Finset (Fin 6)) : ℕ :=
  if U = Finset.univ then 4
  else if {0, 3, 4} ⊆ U ∨ {1, 3, 5} ⊆ U ∨ {2, 4, 5} ⊆ U then 2
  else if U = {3, 4, 5} then 1
  else if {3, 4, 5} ⊆ U then 2
  else 0

/-- The game of the six partners. -/
@[expose]
def game : CoalitionalGame (Fin 6) ℝ := ⟨fun U => worth U, by
  rw [show worth ∅ = 0 by decide]
  exact Nat.cast_zero⟩

/-- The worth in the game, by definition. -/
theorem game_worth (U : Finset (Fin 6)) : game.worth U = worth U := rfl

/-- These payoffs cover the worths of all parts of `S`, and their sum is the worth of `S`. -/
private def inner (S : Finset (Fin 6)) (i : Fin 6) : ℕ :=
  if S = Finset.univ then if i = 2 ∨ i = 3 then 2 else 0
  else
    let k : Fin 6 := if S = {3, 4, 5} then 3 else if 0 ∉ S then 5 else if 1 ∉ S then 4
      else if 2 ∉ S then 3 else if 5 ∉ S then 4 else 5
    if i = k then worth S else 0

/-- These prices for the players outside `S` cover what they can add to `S`. -/
private def outer (S : Finset (Fin 6)) (i : Fin 6) : ℕ :=
  if S = {3, 4, 5} then 1
  else if worth S = 2 then if ∀ j ∉ S, i ≤ j then 2 else 0
  else
    let p : Fin 6 × Fin 6 := if 4 ∉ S ∧ 5 ∉ S then (4, 5) else if 3 ∉ S ∧ 5 ∉ S then (3, 5)
      else if 3 ∉ S ∧ 4 ∉ S then (3, 4) else if 5 ∉ S then (0, 5) else if 4 ∉ S then (1, 4)
      else (2, 3)
    if i = p.1 ∨ i = p.2 then 2 else 0

private theorem inner_spec : ∀ S : Finset (Fin 6), worth S = ∑ i ∈ S, inner S i ∧
    ∀ U ⊆ S, worth U ≤ ∑ i ∈ U, inner S i := by
  decide +kernel

private theorem outer_spec : ∀ S : Finset (Fin 6),
    worth Finset.univ = worth S + ∑ i ∈ Finset.univ \ S, outer S i ∧
      ∀ U, S ⊆ U → worth U ≤ worth S + ∑ i ∈ U \ S, outer S i := by
  decide +kernel

/-- Each coalition sees the empty coalition and the coalition of all players. -/
theorem sees (S : Finset (Fin 6)) : game.Sees S ∅ ∧ game.Sees S Finset.univ := by
  constructor
  · refine (sees_iff_exists (Finset.empty_subset S)).2 ⟨fun i => inner S i, ?_, fun U _ hU => ?_⟩
    · rw [game.worth_empty, zero_add, Finset.sdiff_empty, game_worth]
      beta_reduce
      exact_mod_cast (inner_spec S).1
    · rw [game.worth_empty, zero_add, Finset.sdiff_empty, game_worth]
      beta_reduce
      exact_mod_cast (inner_spec S).2 U hU
  · refine ((sees_iff_exists (Finset.subset_univ S)).2
      ⟨fun i => outer S i, ?_, fun U hU _ => ?_⟩).symm
    · rw [game_worth, game_worth]
      beta_reduce
      exact_mod_cast (outer_spec S).1
    · rw [game_worth, game_worth]
      beta_reduce
      exact_mod_cast (outer_spec S).2 U hU

/-- In the core, the three keys always get at least two. -/
theorem two_le_of_mem_core {x : Fin 6 → ℝ} (hx : x ∈ game.core) : 2 ≤ x 3 + x 4 + x 5 := by
  have h₀ := hx.1
  rw [game_worth, show worth Finset.univ = 4 by decide] at h₀
  have h₁ := hx.2 {0, 3, 4}
  rw [game_worth, show worth {0, 3, 4} = 2 by decide] at h₁
  have h₂ := hx.2 {1, 3, 5}
  rw [game_worth, show worth {1, 3, 5} = 2 by decide] at h₂
  have h₃ := hx.2 {2, 4, 5}
  rw [game_worth, show worth {2, 4, 5} = 2 by decide] at h₃
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    at h₁ h₂ h₃
  rw [Fin.sum_univ_six] at h₀
  push_cast at h₀ h₁ h₂ h₃
  linarith

/-- The game is not exact. -/
theorem not_isExact : ¬ game.IsExact := by
  intro h
  obtain ⟨x, hx, h₁⟩ := h {3, 4, 5}
  rw [game_worth, show worth {3, 4, 5} = 1 by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h₁
  have := two_le_of_mem_core hx
  push_cast at h₁
  linarith

end

end GameTheoryLib.Examples.SixPartners
