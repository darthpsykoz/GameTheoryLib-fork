module

public import GameTheoryLib.Coalitional.AgendaVoting
public import GameTheoryLib.Examples.Coalitional.VotingPlane

import Mathlib.Tactic.FinCases

/-!
# The power of the agenda

Three voters decide between four options by majority. Option `1` defeats option `2`, option `2`
defeats option `3`, option `3` defeats option `0`, and option `0` defeats option `1`. So each option
wins for some agenda, and the person who writes the agenda decides alone.

Option `1` can win, too. But all three voters like option `0` better than option `1`. So a sequence
of votes can lead to a result that is bad for everybody, although all voters look ahead.

The same is true for votes in the plane if the ideal points of the voters are the corners of a
triangle: for all points `x` and `y`, some agenda with `x` has the winner `y`.
-/

namespace GameTheoryLib.Examples.LastWord

public section

open CoalitionalGame

/-- Two of three voters have to agree. -/
@[expose]
noncomputable def game : CoalitionalGame (Fin 3) ℝ := majorityGame 2 two_pos fun _ => 1

/-- The values of the four options for the three voters. -/
@[expose]
def value : Fin 3 → Fin 4 → ℕ := ![![3, 2, 1, 0], ![2, 1, 0, 3], ![1, 0, 3, 2]]

/-- The game is a voting game. -/
theorem isVotingGame : game.IsVotingGame :=
  (isStrongVotingGame_majorityGame two_pos (by simp)).toIsVotingGame

/-- Two voters who like an option better are enough. -/
private theorem defeats {a b : Fin 4} (i j : Fin 3) (hij : i ≠ j) (hi : value i b < value i a)
    (hj : value j b < value j a) : game.Defeats value a b :=
  ⟨{i, j}, by simp [game, majorityGame, hij], by simp [hi, hj]⟩

/-- Option `1` defeats option `2`. -/
theorem defeats_one_two : game.Defeats value 1 2 := defeats 0 1 (by decide) (by decide) (by decide)

/-- Option `2` defeats option `3`. -/
theorem defeats_two_three : game.Defeats value 2 3 :=
  defeats 0 2 (by decide) (by decide) (by decide)

/-- Option `3` defeats option `0`. -/
theorem defeats_three_zero : game.Defeats value 3 0 :=
  defeats 1 2 (by decide) (by decide) (by decide)

/-- All voters like option `0` better than option `1`. -/
theorem value_one_lt_value_zero (i : Fin 3) : value i 1 < value i 0 := by
  revert i
  decide

/-- Each option wins for some agenda that uses all options once. -/
theorem exists_winner_eq (a : Fin 4) : ∃ T : Agenda (Fin 4), T.options.Nodup ∧
    (∀ b, b ∈ T.options) ∧ T.winner (game.Defeats value) = a := by
  refine Agenda.exists_winner_eq fun b => ?_
  have h₀₁ : game.Defeats value 0 1 := defeats 0 1 (by decide) (by decide) (by decide)
  have h₁₂ := Relation.ReflTransGen.single defeats_one_two
  have h₂₃ := Relation.ReflTransGen.single defeats_two_three
  have h₃₀ := Relation.ReflTransGen.single defeats_three_zero
  have h₀₁ := Relation.ReflTransGen.single h₀₁
  have to_zero : Relation.ReflTransGen (game.Defeats value) a 0 := by
    fin_cases a
    exacts [.refl, h₁₂.trans (h₂₃.trans h₃₀), h₂₃.trans h₃₀, h₃₀]
  refine to_zero.trans ?_
  fin_cases b
  exacts [.refl, h₀₁, h₀₁.trans h₁₂, h₀₁.trans (h₁₂.trans h₂₃)]

/-- First, option `0` meets option `3`. The winner meets option `2`, and then the winner meets
option `1`. -/
@[expose]
def agenda : Agenda (Fin 4) := .node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)

/-- **A bad result.** All voters look ahead, and they get option `1`. But all of them like option
`0` better. -/
theorem result_agenda :
    agenda.result game (fun i => agenda.lookAhead game value i) = 1 := by
  rw [Agenda.result_lookAhead isVotingGame]
  simp [agenda, Agenda.winner, defeats_one_two, defeats_two_three, defeats_three_zero]

/-- Three voters live at the corners of a triangle. For all points `x` and `y`, some agenda with
`x` has the winner `y`. -/
theorem exists_winner_triangle (x y : VotingPlane.Plane) : ∃ T : Agenda VotingPlane.Plane,
    x ∈ T.options ∧ y ∈ T.options ∧
      T.winner ((VotingPlane.game 3 2 two_pos).Defeats (spatialValue VotingPlane.triangle)) = y :=
  Agenda.exists_winner_eq_of_reflTransGen (VotingPlane.transGen_triangle x y).to_reflTransGen

end

end GameTheoryLib.Examples.LastWord
