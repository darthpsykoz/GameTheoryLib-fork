module

public import GameTheoryLib.NormalForm.StrictlyPerfect
public import GameTheoryLib.NormalForm.TwoPlayer

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A game without a strictly perfect equilibrium

The column player has three actions, and the first one is always the best. If the column player uses
it, then the row player gets the same payoff with both actions. So only the mistakes of the column
player decide which action of the row player is better. If the second action is the more likely
mistake, then the row player has to use the first row. If the third action is more likely, then the
row player has to use the second row. No mixed strategy of the row player is close to both, so
there is no strictly perfect equilibrium.

This example is our own. It shows that a finite game does not always have a strictly perfect
equilibrium. In contrast, there is always a perfect equilibrium.
-/

namespace GameTheoryLib.Examples.MistakesDecide

open Convexity MathlibExtras StrategicGame

public section

/-- The payoffs of the row player depend on the row only if the column player makes a mistake. -/
@[expose] def bimatrix : TwoPlayerGame (Fin 2) (Fin 3) ℝ where
  payoff₁ := ![![1, 1, 0], ![1, 0, 1]]
  payoff₂ _ := ![1, 0, 0]

/-- The game with two players. -/
abbrev game : StrategicGame TwoPlayer ℝ := bimatrix.toStrategicGame

/-- If one mistake is more likely, then the row player uses the worse row only by mistake. -/
private theorem weights_row {ε : ∀ i, game.strategy i → ℝ} {ν : game.mixedExtension.Profile}
    (hε : ∀ i a, 0 < ε i a) (h : game.IsPerturbedEquilibrium ε ν) :
    (ε .col (2 : Fin 3) < ε .col (1 : Fin 3) → (ν .row).weights (1 : Fin 2) =
      ε .row (1 : Fin 2)) ∧
    (ε .col (1 : Fin 3) < ε .col (2 : Fin 3) → (ν .row).weights (0 : Fin 2) =
      ε .row (0 : Fin 2)) := by
  have : ∀ i, Finite (game.strategy i) := by
    rintro (_ | _)
    · exact inferInstanceAs (Finite (Fin 2))
    · exact inferInstanceAs (Finite (Fin 3))
  have h₁ := (isPerturbedEquilibrium_iff (fun i a => (hε i a).le) h.1).1 h
  have hcol (b : Fin 3) (hb : b ≠ 0) : (ν .col).weights b = ε .col b := by
    refine h₁ .col b (0 : Fin 3) ?_
    refine (TwoPlayerGame.expectedPayoff_deviate_col bimatrix ν b).trans_lt
      (lt_of_lt_of_eq ?_ (TwoPlayerGame.expectedPayoff_deviate_col bimatrix ν 0).symm)
    refine (iConvexComb_const (ν .row : MixedStrategy (Fin 2)) (![1, 0, 0] b : ℝ)).trans_lt
      (lt_of_lt_of_eq ?_
        (iConvexComb_const (ν .row : MixedStrategy (Fin 2)) (![1, 0, 0] 0 : ℝ)).symm)
    fin_cases b
    · exact absurd rfl hb
    · simp
    · simp
  have hrow (a : Fin 2) : game.expectedPayoff (deviate ν .row (.single a)) .row =
      ∑ b : Fin 3, (ν .col).weights b * bimatrix.payoff₁ a b :=
    (TwoPlayerGame.expectedPayoff_deviate_row bimatrix ν a).trans
      (iConvexComb_eq_univ_sum (ι := Fin 3) _ _)
  have h₂ := hcol 1 (by decide)
  have h₃ := hcol 2 (by decide)
  constructor <;> intro hlt
  · refine h₁ .row (1 : Fin 2) (0 : Fin 2) ?_
    rw [hrow, hrow, Fin.sum_univ_three, Fin.sum_univ_three, h₂, h₃]
    simpa [bimatrix] using hlt
  · refine h₁ .row (0 : Fin 2) (1 : Fin 2) ?_
    rw [hrow, hrow, Fin.sum_univ_three, Fin.sum_univ_three, h₂, h₃]
    simpa [bimatrix] using hlt

/-- **There is no strictly perfect equilibrium** in this game. -/
theorem not_isStrictlyPerfectEquilibrium (μ : game.mixedExtension.Profile) :
    ¬game.IsStrictlyPerfectEquilibrium μ := by
  intro h
  obtain ⟨δ, hδ, h⟩ := h (1 / 4) (by norm_num)
  obtain ⟨t, ht₀, ht⟩ := exists_between (lt_min hδ (show (0 : ℝ) < 1 / 4 by norm_num))
  have ht₁ := ht.trans_le (min_le_left _ _)
  have ht₂ := ht.trans_le (min_le_right _ _)
  -- The mistakes in the columns have the probabilities `r b`.
  have key (r : Fin 3 → ℝ) (hr₀ : ∀ b, 0 < r b) (hr : ∀ b, r b < δ) :
      ∃ ν : game.mixedExtension.Profile,
        |(ν .row).weights (0 : Fin 2) - (μ .row).weights (0 : Fin 2)| < 1 / 4 ∧
        (r 2 < r 1 → (ν .row).weights (1 : Fin 2) = t) ∧
        (r 1 < r 2 → (ν .row).weights (0 : Fin 2) = t) := by
    let ε : ∀ i, game.strategy i → ℝ := fun | .row => fun _ => t | .col => r
    have hε₀ : ∀ i a, 0 < ε i a := by
      rintro (_ | _) a
      · exact ht₀
      · exact hr₀ a
    have hε : ∀ i a, ε i a < δ := by
      rintro (_ | _) a
      · exact ht₁
      · exact hr a
    obtain ⟨ν, hν, hc⟩ := h ε hε₀ hε
    exact ⟨ν, hc .row (0 : Fin 2), weights_row hε₀ hν⟩
  obtain ⟨ν₁, hc₁, e₁, -⟩ := key ![t, t, t / 2] (by intro b; fin_cases b <;> simp [ht₀])
    (by intro b; fin_cases b <;> simp <;> linarith)
  obtain ⟨ν₂, hc₂, -, e₂⟩ := key ![t, t / 2, t] (by intro b; fin_cases b <;> simp [ht₀])
    (by intro b; fin_cases b <;> simp <;> linarith)
  replace e₁ := e₁ (show t / 2 < t by linarith)
  replace e₂ := e₂ (show t / 2 < t by linarith)
  have hs : (ν₁ .row).weights (0 : Fin 2) + (ν₁ .row).weights (1 : Fin 2) = 1 := by
    let q : MixedStrategy (Fin 2) := ν₁ .row
    exact (Fin.sum_univ_two q.weights).symm.trans q.total_of_fintype
  have a₁ := abs_lt.1 hc₁
  have a₂ := abs_lt.1 hc₂
  linarith [a₁.1, a₁.2, a₂.1, a₂.2]

end

end GameTheoryLib.Examples.MistakesDecide
