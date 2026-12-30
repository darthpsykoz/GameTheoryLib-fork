module

public import GameTheoryLib.NormalForm.Perfect

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Nothing to lose

Two players get one unit each if both agree to a deal, and nothing otherwise. If one player
refuses, then the other one has nothing to lose by refusing as well, so this is also an equilibrium.
It is not perfect: if there is a small chance that the other player agrees by mistake, then it is
better to agree.
-/

namespace GameTheoryLib.Examples.NothingToLose

open Convexity StrategicGame

public section

/-- Both players get one unit iff both agree.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 7.21. -/
abbrev game : StrategicGame (Fin 2) ℝ where
  strategy _ := Bool
  payoff σ _ := if σ 0 = true ∧ σ 1 = true then 1 else 0

/-- To refuse is an equilibrium. -/
theorem isNashEquilibrium_refuse :
    game.mixedExtension.IsNashEquilibrium fun _ => .single false := by
  refine (game.isNashEquilibrium_mixedExtension_iff _).2 fun i a _ b => ?_
  have (c : Bool) : deviate (G := game.mixedExtension) (fun _ => .single false) i (.single c) =
      fun j => .single (deviate (G := game) (fun _ => false) i c j) :=
    funext fun j => (Function.apply_update (fun _ (c : Bool) => StdSimplex.single c) _ i c j).symm
  rw [this, this, expectedPayoff_single, expectedPayoff_single]
  fin_cases i <;> simp [game, deviate]

/-- The only perfect equilibrium is that both agree.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 7.21 and Theorem
7.28. -/
theorem isPerfectEquilibrium_iff_eq {μ : game.mixedExtension.Profile} :
    game.IsPerfectEquilibrium μ ↔ μ = fun _ => .single true := by
  have (i : Fin 2) : Finite (game.strategy i) := inferInstanceAs (Finite Bool)
  have (i : Fin 2) : Nonempty (game.strategy i) := inferInstanceAs (Nonempty Bool)
  have huniq {μ : game.mixedExtension.Profile} (h : game.IsPerfectEquilibrium μ) :
      μ = fun _ => .single true := by
    funext i
    have h₀ : (μ i).weights false = 0 := by
      refine h.weights_eq_zero (.single true) (fun σ => ?_) ⟨fun _ => true, ?_⟩
      · rw [iConvexComb_single]
        fin_cases i <;> simp [game, deviate] <;> split <;> norm_num
      · rw [iConvexComb_single]
        fin_cases i <;> simp [game, deviate]
    let (i : Fin 2) : Fintype (game.strategy i) := inferInstanceAs (Fintype Bool)
    have h₁ : (μ i).weights true + (μ i).weights false = 1 := by
      simpa using (μ i).total_of_fintype
    refine StdSimplex.ext (Finsupp.ext fun b => ?_)
    cases b
    · simpa using h₀
    · simpa [h₀] using h₁
  refine ⟨huniq, ?_⟩
  rintro rfl
  obtain ⟨ν, hν⟩ := game.exists_isPerfectEquilibrium
  exact huniq hν ▸ hν

end

end GameTheoryLib.Examples.NothingToLose
