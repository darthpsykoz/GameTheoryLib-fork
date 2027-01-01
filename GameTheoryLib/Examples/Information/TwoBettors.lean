module

public import GameTheoryLib.Information.Knowledge.EquilibriumConditions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two bettors

A third player puts a coin on the table. Two bettors can each buy a ticket. The ticket of the first
one wins 1 on heads and loses 2 on tails. The ticket of the second one wins 1 on tails and loses 2
on heads. The first bettor is sure of heads, and the second one is sure of tails. Both buy.

All players are rational in every state, and all know the game and all conjectures. The conjectures
are even common belief, and they are independent. But in no Nash equilibrium do both bettors buy.
What fails is that the bettors disagree about the third player. With a common prior, such a
disagreement is not possible.
-/

namespace GameTheoryLib.Examples

public section

open Convexity MathlibExtras

namespace TwoBettors

/-- The gain of a bettor: a ticket wins 1 or loses 2. -/
def ticket (buys wins : Bool) : ℝ := if buys then if wins then 1 else -2 else 0

/-- The payoffs of the two bettors and of the player who puts the coin. -/
def payoff (a : Fin 3 → Bool) : Fin 3 → ℝ := ![ticket (a 0) (a 2), ticket (a 1) !(a 2), 0]

/-- The state is the side of the coin, where `true` means heads. The first bettor is sure of heads,
the second one is sure of tails, and the third player knows the side. -/
noncomputable def beliefs : ActionBeliefs (Fin 3) (fun _ => Bool) Bool where
  belief i ω := .single (![true, false, ω] i)
  coherent i ω ω' h := by
    have h' : ![true, false, ω] i = ω' := by
      by_contra hne
      simp [hne] at h
    subst h'
    fin_cases i <;> rfl
  act ω := ![true, true, ω]
  payoff _ := payoff
  act_eq i ω ω' h := by
    have h' : ![true, false, ω] i = ω' := by
      by_contra hne
      simp [hne] at h
    subst h'
    fin_cases i <;> rfl
  payoff_eq _ _ _ _ _ := rfl

/-- All players are rational in every state. -/
theorem isRational (i : Fin 3) (ω : Bool) : beliefs.IsRational i ω := by
  intro b
  fin_cases i <;> cases b <;>
    simp [beliefs, payoff, ticket, Function.update]

/-- The conjectures of the two bettors do not depend on the state, and the third player knows that
both bettors buy. So all conjectures are common belief. -/
theorem conjecture_eq (i : Fin 3) (ω ω' : Bool) :
    beliefs.conjecture i ω = beliefs.conjecture i ω' := by
  funext a
  fin_cases i <;>
    simp [ActionBeliefs.conjecture, beliefs, eventWeight, Set.indicator, Fin.forall_fin_succ]

/-- The conjectures are common belief. -/
theorem isCommonBelief_conjecture (ω : Bool) :
    beliefs.IsCommonBelief {ω' | ∀ j, beliefs.conjecture j ω' = beliefs.conjecture j ω} ω :=
  beliefs.isCommonBelief_iff.mpr fun ω' _ j => conjecture_eq j ω' ω

/-- The two bettors disagree about the third player. -/
theorem conjectureAbout_ne (ω : Bool) :
    beliefs.conjectureAbout 0 ω 2 ≠ beliefs.conjectureAbout 1 ω 2 := by
  simp [ActionBeliefs.conjectureAbout, beliefs, StdSimplex.single_injective.eq_iff]

/-- In each conjecture, the actions of the others are independent. -/
theorem hasIndependentConjecture (i : Fin 3) (ω : Bool) : beliefs.HasIndependentConjecture i ω := by
  intro a
  have h (y : Bool) (hy : beliefs.belief i ω = .single y) : beliefs.conjecture i ω a =
      ∏ k ∈ Finset.univ.erase i, (beliefs.conjectureAbout i ω k).weights (a k) := by
    simp [ActionBeliefs.conjecture, ActionBeliefs.conjectureAbout, hy, eventWeight,
      Set.indicator_apply, Finsupp.single_apply, Finset.prod_ite_zero]
  exact h _ rfl

/-- There is no Nash equilibrium in which both bettors buy a ticket. -/
theorem not_isNashEquilibrium (ω : Bool) (σ : Fin 3 → StdSimplex ℝ Bool) (h₀ : σ 0 = .single true)
    (h₁ : σ 1 = .single true) : ¬ (beliefs.game ω).mixedExtension.IsNashEquilibrium σ := by
  intro h
  have hpay (τ : Fin 3 → StdSimplex ℝ Bool) (i : Fin 3) :
      (beliefs.game ω).expectedPayoff τ i =
        (independentProduct τ).iConvexComb fun a => payoff a i :=
    (iConvexComb_independentProduct τ _).symm
  have hmem (τ : Fin 3 → StdSimplex ℝ Bool) (i : Fin 3) (b : Bool) (hτ : τ i = .single b)
      (a : Fin 3 → Bool) (ha : (independentProduct τ).weights a ≠ 0) : a i = b := by
    by_contra hne
    rw [independentProduct_weights] at ha
    refine ha (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    simp [hτ, Ne.symm hne]
  -- Without a ticket, a bettor gets 0.
  have hpos (i : Fin 3) (hi : ∀ a : Fin 3 → Bool, a i = false → payoff a i = 0) :
      0 ≤ (independentProduct σ).iConvexComb fun a => payoff a i := by
    have hi' := h i (StdSimplex.single false)
    change (beliefs.game ω).expectedPayoff _ i ≤ (beliefs.game ω).expectedPayoff σ i at hi'
    rw [hpay, hpay] at hi'
    refine le_trans (le_of_eq ?_) hi'
    refine ((iConvexComb_congr fun a ha => hi a ?_).trans (iConvexComb_const _ (0 : ℝ))).symm
    exact hmem _ i false (by simp [StrategicGame.deviate]) a ha
  have h0 := hpos 0 fun a ha => by simp [payoff, ticket, ha]
  have h1 := hpos 1 fun a ha => by simp [payoff, ticket, ha]
  -- Together, the two tickets lose 1.
  have hsum : ((independentProduct σ).iConvexComb fun a => payoff a 0 + payoff a 1) = -1 := by
    refine (iConvexComb_congr fun a ha => ?_).trans (iConvexComb_const _ (-1 : ℝ))
    cases h₂ : a 2 <;>
      norm_num [payoff, ticket, hmem σ 0 true h₀ a ha, hmem σ 1 true h₁ a ha, h₂]
  rw [iConvexComb_add] at hsum
  linarith

/-- The players have no common prior. -/
theorem not_isConsistent (P : StdSimplex ℝ Bool) : ¬ beliefs.IsConsistent P := by
  intro h
  have h₀ := h 0
  have h₁ := h 1
  simp only [beliefs, Matrix.cons_val_zero, Matrix.cons_val_one, iConvexComb_const] at h₀ h₁
  exact absurd (StdSimplex.single_injective (h₀.trans h₁.symm)) (by simp)

end TwoBettors

end

end GameTheoryLib.Examples
