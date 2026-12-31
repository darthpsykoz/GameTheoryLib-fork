module

public import GameTheoryLib.Information.Bayesian.Subjective
public import Mathlib.Data.Fin.VecNotation

import GameTheoryLib.Information.Knowledge.Betting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A game in which the beliefs do not fit together

There are two players with two types each, so there are four states. Each type has a belief about
the type of the other player. No common prior explains these beliefs. We show this with a bet from
which both players always expect to gain.

The game still has a Bayesian equilibrium. Every type mixes both actions there, and every type
expects a positive payoff.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 10.41.
-/

namespace GameTheoryLib.Examples.IncompatibleBeliefs

@[expose] public section

open Convexity MathlibExtras SubjectiveGame

/-- The probability that a type gives to the first type of the other player. -/
noncomputable def chance : Fin 2 → Fin 2 → ℝ := ![![3 / 7, 2 / 3], ![1 / 2, 4 / 5]]

/-- A mixture of two elements, where the first one has the probability `x`. -/
noncomputable def mix {A : Type*} (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) (a b : A) : StdSimplex ℝ A :=
  .duple a b h.1 (sub_nonneg.mpr h.2) (add_sub_cancel x 1)

private theorem iConvexComb_mix {A : Type*} (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) (a b : A) (f : A → ℝ) :
    (mix x h a b).iConvexComb f = x * f a + (1 - x) * f b := by
  classical
  rw [iConvexComb_eq_sum, mix, StdSimplex.duple]
  rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  rfl

/-- The payoffs of both players in a state: first the state, then the actions. -/
def table : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![![![2, 0], ![0, 1]], ![![0, 0], ![1, 0]]], ![![![0, 0], ![0, 0]], ![![1, 1], ![1, 0]]]],
    ![![![![0, 0], ![0, 0]], ![![1, 1], ![0, 0]]], ![![![0, 0], ![2, 1]], ![![0, 0], ![0, 2]]]]]

/-- The entries of `chance` are probabilities. -/
theorem chance_mem (i τ : Fin 2) : 0 ≤ chance i τ ∧ chance i τ ≤ 1 := by
  fin_cases i <;> fin_cases τ <;> norm_num [chance]

/-- The game: a state is a pair of types. -/
noncomputable def game : SubjectiveGame (Fin 2) (Fin 2 × Fin 2) fun _ => Fin 2 where
  type := ![Prod.fst, Prod.snd]
  belief := ![fun τ => mix (chance 0 τ) (chance_mem 0 τ) (τ, 0) (τ, 1),
    fun τ => mix (chance 1 τ) (chance_mem 1 τ) (0, τ) (1, τ)]
  type_eq i τ ω h := by
    contrapose! h
    obtain ⟨a, b⟩ := ω
    fin_cases i <;> simp_all [mix, StdSimplex.duple]
  action _ _ := Fin 2
  payoff ω a := table ω.1 ω.2 (a 0) (a 1)

/-- A bet: the first player receives this amount from the second player. -/
def bet : Fin 2 × Fin 2 → ℝ := fun ω => (![![9, -6], ![-10, 22]] : Fin 2 → Fin 2 → ℝ) ω.1 ω.2

/-- Both players always expect to gain from the bet. -/
theorem bet_gain (ω : Fin 2 × Fin 2) : 0 < (game.beliefSpace.belief 0 ω).iConvexComb bet ∧
    (game.beliefSpace.belief 1 ω).iConvexComb bet < 0 := by
  obtain ⟨a, b⟩ := ω
  fin_cases a <;> fin_cases b <;>
    norm_num [-iConvexComb_eq_sum, beliefSpace, game, bet, chance, iConvexComb_mix]

/-- No common prior explains the beliefs. -/
theorem not_exists_isConsistent : ¬ ∃ p, game.beliefSpace.IsConsistent p := fun h =>
  (BeliefSpace.exists_isConsistent_iff_fin_two _).mp h ⟨bet, bet_gain⟩

/-- The probability of the first action for each type in the equilibrium. -/
noncomputable def play : Fin 2 → Fin 2 → ℝ := ![![3 / 5, 2 / 5], ![7 / 9, 2 / 9]]

/-- The entries of `play` are probabilities. -/
theorem play_mem (i τ : Fin 2) : 0 ≤ play i τ ∧ play i τ ≤ 1 := by
  fin_cases i <;> fin_cases τ <;> norm_num [play]

/-- The equilibrium. -/
noncomputable def profile : game.Profile :=
  fun i τ => mix (play i τ) (play_mem i τ) (A := Fin 2) 0 1

private theorem belief_zero (τ : Fin 2) :
    game.belief 0 τ = mix (chance 0 τ) (chance_mem 0 τ) (τ, 0) (τ, 1) := rfl

private theorem belief_one (τ : Fin 2) :
    game.belief 1 τ = mix (chance 1 τ) (chance_mem 1 τ) (0, τ) (1, τ) := rfl

private theorem eq_zero_or_eq_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem statePayoff_eq (σ : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2)) (i : Fin 2)
    (ω : Fin 2 × Fin 2) : game.statePayoff σ i ω = (σ 0 ω.1).iConvexComb fun a =>
      (σ 1 ω.2).iConvexComb fun b => table ω.1 ω.2 a b i := by
  let (j : Fin 2) : Fintype ((game.stateGame ω).strategy j) :=
    inferInstanceAs (Fintype (Fin 2))
  refine ((game.stateGame ω).expectedPayoff_eq_sum _ i).trans ?_
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _ (fun a : Fin 2 × Fin 2 =>
    (σ 0 ω.1).weights a.1 *
      ((σ 1 ω.2).weights a.2 * table ω.1 ω.2 a.1 a.2 i))
    fun a => ?_).trans ?_
  · rw [Fin.prod_univ_two, mul_assoc]
    rfl
  · rw [iConvexComb_eq_univ_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iConvexComb_eq_univ_sum, Finset.mul_sum]

private theorem interimPayoff_eq (σ : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2)) (i τ : Fin 2) :
    game.interimPayoff σ i τ = (game.belief i τ).iConvexComb fun ω =>
      (σ 0 ω.1).iConvexComb fun a => (σ 1 ω.2).iConvexComb fun b => table ω.1 ω.2 a b i :=
  iConvexComb_congr fun ω _ => statePayoff_eq σ i ω

/-- The payoffs that the types expect in the equilibrium. The source has `86 / 225` for the last
one, which is a mistake in the arithmetic. -/
theorem interimPayoff_profile (i τ : Fin 2) : game.interimPayoff profile i τ =
    (![![2 / 3, 14 / 27], ![3 / 10, 8 / 25]] : Fin 2 → Fin 2 → ℝ) i τ := by
  refine (interimPayoff_eq (fun i τ => mix (play i τ) (play_mem i τ) 0 1) i τ).trans ?_
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    simp only [belief_zero, belief_one, iConvexComb_mix] <;>
    fin_cases τ <;> norm_num [chance, play, table]

/-- In the equilibrium, every type is indifferent between their actions. -/
theorem interimPayoff_deviateAt_profile (i τ : Fin 2) (a : game.action i τ) :
    game.interimPayoff (game.deviateAt profile i τ (.single a)) i τ =
      game.interimPayoff profile i τ := by
  rw [interimPayoff_profile]
  change Fin 2 at a
  let s : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2) := fun i τ => mix (play i τ) (play_mem i τ) 0 1
  refine (interimPayoff_eq (Function.update s i (Function.update (s i) τ (.single a))) i τ).trans ?_
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one τ with rfl | rfl <;>
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
    simp only [belief_zero, belief_one, iConvexComb_mix, Function.update_self] <;>
    norm_num [-iConvexComb_eq_sum, s, iConvexComb_mix, chance, play, table]

/-- The mixtures form a Bayesian equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 10.41. -/
theorem isBayesianEquilibrium_profile : game.IsBayesianEquilibrium profile :=
  fun i τ a => (interimPayoff_deviateAt_profile i τ a).le

end

end GameTheoryLib.Examples.IncompatibleBeliefs
