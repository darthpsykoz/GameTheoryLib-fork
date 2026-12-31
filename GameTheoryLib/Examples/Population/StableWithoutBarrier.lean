module

public import GameTheoryLib.Examples.Population.RockPaperScissors
public import GameTheoryLib.Population.MixedTypes
public import GameTheoryLib.Population.ScaledColumns

import GameTheoryLib.Population.Carrier
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A state that attracts all paths but is not evolutionarily stable

Play rock, paper, scissors, where a win is worth two and a loss costs one. Then multiply all payoffs
against the third action by three. The state with the shares `3/7`, `3/7` and `1/7` is a Nash
equilibrium. It attracts all paths of the replicator dynamics that use all actions
(`tendsto_state`), and paths that start close to it stay close to it (`eventually_forall_mem`). But
it does not resist all mutants (`not_resistsMutants`).

So if some agents use a certain mixed strategy, then the population can leave this state
(`exists_not_attracts`).

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §5.1, says that there are examples in the literature. This one is our own.
-/

namespace GameTheoryLib.Examples.StableWithoutBarrier

public section

open Convexity Filter MathlibExtras PopulationGame
open scoped Topology

/-- The payoffs of the row against the column. -/
@[expose] def payoff : Fin 3 → Fin 3 → ℝ := ![![0, -1, 6], ![2, 0, -3], ![-1, 2, 0]]

/-- The state with the shares `3/7`, `3/7` and `1/7`. -/
noncomputable def state : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![3 / 7, 3 / 7, 1 / 7]
  nonneg a := by fin_cases a <;> simp <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [Fin.sum_univ_three]
    norm_num

private theorem weights_state (a : Fin 3) : state.weights a = ![3 / 7, 3 / 7, 1 / 7] a := rfl

/-- The factors of the columns. -/
private def factor : Fin 3 → ℝ := ![1, 1, 3]

private theorem factor_pos (a : Fin 3) : 0 < factor a := by
  fin_cases a <;> simp [factor]

private theorem payoff_eq :
    payoff = fun a b => RockPaperScissors.payoffs 2 1 a b * factor b := by
  funext a b
  fin_cases a <;> fin_cases b <;> simp [payoff, RockPaperScissors.payoffs, factor]
  norm_num

private theorem isGloballyEvolutionarilyStable_rescale :
    (matching (RockPaperScissors.payoffs 2 1)).IsGloballyEvolutionarilyStable
      (rescale factor factor_pos state) := by
  have h : rescale factor factor_pos state = RockPaperScissors.center := by
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
    rw [weights_rescale, RockPaperScissors.weights_center, Fin.sum_univ_three]
    fin_cases a <;> simp [weights_state, factor] <;> norm_num
  rw [h]
  exact RockPaperScissors.isGloballyEvolutionarilyStable_center one_lt_two

/-- The state is a Nash equilibrium. All actions earn the same against it. -/
theorem isNashEquilibrium_state : (matching payoff).IsNashEquilibrium state := by
  have h (a : Fin 3) : (matching payoff).payoff state a = 3 / 7 := by
    simp only [matching, iConvexComb_eq_univ_sum, Fin.sum_univ_three, weights_state]
    fin_cases a <;> simp [payoff] <;> norm_num
  have h₁ (y : StdSimplex ℝ (Fin 3)) : (matching payoff).groupPayoff y state = 3 / 7 :=
    (iConvexComb_congr fun a _ => h a).trans (iConvexComb_const y _)
  exact fun y => by rw [h₁, h₁]

/-- **The state attracts all paths** of the replicator dynamics that use all actions. -/
theorem tendsto_state {x : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : (matching payoff).IsReplicatorSolution x) (h₀ : ∀ a, 0 < (x 0).weights a) :
    Tendsto x atTop (𝓝 state) := by
  rw [payoff_eq] at hx
  exact tendsto_scaledColumns factor_pos isGloballyEvolutionarilyStable_rescale hx fun a _ => h₀ a

/-- Paths that start close to the state stay close to it. -/
theorem eventually_forall_mem {U : Set (StdSimplex ℝ (Fin 3))} (hU : U ∈ 𝓝 state) :
    ∀ᶠ y in 𝓝 state, ∀ x, (matching payoff).IsReplicatorSolution x → x 0 = y →
      ∀ t, 0 ≤ t → x t ∈ U := by
  rw [payoff_eq]
  exact eventually_forall_mem_scaledColumns factor_pos isGloballyEvolutionarilyStable_rescale hU

/-- **The state does not resist all mutants.** -/
theorem not_resistsMutants : ¬(matching payoff).ResistsMutants state := by
  intro h
  have h₁ := h.sum_mul_lt_zero (z := ![0, 1, -1])
    (fun a ha => by fin_cases a <;> norm_num [weights_state] at ha)
    (by simp [Fin.sum_univ_three]) fun h => by simpa using congrFun h 1
  simp only [Fin.sum_univ_three, payoff] at h₁
  norm_num at h₁

/-- For some types of agents with mixed strategies, the state does not attract all mean strategies
close to it. -/
theorem exists_not_attracts : ∃ (n : ℕ) (r : Fin n → StdSimplex ℝ (Fin 3)),
    (∃ z : StdSimplex ℝ (Fin n), z.iConvexComb r = state) ∧
      ¬∀ᶠ m in 𝓝 state, ∀ x, (mixedTypes payoff r).IsReplicatorSolution x →
        (x 0).iConvexComb r = m → Tendsto (fun t => (x t).iConvexComb r) atTop (𝓝 state) := by
  by_contra! h
  exact not_resistsMutants (resistsMutants_iff_forall_attracts.2 h)

end

end GameTheoryLib.Examples.StableWithoutBarrier
