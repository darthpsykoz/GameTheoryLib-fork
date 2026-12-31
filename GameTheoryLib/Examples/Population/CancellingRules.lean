module

public import GameTheoryLib.Population.Revision

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two good rules that cancel each other

There are three actions. The last action always earns `1`, and the other two earn `0`. So the only
Nash equilibrium is the state in which everybody uses the last action.

We take two rules. For each of them, the drift is zero only at the equilibrium
(`hasNashStationarity_first`, `hasNashStationarity_second`). But if one half of the population uses
the first rule and the other half the second rule, then the drift is also zero in the state with the
shares `1/4`, `1/4` and `1/2` (`drift_mixture_mixed`). This state is not an equilibrium. The first
rule moves agents from action `0` to action `1`, and the second rule moves the same number back.

So Nash stationarity of all parts is not enough for the whole population
(`not_hasNashStationarity_mixture`). It is enough if agents move to better actions on average, see
`PopulationGame.hasNashStationarity_mixture`.
-/

namespace GameTheoryLib.Examples.CancellingRules

public section

open Convexity PopulationGame

/-- Only the last action earns something. -/
@[expose]
def game : PopulationGame (Fin 3) := ⟨fun _ => ![0, 0, 1]⟩

/-- Agents switch from `0` to `1` at the rate `1`, from `1` to `2` at the rate `1/4`, and from `2`
to `0` at half of the share of `0`. -/
@[expose]
noncomputable def first (x : StdSimplex ℝ (Fin 3)) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, 0, 1 / 4], ![x.weights 0 / 2, 0, 0]]

/-- The first rule with the actions `0` and `1` exchanged. -/
@[expose]
noncomputable def second (x : StdSimplex ℝ (Fin 3)) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 1 / 4], ![1, 0, 0], ![0, x.weights 1 / 2, 0]]

variable {x : StdSimplex ℝ (Fin 3)}

private theorem total (x : StdSimplex ℝ (Fin 3)) :
    x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
  simp [← Fin.sum_univ_three]

/-- In the only equilibrium, nobody uses the first two actions. -/
theorem isNashEquilibrium_iff :
    game.IsNashEquilibrium x ↔ x.weights 0 = 0 ∧ x.weights 1 = 0 := by
  have h₀ := x.weights_nonneg 0
  have h₁ := x.weights_nonneg 1
  have h := total x
  rw [isNashEquilibrium_iff_forall_payoff_le, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [groupPayoff_eq_sum, Fin.sum_univ_three, game]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, mul_zero, mul_one, zero_add]
  constructor
  · rintro ⟨-, -, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem drift_first (x : StdSimplex ℝ (Fin 3)) : drift first x =
    ![x.weights 2 * (x.weights 0 / 2) - x.weights 0, x.weights 0 - x.weights 1 * (1 / 4),
      x.weights 1 * (1 / 4) - x.weights 2 * (x.weights 0 / 2)] := by
  funext a
  fin_cases a <;> simp [drift, first, Fin.sum_univ_three]

private theorem drift_second (x : StdSimplex ℝ (Fin 3)) : drift second x =
    ![x.weights 1 - x.weights 0 * (1 / 4), x.weights 2 * (x.weights 1 / 2) - x.weights 1,
      x.weights 0 * (1 / 4) - x.weights 2 * (x.weights 1 / 2)] := by
  funext a
  fin_cases a <;> simp [drift, second, Fin.sum_univ_three]

/-- The first rule rests exactly at the equilibrium. -/
theorem hasNashStationarity_first : game.HasNashStationarity first := by
  intro x
  rw [isNashEquilibrium_iff, drift_first, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h₀, h₁, -⟩
    have h₂ := x.weights_apply_le_one 2
    have h₃ := x.weights_nonneg 0
    have h₄ : x.weights 0 = 0 := by nlinarith
    exact ⟨h₄, by linarith⟩
  · rintro ⟨h₀, h₁⟩
    simp [h₀, h₁]

/-- The second rule rests exactly at the equilibrium. -/
theorem hasNashStationarity_second : game.HasNashStationarity second := by
  intro x
  rw [isNashEquilibrium_iff, drift_second, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h₀, h₁, -⟩
    have h₂ := x.weights_apply_le_one 2
    have h₃ := x.weights_nonneg 1
    have h₄ : x.weights 1 = 0 := by nlinarith
    exact ⟨by linarith, h₄⟩
  · rintro ⟨h₀, h₁⟩
    simp [h₀, h₁]

/-- The state with the shares `1/4`, `1/4` and `1/2`. -/
noncomputable def mixed : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 4, 1 / 4, 1 / 2]
  nonneg a := by
    change (0 : ℝ) ≤ (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) a
    fin_cases a <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) a = 1
    norm_num [Fin.sum_univ_three]

private theorem mixed_weights (a : Fin 3) :
    mixed.weights a = (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) a := rfl

/-- **The rules cancel each other.** If each rule is used by one half of the population, then the
drift is zero in the state `mixed`. -/
theorem drift_mixture_mixed (a : Fin 3) :
    drift (mixture (fun _ => 1 / 2) ![first, second]) mixed a = 0 := by
  rw [drift_mixture, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, drift_first, drift_second, mixed_weights]
  fin_cases a <;> norm_num

/-- **Nash stationarity of all rules is not enough** for the whole population.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Proposition
174, states the opposite. -/
theorem not_hasNashStationarity_mixture :
    ¬ game.HasNashStationarity (mixture (fun _ => 1 / 2) ![first, second]) := by
  intro h
  have h₁ := (isNashEquilibrium_iff.1 ((h mixed).1 drift_mixture_mixed)).1
  norm_num [mixed_weights] at h₁

end

end GameTheoryLib.Examples.CancellingRules
