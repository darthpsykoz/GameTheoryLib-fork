module

public import GameTheoryLib.Population.LogitLearning

import GameTheoryLib.Population.RevisionExistence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two channels with different capacities

Many users of a wireless network choose one of two channels. The data rate falls with the load. If
the share `s` of all users is on a channel, then the first channel gives the rate `5 - 3 * s`, and
the second channel gives `4 - 3 * s`. In the only equilibrium, two thirds of the users are on the
first channel, and all users have the rate `3` (`isNashEquilibrium_iff`).

Let all users start on the second channel. If they only imitate each other, then they stay there
forever (`isReplicatorSolution_crowded`), because nobody shows that the first channel is better. If
they compare the rates of the channels, then the loads converge to the equilibrium, for each start
(`tendsto_comparisonRule`). It is enough if one of a hundred users compares the rates and all others
imitate (`tendsto_few_compare`).

With the logit rule, users sometimes choose the worse channel. The loads still converge, but not to
the equilibrium. In the limit, nobody can gain more than `η * log 2` (`exists_tendsto_logitRule`).
-/

namespace GameTheoryLib.Examples.ChannelLearning

public section

open Convexity Filter PopulationGame
open scoped Topology

/-- The data rates of the two channels as functions of the load. -/
@[expose]
def rate (a : Fin 2) (s : ℝ) : ℝ := ![5, 4] a - 3 * s

/-- Two thirds of the users are on the first channel. -/
noncomputable def balanced : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![2 / 3, 1 / 3]
  nonneg a := by
    change (0 : ℝ) ≤ (![2 / 3, 1 / 3] : Fin 2 → ℝ) a
    fin_cases a <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, (![2 / 3, 1 / 3] : Fin 2 → ℝ) a = 1
    norm_num [Fin.sum_univ_two]

/-- The shares of the channels in the balanced state. -/
theorem balanced_weights (a : Fin 2) :
    balanced.weights a = (![2 / 3, 1 / 3] : Fin 2 → ℝ) a := by
  rfl

private theorem continuous_rate (a : Fin 2) : Continuous (rate a) :=
  continuous_const.sub (continuous_const.mul continuous_id)

private theorem strictAnti_rate (a : Fin 2) : StrictAnti (rate a) := fun s t h => by
  simp only [rate]
  linarith

private theorem isNashEquilibrium_balanced : (loadGame rate).IsNashEquilibrium balanced := by
  rw [isNashEquilibrium_iff_forall_payoff_le]
  intro a
  simp only [groupPayoff_eq_sum, Fin.sum_univ_two, loadGame, rate, balanced_weights]
  fin_cases a <;> norm_num

/-- The balanced state is the only equilibrium. -/
theorem isNashEquilibrium_iff {x : StdSimplex ℝ (Fin 2)} :
    (loadGame rate).IsNashEquilibrium x ↔ x = balanced := by
  obtain ⟨z, hz, -⟩ := exists_forall_tendsto_loadGame continuous_rate strictAnti_rate
  rw [hz, ← (hz balanced).1 isNashEquilibrium_balanced]

private theorem tendsto_of_rule {ρ : StdSimplex ℝ (Fin 2) → Fin 2 → Fin 2 → ℝ}
    (hd : ∀ a, Continuous fun x => drift ρ x a) (hρ : (loadGame rate).HasPositiveCorrelation ρ)
    (hρ' : (loadGame rate).HasNashStationarity ρ) {x : ℝ → StdSimplex ℝ (Fin 2)}
    (hx : IsRevisionPath ρ x) : Tendsto x atTop (𝓝 balanced) := by
  obtain ⟨z, hz, h⟩ := exists_forall_tendsto_loadGame continuous_rate strictAnti_rate
  rw [(hz balanced).1 isNashEquilibrium_balanced]
  exact h ρ hd hρ hρ' x hx

private theorem continuous_payoff (a : Fin 2) :
    Continuous fun x => (loadGame rate).payoff x a :=
  continuous_payoff_loadGame continuous_rate a

/-- **Comparing the channels** leads to the equilibrium, for each start. -/
theorem tendsto_comparisonRule {γ : ℝ} (hγ : 0 < γ) {x : ℝ → StdSimplex ℝ (Fin 2)}
    (hx : IsRevisionPath ((loadGame rate).comparisonRule γ) x) :
    Tendsto x atTop (𝓝 balanced) :=
  tendsto_of_rule (continuous_drift (continuous_comparisonRule continuous_payoff hγ.le))
    (hasPositiveCorrelation_comparisonRule hγ) (hasNashStationarity_comparisonRule hγ) hx

/-- For each start there is a path that compares the channels. -/
theorem exists_isRevisionPath {γ : ℝ} (hγ : 1 ≤ γ) (p : StdSimplex ℝ (Fin 2)) :
    ∃ x, IsRevisionPath ((loadGame rate).comparisonRule γ) x ∧ x 0 = p := by
  refine IsLipschitz.exists_isRevisionPath_comparisonRule (K := 3) (fun x y a => ?_) hγ p
  have h₁ : (loadGame rate).payoff x a - (loadGame rate).payoff y a =
      -3 * (x.weights a - y.weights a) := by
    simp only [loadGame, rate]
    ring
  rw [h₁, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun a => |x.weights a - y.weights a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    (by norm_num)

/-- **Only imitating** can be a trap. If all users are on the second channel, then they stay there,
although the first channel is better. -/
theorem isReplicatorSolution_crowded :
    (loadGame rate).IsReplicatorSolution fun _ => .single 1 := by
  refine isReplicatorSolution_const_iff.2 fun a ha => ?_
  have h : a = 1 := by
    by_contra h
    exact Finsupp.mem_support_iff.1 ha (by simp [Ne.symm h])
  rw [h, groupPayoff_single]

/-- **One of a hundred users is enough.** If one percent of the users compares the channels and all
others imitate, then the loads converge to the equilibrium, for each start.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), the remark
after Proposition 174. There, 99 percent compare and one percent imitates, but the text says that
each positive share is enough. It is about the rest points in all games. -/
theorem tendsto_few_compare {γ : ℝ} (hγ : 0 < γ) {x : ℝ → StdSimplex ℝ (Fin 2)}
    (hx : IsRevisionPath (mixture ![1 / 100, 99 / 100]
      ![(loadGame rate).comparisonRule γ, (loadGame rate).imitationRule]) x) :
    Tendsto x atTop (𝓝 balanced) := by
  have hw : ∀ i, (0 : ℝ) ≤ ![1 / 100, 99 / 100] i := by
    intro i
    fin_cases i <;> norm_num
  have hρ : ∀ i, (loadGame rate).HasPositiveCorrelation
      (![(loadGame rate).comparisonRule γ, (loadGame rate).imitationRule] i) :=
    Fin.forall_fin_two.2 ⟨hasPositiveCorrelation_comparisonRule hγ,
      hasPositiveCorrelation_imitationRule⟩
  refine tendsto_of_rule (fun a => ?_) (hasPositiveCorrelation_mixture hw hρ)
    (hasNashStationarity_mixture (i := 0) hw hρ (Fin.forall_fin_two.2
      ⟨fun x h => (hasNashStationarity_comparisonRule hγ x).2 h,
        fun x h => drift_imitationRule_eq_zero h⟩) (by norm_num)
      (hasNashStationarity_comparisonRule hγ)) hx
  simp only [drift_mixture, Fin.sum_univ_two]
  exact (continuous_const.mul (continuous_drift
    (continuous_comparisonRule continuous_payoff hγ.le) a)).add
      (continuous_const.mul (continuous_drift_imitationRule continuous_payoff a))

/-- **Users who make mistakes.** With the logit rule, all paths converge to the same loads. This is
not the equilibrium, but no user can gain more than `η * log 2` there. -/
theorem exists_tendsto_logitRule {η : ℝ} (hη : 0 < η) : ∃ z : StdSimplex ℝ (Fin 2),
    z ≠ balanced ∧
      (∀ a, (loadGame rate).payoff z a ≤ (loadGame rate).groupPayoff z z + η * Real.log 2) ∧
        ∀ x, IsRevisionPath ((loadGame rate).logitRule η) x → Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := exists_forall_tendsto_logitRule_loadGame continuous_rate strictAnti_rate hη
  have hrest := (hz z).2 rfl
  refine ⟨z, ?_, fun a => ?_, h⟩
  · rintro rfl
    have h₁ (a : Fin 2) : (loadGame rate).payoff balanced a = 3 := by
      simp only [loadGame, rate, balanced_weights]
      fin_cases a <;> norm_num
    have h₂ := congrArg (fun p => p.weights 0) hrest
    simp only [logit_weights, h₁, Fin.sum_univ_two, balanced_weights] at h₂
    have := Real.exp_pos (3 / η)
    field_simp at h₂
    norm_num at h₂
  · simpa using groupPayoff_le_of_logit_eq hη hrest (.single a)

end

end GameTheoryLib.Examples.ChannelLearning
