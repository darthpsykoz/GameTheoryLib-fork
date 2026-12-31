module

public import GameTheoryLib.NormalForm.Experiments

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trying again and again

Each of `n` players has a good action and a bad action. The payoff is `1` or `0`, and the others do
not matter. So everybody chooses the good action in the only Nash equilibrium.

Suppose that the players learn by experiments. They start at the equilibrium, and in each step, each
player tries an action by chance with the probability `ε`. Nobody ever learns the bad action. But
the players only play the equilibrium with the probability `(1 - ε / 2) ^ n` in each step. For three
players and `0 < ε ≤ 1 / 2`, this is less than `1 - ε`. So Theorem 161 of Lasaulce and Tembine
(2011) is not correct as printed. If a share `δ` of the steps can be lost, then the probability of
an experiment has to be much smaller than `δ` for many players.
-/

namespace GameTheoryLib.Examples.KeepTrying

@[expose] public section

open Convexity MathlibExtras StrategicGame

variable {N : Type*}

/-- The game: `true` stands for the good action. -/
abbrev game (N : Type*) : StrategicGame N ℝ where
  strategy _ := Bool
  payoff σ i := if σ i then 1 else 0

/-- The players choose the good action and remember its payoff. -/
def start (N : Type*) : (game N).Profile × (N → ℝ) := (fun _ => true, fun _ => 1)

variable [DecidableEq N]

/-- In the only equilibrium, everybody chooses the good action. -/
theorem isNashEquilibrium_iff {σ : (game N).Profile} :
    (game N).IsNashEquilibrium σ ↔ ∀ i, σ i = true := by
  constructor
  · intro h i
    have := h i true
    by_contra hi
    norm_num [deviate, hi] at this
  · intro h i a
    simp only [h i, deviate, Function.update_self]
    split_ifs <;> simp

/-- The game is weakly acyclic. -/
theorem isWeaklyAcyclic [Finite N] : (game N).IsWeaklyAcyclic := by
  cases nonempty_fintype N
  have hΦ : (game N).IsExactPotential fun σ => ∑ i, if σ i then (1 : ℝ) else 0 := by
    intro σ i a
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hj
      simp [deviate, hj]
    · simp
  exact (hΦ.isOrdinalPotential.isGeneralizedOrdinalPotential.isWeaklyAcyclicUnderBestReplies
    ).isWeaklyAcyclic

omit [DecidableEq N] in
/-- Nobody ever learns the bad action. -/
theorem remember_start (e : N → Option Bool) : (game N).remember e (start N) = start N := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases h : (e i).getD true = true <;> simp [remember, start, tryOut, h]
  · rcases h : e i with - | - | - <;> simp [remember, start, tryOut, h]

variable [Fintype N]

/-- **The chance of the equilibrium** is `(1 - ε / 2) ^ n` in each step. -/
theorem equilibriumChance_eq {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    (game N).equilibriumChance (fun _ => uniformExperiment Bool ε) (start N) t =
      (1 - ε / 2) ^ Fintype.card N := by
  have hlaw : (game N).experimentLaw (fun _ => uniformExperiment Bool ε) (start N) t =
      .single (start N) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [experimentLaw, Function.iterate_succ_apply', ← experimentLaw, ih, iConvexComb_single]
      simp only [remember_start, StdSimplex.map_const]
  rw [equilibriumChance, hlaw, iConvexComb_single, eventWeight]
  have hind (e : N → Option Bool) : ({e | (game N).IsNashEquilibrium (tryOut (start N).1 e)} :
      Set (N → Option Bool)).indicator (fun _ => (1 : ℝ)) e =
      ∏ i, if (e i).getD true = true then 1 else 0 := by
    rw [Finset.prod_ite_zero]
    simp [Set.indicator, isNashEquilibrium_iff, tryOut, start]
  rw [funext hind, iConvexComb_eq_univ_sum]
  simp only [independentProduct_weights, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    fun _ (o : Option Bool) =>
      (uniformExperiment Bool ε).weights o * if o.getD true = true then 1 else 0]
  have h : ∑ o : Option Bool, (uniformExperiment Bool ε).weights o *
      (if o.getD true = true then 1 else 0) = 1 - ε / 2 := by
    rw [Fintype.sum_option, Fintype.sum_bool, uniformExperiment_none hε, uniformExperiment_some hε,
      uniformExperiment_some hε]
    simp
    ring
  rw [h, Finset.prod_const, Finset.card_univ]

/-- **More than the share `ε` is lost.** Three players play the equilibrium with a probability of
less than `1 - ε` in each step. -/
theorem equilibriumChance_lt {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (t : ℕ) :
    (game (Fin 3)).equilibriumChance (fun _ => uniformExperiment Bool ε) (start (Fin 3)) t <
      1 - ε := by
  rw [equilibriumChance_eq ⟨hε.le, by linarith⟩, Fintype.card_fin]
  nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε]

end

end GameTheoryLib.Examples.KeepTrying
