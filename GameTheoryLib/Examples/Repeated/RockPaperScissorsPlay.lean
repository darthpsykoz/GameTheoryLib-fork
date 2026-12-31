module

public import GameTheoryLib.Repeated.Learning.FictitiousPlayZeroSum

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fictitious play in rock, paper, scissors

Two players choose rock, paper or scissors. The winner gets one, and the loser pays one.

In each fictitious play, the frequencies of the choices converge: in the long run, each player uses
each action one third of the time (`tendsto_beliefs`). This holds for all first choices and for all
ways to break ties.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Table 5.1.
The caption of this table says that fictitious play does not converge in this game. This is not
true. The game of Shapley (1964), for which the frequencies do not converge, has other payoffs: the
sum of the payoffs is not constant there.
-/

namespace GameTheoryLib.Examples.RockPaperScissorsPlay

@[expose] public section

open Convexity Filter MathlibExtras StrategicGame
open scoped Topology

/-- The payoff of the action `a` against `b`. The actions `0`, `1` and `2` are rock, paper and
scissors. -/
def win : Fin 3 → Fin 3 → ℝ := ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]]

/-- Both players get the payoff of the own action against the other one. -/
def payoff (a : Fin 2 → Fin 3) (i : Fin 2) : ℝ := win (a i) (a (1 - i))

/-- Rock, paper, scissors.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Table
5.1. -/
def game : StrategicGame (Fin 2) ℝ where
  strategy _ := Fin 3
  payoff := payoff

instance (i : Fin 2) : Fintype (game.strategy i) := inferInstanceAs (Fintype (Fin 3))

private theorem win_add (a b : Fin 3) : win a b + win b a = 0 := by
  fin_cases a <;> fin_cases b <;> simp [win]

/-- The game is a zero-sum game. -/
theorem sum_payoff (a : game.Profile) : ∑ i, game.payoff a i = 0 := by
  change ∑ i, payoff a i = 0
  rw [Fin.sum_univ_two]
  exact win_add (a 0) (a 1)

private theorem average_eq (x : Fin 2 → MixedStrategy (Fin 3)) (j : Fin 2) (f : Fin 3 → ℝ) :
    (independentProduct x).iConvexComb (fun a => f (a j)) = (x j).iConvexComb f := by
  have h := iConvexComb_independentProduct_mul x j f (fun _ => 1) (by simp)
  rwa [iConvexComb_const, mul_one, iConvexComb_congr fun a _ => mul_one (f (a j))] at h

/-- The payoff of an action is an average over the actions of the other player. -/
theorem expectedPayoff_single (x : game.mixedExtension.Profile) (i : Fin 2) (c : Fin 3) :
    game.expectedPayoff (deviate (G := game.mixedExtension) x i (StdSimplex.single c)) i =
      (x (1 - i)).weights (0 : Fin 3) * win c 0 + (x (1 - i)).weights (1 : Fin 3) * win c 1 +
        (x (1 - i)).weights (2 : Fin 3) * win c 2 := by
  refine (game.iConvexComb_independentProduct_deviate x i c).symm.trans ?_
  have h (a : Fin 2 → Fin 3) : payoff (Function.update a i c) i = win c (a (1 - i)) := by
    have hne : 1 - i ≠ i := by fin_cases i <;> decide
    rw [payoff, Function.update_self, Function.update_of_ne hne]
  refine (iConvexComb_congr fun a _ => h a).trans ((average_eq x (1 - i) (win c)).trans ?_)
  exact (iConvexComb_eq_univ_sum _ _).trans (Fin.sum_univ_three _)

/-- Both players use all actions with the same probability. -/
noncomputable def center : game.mixedExtension.Profile :=
  fun _ => (StdSimplex.barycenter : StdSimplex ℝ (Fin 3))

/-- In the center, each action has the probability `1 / 3`. -/
theorem center_weights (i : Fin 2) (c : game.strategy i) : (center i).weights c = 1 / 3 := by
  have h (c : Fin 3) : (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights c = 1 / 3 := by
    rw [StdSimplex.weights_barycenter_apply]
    norm_num
  exact h c

/-- The center is an equilibrium. -/
theorem isNashEquilibrium_center : game.mixedExtension.IsNashEquilibrium center := by
  have h (i : Fin 2) (c : Fin 3) : game.expectedPayoff
      (deviate (G := game.mixedExtension) center i (StdSimplex.single c)) i = 0 := by
    rw [expectedPayoff_single, center_weights (1 - i) (0 : Fin 3),
      center_weights (1 - i) (1 : Fin 3), center_weights (1 - i) (2 : Fin 3)]
    fin_cases c <;> simp [win]
  exact isNashEquilibrium_mixedExtension_of_const_pure fun i a b => (h i a).trans (h i b).symm

/-- The center is the only equilibrium. -/
theorem eq_center {z : game.mixedExtension.Profile} (hz : game.mixedExtension.IsNashEquilibrium z) :
    z = center := by
  have h (i : Fin 2) (c : game.strategy i) := expectedPayoff_single_eq (by simp) sum_payoff
    isNashEquilibrium_center (fun i c => by rw [center_weights]; norm_num) hz i c
  have key (i : Fin 2) (c : Fin 3) : (z (1 - i)).weights c = 1 / 3 := by
    have h₀ := (expectedPayoff_single z i 0).symm.trans
      (((h i (0 : Fin 3)).trans (h i (1 : Fin 3)).symm).trans (expectedPayoff_single z i 1))
    have h₁ := (expectedPayoff_single z i 1).symm.trans
      (((h i (1 : Fin 3)).trans (h i (2 : Fin 3)).symm).trans (expectedPayoff_single z i 2))
    have hsum : (z (1 - i)).weights (0 : Fin 3) + (z (1 - i)).weights (1 : Fin 3) +
        (z (1 - i)).weights (2 : Fin 3) = 1 :=
      (Fin.sum_univ_three _).symm.trans (StdSimplex.total_of_fintype (X := Fin 3) (z (1 - i)))
    simp only [win, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h₀ h₁
    fin_cases c
    · change (z (1 - i)).weights (0 : Fin 3) = 1 / 3
      linarith
    · change (z (1 - i)).weights (1 : Fin 3) = 1 / 3
      linarith
    · change (z (1 - i)).weights (2 : Fin 3) = 1 / 3
      linarith
  refine funext fun i => StdSimplex.weights_inj.1 (Finsupp.ext fun c => ?_)
  rw [center_weights]
  have := key (1 - i) c
  rwa [sub_sub_cancel] at this

/-- **Fictitious play converges in rock, paper, scissors.** In the long run, each player uses each
action one third of the time. This holds for all first choices and for all ways to break ties. -/
theorem tendsto_beliefs {s : ℕ → game.Profile} (hs : game.IsFictitiousPlay s) :
    Tendsto (game.beliefs s) atTop (𝓝 center) := by
  have (i : Fin 2) : Finite (game.strategy i) := Finite.of_fintype _
  exact hs.tendsto_beliefs (by simp) sum_payoff fun _ => eq_center

end

end GameTheoryLib.Examples.RockPaperScissorsPlay
