module

public import GameTheoryLib.Information.Communication.MarketSignalling

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# A warranty for a used car

A used car has the value 1 or 2 for the buyers, and only the seller knows it. A warranty of length
`s` costs `s` for a bad car and `s / 2` for a good one. The only equilibrium outcome that passes the
intuitive criterion has no warranty for a bad car and the length 1 for a good one. The payoffs are
`1` and `3 / 2`.

This does not depend on the share of good cars. If more than half of the cars are good, then both
types of sellers would like it better if nobody gave a warranty.
-/

namespace GameTheoryLib.Examples.Warranty

public section

open Convexity MathlibExtras SignallingGame
open scoped NNReal

/-- The value of the car. -/
@[expose]
def quality (t : Bool) : ℝ := if t then 2 else 1

/-- The cost of the warranty. -/
@[expose]
noncomputable def cost (t : Bool) (s : ℝ≥0) : ℝ := if t then s / 2 else s

/-- The length 1 is not worth imitating. -/
theorem isRegularMarket : IsRegularMarket quality cost 1 where
  quality_lt := by norm_num [quality]
  continuous_cost t := by
    cases t
    · exact NNReal.continuous_coe
    · exact NNReal.continuous_coe.div_const 2
  strictMono_cost t s s' h := by
    have : (s : ℝ) < s' := h
    cases t
    · simpa [cost] using this
    · simp only [cost, ite_true]
      linarith
  tendsto_cost := NNReal.tendsto_coe_atTop.2 Filter.tendsto_id
  strictMono_sub s s' h := by
    have : (s : ℝ) < s' := h
    simp only [cost, Bool.false_eq_true, ite_false, ite_true]
    linarith
  cost_eq := by norm_num [cost, quality]

/-- The payoffs of the sellers with the separating warranties. -/
theorem typePayoff_separating :
    (market quality cost).typePayoff (separatingRule 1) (separatingPrice quality 1) false = 1 ∧
      (market quality cost).typePayoff (separatingRule 1) (separatingPrice quality 1) true =
        3 / 2 := by
  constructor <;>
    norm_num [typePayoff, separatingRule, separatingPrice, Experiment.deterministic, market,
      quality, cost]

/-- Without warranties, there is an equilibrium with the
payoff `1 + x` for both types, where `x` is the share of good cars. -/
theorem typePayoff_pooling (μ : StdSimplex ℝ Bool) (t : Bool) :
    (market quality cost).typePayoff (fun _ => .single 0)
      (fun s => .single (if s = 0 then μ.iConvexComb quality else quality false)) t =
        1 + μ.weights true := by
  have h := iConvexComb_eq_univ_sum μ fun _ => (1 : ℝ)
  rw [iConvexComb_const, Fintype.sum_bool] at h
  have hq : μ.iConvexComb quality = 1 + μ.weights true := by
    rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
    simp only [quality, Bool.false_eq_true, ite_false, ite_true]
    linarith
  rw [← hq]
  cases t <;> simp [typePayoff, market, cost]

/-- The equilibrium without warranties fails the intuitive criterion. -/
theorem failsIntuitiveCriterion_pooling {μ : StdSimplex ℝ Bool} (hμ : ∀ t, μ.weights t ≠ 0) :
    (market quality cost).FailsIntuitiveCriterion (fun _ => .single 0)
      (fun s => .single (if s = 0 then μ.iConvexComb quality else quality false)) := by
  by_contra h
  have := (isRegularMarket.eq_of_not_failsIntuitiveCriterion hμ
    (isRegularMarket.isSequentialEquilibrium_pooling μ) h).1
  have := congrArg (fun σ => (σ true).iConvexComb fun s : ℝ≥0 => (s : ℝ)) this
  simp [separatingRule, Experiment.deterministic] at this

end

end GameTheoryLib.Examples.Warranty
