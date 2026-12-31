module

public import GameTheoryLib.Examples.Information.Warranty
public import GameTheoryLib.Information.Communication.Screening

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Buyers who offer contracts with a warranty

This is the used car of `GameTheoryLib.Examples.Warranty`, but now the buyers move first. Each buyer
offers contracts with a warranty and a price, and then the seller chooses one.

An equilibrium exists if and only if at most half of the cars are good. If more than half of them
are good, then a buyer can offer a price between `3 / 2` and the expected value for all cars,
without a warranty.
-/

namespace GameTheoryLib.Examples.Warranty

public section

open Convexity MathlibExtras SignallingGame
open scoped NNReal

variable {N : Type*} [DecidableEq N] [Finite N] [Nontrivial N] {μ : StdSimplex ℝ Bool}

/-- Without a warranty, each car is worth more than it costs. -/
theorem cost_zero_lt (t : Bool) : cost t 0 < quality false := by
  cases t <;> norm_num [cost, quality]

/-- An equilibrium exists if and only if at most half of the cars are good. -/
theorem exists_isScreeningEquilibrium_iff_le (hμ : ∀ t, 0 < μ.weights t) :
    (∃ (m : N → Finset (ℝ≥0 × ℝ)) (χ : _), IsScreeningEquilibrium μ quality cost m χ) ↔
      μ.weights true ≤ 1 / 2 := by
  have h := iConvexComb_eq_univ_sum μ fun _ => (1 : ℝ)
  rw [iConvexComb_const, Fintype.sum_bool] at h
  rw [exists_isScreeningEquilibrium_iff isRegularMarket hμ cost_zero_lt]
  simp only [cost, Bool.false_eq_true, ite_true, ite_false, NNReal.coe_one]
  constructor
  · intro h'
    have := h' 0 zero_le_one
    rw [NNReal.coe_zero] at this
    linarith
  · intro h' s hs
    have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
    have := mul_nonneg (show 0 ≤ μ.weights false - 1 / 2 by linarith) (sub_nonneg.2 hs')
    linarith

end

end GameTheoryLib.Examples.Warranty
