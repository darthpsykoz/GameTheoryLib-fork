module

public import GameTheoryLib.Dynamic.Differential.RenewableResource

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two fishers and one lake

Two fishers use the same lake. Without them, the stock `x` grows at the rate `x * (4 - log x)`.
Both have the discount rate one.

In the equilibrium, each fisher catches the share two of the stock per unit of time. Then the stock
tends to one, and each fisher catches two units per unit of time in the long run. If each of them
only catches the share one, then the stock tends to `exp 2`. Now each fisher catches more than seven
units in the long run, with half of the effort.
-/

namespace GameTheoryLib.Examples.TwoFishers

open Filter RenewableResource
open scoped Topology

public section

/-- Both fishers always catch the share two. -/
theorem isEquilibrium : IsEquilibrium (growth 4 1) (fun _ : Fin 2 => 1) (fun _ z => 2 * z)
    fun _ => value 4 1 1 2 4 := by
  have h := isEquilibrium_share (N := Fin 2) (a := 4) (r := fun _ => 1) zero_le_one
    fun _ => one_pos
  norm_num at h
  exact h

/-- In the equilibrium, each fisher catches two units in the long run. -/
theorem tendsto_catch (x₀ : ℝ) :
    Tendsto (fun t => 2 * stock 4 1 4 x₀ t) atTop (𝓝 2) := by
  simpa using (tendsto_stock one_pos 4 4 x₀).const_mul 2

/-- If both fishers only catch the share one, then each of them catches more than seven units in the
long run. -/
theorem tendsto_catch_together (x₀ : ℝ) :
    Tendsto (fun t => 1 * stock 4 1 2 x₀ t) atTop (𝓝 (Real.exp 2)) ∧ 7 < Real.exp 2 := by
  constructor
  · have h := (tendsto_stock one_pos 4 2 x₀).const_mul 1
    norm_num at h ⊢
    exact h
  · have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have := Real.exp_one_gt_d9
    nlinarith

end

end GameTheoryLib.Examples.TwoFishers
