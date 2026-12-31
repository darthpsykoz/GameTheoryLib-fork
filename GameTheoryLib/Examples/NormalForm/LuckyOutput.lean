module

public import GameTheoryLib.NormalForm.IncentivePay
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The highest output does not give the highest pay

A relay node forwards packets with a low or a high power. The output is zero, six or twelve. The
high power makes higher outputs more probable: each level is reached with a higher probability. But
the highest output also happens often with the low power, when the channel is good. The output in
the middle speaks more for the high power. So the best contract pays more for the output in the
middle than for the highest one.

This shows that the pay needs the condition on the likelihood ratios to increase with the output.
-/

namespace GameTheoryLib.Examples.LuckyOutput

public section

/-- The probabilities of the three outputs. The first action is the low power, and the second one is
the high power. -/
@[expose]
noncomputable def law : Fin 2 → Fin 3 → ℝ := ![![1 / 2, 1 / 6, 1 / 3], ![1 / 6, 1 / 3, 1 / 2]]

/-- The utility of the relay for its power. -/
@[expose]
def powerUtility : Fin 2 → ℝ := ![0, -449]

/-- The problem of the network operator, who is neutral to risk. The relay does not like risk. -/
@[expose]
noncomputable def relay : ContractProblem (Fin 2) (Fin 3) where
  output := ![0, 6, 12]
  law := law
  law_nonneg a s := by fin_cases a <;> fin_cases s <;> norm_num [law]
  sum_law a := by fin_cases a <;> norm_num [law, Fin.sum_univ_three]
  agentUtility a x := powerUtility a + -1440 * Real.exp (-x)
  principalUtility x := x
  outside := -767

/-- The payments for the three outputs. -/
@[expose]
noncomputable def pay : Fin 3 → ℝ := ![0, Real.log 16, Real.log 15]

/-- With the high power, each level of the output is reached with at least the same probability. -/
theorem cdf_le (s : Fin 3) : relay.cdf 1 s ≤ relay.cdf 0 s := by
  have h0 : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 3) = {0, 1, 2} := by decide
  fin_cases s <;> norm_num [ContractProblem.cdf, relay, law, h0, h1, h2]

/-- The highest output does not speak more for the high power than the output in the middle. -/
theorem not_hasMonotoneLikelihoodRatio : ¬relay.HasMonotoneLikelihoodRatio := by
  intro h
  have := h (show (0 : Fin 2) < 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  norm_num [relay, law] at this

/-- The payment `x` is above the tangent at `y` of the payment as a function of the utility. -/
private theorem tangent_le (x y : ℝ) : y + 1 - Real.exp y * Real.exp (-x) ≤ x := by
  have := Real.add_one_le_exp (y - x)
  rw [← Real.exp_add, ← sub_eq_add_neg]
  linarith

/-- This contract is second-best, and the relay uses the high power. -/
theorem isSecondBest : relay.IsSecondBest 1 pay := by
  have e1 : Real.exp (-Real.log 16) = 1 / 16 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have e2 : Real.exp (-Real.log 15) = 1 / 15 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hagent (a : Fin 2) (q : Fin 3 → ℝ) : relay.agentPayoff a q =
      law a 0 * (powerUtility a + -1440 * Real.exp (-q 0)) +
        law a 1 * (powerUtility a + -1440 * Real.exp (-q 1)) +
        law a 2 * (powerUtility a + -1440 * Real.exp (-q 2)) := by
    simp [ContractProblem.agentPayoff, Fin.sum_univ_three, relay]
  have hprincipal (a : Fin 2) (q : Fin 3 → ℝ) : relay.principalPayoff a q =
      law a 0 * (0 - q 0) + law a 1 * (6 - q 1) + law a 2 * (12 - q 2) := by
    simp [ContractProblem.principalPayoff, Fin.sum_univ_three, relay]
  refine ⟨⟨?_, fun a => ?_⟩, fun a q hacc hic => ?_⟩
  · rw [hagent]
    norm_num [relay, law, powerUtility, pay, e1, e2]
  · rw [hagent, hagent]
    fin_cases a <;> norm_num [law, powerUtility, pay, e1, e2]
  have h0 := hic 0
  have h1 := hic 1
  rw [hagent, hagent] at h0 h1
  rw [hagent] at hacc
  rw [hprincipal, hprincipal]
  have ho : relay.outside = -767 := rfl
  rw [ho] at hacc
  fin_cases a
  · -- With the low power, the output is too small.
    have t0 := tangent_le (q 0) 0
    have t1 := tangent_le (q 1) 0
    have t2 := tangent_le (q 2) 0
    have l1 : Real.log 16 < 2.8 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    have l2 : Real.log 15 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
    norm_num [law, powerUtility, pay] at hacc t0 t1 t2 l1 ⊢
    linarith
  · -- With the high power, add the tangents and use both conditions.
    have t0 := tangent_le (q 0) 0
    have t1 := tangent_le (q 1) (Real.log 16)
    have t2 := tangent_le (q 2) (Real.log 15)
    rw [Real.exp_log (by norm_num)] at t1 t2
    norm_num [law, powerUtility, pay] at hacc h0 t0 t1 t2 ⊢
    linarith

/-- The pay does not increase with the output. -/
theorem not_monotone_pay : ¬Monotone pay := by
  intro h
  have := h (show (1 : Fin 3) ≤ 2 by decide)
  exact this.not_gt (Real.log_lt_log (by norm_num) (by norm_num))

end

end GameTheoryLib.Examples.LuckyOutput
