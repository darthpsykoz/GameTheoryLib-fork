module

public import GameTheoryLib.Examples.Repeated.SatisfiedLinks
public import GameTheoryLib.Repeated.Learning.SmallSteps

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two radio links with small steps

We take the two radio links from `GameTheoryLib.Examples.Repeated.SatisfiedLinks` again. The high
power is always better for the own link, but both links get more if both use the low power.

Now both links use cross learning with small steps. At the start, they use both powers with the
same probability. Then in the end, both links use the high power, with a probability of at least 99
percent. So they learn the equilibrium. With the rule of Bush and Mosteller and high aspiration
levels, they learn the low power, which is better for both.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §6.4.2 and
Example 167. The numbers are our own.
-/

namespace GameTheoryLib.Examples.SmallStepLinks

@[expose] public section

open Filter Reinforcement MathlibExtras SatisfiedLinks StrategicGame
open scoped Topology

/-- The game between the two links. The action `true` is the high power. -/
noncomputable def game : StrategicGame (Fin 2) ℝ where
  strategy _ := Bool
  payoff := payoff

instance (i : Fin 2) : Fintype (game.strategy i) := inferInstanceAs (Fintype Bool)

instance (i : Fin 2) : Nonempty (game.strategy i) := inferInstanceAs (Nonempty Bool)

private theorem lt_log_seven_fifths : 5 / 16 < Real.log (7 / 5) := by
  have h₁ : Real.exp 1 ^ 5 < (7 / 5) ^ 16 :=
    (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have h₂ := Real.log_lt_log (by positivity) h₁
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at h₂
  push_cast at h₂
  linarith

private theorem mem_Ioo (a : Fin 2 → Bool) (i : Fin 2) :
    SatisfiedLinks.payoff a i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h₁ := lt_low_low
  have h₂ := high_high_mem
  have h₃ := lt_high_low
  have h₄ := lt_log_seven_fifths
  have h₅ : Real.log (1 + 1 / (1 + 1)) < 1 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (1 + 1) by norm_num) (by norm_num)
    linarith
  have h₆ : Real.log (1 + 3 / (1 + 1)) < 1 + 3 / 8 := by
    have := Real.log_lt_log (show (0 : ℝ) < 1 + 3 / (1 + 1) by norm_num)
      (show (1 : ℝ) + 3 / (1 + 1) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
    rw [Real.log_exp] at this
    linarith
  have h₇ : 1 / 8 < Real.log (1 + 1 / (1 + 3)) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + 1 / (1 + 3) by norm_num)
    norm_num at this ⊢
    linarith
  have h₈ := low_high_lt
  rw [SatisfiedLinks.payoff]
  cases a i <;> cases a (1 - i) <;>
    simp only [power, Bool.false_eq_true, ite_true, ite_false] <;>
    constructor <;> linarith [h₂.1, h₂.2]

/-- All payoffs are between zero and one. -/
theorem payoff_mem (a : game.Profile) (i : Fin 2) : game.payoff a i ∈ Set.Ioo (0 : ℝ) 1 :=
  mem_Ioo a i

private theorem low_add_le (i : Fin 2) (a : Fin 2 → Bool) :
    SatisfiedLinks.payoff (Function.update a i false) i + 1 / 16 ≤
      SatisfiedLinks.payoff (Function.update a i true) i := by
  have hi : 1 - i ≠ i := by fin_cases i <;> decide
  have h₁ := lt_high_low
  have h₂ : Real.log (1 + 1 / (1 + 1)) < 1 / 2 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (1 + 1) by norm_num) (by norm_num)
    linarith
  have h₃ : Real.log (1 + 3 / (1 + 3)) = Real.log (7 / 5) + Real.log (1 + 1 / (1 + 3)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₄ := lt_log_seven_fifths
  rw [SatisfiedLinks.payoff, SatisfiedLinks.payoff, Function.update_self, Function.update_self,
    Function.update_of_ne hi, Function.update_of_ne hi]
  cases a (1 - i) <;> simp only [power, Bool.false_eq_true, ite_true, ite_false] <;> linarith

/-- The high power gives at least `1/16` more than the low power. -/
theorem payoff_low_add_le (i : Fin 2) (a : game.Profile) :
    game.payoff (deviate a i false) i + 1 / 16 ≤ game.payoff (deviate a i true) i :=
  low_add_le i a

/-- **Small steps lead to the equilibrium.** Both links start with the same probability for both
powers, and the step is `1/200`. Then in the end, with a probability of more than 99 percent, both
links use the high power with a probability of at least 99 percent. -/
theorem eventually_lt {x : ∀ i, MixedStrategy (game.strategy i)}
    (hx : ∀ i, (x i).weights true = 1 / 2) :
    ∀ᶠ t in atTop, eventWeight (crossLaw game (1 / 200) x t)
      {y | ¬Close (1 / 100) (fun _ => true) y} < 1 / 100 := by
  obtain ⟨C, q, hq₀, hq₁, h⟩ := exists_not_close_le_of_dominant (l := 1 / 200)
    (c := fun _ => true) (g := 1 / 16) payoff_mem (by constructor <;> norm_num)
    (by constructor <;> norm_num) fun i a b hb => by
      rw [Bool.eq_false_of_ne_true hb]
      exact payoff_low_add_le i a
  have hlim : Tendsto (fun t : ℕ => C * q ^ t / √(1 / 100)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).const_mul C).div_const
      (√(1 / 100))
  have hexp : Real.exp (-(49 / 8)) < 1 / 300 := by
    have h₁ : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h₁
    have h₂ : Real.exp (((6 : ℕ) : ℝ) * 1) < Real.exp (49 / 8) :=
      Real.exp_lt_exp.2 (by norm_num)
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (lt_trans (by norm_num) (h₁.trans h₂))
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 / 300 by norm_num)] with t ht
  refine (h x t _ (by norm_num) (by norm_num)).trans_lt ?_
  have h₁ (i : Fin 2) : Real.exp (-(1 / 16 / (1 / 200)) * ((x i).weights true - 1 / 100)) =
      Real.exp (-(49 / 8)) := by
    rw [hx]
    norm_num
  rw [Fin.sum_univ_two, h₁, h₁]
  linarith

end

end GameTheoryLib.Examples.SmallStepLinks
