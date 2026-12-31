module

public import GameTheoryLib.Repeated.Learning.Reinforcement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two radio links with aspirations

Two radio links use the power `1` or `3`. All gains and the noise are one, and each unit of power
costs `1/8`. So a link with the power `p` gets `log (1 + p / (1 + q)) - p / 8` if the other one has
the power `q`. The high power is always better for the own link. But both links get more if both use
the low power.

Both links learn with the rule of Bush and Mosteller. The result depends on the aspiration level. If
it is `1/4`, then in the end both links use the low power. This is not an equilibrium. If it is
`1/8`, then in the end both links use the same power. This can also be the high power, which is
worse for both.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Example
167. The numbers are our own.
-/

namespace GameTheoryLib.Examples.SatisfiedLinks

@[expose] public section

open Reinforcement MathlibExtras

/-- The two powers. The action `true` is the high power. -/
def power (b : Bool) : ℝ := if b then 3 else 1

/-- The rate of a link minus the costs of the power. -/
noncomputable def payoff (a : Fin 2 → Bool) (i : Fin 2) : ℝ :=
  Real.log (1 + power (a i) / (1 + power (a (1 - i)))) - power (a i) / 8

private theorem lt_log {x : ℝ} {k : ℕ} (h : Real.exp 1 ^ k < x ^ 8) :
    (k : ℝ) / 8 < Real.log x := by
  have h₁ := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at h₁
  push_cast at h₁
  linarith

private theorem log_lt {x : ℝ} (hx : 0 < x) {k : ℕ} (h : x ^ 8 < Real.exp 1 ^ k) :
    Real.log x < (k : ℝ) / 8 := by
  have h₁ := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at h₁
  push_cast at h₁
  linarith

/-- If both links use the low power, then each of them gets more than `1/4`. -/
theorem lt_low_low : 1 / 4 < Real.log (1 + 1 / (1 + 1)) - 1 / 8 := by
  have := lt_log (x := 1 + 1 / (1 + 1)) (k := 3)
    ((pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le three_ne_zero).trans (by norm_num))
  push_cast at this
  linarith

/-- If both links use the high power, then each of them gets less than `1/4`, but more than
`1/8`. -/
theorem high_high_mem : Real.log (1 + 3 / (1 + 3)) - 3 / 8 ∈ Set.Ioo (1 / 8 : ℝ) (1 / 4) := by
  have h₁ := lt_log (x := 1 + 3 / (1 + 3)) (k := 4)
    ((pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le four_ne_zero).trans
      (by norm_num))
  have h₂ := log_lt (x := 1 + 3 / (1 + 3)) (by norm_num) (k := 5)
    (lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)))
  push_cast at h₁ h₂
  constructor <;> linarith

/-- A link with the high power gets more than `1/2` if the other one uses the low power. -/
theorem lt_high_low : 1 / 2 < Real.log (1 + 3 / (1 + 1)) - 3 / 8 := by
  have := lt_log (x := 1 + 3 / (1 + 1)) (k := 7)
    ((pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num))
  push_cast at this
  linarith

/-- A link with the low power gets less than `1/8` if the other one uses the high power. -/
theorem low_high_lt : Real.log (1 + 1 / (1 + 3)) - 1 / 8 < 1 / 8 := by
  have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (1 + 3) by norm_num) (by norm_num)
  linarith

/-- The high power is always better for the own link. -/
theorem payoff_lt_payoff (i : Fin 2) (a b : Fin 2 → Bool) (h : a (1 - i) = b (1 - i))
    (ha : a i = false) (hb : b i = true) : payoff a i < payoff b i := by
  have h₁ := high_high_mem
  have h₂ := lt_high_low
  have h₃ := low_high_lt
  have h₄ : Real.log (1 + 1 / (1 + 1)) < 1 / (1 + 1) := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (1 + 1) by norm_num) (by norm_num)
    linarith
  rw [payoff, payoff, ha, hb, h]
  cases b (1 - i) <;> simp only [power, Bool.false_eq_true, ite_true, ite_false] <;>
    linarith [h₁.1]

private theorem high_aspiration_iff (a : Fin 2 → Bool) :
    (∀ i, 1 / 4 < payoff a i) ↔ a = fun _ => false := by
  have h₁ := lt_low_low
  have h₂ := high_high_mem
  have h₃ := low_high_lt
  constructor
  · intro h
    have h₄ := h 0
    have h₅ := h 1
    simp only [payoff, sub_zero, sub_self] at h₄ h₅
    funext i
    cases h₆ : a 0 <;> cases h₇ : a 1 <;> rw [h₆, h₇] at h₄ h₅ <;>
      simp only [power, Bool.false_eq_true, ite_true, ite_false] at h₄ h₅
    · fin_cases i <;> assumption
    · linarith
    · linarith
    · linarith [h₂.2]
  · rintro rfl i
    simpa only [payoff, power, Bool.false_eq_true, ite_false] using h₁

private theorem low_aspiration_iff (a : Fin 2 → Bool) :
    (∀ i, 1 / 8 < payoff a i) ↔ a 0 = a 1 := by
  have h₁ := lt_low_low
  have h₂ := high_high_mem
  have h₃ := low_high_lt
  constructor
  · intro h
    have h₄ := h 0
    have h₅ := h 1
    simp only [payoff, sub_zero, sub_self] at h₄ h₅
    cases h₆ : a 0 <;> cases h₇ : a 1 <;> rw [h₆, h₇] at h₄ h₅ <;>
      simp only [power, Bool.false_eq_true, ite_true, ite_false] at h₄ h₅ ⊢ <;> linarith
  · intro h i
    have h₄ : a (1 - i) = a i := by
      fin_cases i
      · exact h.symm
      · exact h
    rw [payoff, h₄]
    cases a i <;> simp only [power, Bool.false_eq_true, ite_true, ite_false]
    · linarith
    · exact h₂.1

private theorem payoff_ne_high (a : Fin 2 → Bool) (i : Fin 2) : payoff a i ≠ 1 / 4 := by
  have h₁ := lt_low_low
  have h₂ := high_high_mem.2
  have h₃ := lt_high_low
  have h₄ := low_high_lt
  rw [payoff]
  cases a i <;> cases a (1 - i) <;>
    simp only [power, Bool.false_eq_true, ite_true, ite_false] <;> intro h <;> linarith

private theorem payoff_ne_low (a : Fin 2 → Bool) (i : Fin 2) : payoff a i ≠ 1 / 8 := by
  have h₁ := lt_low_low
  have h₂ := high_high_mem.1
  have h₃ := lt_high_low
  have h₄ := low_high_lt
  rw [payoff]
  cases a i <;> cases a (1 - i) <;>
    simp only [power, Bool.false_eq_true, ite_true, ite_false] <;> intro h <;> linarith

/-- With the aspiration level `1/4`, both links can always settle. -/
theorem canSettle_high : CanSettle (A := fun _ => Bool) (goal payoff fun _ => 1 / 4) := by
  refine canSettle_of_high (fun i c => ⟨fun j => if j = i then c else true, by simp, ?_⟩)
    (s := fun _ => false) fun i => ((high_aspiration_iff _).2 rfl i).le
  have hi : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
  simp only [payoff, hi, ite_true, ite_false]
  cases c
  · simp only [power, Bool.false_eq_true, ite_true, ite_false]
    linarith [low_high_lt]
  · simp only [power, ite_true]
    exact high_high_mem.2

/-- With the aspiration level `1/8`, both links can always settle. -/
theorem canSettle_low : CanSettle (A := fun _ => Bool) (goal payoff fun _ => 1 / 8) := by
  refine canSettle_of_low fun i => ⟨true, fun a ha => ?_⟩
  rw [payoff, ha]
  cases a (1 - i) <;> simp only [power, Bool.false_eq_true, ite_true, ite_false]
  · linarith [lt_high_low]
  · exact high_high_mem.1

variable {l : Fin 2 → ℝ}

/-- **High aspirations.** If both links want more than `1/4`, then in the end both use the low
power. -/
theorem exists_far_le_high (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : Fin 2 → MixedStrategy Bool) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (law (A := fun _ => Bool) (goal payoff fun _ => 1 / 4)
        (speed payoff (fun _ => 1 / 4) l) x t) {y | ¬Close δ (fun _ => false) y} ≤
          C * q ^ t / √δ := by
  have h := exists_far_le_goal payoff_ne_high hl canSettle_high
  simpa only [high_aspiration_iff, forall_eq] using h

/-- **Low aspirations.** If both links are content with `1/8`, then in the end both use the same
power. -/
theorem exists_far_le_low (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : Fin 2 → MixedStrategy Bool) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (law (A := fun _ => Bool) (goal payoff fun _ => 1 / 8)
        (speed payoff (fun _ => 1 / 8) l) x t) {y | ∀ b, ¬Close δ (fun _ => b) y} ≤
          C * q ^ t / √δ := by
  obtain ⟨C, q, hq₀, hq₁, h⟩ := exists_far_le_goal payoff_ne_low hl canSettle_low
  refine ⟨C, q, hq₀, hq₁, fun x t δ hδ hδ₁ => (h x t δ hδ hδ₁).trans' ?_⟩
  have hsub (y : Fin 2 → MixedStrategy Bool) (hy : ∀ b, ¬Close δ (fun _ => b) y)
      (a : Fin 2 → Bool) (ha : ∀ i, 1 / 8 < payoff a i) : ¬Close δ a y := by
    have h₁ := (low_aspiration_iff a).1 ha
    have h₂ : a = fun _ => a 0 := by
      funext i
      fin_cases i
      · rfl
      · exact h₁.symm
    rw [h₂]
    exact hy _
  refine iConvexComb_mono fun y _ => ?_
  by_cases hy : y ∈ {y : Fin 2 → MixedStrategy Bool | ∀ b, ¬Close δ (fun _ => b) y}
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub y hy)]
  · rw [Set.indicator_of_notMem hy]
    classical
    rw [Set.indicator_apply]
    split_ifs <;> norm_num

/-- With low aspirations and first strategies that use both powers, both results are possible: each
common power `b` has a positive probability in the end. -/
theorem exists_forall_le_close_low (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1) (b : Bool)
    {x : Fin 2 → MixedStrategy Bool} (hx : ∀ i, 0 < (x i).weights b) :
    ∃ ε > 0, ∀ δ > 0, ∀ᶠ t in Filter.atTop, ε ≤
      eventWeight (law (A := fun _ => Bool) (goal payoff fun _ => 1 / 8)
        (speed payoff (fun _ => 1 / 8) l) x t) {y | Close δ (fun _ => b) y} :=
  exists_forall_le_close_goal payoff_ne_low hl canSettle_low ((low_aspiration_iff _).2 rfl) hx

end

end GameTheoryLib.Examples.SatisfiedLinks
