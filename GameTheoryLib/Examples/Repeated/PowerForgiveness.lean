module

public import GameTheoryLib.Examples.Repeated.PowerCooperation

import GameTheoryLib.Examples.ExtensiveForm.PowerHierarchyOutage
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Do not forget a deviation too early

This continues `PowerCooperation`. In the *forgetful plan*, the users only look at the total power
of the last round. If it is the total of the agreement, then they use the powers of the agreement.
If not, then they use the powers of the equilibrium of one round.

This plan has a gap. During the punishment, one user can choose a power that brings the total back
to the total of the agreement. Then the punishment ends at once.

The example has two users with the success rate `exp (-1 / (4 * x))`. The game stops after each
round with the probability `1 / 10`. The condition of the book holds. The grim plan is a
subgame-perfect equilibrium, but the forgetful plan is not (`grim_but_not_forgetful`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(7.27), read word by word.
-/

namespace GameTheoryLib.Examples.PowerControl

public section

open Finset Function RepeatedGame
open scoped NNReal

open Classical in
/-- **The forgetful plan.** In the state `true`, all users have the ratio `γ` of the agreement. In
the state `false`, they have the ratio `β`. The next state is `true` if the total power of this
round is the total of the agreement. The older rounds do not matter. -/
@[expose]
noncomputable def forgetfulPlan {N : Type*} [Fintype N] [DecidableEq N] (h : N → ℝ≥0) (s : ℝ≥0)
    (R : N → ℝ) (f : ℝ → ℝ) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) (β γ : ℝ) :
    (repeatedPowerGame h s R f h₀ h₁).Automaton Bool where
  output b := equalPowers h s (if b then γ else β)
  step _ p := decide (signal h s p = signal h s (equalPowers h s γ))

/-- The success rate of the example. -/
@[expose]
noncomputable def quarterRate (x : ℝ) : ℝ := Real.exp (-((1 / 4) / x))

private abbrev one : Fin 2 → ℝ≥0 := fun _ => 1

private theorem exp_quarter : (0.775 : ℝ) < Real.exp (-(1 / 4)) := by
  have h1 : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32)) := by linarith [Real.add_one_le_exp (-(1 / 32))]
  have h2 : Real.exp (-(1 / 4)) = Real.exp (-(1 / 32)) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 8)

private theorem exp_neg_one : (0.35 : ℝ) < Real.exp (-1) := by
  have h2 : Real.exp (-1) = Real.exp (-(1 / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_quarter.le 4)

private theorem isTarget_quarterRate :
    IsTarget quarterRate ((Fintype.card (Fin 2) : ℝ) - 1) (1 / 5) := by
  have := isTarget_exp (c := 1 / 4) (b := 1) (by norm_num) (by norm_num)
  norm_num at this
  convert this using 1
  · ext x
    norm_num [quarterRate]
  · norm_num

/-- **Grim, but not forgetful.** The game goes on with the probability `9 / 10`. If a deviation
has consequences for all time, then all users keep the agreement. If the users only look at the
last round, then there is a history after which one user gains by a change.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 185. -/
theorem grim_but_not_forgetful (h₀ : (0 : ℝ) ≤ 9 / 10) (h₁ : (9 / 10 : ℝ) < 1) :
    (repeatedPowerGame (fun _ : Fin 2 => 1) 1 (fun _ => 1) quarterRate h₀ h₁).IsSubgamePerfect
        ((grimPlan (fun _ => 1) 1 (fun _ => 1) quarterRate h₀ h₁ (1 / 4) (1 / 5)).profile true) ∧
      ¬ (repeatedPowerGame (fun _ : Fin 2 => 1) 1 (fun _ => 1) quarterRate h₀ h₁).IsSubgamePerfect
        ((forgetfulPlan (fun _ => 1) 1 (fun _ => 1) quarterRate h₀ h₁ (1 / 4) (1 / 5)).profile
          true) := by
  have hf : IsPeak quarterRate ((1 / 4 : ℝ≥0) : ℝ) := by
    rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num]
    exact isPeak_exp (c := 1 / 4) (by norm_num)
  have hf0 (x : ℝ) : 0 ≤ quarterRate x := (Real.exp_pos _).le
  have e1 : quarterRate (1 / 4) = Real.exp (-1) := by norm_num [quarterRate]
  have e2 : quarterRate (1 / 5) = Real.exp (-1) * Real.exp (-(1 / 4)) := by
    rw [← Real.exp_add]
    norm_num [quarterRate]
  have e3 : quarterRate (1 / 8) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num [quarterRate]
  have hpos := Real.exp_pos (-1)
  have hq := exp_quarter
  constructor
  · have := isSubgamePerfect_grimPlan_of_le (N := Fin 2) (h := fun _ => 1) (s := 1)
      (R := fun _ => 1) (fun _ => one_pos) one_pos (fun _ => one_pos) hf hf0 (by norm_num)
      isTarget_quarterRate h₀ h₁ (by
        norm_num [e1, e2, mul_div_cancel_left₀ _ hpos.ne'] at *
        linarith)
    simpa using this
  · intro hall
    have g1 : ((Fintype.card (Fin 2) : ℝ) - 1) * (1 / 5) < 1 := by norm_num
    have g2 : ((Fintype.card (Fin 2) : ℝ) - 1) * (1 / 4) < 1 := by norm_num
    have hone (i : Fin 2) : 0 < one i := one_pos
    let A := forgetfulPlan one 1 (fun _ => 1) quarterRate h₀ h₁ (1 / 4) (1 / 5)
    have hsig : (signal one 1 (equalPowers one 1 (1 / 5)) : ℝ) = 3 / 2 := by
      rw [signal_equalPowers hone (by norm_num) g1]
      norm_num
    have hsig' : (signal one 1 (equalPowers one 1 (1 / 4)) : ℝ) = 5 / 3 := by
      rw [signal_equalPowers hone (by norm_num) g2]
      norm_num
    have hp (i : Fin 2) : (equalPowers one 1 (1 / 4) i : ℝ) = 1 / 3 := by
      have := mul_equalPowers (s := 1) hone (by norm_num) g2 i
      norm_num at this ⊢
      exact this
    -- Both states stay the same if the users have the powers of the agreement, or of the
    -- equilibrium.
    have ht : (repeatedPowerGame one 1 (fun _ => 1) quarterRate h₀ h₁).payoffAt
        (repeatedPowerGame one 1 (fun _ => 1) quarterRate h₀ h₁).discount (A.profile true) 0 =
        4 * (Real.exp (-1) * Real.exp (-(1 / 4))) := by
      refine (payoffAt_eq_of_step A (by simp [A, forgetfulPlan]) 0).trans ?_
      change efficiency one 1 (fun _ => 1) quarterRate (equalPowers one 1 (1 / 5)) 0 = _
      rw [efficiency_equalPowers hone one_pos (by norm_num) g1 0]
      norm_num [loadedEfficiency, ← e2]
      ring
    have hsf : A.step false (A.output false) = false := by
      have : signal one 1 (equalPowers one 1 (1 / 4)) ≠ signal one 1 (equalPowers one 1 (1 / 5)) :=
        fun h => by
          have := congrArg ((↑) : ℝ≥0 → ℝ) h
          rw [hsig, hsig'] at this
          norm_num at this
      exact decide_eq_false this
    have hv : (repeatedPowerGame one 1 (fun _ => 1) quarterRate h₀ h₁).payoffAt
        (repeatedPowerGame one 1 (fun _ => 1) quarterRate h₀ h₁).discount (A.profile false) 0 =
        3 * Real.exp (-1) := by
      refine (payoffAt_eq_of_step A hsf 0).trans ?_
      change efficiency one 1 (fun _ => 1) quarterRate (equalPowers one 1 (1 / 4)) 0 = _
      rw [efficiency_equalPowers hone one_pos (by norm_num) g2 0]
      norm_num [loadedEfficiency, ← e1]
      ring
    -- User `0` brings the total back to the agreement.
    let q : Fin 2 → ℝ≥0 := update (equalPowers one 1 (1 / 4)) 0 (1 / 6)
    have hback : A.step false q = true := by
      have : signal one 1 q = signal one 1 (equalPowers one 1 (1 / 5)) := by
        refine NNReal.eq ?_
        rw [hsig, signal]
        push_cast
        rw [Fin.sum_univ_two, show q 0 = 1 / 6 from update_self .., show q 1 = _ from
          update_of_ne (by decide) .., hp 1]
        norm_num
      exact decide_eq_true this
    have hgain : efficiency one 1 (fun _ => 1) quarterRate q 0 =
        6 * (Real.exp (-1) * Real.exp (-1)) := by
      obtain ⟨z, -, hz, he⟩ := efficiency_update_equalPowers (R := fun _ => 1) (f := quarterRate)
        hone one_pos (by norm_num) g2 (0 : Fin 2) (1 / 6)
      have hz' : z = 1 / 8 := by
        rw [hz]
        norm_num
      rw [he, hz', e3]
      norm_num
      ring
    have hacc : A.Accessible true false := by
      refine ⟨1, fun _ => equalPowers one 1 (1 / 4), ?_⟩
      exact hsf
    have hb := boundedPayoff_game (h := one) (s := 1) (R := fun _ => 1) hone one_pos
      (fun _ => one_pos) hf hf0
    have := (Automaton.isSubgamePerfect_iff A true hb).1 hall false hacc 0 (1 / 6 : ℝ≥0)
    change (1 - 9 / 10) * efficiency one 1 (fun _ => 1) quarterRate q 0 +
      9 / 10 * (repeatedPowerGame one 1 (fun _ => 1) quarterRate h₀ h₁).payoffAt
        (repeatedPowerGame one 1 (fun _ => 1) quarterRate h₀ h₁).discount
        (A.profile (A.step false q)) 0 ≤ _ at this
    rw [hback, ht, hv, hgain] at this
    nlinarith [mul_lt_mul_of_pos_left exp_neg_one hpos, mul_lt_mul_of_pos_left hq hpos]

end

end GameTheoryLib.Examples.PowerControl
