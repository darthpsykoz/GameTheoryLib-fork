module

public import GameTheoryLib.Population.Convergence
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Which rate of transmission is stable?

This continues `RandomAccess`. Now there is a large population of equal transmitters. In each time
slot, a user meets `n` other users at random at the same channel. The state of the population says
how many users transmit.

- `isEvolutionarilyStable_iff`: there is exactly one evolutionarily stable state. This is the
  equilibrium in which all users transmit with the same probability.
- `tendsto_replicator`: if some users transmit and some wait at the start, then the replicator
  dynamics lead to this state.
- `throughput_le` and `exp_neg_one_le_throughput`: what is the best rate for all users together? If
  `n + 1` users transmit with the probability `1 / (n + 1)`, then the part of the time slots with
  a successful transmission is `(n / (n + 1)) ^ n`. No other common probability is better, and
  this is at least `1 / e`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§9.2.1.1,
9.2.2.3 and 9.2.4.1.
-/

namespace GameTheoryLib.Examples.RandomAccess

open Convexity Filter PopulationGame
open scoped Topology

public section

variable {a b : ℝ} {n : ℕ}

/-- The population game. A user who transmits is successful if all `n` others wait. The reward is
`a`, and the cost of a collision is `b`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.2.3. -/
@[expose]
def populationAccess (a b : ℝ) (n : ℕ) : PopulationGame Bool where
  payoff x c := if c then (a + b) * x.weights false ^ n - b else 0

private theorem weights_true (x : StdSimplex ℝ Bool) : x.weights true = 1 - x.weights false := by
  have := x.total
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at this
  linarith

private theorem eq_of_weights_false {x y : StdSimplex ℝ Bool}
    (h : x.weights false = y.weights false) : x = y := by
  refine StdSimplex.ext (Finsupp.ext fun c => ?_)
  cases c
  · exact h
  · rw [weights_true, weights_true, h]

private theorem groupPayoff_eq (x y : StdSimplex ℝ Bool) :
    (populationAccess a b n).groupPayoff x y =
      (1 - x.weights false) * ((a + b) * y.weights false ^ n - b) := by
  rw [groupPayoff_eq_sum, Fintype.sum_bool, weights_true]
  simp [populationAccess]

private theorem continuous_payoff (c : Bool) :
    Continuous fun x => (populationAccess a b n).payoff x c := by
  cases c
  · simpa [populationAccess] using continuous_const
  · have h := StdSimplex.continuous_weights_apply ℝ (M := Bool) false
    change Continuous fun x : StdSimplex ℝ Bool => (a + b) * x.weights false ^ n - b
    fun_prop

/-- Let the silence of `n` others be exactly the threshold. Then the state is stable against all
other states. -/
theorem isGloballyEvolutionarilyStable (ha : 0 < a) (hb : 0 < b) (hn : n ≠ 0)
    {x : StdSimplex ℝ Bool} (hx : x.weights false ^ n = b / (a + b)) :
    (populationAccess a b n).IsGloballyEvolutionarilyStable x := by
  intro y hy
  have hab : 0 < a + b := by positivity
  have hb' : b = (a + b) * x.weights false ^ n := by rw [hx, mul_div_cancel₀ _ hab.ne']
  rw [groupPayoff_eq, groupPayoff_eq]
  have hx0 := x.nonneg false
  have hy0 := y.nonneg false
  have key : 0 < (y.weights false - x.weights false) *
      ((a + b) * y.weights false ^ n - b) := by
    have h1 : (a + b) * y.weights false ^ n - b =
        (a + b) * (y.weights false ^ n - x.weights false ^ n) := by
      rw [mul_sub, ← hb']
    rw [h1]
    rcases lt_or_gt_of_ne fun h => hy (eq_of_weights_false h) with h | h
    · have := pow_lt_pow_left₀ h hy0 hn
      exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hab (by linarith))
    · have := pow_lt_pow_left₀ h hx0 hn
      exact mul_pos (by linarith) (mul_pos hab (by linarith))
  linarith

/-- **The stable rate.** There is exactly one evolutionarily stable state: the silence of `n`
others is exactly the threshold `b / (a + b)`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.25). -/
theorem isEvolutionarilyStable_iff (ha : 0 < a) (hb : 0 < b) (hn : n ≠ 0)
    {x : StdSimplex ℝ Bool} :
    (populationAccess a b n).IsEvolutionarilyStable x ↔ x.weights false ^ n = b / (a + b) := by
  refine ⟨fun h => ?_, fun h =>
    (isGloballyEvolutionarilyStable ha hb hn h).isEvolutionarilyStable⟩
  have hN := h.isNashEquilibrium continuous_payoff
  have hab : 0 < a + b := by positivity
  have h0 := hN (.single false)
  have h1 := hN (.single true)
  rw [groupPayoff_eq, groupPayoff_eq] at h0 h1
  rw [StdSimplex.weights_single, Finsupp.single_eq_same] at h0
  rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (by decide)] at h1
  have hx0 := x.nonneg false
  have hx1 := x.nonneg true
  rw [weights_true] at hx1
  rw [eq_div_iff hab.ne', mul_comm]
  have hx1' : x.weights false ≤ 1 := sub_nonneg.1 hx1
  rcases hx0.eq_or_lt with h2 | h2
  · -- If everybody transmits, then waiting is better.
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [← h2, zero_pow hn] at h0
    linarith
  rcases hx1'.eq_or_lt with h3 | h3
  · rw [h3, one_pow] at h1
    linarith
  · simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
    refine le_antisymm ?_ ?_ <;> by_contra! hlt <;> nlinarith

/-- The replicator dynamics lead to the stable state, if some users transmit and some wait at the
start. -/
theorem tendsto_replicator (ha : 0 < a) (hb : 0 < b) (hn : n ≠ 0) {p : StdSimplex ℝ Bool}
    (hp : p.weights false ^ n = b / (a + b)) {x : ℝ → StdSimplex ℝ Bool}
    (hx : (populationAccess a b n).IsReplicatorSolution x) (h0 : ∀ c, 0 < (x 0).weights c) :
    Tendsto x atTop (𝓝 p) :=
  (isGloballyEvolutionarilyStable ha hb hn hp).tendsto continuous_payoff hx fun c _ => h0 c

/-! ### The best common rate -/

/-- Let `n + 1` users transmit with the same probability `p`. Then the probability of a successful
transmission is largest for `p = 1 / (n + 1)`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§9.2.1.1. -/
theorem throughput_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hn : n ≠ 0) :
    (n + 1) * p * (1 - p) ^ n ≤ (n / (n + 1) : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rcases hp.2.eq_or_lt with rfl | hp1
  · rw [sub_self, zero_pow hn, mul_zero]
    positivity
  -- Use the inequality of Bernoulli for `1 / y`.
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - p) * (n + 1) / n := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]
    exact div_pos (mul_pos (sub_pos.2 hp1) (by linarith)) hn0
  have hp' : (n + 1) * p = 1 + n * (1 - y) := by
    rw [hy]
    field_simp
    ring
  have h1 : 1 - p = y * (n / (n + 1)) := by
    rw [hy]
    field_simp
  have h2 : 1 + n * (y⁻¹ - 1) ≤ y⁻¹ ^ n := by
    have := one_add_mul_le_pow (a := y⁻¹ - 1) (by linarith [inv_pos.2 hy0]) n
    rwa [add_sub_cancel] at this
  have h3 : 1 - y ≤ y⁻¹ - 1 := by
    have : 0 ≤ (y - 1) ^ 2 * y⁻¹ := by positivity
    have h4 : (y - 1) ^ 2 * y⁻¹ = y - 2 + y⁻¹ := by
      field_simp
      ring
    linarith
  have h5 : (1 + n * (1 - y)) * y ^ n ≤ 1 := by
    have : 1 + n * (1 - y) ≤ y⁻¹ ^ n := by nlinarith
    calc (1 + n * (1 - y)) * y ^ n ≤ y⁻¹ ^ n * y ^ n :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hy0.ne', one_pow]
  rw [hp', h1, mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h5

/-- The best common probability gives a successful transmission in at least the part `1 / e` of the
time slots.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§9.2.1.1. -/
theorem exp_neg_one_le_throughput (n : ℕ) : Real.exp (-1) ≤ (n / (n + 1) : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 + 1 / n : ℝ) ^ n ≤ Real.exp 1 := by
    have := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / n : ℝ)) n
    rwa [← Real.exp_nat_mul, mul_one_div_cancel hn0.ne', add_comm] at this
  have h2 : (n / (n + 1) : ℝ) = (1 + 1 / n : ℝ)⁻¹ := by
    field_simp
  rw [Real.exp_neg, h2, inv_pow]
  exact inv_anti₀ (by positivity) h1

end

end GameTheoryLib.Examples.RandomAccess
