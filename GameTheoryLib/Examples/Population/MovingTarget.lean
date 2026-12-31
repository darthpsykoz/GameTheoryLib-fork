module

public import GameTheoryLib.Population.ContinuousStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable, but not reached

Strategies are numbers from `-1` to `1`. An agent with the strategy `r` earns
`a * r ^ 2 + b * r * m` if `m` is the mean strategy of the population. We ask two questions
about the strategy `0`.

* Can mutants enter a population that uses `0`? They cannot if and only if `a < 0`
  (`isStrictEquilibrium_iff`), and then there is also a uniform invasion barrier
  (`hasUniformInvasionBarrier`).
* Do small mutations move a population that is close to `0` to this strategy? They do if and only if
  `2 * a + b < 0` (`isContinuouslyStable_iff`).

So all four answers are possible. For `a = -1` and `b = 3`, no mutants enter the population `0`. But
after a small change, the population moves away from it (`stable_not_reached`). For `a = 1` and
`b = -3`, the population first comes to `0`, and then all mutants can enter (`reached_not_stable`).

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, pages 947–948, state that a uniform invasion barrier is not enough for continuous
stability. The example and the proofs are our own.
-/

namespace GameTheoryLib.Examples.MovingTarget

open Filter Set
open scoped Topology

public section

/-- The payoff has a part for the own strategy and a part for the own strategy times the mean. -/
@[expose] def game (a b : ℝ) : FieldGame ℝ where
  strategies := Icc (-1) 1
  payoff r p q ε := a * r ^ 2 + b * r * ((1 - ε) * p + ε * q)

variable {a b : ℝ}

/-- No other strategy is as good as `0` in the population `0` if and only if `a < 0`. -/
theorem isStrictEquilibrium_iff : (game a b).IsStrictEquilibrium 0 ↔ a < 0 := by
  refine ⟨fun h => ?_, fun ha => ⟨by simp [game], fun q _ hq => ?_⟩⟩
  · simpa [game] using h.2 1 (by simp [game]) one_ne_zero
  · have : 0 < q ^ 2 := by positivity
    have := mul_neg_of_neg_of_pos ha this
    simpa [game] using this

/-- For `a < 0`, all mutants earn less than `0` as long as their share is small. The bound on the
share is the same for all mutants. -/
theorem hasUniformInvasionBarrier (ha : a < 0) : (game a b).HasUniformInvasionBarrier 0 := by
  have hb : 0 < |b| + 1 := by positivity
  refine ⟨-a / (|b| + 1), div_pos (neg_pos.2 ha) hb, fun q _ hq ε hε => ?_⟩
  have h₁ := (lt_div_iff₀ hb).1 hε.2
  have h₂ : ε * b ≤ ε * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hε.1.le
  have h₃ : 0 < q ^ 2 := by positivity
  have h₄ : a * q ^ 2 + b * q * ((1 - ε) * 0 + ε * q) = (a + ε * b) * q ^ 2 := by ring
  have h₅ : (a + ε * b) * q ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith [hε.1]) h₃
  simpa [game, ← h₄] using h₅

/-- The slope of the payoff for rare mutants. -/
theorem invasionSlope_eq (r : ℝ) : (game a b).invasionSlope r = (2 * a + b) * r := by
  have h : HasDerivAt (fun q => (game a b).payoff q r r 0) (a * (2 * r) + b * r) r := by
    have h₁ : HasDerivAt (fun q : ℝ => a * q ^ 2) (a * (2 * r)) r := by
      simpa using HasDerivAt.const_mul a (hasDerivAt_pow 2 r)
    have h₂ : HasDerivAt (fun q : ℝ => b * q * r) (b * r) r := by
      simpa using (HasDerivAt.const_mul b (hasDerivAt_id r)).mul_const r
    convert h₁.add h₂ using 1
    funext q
    simp [game]
  rw [FieldGame.invasionSlope, h.deriv]
  ring

private theorem deriv_slope : deriv (game a b).invasionSlope 0 = 2 * a + b := by
  rw [funext invasionSlope_eq]
  simp

private theorem contDiffAt_payoff :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (game a b).payoff z.1 z.2 z.2 0) (0, 0) := by
  simp only [game]
  exact ContDiff.contDiffAt (by fun_prop)

/-- Small mutations move the population to `0` if and only if `2 * a + b < 0`. -/
theorem isContinuouslyStable_iff : (game a b).IsContinuouslyStable 0 ↔ 2 * a + b < 0 := by
  have hint : (0 : ℝ) ∈ interior (game a b).strategies := by simp [game]
  refine ⟨fun h => ?_, fun h => FieldGame.isContinuouslyStable_of_deriv_neg hint
    contDiffAt_payoff (by simp [invasionSlope_eq]) (by rwa [deriv_slope])⟩
  have h₁ := (h.deriv_invasionSlope_nonpos contDiffAt_payoff).2
  rw [deriv_slope] at h₁
  refine h₁.lt_of_ne fun h₀ => ?_
  -- Now mutants on both sides of the population earn the same.
  obtain ⟨r, hr, hr₀⟩ := (h.2.and self_mem_nhdsWithin).exists
  have hgain (q : ℝ) : (game a b).payoff q r r 0 - (game a b).payoff r r r 0 = a * (q - r) ^ 2 := by
    have hb : b = -(2 * a) := by linarith
    simp only [game, hb]
    ring
  obtain ⟨δ, hδ, hr⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hr)
  have h₂ := @hr (r + δ / 2) (by simp [abs_of_pos hδ, hδ]) (by simp [hδ.ne'])
  have h₃ := @hr (r - δ / 2) (by simp [abs_of_pos hδ, hδ]) (by
    simp [sub_eq_self, hδ.ne'])
  rw [← sub_pos, hgain] at h₂ h₃
  have h₄ : a * (r + δ / 2 - r) ^ 2 = a * (r - δ / 2 - r) ^ 2 := by ring
  rw [h₄, h₃] at h₂
  have hr₀' : 0 - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr₀)
  rcases hr₀'.lt_or_gt with h₅ | h₅
  · have h₆ := h₂.1 (by nlinarith)
    nlinarith
  · have h₆ := h₂.2 (by nlinarith)
    nlinarith

/-- From each start `x₀`, this path moves with the speed of the slope. -/
theorem isAdaptivePath_exp (x₀ : ℝ) :
    (game a b).IsAdaptivePath fun t => x₀ * Real.exp ((2 * a + b) * t) := fun t _ => by
  rw [invasionSlope_eq]
  have h : HasDerivAt (fun t => x₀ * Real.exp ((2 * a + b) * t))
      (x₀ * (Real.exp ((2 * a + b) * t) * (2 * a + b))) t := by
    simpa using HasDerivAt.const_mul x₀ (HasDerivAt.const_mul (2 * a + b) (hasDerivAt_id t)).exp
  convert h.hasDerivWithinAt using 1
  ring

/-- **Stable, but not reached.** Mutants cannot enter the population `0`. But close to it, mutations
move the population away. -/
theorem stable_not_reached : (game (-1) 3).HasUniformInvasionBarrier 0 ∧
    ¬(game (-1) 3).IsContinuouslyStable 0 ∧
    (game (-1) 3).IsAdaptivePath fun t => (1 / 100) * Real.exp t := by
  refine ⟨hasUniformInvasionBarrier (by norm_num), fun h => ?_, ?_⟩
  · have := isContinuouslyStable_iff.1 h
    norm_num at this
  · convert isAdaptivePath_exp (a := -1) (b := 3) (1 / 100) using 5
    ring

/-- **Reached, but not stable.** Mutations move the population to `0`. But then all other strategies
are better than `0`. -/
theorem reached_not_stable : (game 1 (-3)).IsContinuouslyStable 0 ∧
    ∀ q ≠ 0, (game 1 (-3)).payoff 0 0 0 0 < (game 1 (-3)).payoff q 0 0 0 := by
  refine ⟨isContinuouslyStable_iff.2 (by norm_num), fun q hq => ?_⟩
  simp only [game]
  have : 0 < q ^ 2 := by positivity
  linarith

end

end GameTheoryLib.Examples.MovingTarget
