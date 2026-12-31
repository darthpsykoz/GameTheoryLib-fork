module

public import GameTheoryLib.Population.PlayingTheField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A strict equilibrium without a uniform invasion barrier

The strategies are the numbers from `-1` to `1`. The strategy `r` earns `ε * r - r ^ 2`, where `ε`
is the share of the mutants. If there are no mutants, then `0` is the only best reply to each
population. The payoffs are smooth, and the second derivative is negative. But mutants with a small
strategy `q > 0` earn more than `0` if `q < ε`. So there is no bound on the share that works for all
mutants.

The source of `FieldGame.IsStrictEquilibrium.hasUniformInvasionBarrier` does not state the condition
that the share does not matter if the mutants use the same strategy as the others. This game shows
that the condition is necessary.
-/

namespace GameTheoryLib.Examples.ShareMatters

open Set

public section

/-- The payoff depends on the strategy and on the share of the mutants. -/
@[expose] def game : FieldGame ℝ where
  strategies := Icc (-1) 1
  payoff r _ _ ε := ε * r - r ^ 2

/-- The strategy zero is a strict equilibrium. -/
theorem isStrictEquilibrium_zero : game.IsStrictEquilibrium 0 := by
  refine ⟨by simp [game], fun q _ hq => ?_⟩
  have := pow_pos (abs_pos.2 hq) 2
  rw [sq_abs] at this
  simpa [game] using this

/-- If there are no mutants, then the strategy of the mutants does not matter. -/
theorem payoff_zero (r p q : ℝ) : game.payoff r p q 0 = game.payoff r p p 0 := by rfl

/-- The payoffs are smooth. -/
theorem contDiff_payoff :
    ContDiff ℝ 2 fun z : ℝ × ℝ × ℝ => game.payoff z.1 0 z.2.1 z.2.2 := by
  simp only [game]
  fun_prop

/-- On each line from zero to another strategy, the second derivative of the payoff is negative. -/
theorem deriv_deriv_payoff_neg {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv fun t : ℝ => game.payoff (0 + t • (r - 0)) 0 0 0) 0 < 0 := by
  have h₁ : (fun t : ℝ => game.payoff (0 + t • (r - 0)) 0 0 0) = fun t => -r ^ 2 * t ^ 2 := by
    funext t
    simp only [game, smul_eq_mul]
    ring
  have h₂ : deriv (fun t : ℝ => -r ^ 2 * t ^ 2) = fun t => -r ^ 2 * (2 * t) := funext fun t => by
    simpa using (HasDerivAt.const_mul (-r ^ 2) (hasDerivAt_pow 2 t)).deriv
  have h₃ : HasDerivAt (fun t : ℝ => -r ^ 2 * (2 * t)) (-r ^ 2 * (2 * 1)) 0 :=
    HasDerivAt.const_mul (-r ^ 2) (HasDerivAt.const_mul 2 (hasDerivAt_id 0))
  rw [h₁, h₂, h₃.deriv]
  have := pow_pos (abs_pos.2 hr) 2
  rw [sq_abs] at this
  linarith

/-- **There is no uniform invasion barrier.** -/
theorem not_hasUniformInvasionBarrier : ¬game.HasUniformInvasionBarrier 0 := by
  rintro ⟨ε₀, hε₀, h⟩
  -- Mutants with the share `ε` and the strategy `ε / 2` earn more than zero.
  have hε : 0 < min ε₀ 1 / 2 := half_pos (lt_min hε₀ one_pos)
  have hε₁ : min ε₀ 1 / 2 < ε₀ := (half_lt_self (lt_min hε₀ one_pos)).trans_le (min_le_left _ _)
  have hε₂ : min ε₀ 1 ≤ 1 := min_le_right _ _
  have h₁ := h (min ε₀ 1 / 2 / 2) ⟨by linarith, by linarith⟩ (half_pos hε).ne' _ ⟨hε, hε₁⟩
  simp only [game] at h₁
  nlinarith [mul_pos hε hε]

end

end GameTheoryLib.Examples.ShareMatters
