module

public import GameTheoryLib.Information.Statistics.ProportionEstimate

import Mathlib.Tactic.NormNum

/-!
# Estimate a probability from four experiments

An experiment is repeated four times with `k` successes. The minimax estimate is `(k + 1) / 6`: add
one success and one failure. Its risk is `1 / 36` for all probabilities. The share `k / 4` has the
larger risk `1 / 16` if the probability is one half, but no risk at all if the experiment always
succeeds.
-/

namespace GameTheoryLib.Examples.FourExperiments

public section

open MeasureTheory ProbabilityTheory ProportionEstimate
open scoped ENNReal unitInterval

private theorem sqrt_four : √((4 : ℕ) : ℝ) = 2 := by
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]

/-- The estimate adds one success and one failure. -/
theorem shrinkage_four (k : ℕ) : shrinkage 4 k = (k + 1) / 6 := by
  rw [shrinkage, sqrt_four]
  norm_num

/-- No rule has a smaller risk than `1 / 36` for all probabilities. -/
theorem minimaxRisk_four :
    minimaxRisk squaredError (successes 4) = ENNReal.ofReal (1 / 36) := by
  rw [minimaxRisk_binomial four_ne_zero, sqrt_four]
  norm_num

/-- The share of successes is a worse estimate if the probability is one half. -/
theorem risk_share_half :
    ∫⁻ y, squaredError ⟨1 / 2, by norm_num, by norm_num⟩ y
      ∂((Kernel.deterministic (fun k : ℕ => (k / (4 : ℕ) : ℝ)) .of_discrete ∘ₖ successes 4)
        ⟨1 / 2, by norm_num, by norm_num⟩) = ENNReal.ofReal (1 / 16) := by
  rw [risk_share four_ne_zero]
  norm_num

/-- The share of successes has no risk if the experiment always succeeds. -/
theorem risk_share_one :
    ∫⁻ y, squaredError 1 y ∂((Kernel.deterministic (fun k : ℕ => (k / (4 : ℕ) : ℝ)) .of_discrete ∘ₖ
      successes 4) 1) = 0 := by
  rw [risk_share four_ne_zero]
  norm_num

end

end GameTheoryLib.Examples.FourExperiments
