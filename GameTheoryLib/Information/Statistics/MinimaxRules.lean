module

public import Mathlib.Probability.Decision.BayesEstimator
public import Mathlib.Probability.Decision.Risk.Basic

/-!
# Statistics as a game against nature

Nature chooses a parameter `θ`. The statistician sees data with the law `P θ`, and then chooses an
action `y`, possibly at random. The loss is `ℓ θ y`. A mixed strategy of nature is a distribution
of the parameter, which is called a prior. These games are in Mathlib: `avgRisk` is the payoff for a
prior, `bayesRisk` is the best payoff against a prior, and `minimaxRisk` is the best payoff against
all parameters.

A rule that is best against a prior, and whose risk is never larger than the average risk, is a
minimax rule (`minimaxRisk_eq_of_isBayesEstimator`). Then the prior is an optimal strategy of nature
(`bayesRisk_le_of_isBayesEstimator`). This is true for an equalizer, which has the same risk for all
parameters.
-/

namespace GameTheoryLib

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Θ 𝓧 𝓨 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  {ℓ : Θ → 𝓨 → ℝ≥0∞} {P : Kernel Θ 𝓧} {κ : Kernel 𝓧 𝓨} {π : Measure Θ}

/-- **A test for minimax rules.** Let the rule `κ` be best against the prior `π`, and let its risk
never be larger than the average risk. Then the minimax risk is this average risk.

Reference: Schwarz, *Game Theory and Statistics* (1994), appendix, for rules with the same risk for
all parameters. -/
theorem minimaxRisk_eq_of_isBayesEstimator [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (hB : IsBayesEstimator ℓ P κ π)
    (h : ∀ θ, ∫⁻ y, ℓ θ y ∂((κ ∘ₖ P) θ) ≤ avgRisk ℓ P κ π) :
    minimaxRisk ℓ P = avgRisk ℓ P κ π :=
  le_antisymm ((iInf₂_le κ ‹IsMarkovKernel κ›).trans (iSup_le h))
    (hB.trans_le (bayesRisk_le_minimaxRisk ℓ P π))

/-- Under the same conditions, the prior `π` is the worst one for the statistician.

Reference: Schwarz, *Game Theory and Statistics* (1994), §5. -/
theorem bayesRisk_le_of_isBayesEstimator [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (hB : IsBayesEstimator ℓ P κ π)
    (h : ∀ θ, ∫⁻ y, ℓ θ y ∂((κ ∘ₖ P) θ) ≤ avgRisk ℓ P κ π) (π' : Measure Θ)
    [IsProbabilityMeasure π'] : bayesRisk ℓ P π' ≤ bayesRisk ℓ P π :=
  (bayesRisk_le_minimaxRisk ℓ P π').trans_eq
    ((minimaxRisk_eq_of_isBayesEstimator hB h).trans hB)

/-- **Equalizers.** A rule with the risk `C` for all parameters is a minimax rule if it is best
against some prior.

Reference: Schwarz, *Game Theory and Statistics* (1994), appendix. -/
theorem minimaxRisk_eq_of_equalizer [IsMarkovKernel κ] [IsProbabilityMeasure π] {C : ℝ≥0∞}
    (hC : ∀ θ, ∫⁻ y, ℓ θ y ∂((κ ∘ₖ P) θ) = C) (hB : IsBayesEstimator ℓ P κ π) :
    minimaxRisk ℓ P = C := by
  have h : avgRisk ℓ P κ π = C := by
    rw [avgRisk]
    simp only [hC, lintegral_const, measure_univ, mul_one]
  rw [← h]
  exact minimaxRisk_eq_of_isBayesEstimator hB fun θ => (hC θ).trans_le h.ge

end

end GameTheoryLib
