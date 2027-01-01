module

public import GameTheoryLib.NormalForm.ComparisonUtility
public import GameTheoryLib.NormalForm.ExpectedUtility
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two choices that expected utility cannot explain

**A certain prize.** Many people like `3000` dollars for sure better than `4000` dollars with the
probability `4/5`. But they like `4000` dollars with the probability `1/5` better than `3000`
dollars with the probability `1/4`. No payoff function explains both choices
(`not_isLotteryPreference_of_certainty`): the second choice is the first one, mixed with a chance of
`3/4` to get nothing. But the choices are possible if each outcome also has a weight. It is enough
that the utility is the amount of money, and nothing has twice the weight of a prize
(`certainty_of_weight`).

**A fair coin.** One of two children gets a toy, and both outcomes are equally bad for the planner.
It may look fair to throw a coin. But a planner who satisfies the conditions of von Neumann and
Morgenstern cannot like the coin better than both outcomes (`not_isLotteryPreference_of_coin`).

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §5, for the first example, after Allais (1953) and Kahneman and Tversky (1979).
-/

namespace GameTheoryLib.Examples.LotteryChoices

public section

/-- `3000` dollars for sure. The outcomes are `0`, `3000` and `4000` dollars. -/
@[expose] noncomputable def sure : Fin 3 → ℝ := ![0, 1, 0]

/-- `4000` dollars with the probability `4/5`. -/
@[expose] noncomputable def risky : Fin 3 → ℝ := ![1 / 5, 0, 4 / 5]

/-- `3000` dollars with the probability `1/4`. -/
@[expose] noncomputable def smallSure : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]

/-- `4000` dollars with the probability `1/5`. -/
@[expose] noncomputable def smallRisky : Fin 3 → ℝ := ![4 / 5, 0, 1 / 5]

/-- If `sure` is better than `risky`, but `smallRisky` is better than `smallSure`, then the
preference does not satisfy the conditions. -/
theorem not_isLotteryPreference_of_certainty {R : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop}
    (h₁ : ¬ R risky sure) (h₂ : ¬ R smallSure smallRisky) :
    ¬ IsLotteryPreference (lotteries (Fin 3)) R := by
  rw [isLotteryPreference_lotteries_iff]
  rintro ⟨U, hU⟩
  have m₁ : sure ∈ lotteries (Fin 3) :=
    ⟨fun o => by fin_cases o <;> simp [sure], by simp [sure, Fin.sum_univ_three]⟩
  have m₂ : risky ∈ lotteries (Fin 3) :=
    ⟨fun o => by fin_cases o <;> norm_num [risky], by norm_num [risky, Fin.sum_univ_three]⟩
  have m₃ : smallSure ∈ lotteries (Fin 3) :=
    ⟨fun o => by fin_cases o <;> norm_num [smallSure],
      by norm_num [smallSure, Fin.sum_univ_three]⟩
  have m₄ : smallRisky ∈ lotteries (Fin 3) :=
    ⟨fun o => by fin_cases o <;> norm_num [smallRisky],
      by norm_num [smallRisky, Fin.sum_univ_three]⟩
  rw [hU _ m₂ _ m₁, not_le] at h₁
  rw [hU _ m₃ _ m₄, not_le] at h₂
  simp only [sure, risky, smallSure, smallRisky, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h₁ h₂
  linarith

/-- The mean amount of money, in thousands of dollars. -/
@[expose] noncomputable def money (p : Fin 3 → ℝ) : ℝ := 3 * p 1 + 4 * p 2

/-- The mean weight. The outcome `0` has the weight `1`, and a prize has the weight `1/2`. -/
@[expose] noncomputable def weight (p : Fin 3 → ℝ) : ℝ := p 0 + p 1 / 2 + p 2 / 2

/-- A player who compares the money per weight makes both choices: `sure` is better than `risky`,
and `smallRisky` is better than `smallSure`. The comparison of two lotteries `p` and `q` by
`money p * weight q - money q * weight p` is a comparison utility, and all weights are positive. -/
theorem certainty_of_weight :
    IsComparisonUtility (lotteries (Fin 3)) (fun p q => money p * weight q - money q * weight p) ∧
      (∀ p ∈ lotteries (Fin 3), 0 < weight p) ∧
      money risky / weight risky < money sure / weight sure ∧
      money smallSure / weight smallSure < money smallRisky / weight smallRisky := by
  refine ⟨isComparisonUtility_weighted (fun p _ q _ t _ _ => ?_) (fun p _ q _ t _ _ => ?_),
    fun p hp => ?_, ?_, ?_⟩
  · simp only [money, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have h := hp.2
    rw [Fin.sum_univ_three] at h
    have h₀ := hp.1 0
    rw [weight]
    linarith
  · norm_num [money, weight, risky, sure]
  · norm_num [money, weight, smallSure, smallRisky]

/-- The first child gets the toy, or the second child gets it. -/
@[expose] noncomputable def toy (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

/-- A fair coin decides. -/
@[expose] noncomputable def coin : Fin 2 → ℝ := fun _ => 1 / 2

/-- A planner who likes the coin better than both outcomes does not satisfy the conditions. -/
theorem not_isLotteryPreference_of_coin {S : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop}
    (h : ∀ i, ¬ S (toy i) coin) : ¬ IsLotteryPreference (lotteries (Fin 2)) S := by
  rw [isLotteryPreference_lotteries_iff]
  rintro ⟨U, hU⟩
  have hc : coin ∈ lotteries (Fin 2) :=
    ⟨fun o => by norm_num [coin], by norm_num [coin]⟩
  have h₀ := h 0
  have h₁ := h 1
  rw [toy, hU _ (single_mem_lotteries 0) _ hc, not_le] at h₀
  rw [toy, hU _ (single_mem_lotteries 1) _ hc, not_le] at h₁
  simp [coin, Fin.sum_univ_two] at h₀ h₁
  linarith

end

end GameTheoryLib.Examples.LotteryChoices
