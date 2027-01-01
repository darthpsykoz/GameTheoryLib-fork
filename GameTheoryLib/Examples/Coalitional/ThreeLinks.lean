module

public import GameTheoryLib.Coalitional.Bargaining.DisagreementPoint
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three links in a row

Three radio links share a channel. The link in the middle disturbs both other links, and they do not
disturb each other. So the rates of the middle link and of each other link add up to at most `2`.
The links bargain over the rates, and use the Nash solution.

Without an agreement, nobody can transmit. Then the rates are `4/3, 2/3, 4/3`. Now the first link
finds another channel with the rate `3/4`, and only uses it if there is no agreement. The new rates
are `3/2, 1/2, 3/2` (`nashSolution_zero`). The first link gains, but the last link gains as well
(`last_gains`). This cannot happen at a proportional solution, see
`BargainingGame.proportional_moveDisagreement`.

The first link may also be unsure about the other channel. The rate is `3/4` with the probability
`7/15`, and zero otherwise, so the mean is `7/20`. An agreement today gives the first link the rate
`7/5`. It is better to wait until the rate is known (`better_to_wait`).

Reference: Thomson, *Cooperative models of bargaining*, in: *Handbook of Game Theory* 2 (1994),
ch. 35, §§5.1–5.2, states that the Nash solution does not have these two properties. The example is
our own.
-/

namespace GameTheoryLib.Examples.ThreeLinks

open BargainingGame

public section

/-- The links bargain over three rates. Without an agreement, the rates are zero. -/
@[expose] noncomputable def game : BargainingGame (Fin 3) where
  alternatives := {x | 0 ≤ x ∧ x 0 + x 1 ≤ 2 ∧ x 1 + x 2 ≤ 2}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := fun _ => 2)).of_isClosed_subset ?_ ?_
    · have h (i : Fin 3) : Continuous fun x : Fin 3 → ℝ => x i := continuous_apply i
      exact isClosed_Ici.inter ((isClosed_le ((h 0).add (h 1)) continuous_const).inter
        (isClosed_le ((h 1).add (h 2)) continuous_const))
    · rintro x ⟨h₀, h₁, h₂⟩
      refine ⟨h₀, fun i => ?_⟩
      have a₀ : 0 ≤ x 0 := h₀ 0
      have a₁ : 0 ≤ x 1 := h₀ 1
      have a₂ : 0 ≤ x 2 := h₀ 2
      fin_cases i <;> simp <;> linarith
  convex := by
    rintro x ⟨h₀, h₁, h₂⟩ y ⟨k₀, k₁, k₂⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (h₀ i)) (mul_nonneg hb (k₀ i)), ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ ha,
        mul_le_mul_of_nonneg_left k₁ hb, mul_le_mul_of_nonneg_left k₂ hb]
  disagreement_mem := by simp
  exists_lt := ⟨fun _ => 1, ⟨fun _ => zero_le_one, by norm_num, by norm_num⟩,
    fun _ => zero_lt_one⟩

/-- The links can also use less time than in an agreement. -/
theorem isComprehensive_game : game.IsComprehensive := by
  rintro x ⟨h₀, h₁, h₂⟩
  exact ⟨h₀, fun y hy hyx => ⟨hy, by linarith [hyx 0, hyx 1], by linarith [hyx 1, hyx 2]⟩⟩

/-- Without an agreement, the first link gets the rate `c` on another channel. -/
@[expose] noncomputable def fallback (c : ℝ) : Fin 3 → ℝ := ![c, 0, 0]

theorem fallback_mem {c : ℝ} (hc : 0 ≤ c) (hc' : c < 2) : fallback c ∈ game.alternatives := by
  refine ⟨fun i => ?_, by simpa [fallback] using hc'.le, by simp [fallback]⟩
  fin_cases i <;> simp [fallback, hc]

theorem exists_fallback_lt {c : ℝ} (hc : 0 ≤ c) (hc' : c < 2) :
    ∃ x ∈ game.alternatives, ∀ i, fallback c i < x i := by
  refine ⟨![1 + c / 2, (2 - c) / 4, 1], ⟨fun i => ?_, ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · simp; linarith
  · simp; linarith
  · fin_cases i <;> simp [fallback] <;> linarith

/-- The bargaining game with the other channel. -/
@[expose] noncomputable def withFallback (c : ℝ) (hc : 0 ≤ c) (hc' : c < 2) :
    BargainingGame (Fin 3) :=
  game.moveDisagreement (fallback c) (fallback_mem hc hc') (exists_fallback_lt hc hc')

/-- The rates at the Nash solution, if the middle link gets the rate `t`. This is the case if the
other channel has the rate `c` with `2 * (2 - c) * (1 - t) = t * (4 - 3 * t)`. -/
theorem nashSolution_eq {c t : ℝ} (hc : 0 ≤ c) (hc' : c < 2) (ht : 0 < t) (ht' : t < 1)
    (hct : c < 2 - t) (h : 2 * (2 - c) * (1 - t) = t * (4 - 3 * t)) :
    (withFallback c hc hc').nashSolution = ![2 - t, t, 2 - t] := by
  have hmem : ![2 - t, t, 2 - t] ∈ (withFallback c hc hc').alternatives := by
    refine ⟨⟨fun i => ?_, by simp, by simp⟩, fun i => ?_⟩ <;>
      fin_cases i <;> simp [fallback] <;> linarith
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem fun i => ?_).2
    fun y hy => ?_)).symm
  · change fallback c i < _
    fin_cases i <;> simp [fallback] <;> linarith
  · obtain ⟨⟨-, h₁, h₂⟩, -⟩ := hy
    change ∑ i, (y i - fallback c i) / (![2 - t, t, 2 - t] i - fallback c i) ≤ _
    have ha : 0 < 2 - t - c := by linarith
    have hb : 0 < 2 - t := by linarith
    -- The middle link pays the sum of both prices.
    have hprice : 1 / t = 1 / (2 - t - c) + 1 / (2 - t) := by
      field_simp
      linarith
    simp only [Fin.sum_univ_three, fallback, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_zero, Fintype.card_fin]
    have e₁ : (y 0 - c) / (2 - t - c) + y 1 / t + y 2 / (2 - t) =
        (y 0 + y 1 - c) * (1 / (2 - t - c)) + (y 1 + y 2) * (1 / (2 - t)) := by
      rw [div_eq_mul_one_div (y 1) t, hprice]
      ring
    have e₂ : (2 - c) * (1 / (2 - t - c)) + 2 * (1 / (2 - t)) = 3 := by
      have : (2 - c) * (1 / (2 - t - c)) + 2 * (1 / (2 - t)) =
          2 + t * (1 / (2 - t - c) + 1 / (2 - t)) := by
        field_simp
        ring
      rw [this, ← hprice, mul_one_div_cancel ht.ne']
      norm_num
    rw [e₁]
    have g₁ := mul_le_mul_of_nonneg_right (sub_le_sub_right h₁ c) (one_div_pos.2 ha).le
    have g₂ := mul_le_mul_of_nonneg_right h₂ (one_div_pos.2 hb).le
    push_cast
    linarith

/-- The rates without another channel, and with a channel of the rate `3/4`. -/
theorem nashSolution_zero :
    (withFallback 0 le_rfl two_pos).nashSolution = ![4 / 3, 2 / 3, 4 / 3] ∧
      (withFallback (3 / 4) (by norm_num) (by norm_num)).nashSolution = ![3 / 2, 1 / 2, 3 / 2] := by
  constructor
  · rw [nashSolution_eq (t := 2 / 3) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [nashSolution_eq (t := 1 / 2) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- The last link gains if the first link finds another channel. -/
theorem last_gains : (withFallback 0 le_rfl two_pos).nashSolution 2 <
    (withFallback (3 / 4) (by norm_num) (by norm_num)).nashSolution 2 := by
  rw [nashSolution_zero.1, nashSolution_zero.2]
  norm_num [Matrix.cons_val]

/-- The mean of the two fallback positions is `7/20`. An agreement for the mean is worse for the
first link than the mean of the rates after waiting. -/
theorem better_to_wait :
    fallback (7 / 20) = (8 / 15 : ℝ) • fallback 0 + (7 / 15 : ℝ) • fallback (3 / 4) ∧
      (withFallback (7 / 20) (by norm_num) (by norm_num)).nashSolution 0 <
        8 / 15 * (withFallback 0 le_rfl two_pos).nashSolution 0 +
          7 / 15 * (withFallback (3 / 4) (by norm_num) (by norm_num)).nashSolution 0 := by
  constructor
  · funext i
    fin_cases i <;> norm_num [fallback]
  · rw [nashSolution_zero.1, nashSolution_zero.2, nashSolution_eq (t := 3 / 5) _ _ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end

end GameTheoryLib.Examples.ThreeLinks
