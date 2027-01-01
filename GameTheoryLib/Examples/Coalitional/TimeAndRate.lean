module

public import GameTheoryLib.Coalitional.Bargaining.Multiplication
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Time and rate

Two radio links bargain. The data that a link sends is its time multiplied by its rate. The rate of
the first link is at most `1`, and a higher rate of the first link makes the second one slower.

With the Nash solution, the rates are `1` and `1 / 2` (`nashSolution_rates`). Now the links also
bargain about the time. They have exactly the choices of time for which the data of both links
together is at most `1`. The Nash solution gives the second link twice as much time
(`nashSolution_dual`). So both links send the same data. They get the same result if they directly
bargain about the data.

The solution of Kalai and Smorodinsky gives both links the rate `2 / 3`. With this solution, the
order of the bargaining matters (`not_isSeparable_kalaiSmorodinsky`).
-/

namespace GameTheoryLib.Examples.TimeAndRate

open BargainingGame

public section

/-- The possible rates of the two links. -/
@[expose] noncomputable def rates : BargainingGame (Fin 2) where
  alternatives := {x | 0 ≤ x ∧ x 0 ≤ 1 ∧ x 0 + 2 * x 1 ≤ 2}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := fun _ => 1)).of_isClosed_subset ?_ ?_
    · have h (i : Fin 2) : Continuous fun x : Fin 2 → ℝ => x i := continuous_apply i
      exact isClosed_Ici.inter ((isClosed_le (h 0) continuous_const).inter
        (isClosed_le ((h 0).add (continuous_const.mul (h 1))) continuous_const))
    · rintro x ⟨h₀, h₁, h₂⟩
      refine ⟨h₀, fun i => ?_⟩
      have a₀ : 0 ≤ x 0 := h₀ 0
      fin_cases i <;> simp <;> linarith
  convex := by
    rintro x ⟨h₀, h₁, h₂⟩ y ⟨k₀, k₁, k₂⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (h₀ i)) (mul_nonneg hb (k₀ i)), ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ ha,
        mul_le_mul_of_nonneg_left k₁ hb, mul_le_mul_of_nonneg_left k₂ hb]
  disagreement_mem := by simp
  exists_lt := ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num, by norm_num⟩,
    fun _ => by norm_num⟩

theorem isNormalized_rates : rates.IsNormalized := by
  refine ⟨rfl, ?_⟩
  rintro x ⟨h₀, h₁, h₂⟩
  exact ⟨h₀, fun y hy hyx => ⟨hy, (hyx 0).trans h₁, by linarith [hyx 0, hyx 1]⟩⟩

/-- **The rates of the Nash solution.** -/
theorem nashSolution_rates : rates.nashSolution = ![1, 1 / 2] := by
  have hmem : ![1, 1 / 2] ∈ rates.alternatives :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num, by norm_num⟩
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem fun i => ?_).2
    fun y hy => ?_)).symm
  · fin_cases i <;> simp [rates]
  · obtain ⟨-, h₁, h₂⟩ := hy
    simp only [rates, Fin.sum_univ_two, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.card_fin]
    norm_num
    linarith

/-- If the links share one unit, then each of them gets one half. -/
theorem nashSolution_shareOne : (shareOne (Fin 2)).nashSolution = ![1 / 2, 1 / 2] := by
  have hmem : ![1 / 2, 1 / 2] ∈ (shareOne (Fin 2)).alternatives :=
    ⟨fun i => by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem fun i => ?_).2
    fun y hy => ?_)).symm
  · fin_cases i <;> simp [shareOne]
  · have h := hy.2
    rw [Fin.sum_univ_two] at h
    simp only [shareOne, Fin.sum_univ_two, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.card_fin]
    norm_num
    linarith

/-- **Bargaining about the time.** The slow link gets more time, and both links send the same
data. -/
theorem nashSolution_dual : (rates.dual isNormalized_rates).nashSolution = ![1 / 2, 1] := by
  have h := (isSeparable_iff_eq_nashSolution.2 fun G _ => rfl).2 rates
    (rates.dual isNormalized_rates) _ isNormalized_rates (isNormalized_dual isNormalized_rates)
    isNormalized_shareOne (shareOne_eq_image2_dual isNormalized_rates)
  rw [nashSolution_shareOne, nashSolution_rates] at h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [Pi.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  funext i
  fin_cases i
  · change (rates.dual isNormalized_rates).nashSolution 0 = 1 / 2
    linarith
  · change (rates.dual isNormalized_rates).nashSolution 1 = 1
    linarith

/-- The solution of Kalai and Smorodinsky gives both links the same rate. -/
theorem kalaiSmorodinsky_rates (i : Fin 2) : rates.kalaiSmorodinsky i = 2 / 3 := by
  have hu (i : Fin 2) : rates.utopia i = 1 := by
    fin_cases i
    · exact utopia_eq (fun x hx => hx.2.1)
        ⟨![1, 0], ⟨fun i => by fin_cases i <;> norm_num, by norm_num, by norm_num⟩, rfl⟩
    · refine utopia_eq (fun x hx => ?_)
        ⟨![0, 1], ⟨fun i => by fin_cases i <;> norm_num, by norm_num, by norm_num⟩, rfl⟩
      have h₀ : 0 ≤ x 0 := hx.1 0
      have h₂ := hx.2.2
      change x 1 ≤ 1
      linarith
  have hs (t : ℝ) (i : Fin 2) : rates.shareOfUtopia t i = t := by
    rw [shareOfUtopia_apply, hu]
    simp [rates]
  have hmax : rates.maxShare = 2 / 3 := by
    refine maxShare_eq ⟨fun i => ?_, ?_, ?_⟩ fun t ht => ?_
    · rw [hs]
      norm_num
    · rw [hs]
      norm_num
    · rw [hs, hs]
      norm_num
    · have h := ht.2.2
      rw [hs, hs] at h
      linarith
  rw [kalaiSmorodinsky, hs, hmax]

/-- **The order can matter.** The solution of Kalai and Smorodinsky is not separable. -/
theorem not_isSeparable_kalaiSmorodinsky :
    ¬ IsSeparable (kalaiSmorodinsky (N := Fin 2)) := by
  intro h
  have := (isSeparable_iff_eq_nashSolution.1 ⟨fun G hG => ⟨G.kalaiSmorodinsky_mem,
    isEfficient_kalaiSmorodinsky hG.2, kalaiSmorodinsky_apply_eq⟩, h⟩) rates isNormalized_rates
  have h₀ := congrFun this 0
  rw [kalaiSmorodinsky_rates, nashSolution_rates] at h₀
  norm_num at h₀

end

end GameTheoryLib.Examples.TimeAndRate
