module

public import GameTheoryLib.Examples.Information.UniformAuction
public import GameTheoryLib.Information.Trade.Partnership
public import GameTheoryLib.Information.Trade.TwoTraders

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two partners and one good

Two partners own the shares `x` and `1 - x` of one good. Their values are uniform on `[0, 1]`. The
good can go to the partner with the higher value if and only if both shares are between about `0.21`
and `0.79`.

If one of the two owns the whole good, then this is the trade between a seller and a buyer. It is
not possible that they trade exactly when the buyer has the higher value.

## References

* `[ACD02]`, §2, after Theorem 3
-/

namespace GameTheoryLib.Examples.TwoPartners

public section

open MeasureTheory Set UniformAuction

/-- The values lie between zero and one. -/
theorem areValuesBetween :
    AreValuesBetween (fun _ : Fin 2 => uniform) (fun _ => 0) fun _ => 1 where
  le _ := zero_le_one
  ae_mem _ := ae_restrict_mem measurableSet_Icc

/-- The mean of the higher value, if one partner has the value `v`. -/
theorem meanHighest_eq (i : Fin 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    meanHighest (fun _ : Fin 2 => uniform) i v = (1 + v ^ 2) / 2 := by
  have hint (a b : ℝ) : IntervalIntegrable (fun y => max v y) volume a b :=
    (continuous_const.max continuous_id).intervalIntegrable _ _
  rw [meanHighest_const, rivalLaw_eq, uniform, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 v) (hint v 1)]
  have h₁ : ∫ y in (0 : ℝ)..v, max v y = ∫ _y in (0 : ℝ)..v, v := by
    refine intervalIntegral.integral_congr fun y hy => max_eq_left ?_
    rw [uIcc_of_le hv.1] at hy
    exact hy.2
  have h₂ : ∫ y in v..(1 : ℝ), max v y = ∫ y in v..(1 : ℝ), y := by
    refine intervalIntegral.integral_congr fun y hy => max_eq_right ?_
    rw [uIcc_of_le hv.2] at hy
    exact hy.1
  rw [h₁, h₂, intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The mean of the higher value is `2 / 3`. -/
theorem integral_highest : ∫ w : Fin 2 → ℝ, ⨆ j, w j ∂Measure.pi (fun _ => uniform) = 2 / 3 := by
  rw [integral_ciSup_eq areValuesBetween 0]
  have h₁ : ∫ v, meanHighest (fun _ : Fin 2 => uniform) 0 v ∂uniform =
      ∫ v in Icc (0 : ℝ) 1, (1 + v ^ 2) / 2 :=
    setIntegral_congr_fun measurableSet_Icc fun v hv => meanHighest_eq 0 hv
  rw [h₁, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div, intervalIntegral.integral_add (by simp) (by simp),
    intervalIntegral.integral_const, integral_pow]
  norm_num

/-- The type that expects the least has a value equal to the own share. -/
private theorem ciInf_eq (i : Fin 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ⨅ v : Icc (0 : ℝ) 1, (meanHighest (fun _ : Fin 2 => uniform) i v - r * v) =
      (1 - r ^ 2) / 2 := by
  have h₁ (v : Icc (0 : ℝ) 1) : meanHighest (fun _ : Fin 2 => uniform) i v - r * v =
      (1 - r ^ 2) / 2 + (v - r) ^ 2 / 2 := by
    rw [meanHighest_eq i v.2]
    ring
  simp only [h₁]
  refine le_antisymm ((ciInf_le ⟨(1 - r ^ 2) / 2, ?_⟩ ⟨r, hr⟩).trans_eq (by simp))
    (le_ciInf fun v => ?_)
  · rintro _ ⟨v, rfl⟩
    exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_right (by positivity)

/-- **Two partners can split up if their shares are not too different.** The largest possible share
is about `0.79`.

Reference: Ausubel, Cramton & Deneckere (2002), after Theorem 3. -/
theorem isEfficientTradePossible_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IsEfficientTradePossible (shareChanges ![x, 1 - x]) (fun _ => uniform) (fun _ => 0)
      (fun _ => 1) ↔ |x - 1 / 2| ≤ √3 / 6 := by
  rw [isEfficientTradePossible_partners_iff areValuesBetween, integral_highest, Fin.sum_univ_two,
    Fintype.card_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ciInf_eq 0 hx, ciInf_eq 1 ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩,
    ← abs_of_nonneg (show 0 ≤ √3 / 6 by positivity), ← sq_le_sq, div_pow,
    Real.sq_sqrt (by norm_num)]
  push_cast
  constructor <;> intro h <;> linarith

/-- A seller and a buyer with these values cannot always trade when they should. -/
theorem not_isEfficientTradePossible_oneUnit :
    ¬ IsEfficientTradePossible oneUnitTrades (fun _ => uniform) (fun _ => 0) (fun _ => 1) := by
  rw [isEfficientTradePossible_oneUnit_iff areValuesBetween (fun _ => zero_lt_one)
    fun _ => uniform_Ioo_pos]
  norm_num

end

end GameTheoryLib.Examples.TwoPartners
