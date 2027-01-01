module

public import GameTheoryLib.NormalForm.AccidentLaw
public import GameTheoryLib.NormalForm.ContractDamages
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A road with two careless people, and a spare part that does not arrive

**A road.** A driver and a walker can both take care. Each of them can lower the expected loss
from `8` to zero by spending `2`, in steps that become less and less useful. It is efficient that
both spend `3 / 2` (`isEfficientCare_road`). A rule that looks only at the care of the driver is
enough to reach this (`isNashEquilibrium_road_iff`).

**A spare part.** A seller promises a spare part. With the care `x`, the delivery fails with the
probability `1 / (2 + x)`. After the investment `y`, the part is worth `4 √y + 1` to the buyer.

* With expectation damages, the seller spends `1` and the buyer invests `4`
  (`isNashEquilibrium_expectation_part_iff`). The sum of both payoffs is `1`.
* With reliance damages, the seller spends nothing, and the buyer still invests `4`
  (`isNashEquilibrium_reliance_part_iff`). The sum of both payoffs is `1 / 2`.
* If the seller spends `1` and the buyer only invests `16 / 9`, then the sum is `13 / 9`
  (`welfare_part`). So the buyer invests too much in both cases.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions*, in:
*Handbook of Game Theory* 3 (2002), ch. 60, §2, for the models. The numbers are our own.
-/

namespace GameTheoryLib.Examples.SparePart

public section

open scoped NNReal

/-! ### The road -/

/-- The expected loss for the two levels of care. -/
@[expose] noncomputable def road : AccidentProblem where
  loss x y := max (2 - (x : ℝ)) 0 ^ 2 + max (2 - (y : ℝ)) 0 ^ 2
  loss_nonneg x y := by positivity

private theorem care_add_sq (x : ℝ) :
    7 / 4 ≤ x + max (2 - x) 0 ^ 2 ∧ (x + max (2 - x) 0 ^ 2 ≤ 7 / 4 → x = 3 / 2) := by
  rcases le_total x 2 with h | h
  · rw [max_eq_left (by linarith)]
    refine ⟨by nlinarith [sq_nonneg (x - 3 / 2)], fun h₁ => ?_⟩
    have h₂ : (x - 3 / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h₂]
  · rw [max_eq_right (by linarith)]
    exact ⟨by linarith, fun h₁ => by linarith⟩

/-- It is efficient that both spend `3 / 2`. -/
theorem isEfficientCare_road : road.IsEfficientCare (3 / 2) (3 / 2) := by
  intro x y h
  have hx := care_add_sq x
  have hy := care_add_sq y
  have h₁ : max (2 - 3 / 2 : ℝ) 0 = 1 / 2 := by norm_num
  simp only [AccidentProblem.totalCost, road, NNReal.coe_div, NNReal.coe_ofNat, h₁] at h
  exact ⟨NNReal.eq (by simpa using hx.2 (by linarith)),
    NNReal.eq (by simpa using hy.2 (by linarith))⟩

/-- The driver pays for the whole loss after spending less than `3 / 2`, and nothing otherwise. Then
the efficient care is the only equilibrium. -/
theorem isNashEquilibrium_road_iff {x y : ℝ≥0} :
    (road.game fun x _ => if x < 3 / 2 then 1 else 0).toStrategicGame.IsNashEquilibrium
      ((road.game _).profile x y) ↔ x = 3 / 2 ∧ y = 3 / 2 := by
  refine AccidentProblem.IsNegligenceRule.isNashEquilibrium_iff (Y := 0) ⟨fun x _ hx => ?_,
    fun x _ hx _ => ?_, fun x _ => ?_⟩ isEfficientCare_road zero_le
  · simp [not_lt.2 hx]
  · simp [hx]
  · split_ifs <;> simp

/-! ### The spare part -/

/-- The contract for the spare part. -/
@[expose] noncomputable def part (price : ℝ) : DeliveryContract where
  failure x := 1 / (2 + x)
  value y := 4 * √y + 1
  price := price
  failure_nonneg x := by positivity
  failure_lt_one x := by
    have hx : (0 : ℝ) ≤ x := x.2
    rw [div_lt_one (by linarith)]
    linarith

private theorem isMaxOn_value_iff {price : ℝ} {y : ℝ≥0} :
    IsMaxOn (fun y : ℝ≥0 => (part price).value y - y) Set.univ y ↔ y = 4 := by
  have hsq (y : ℝ≥0) : (part price).value y - y = 5 - (√y - 2) ^ 2 := by
    have h := Real.sq_sqrt y.2
    simp only [part, NNReal.val_eq_coe] at h ⊢
    linarith
  have h₄ : √((4 : ℝ≥0) : ℝ) = 2 := by
    rw [NNReal.coe_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simp only [isMaxOn_iff, Set.mem_univ, true_implies, hsq]
  constructor
  · intro h
    have h₁ := h 4
    rw [h₄] at h₁
    have h₂ : (√(y : ℝ) - 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have h₃ : √(y : ℝ) = 2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)
    refine NNReal.eq ?_
    have h₅ := Real.sq_sqrt y.2
    rw [NNReal.val_eq_coe, h₃] at h₅
    rw [← h₅, NNReal.coe_ofNat]
    norm_num
  · rintro rfl y
    rw [h₄]
    linarith [sq_nonneg (√(y : ℝ) - 2)]

private theorem isMinOn_care_iff {price c : ℝ} {x x₀ : ℝ≥0} (hc : (2 + x₀ : ℝ) ^ 2 = c) :
    IsMinOn (fun x : ℝ≥0 => x + (part price).failure x * c) Set.univ x ↔ x = x₀ := by
  have hsq (x : ℝ≥0) : x + (part price).failure x * c =
      2 + 2 * x₀ + (x - x₀ : ℝ) ^ 2 / (2 + x) := by
    have hx : (2 + x : ℝ) ≠ 0 := by positivity
    simp only [part]
    rw [← hc]
    field_simp
    ring
  simp only [isMinOn_iff, Set.mem_univ, true_implies, hsq]
  have hpos (x : ℝ≥0) : 0 ≤ (x - x₀ : ℝ) ^ 2 / (2 + x) := by positivity
  constructor
  · intro h
    have h₁ := h x₀
    rw [sub_self, zero_pow two_ne_zero, zero_div, add_le_add_iff_left] at h₁
    have h₂ := (div_eq_zero_iff.1 (h₁.antisymm (hpos x))).resolve_right (by positivity)
    exact NNReal.eq (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂))
  · rintro rfl x'
    rw [sub_self, zero_pow two_ne_zero, zero_div, add_le_add_iff_left]
    exact hpos x'

private theorem value_four (price : ℝ) : (part price).value 4 = 9 := by
  simp only [part]
  rw [NNReal.coe_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

/-- With expectation damages, the seller spends `1` and the buyer invests `4`. -/
theorem isNashEquilibrium_expectation_part_iff {price : ℝ} {x y : ℝ≥0} :
    ((part price).game (part price).value).toStrategicGame.IsNashEquilibrium
      (((part price).game _).profile x y) ↔ x = 1 ∧ y = 4 := by
  rw [DeliveryContract.isNashEquilibrium_expectation_iff, isMaxOn_value_iff]
  refine and_congr_left fun hy => ?_
  rw [hy, value_four]
  exact isMinOn_care_iff (by norm_num)

/-- With reliance damages, the seller spends nothing and the buyer still invests `4`. -/
theorem isNashEquilibrium_reliance_part_iff {price : ℝ} {x y : ℝ≥0} :
    ((part price).game fun y => y).toStrategicGame.IsNashEquilibrium
      (((part price).game _).profile x y) ↔ x = 0 ∧ y = 4 := by
  rw [DeliveryContract.isNashEquilibrium_reliance_iff, isMaxOn_value_iff]
  refine and_congr_left fun hy => ?_
  rw [hy]
  exact isMinOn_care_iff (by norm_num)

/-- The sum of both payoffs in the two equilibria, and for a smaller investment. -/
theorem welfare_part (price : ℝ) : (part price).welfare 1 4 = 1 ∧
    (part price).welfare 0 4 = 1 / 2 ∧ (part price).welfare 1 (16 / 9) = 13 / 9 := by
  have h : √((16 / 9 : ℝ≥0) : ℝ) = 4 / 3 := by
    rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat,
      show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [DeliveryContract.welfare, value_four]
    norm_num [part]
  · simp only [DeliveryContract.welfare, value_four]
    norm_num [part]
  · simp only [DeliveryContract.welfare, part, h]
    norm_num

end

end GameTheoryLib.Examples.SparePart
