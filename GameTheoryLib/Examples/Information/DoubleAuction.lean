module

public import GameTheoryLib.Examples.Information.UniformAuction
public import GameTheoryLib.Information.Trade.SecondBest

import GameTheoryLib.MathlibExtras.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A double auction

A seller and a buyer have uniform values on `[0, 1]` and know only their own values. Both make an
offer at the same time. If the offer of the seller is lower, then they trade, and the price is
halfway between the two offers.

There is an equilibrium with linear strategies (`isEquilibrium_linear`). They trade if and only if
the value of the buyer is higher by more than `1 / 4`. Then the mean gain is `9 / 64`. With
efficient trade, it would be `1 / 6`. But no possible rule for trade gives more than `9 / 64`
(`integral_gain_le`).

## References

* `[ACD02]`, §2, the example of Chatterjee and Samuelson
-/

namespace GameTheoryLib.Examples.DoubleAuction

public section

open Function MeasureTheory Set UniformAuction

/-! ### The equilibrium -/

/-- The mean payoff of a buyer with the value `b` who offers `y`. A seller with the value `s` offers
`σ s`. -/
@[expose]
noncomputable def buyerPayoff (σ : ℝ → ℝ) (b y : ℝ) : ℝ :=
  ∫ s, (if σ s < y then b - (σ s + y) / 2 else 0) ∂uniform

/-- The mean payoff of a seller with the value `s` who offers `x`. A buyer with the value `b` offers
`β b`. -/
@[expose]
noncomputable def sellerPayoff (β : ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∫ b, (if x < β b then (x + β b) / 2 - s else 0) ∂uniform

/-- For each value, the own offer is a best answer to the offers of the other player. -/
@[expose]
def IsEquilibrium (σ β : ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, sellerPayoff β s x ≤ sellerPayoff β s (σ s)) ∧
    ∀ b ∈ Icc (0 : ℝ) 1, ∀ y, buyerPayoff σ b y ≤ buyerPayoff σ b (β b)

/-- The offer of the seller. -/
@[expose]
noncomputable def sellerOffer (s : ℝ) : ℝ :=
  2 * s / 3 + 1 / 4

/-- The offer of the buyer. -/
@[expose]
noncomputable def buyerOffer (b : ℝ) : ℝ :=
  2 * b / 3 + 1 / 12

/-- They trade if and only if the value of the buyer is higher by more than `1 / 4`. -/
theorem sellerOffer_lt_buyerOffer_iff {s b : ℝ} : sellerOffer s < buyerOffer b ↔ s + 1 / 4 < b := by
  unfold sellerOffer buyerOffer
  constructor <;> intro h <;> linarith

private theorem integral_uniform (g : ℝ → ℝ) : ∫ s, g s ∂uniform = ∫ s in (0 : ℝ)..1, g s := by
  rw [uniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- An integral over the values below `z`. -/
private theorem integral_ite_lt (g : ℝ → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∫ s, (if s < z then g s else 0) ∂uniform = ∫ s in (0 : ℝ)..z, g s := by
  change ∫ s, (Iio z).indicator g s ∂uniform = _
  rw [uniform, setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hz.1,
    ← integral_Ico_eq_integral_Ioc]
  congr 2
  ext t
  simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (h.2.trans_le hz.2).le⟩, h.2⟩⟩

/-- An integral over the values above `z`. -/
private theorem integral_ite_gt (g : ℝ → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∫ s, (if z < s then g s else 0) ∂uniform = ∫ s in z..1, g s := by
  change ∫ s, (Ioi z).indicator g s ∂uniform = _
  rw [uniform, setIntegral_indicator measurableSet_Ioi, intervalIntegral.integral_of_le hz.2]
  congr 2
  ext t
  simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hz.1.trans h.1.le, h.2⟩, h.1⟩⟩

private theorem integral_linear (c d z : ℝ) :
    ∫ s in (0 : ℝ)..z, (c - d * s) = c * z - d * z ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- Let `y` be the offer of the buyer. Sellers with values below `z` offer less. -/
private theorem buyerPayoff_eq (b : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    buyerPayoff sellerOffer b (2 * z / 3 + 1 / 4) = (b - 1 / 4) * z - z ^ 2 / 2 := by
  have h₁ (s : ℝ) : (if sellerOffer s < 2 * z / 3 + 1 / 4
      then b - (sellerOffer s + (2 * z / 3 + 1 / 4)) / 2 else 0) =
      if s < z then (b - z / 3 - 1 / 4) - 1 / 3 * s else 0 := by
    refine ite_congr (propext ?_) (fun _ => ?_) fun _ => rfl
    · unfold sellerOffer
      constructor <;> intro h <;> linarith
    · unfold sellerOffer
      ring
  rw [buyerPayoff]
  simp only [h₁]
  rw [integral_ite_lt _ hz, integral_linear]
  ring

private theorem buyerPayoff_of_le (b : ℝ) {y : ℝ} (hy : y ≤ 1 / 4) :
    buyerPayoff sellerOffer b y = 0 := by
  refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
  refine ite_eq_right (not_lt.2 ?_)
  unfold sellerOffer
  linarith [hs.1]

/-- No offer of the buyer is better than the linear one. -/
private theorem buyerPayoff_le (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    buyerPayoff sellerOffer b y ≤ buyerPayoff sellerOffer b (buyerOffer b) := by
  have hown : buyerPayoff sellerOffer b (buyerOffer b) = max (b - 1 / 4) 0 ^ 2 / 2 := by
    rcases le_total b (1 / 4) with h | h
    · rw [buyerPayoff_of_le b (by unfold buyerOffer; linarith), max_eq_right (by linarith)]
      norm_num
    · have h₁ : buyerOffer b = 2 * (b - 1 / 4) / 3 + 1 / 4 := by
        unfold buyerOffer
        ring
      rw [h₁, buyerPayoff_eq b ⟨by linarith, by linarith [hb.2]⟩, max_eq_left (by linarith)]
      ring
  have hbound {z : ℝ} (hz : 0 ≤ z) :
      (b - 1 / 4) * z - z ^ 2 / 2 ≤ max (b - 1 / 4) 0 ^ 2 / 2 := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left (b - 1 / 4) 0) hz
    linarith [sq_nonneg (max (b - 1 / 4) 0 - z)]
  rw [hown]
  rcases le_total y (1 / 4) with h | h
  · rw [buyerPayoff_of_le b h]
    positivity
  rcases le_total y (11 / 12) with h' | h'
  · have h₁ : y = 2 * (3 / 2 * (y - 1 / 4)) / 3 + 1 / 4 := by ring
    have hz : 3 / 2 * (y - 1 / 4) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [h₁, buyerPayoff_eq b hz]
    exact hbound hz.1
  · -- A higher offer does not lead to more trade, but to a higher price.
    have h₁ : buyerPayoff sellerOffer b y = (b - 1 / 8 - y / 2) - 1 / 6 := by
      have h₂ : ∀ᵐ s ∂uniform, (if sellerOffer s < y then b - (sellerOffer s + y) / 2 else 0) =
          (b - 1 / 8 - y / 2) - 1 / 3 * s := by
        have h₃ : ∀ᵐ s ∂uniform, s ≠ 1 := compl_mem_ae_iff.2 (measure_singleton 1)
        filter_upwards [ae_restrict_mem measurableSet_Icc, h₃] with s hs hs'
        have h₄ : s < 1 := lt_of_le_of_ne hs.2 hs'
        rw [ite_eq_left (by unfold sellerOffer; linarith), sellerOffer]
        ring
      rw [buyerPayoff, integral_congr_ae h₂, integral_uniform, integral_linear]
      ring
    rw [h₁]
    linarith [hbound (z := 1) zero_le_one]

/-- The seller is a buyer who looks at the values and the prices from the other end. -/
private theorem sellerPayoff_eq (s x : ℝ) :
    sellerPayoff buyerOffer s x = buyerPayoff sellerOffer (1 - s) (1 - x) := by
  rw [sellerPayoff, buyerPayoff, integral_uniform, integral_uniform]
  have h₁ := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun b => if x < buyerOffer b then (x + buyerOffer b) / 2 - s else 0) 1
  rw [sub_self, sub_zero] at h₁
  rw [← h₁]
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine ite_congr (propext ?_) (fun _ => ?_) fun _ => rfl
  · unfold sellerOffer buyerOffer
    constructor <;> intro h <;> linarith
  · unfold sellerOffer buyerOffer
    ring

/-- **An equilibrium of the double auction.** The seller offers `2 * s / 3 + 1 / 4` and the buyer
offers `2 * b / 3 + 1 / 12`.

Reference: Ausubel, Cramton & Deneckere (2002), §2, which refers to Chatterjee and Samuelson
(1983). -/
theorem isEquilibrium_linear : IsEquilibrium sellerOffer buyerOffer := by
  refine ⟨fun s hs x => ?_, buyerPayoff_le⟩
  have h₁ : 1 - sellerOffer s = buyerOffer (1 - s) := by
    unfold sellerOffer buyerOffer
    ring
  rw [sellerPayoff_eq, sellerPayoff_eq, h₁]
  exact buyerPayoff_le (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩ _

/-! ### The best possible trade -/

open Classical in
/-- They trade if and only if the value of the buyer is higher by more than `c`. -/
@[expose]
noncomputable def tradeAbove (c : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  if w 0 + c < w 1 then 1 else 0

/-- The uniform law has the density one. -/
theorem hasPositiveDensity_uniform : HasPositiveDensity uniform 0 1 fun _ => 1 where
  measurable := measurable_const
  pos _ _ := one_pos
  eq_withDensity := by simp [uniform]

private theorem isTradeRule_tradeAbove (c : ℝ) :
    IsTradeRule (fun _ => 0) (fun _ => 1) (tradeAbove c) where
  measurable := Measurable.ite (measurableSet_lt
    ((measurable_pi_apply (X := fun _ : Fin 2 => ℝ) 0).add_const c) (measurable_pi_apply 1))
    measurable_const measurable_const
  mem w _ := by
    unfold tradeAbove
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- First fix the value of the buyer. Then only sellers with much lower values trade. -/
private theorem integral_tradeAbove {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (d e k : ℝ) :
    ∫ w, tradeAbove c w * (d * w 1 - k * w 0 - e) ∂Measure.pi (fun _ : Fin 2 => uniform) =
      ∫ b in c..1, ((d * b - e) * (b - c) - k * (b - c) ^ 2 / 2) := by
  have hval : AreValuesBetween (fun _ : Fin 2 => uniform) (fun _ => 0) fun _ => 1 :=
    ⟨fun _ => zero_le_one, fun _ => hasPositiveDensity_uniform.ae_mem⟩
  have hint : Integrable (fun w => tradeAbove c w * (d * w 1 - k * w 0 - e))
      (Measure.pi (update (fun _ : Fin 2 => uniform) 1 uniform)) := by
    have h₁ : update (fun _ : Fin 2 => uniform) 1 uniform = fun _ => uniform :=
      update_eq_self 1 fun _ : Fin 2 => uniform
    rw [h₁]
    have h₂ : Integrable (fun w : Fin 2 → ℝ => d * w 1 - k * w 0 - e)
        (Measure.pi fun _ => uniform) :=
      (((hval.integrable_eval 1).const_mul d).sub ((hval.integrable_eval 0).const_mul k)).sub
        (integrable_const e)
    refine h₂.bdd_mul (c := 1) (isTradeRule_tradeAbove c).measurable.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    unfold tradeAbove
    split_ifs <;> simp
  have h₁ := MathlibExtras.integral_pi_update hint
  have h₂ : update (fun _ : Fin 2 => uniform) 1 uniform = fun _ => uniform :=
    update_eq_self 1 fun _ : Fin 2 => uniform
  rw [h₂] at h₁
  rw [h₁, ← integral_ite_gt _ hc]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun b hb => ?_)
  have h₃ (w : Fin 2 → ℝ) : tradeAbove c (update w 1 b) *
      (d * update w 1 b 1 - k * update w 1 b 0 - e) =
        (fun s => if s < b - c then (d * b - e) - k * s else 0) (w 0) := by
    simp only [tradeAbove, update_self, update_of_ne (zero_ne_one (α := Fin 2)), ite_mul, one_mul,
      zero_mul]
    refine ite_congr (propext ?_) (fun _ => ?_) fun _ => rfl
    · constructor <;> intro h <;> linarith
    · ring
  have h₄ := integral_comp_eval (μ := fun _ : Fin 2 => uniform) (i := 0)
    (f := fun s => if s < b - c then (d * b - e) - k * s else 0)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const).aestronglyMeasurable
  refine (integral_congr_ae (ae_of_all _ h₃)).trans (h₄.trans ?_)
  beta_reduce
  split_ifs with hbc
  · rw [integral_ite_lt _ ⟨sub_nonneg.2 hbc.le, by linarith [hb.2, hc.1]⟩, integral_linear]
  · refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
    exact ite_eq_right (not_lt.2 (by linarith [hs.1]))

private theorem integral_quadratic (c d e z : ℝ) :
    ∫ b in c..z, (d * (b - c) ^ 2 + e * (b - c)) =
      d * (z - c) ^ 3 / 3 + e * (z - c) ^ 2 / 2 := by
  have h₁ := intervalIntegral.integral_comp_sub_right (a := c) (b := z)
    (fun t => d * t ^ 2 + e * t) c
  rw [h₁, sub_self,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id]
  ring

/-- The mean gain is `9 / 64` if they trade as in the equilibrium of the double auction. -/
theorem integral_gain_quarter :
    ∫ w, tradeAbove (1 / 4) w * (w 1 - w 0) ∂Measure.pi (fun _ : Fin 2 => uniform) = 9 / 64 := by
  have h₁ := integral_tradeAbove (c := 1 / 4) (by norm_num) 1 0 1
  have h₂ (b : ℝ) : (1 * b - 0) * (b - 1 / 4) - 1 * (b - 1 / 4) ^ 2 / 2 =
      1 / 2 * (b - 1 / 4) ^ 2 + 1 / 4 * (b - 1 / 4) := by ring
  simp only [h₂, integral_quadratic] at h₁
  simp only [one_mul, sub_zero] at h₁
  rw [h₁]
  norm_num

/-- The mean gain of efficient trade is `1 / 6`. -/
theorem integral_gain_zero :
    ∫ w, tradeAbove 0 w * (w 1 - w 0) ∂Measure.pi (fun _ : Fin 2 => uniform) = 1 / 6 := by
  have h₁ := integral_tradeAbove (c := 0) (by norm_num) 1 0 1
  have h₂ (b : ℝ) : (1 * b - 0) * (b - 0) - 1 * (b - 0) ^ 2 / 2 =
      1 / 2 * (b - 0) ^ 2 + 0 * (b - 0) := by ring
  simp only [h₂, integral_quadratic] at h₁
  simp only [one_mul, sub_zero] at h₁
  rw [h₁]
  norm_num

private theorem uniform_real_Ici {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    uniform.real (Ici b) = 1 - b := by
  have h₁ : (Iio b)ᶜ = Ici b := compl_Iio
  rw [← h₁, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def,
    measure_congr Iio_ae_eq_Iic, ← measureReal_def, uniform_real_Iic hb]

private theorem sellerValue_eq (α : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sellerValue uniform (fun _ => 1) α s = s + α * s := by
  rw [sellerValue, uniform_real_Iic hs, div_one]

private theorem buyerValue_eq (α : ℝ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    buyerValue uniform (fun _ => 1) α b = b - α * (1 - b) := by
  rw [buyerValue, uniform_real_Ici hb, div_one]

/-- For `α = 1 / 3`, the rule of the general theorem is the rule of the double auction. -/
theorem changedValueTrade_eq {w : Fin 2 → ℝ}
    (hw : w ∈ Icc (fun _ => (0 : ℝ)) fun _ => 1) :
    changedValueTrade (fun _ => uniform) (fun _ _ => 1) (1 / 3) w = tradeAbove (1 / 4) w := by
  rw [changedValueTrade, tradeAbove, sellerValue_eq _ ⟨hw.1 0, hw.2 0⟩,
    buyerValue_eq _ ⟨hw.1 1, hw.2 1⟩]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  constructor <;> intro h <;> linarith

private theorem areValuesBetween :
    AreValuesBetween (fun _ : Fin 2 => uniform) (fun _ => 0) fun _ => 1 :=
  areValuesBetween_of_hasPositiveDensity (fun _ => zero_le_one) fun _ => hasPositiveDensity_uniform

/-- The mean gain for the virtual values is zero. -/
private theorem integral_virtual :
    ∫ w, changedValueTrade (fun _ => uniform) (fun _ _ => 1) (1 / 3) w *
      (buyerValue uniform (fun _ => 1) 1 (w 1) - sellerValue uniform (fun _ => 1) 1 (w 0))
        ∂Measure.pi (fun _ : Fin 2 => uniform) = 0 := by
  have h₁ := integral_tradeAbove (c := 1 / 4) (by norm_num) 2 1 2
  have h₂ (b : ℝ) : (2 * b - 1) * (b - 1 / 4) - 2 * (b - 1 / 4) ^ 2 / 2 =
      1 * (b - 1 / 4) ^ 2 + -1 / 2 * (b - 1 / 4) := by ring
  simp only [h₂, integral_quadratic] at h₁
  refine Eq.trans (integral_congr_ae (areValuesBetween.ae_pi.mono fun w hw => ?_))
    (h₁.trans (by norm_num))
  simp only
  rw [changedValueTrade_eq hw, sellerValue_eq _ ⟨hw.1 0, hw.2 0⟩,
    buyerValue_eq _ ⟨hw.1 1, hw.2 1⟩]
  ring

/-- There are payments for the rule of the double auction such that nobody wants to lie, both want
to take part, and no money comes from outside. -/
theorem isPossibleTrade_changedValueTrade :
    IsPossibleTrade (fun _ => uniform) (fun _ => 0) (fun _ => 1)
      (changedValueTrade (fun _ => uniform) (fun _ _ => 1) (1 / 3)) := by
  refine (isPossibleTrade_changedValueTrade_iff (fun _ => zero_le_one)
    (fun _ => hasPositiveDensity_uniform) (by norm_num) ?_ ?_).2 integral_virtual.ge
  · intro x hx y hy hxy
    rw [sellerValue_eq _ hx, sellerValue_eq _ hy]
    linarith
  · intro x hx y hy hxy
    rw [buyerValue_eq _ hx, buyerValue_eq _ hy]
    linarith

/-- **No rule for trade is better than the double auction.** Take a rule for which there are
payments such that nobody wants to lie, both want to take part, and no money comes from outside.
Then the mean gain is at most `9 / 64`.

Reference: Ausubel, Cramton & Deneckere (2002), §2. -/
theorem integral_gain_le {p : (Fin 2 → ℝ) → ℝ} (hp : IsTradeRule (fun _ => 0) (fun _ => 1) p)
    (hposs : IsPossibleTrade (fun _ => uniform) (fun _ => 0) (fun _ => 1) p) :
    ∫ w, p w * (w 1 - w 0) ∂Measure.pi (fun _ : Fin 2 => uniform) ≤ 9 / 64 := by
  refine (integral_gain_le_of_isPossibleTrade (fun _ => zero_le_one)
    (fun _ => hasPositiveDensity_uniform) (α := 1 / 3) (by norm_num) (by norm_num)
    integral_virtual hp hposs).trans_eq ?_
  rw [← integral_gain_quarter]
  exact integral_congr_ae (areValuesBetween.ae_pi.mono fun w hw => by
    simp only [changedValueTrade_eq hw])

end

end GameTheoryLib.Examples.DoubleAuction
