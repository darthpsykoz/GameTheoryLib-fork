module

public import GameTheoryLib.Information.Trade.Efficient
public import Mathlib.Data.Fin.VecNotation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# One seller and one buyer

Player `0` has one unit of a good and player `1` can buy it. Only the seller knows the value of the
seller, and only the buyer knows the value of the buyer. We ask for trade whenever the buyer has the
higher value.

This is possible only if it is clear from the start whether they should trade
(`isEfficientTradePossible_oneUnit_iff`). If the values can be in both orders, then somebody from
outside must pay. This is the theorem of Myerson and Satterthwaite.

The proof compares the gain with two other numbers for each pair of values: the gain of the buyer
with the highest type of the seller, and the gain of the seller with the lowest type of the buyer.
The two numbers together are at most the gain, and sometimes they are smaller.

## References

* `[ACD02]`, §2, Corollary 1
-/

namespace GameTheoryLib

@[expose] public section

open Function MeasureTheory Set

/-- The seller `0` gives at most one unit to the buyer `1`. A part of a unit can also stand for a
probability. -/
def oneUnitTrades : Set (Fin 2 → ℝ) :=
  {a | ∃ p ∈ Icc (0 : ℝ) 1, a = ![-p, p]}

/-- They trade if the value of the buyer is higher. -/
noncomputable def tradeIfHigher (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if w 0 < w 1 then ![-1, 1] else ![0, 0]

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {lo hi : Fin 2 → ℝ}

/-- The gain is the difference of the values, if the buyer has the higher value. -/
theorem gain_tradeIfHigher (w : Fin 2 → ℝ) : gain tradeIfHigher w = max (w 1 - w 0) 0 := by
  rw [gain, Fin.sum_univ_two, tradeIfHigher]
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [max_eq_right (by linarith)]
    simp

/-- This rule is efficient. -/
theorem isEfficientRule_tradeIfHigher :
    IsEfficientRule oneUnitTrades lo hi tradeIfHigher where
  measurable := Measurable.ite
    (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)) measurable_const
    measurable_const
  exists_bound := by
    refine ⟨1, fun w _ i => ?_⟩
    unfold tradeIfHigher
    split_ifs <;> fin_cases i <;> simp
  mem w _ := by
    unfold tradeIfHigher
    split_ifs
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  le_gain w _ a ha := by
    obtain ⟨p, hp, rfl⟩ := ha
    rw [gain_tradeIfHigher, Fin.sum_univ_two]
    have h₁ : p * (w 1 - w 0) ≤ max (w 1 - w 0) 0 := by
      rcases le_total (w 1 - w 0) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos hp.1 h).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left h hp.2).trans (le_max_left _ _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem meanGain_zero (v : ℝ) :
    meanGain μ tradeIfHigher 0 v = ∫ w, max (w 1 - v) 0 ∂Measure.pi μ := by
  simp [meanGain, gain_tradeIfHigher]

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem meanGain_one (v : ℝ) :
    meanGain μ tradeIfHigher 1 v = ∫ w, max (v - w 0) 0 ∂Measure.pi μ := by
  simp [meanGain, gain_tradeIfHigher]

/-- If the lowest type of the buyer is not lower than the highest type of the seller, or the other
way around, then efficient trade is possible. In the first case, they always trade for a fixed
price. -/
theorem isEfficientTradePossible_oneUnit (h : AreValuesBetween μ lo hi)
    (hdis : hi 0 ≤ lo 1 ∨ hi 1 ≤ lo 0) :
    IsEfficientTradePossible oneUnitTrades μ lo hi := by
  have hne (i : Fin 2) : Nonempty (Icc (lo i) (hi i)) := ⟨⟨lo i, le_rfl, h.le i⟩⟩
  rw [isEfficientRule_tradeIfHigher.isEfficientTradePossible_iff h, Fin.sum_univ_two,
    Fintype.card_fin]
  simp only [meanGain_zero, meanGain_one, gain_tradeIfHigher]
  have hpos (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ → ℝ) :
      0 ≤ ⨅ v : Icc (lo i) (hi i), ∫ w, max (f w v) 0 ∂Measure.pi μ :=
    le_ciInf fun v => integral_nonneg fun w => le_max_right _ _
  have h₀ := h.integrable_eval 0
  have h₁ := h.integrable_eval 1
  rcases hdis with hdis | hdis
  · have hgain : ∫ w, max (w 1 - w 0) 0 ∂Measure.pi μ =
        ∫ w, w 1 ∂Measure.pi μ - ∫ w, w 0 ∂Measure.pi μ := by
      rw [← integral_sub h₁ h₀]
      refine integral_congr_ae (h.ae_pi.mono fun w hw => max_eq_left ?_)
      linarith [hw.1 1, hw.2 0]
    have hseller : ∫ w, w 1 ∂Measure.pi μ - hi 0 ≤
        ⨅ v : Icc (lo 0) (hi 0), ∫ w, max (w 1 - v) 0 ∂Measure.pi μ := by
      refine le_ciInf fun v => ?_
      have h₂ : ∫ w, w 1 ∂Measure.pi μ - (v : ℝ) = ∫ w, (w 1 - (v : ℝ)) ∂Measure.pi μ := by
        rw [integral_sub h₁ (integrable_const _), integral_const, probReal_univ, one_smul]
      refine (sub_le_sub_left v.2.2 _).trans (h₂.trans_le ?_)
      exact integral_mono (h₁.sub (integrable_const _)) (h₁.sub (integrable_const _)).pos_part
        fun w => le_max_left _ _
    have hbuyer : lo 1 - ∫ w, w 0 ∂Measure.pi μ ≤
        ⨅ v : Icc (lo 1) (hi 1), ∫ w, max ((v : ℝ) - w 0) 0 ∂Measure.pi μ := by
      refine le_ciInf fun v => ?_
      have h₂ : (v : ℝ) - ∫ w, w 0 ∂Measure.pi μ = ∫ w, ((v : ℝ) - w 0) ∂Measure.pi μ := by
        rw [integral_sub (integrable_const _) h₀, integral_const, probReal_univ, one_smul]
      refine (sub_le_sub_right v.2.1 _).trans (h₂.trans_le ?_)
      exact integral_mono ((integrable_const _).sub h₀) ((integrable_const _).sub h₀).pos_part
        fun w => le_max_left _ _
    push_cast
    linarith
  · have hgain : ∫ w, max (w 1 - w 0) 0 ∂Measure.pi μ = 0 := by
      refine integral_eq_zero_of_ae (h.ae_pi.mono fun w hw => max_eq_right ?_)
      linarith [hw.1 0, hw.2 1]
    rw [hgain, mul_zero]
    exact add_nonneg (hpos 0 fun w v => w 1 - v) (hpos 1 fun w v => v - w 0)

/-- **The theorem of Myerson and Satterthwaite.** Each interval of possible values has a positive
probability. Then efficient trade is possible if and only if one of the two always has the higher
value.

Reference: Ausubel, Cramton & Deneckere (2002), Corollary 1, which is due to Myerson and
Satterthwaite (1983). -/
theorem isEfficientTradePossible_oneUnit_iff (h : AreValuesBetween μ lo hi)
    (hlt : ∀ i, lo i < hi i)
    (hpos : ∀ i, ∀ x ∈ Icc (lo i) (hi i), ∀ y ∈ Icc (lo i) (hi i), x < y → 0 < μ i (Ioo x y)) :
    IsEfficientTradePossible oneUnitTrades μ lo hi ↔ hi 0 ≤ lo 1 ∨ hi 1 ≤ lo 0 := by
  refine ⟨fun hposs => ?_, isEfficientTradePossible_oneUnit h⟩
  by_contra! hcross
  obtain ⟨hc₁, hc₂⟩ := hcross
  have hrule := isEfficientRule_tradeIfHigher (lo := lo) (hi := hi)
  rw [hrule.isEfficientTradePossible_iff h, Fin.sum_univ_two, Fintype.card_fin] at hposs
  have hinf (i : Fin 2) (v : ℝ) (hv : v ∈ Icc (lo i) (hi i)) :
      ⨅ v : Icc (lo i) (hi i), meanGain μ tradeIfHigher i v ≤ meanGain μ tradeIfHigher i v :=
    ciInf_le (hrule.bddBelow_meanGain h i) ⟨v, hv⟩
  have hseller := hinf 0 (hi 0) ⟨h.le 0, le_rfl⟩
  have hbuyer := hinf 1 (lo 1) ⟨le_rfl, h.le 1⟩
  rw [meanGain_zero] at hseller
  rw [meanGain_one] at hbuyer
  have hi₀ : Integrable (fun w : Fin 2 → ℝ => max (w 1 - hi 0) 0) (Measure.pi μ) :=
    ((h.integrable_eval 1).sub (integrable_const _)).pos_part
  have hi₁ : Integrable (fun w : Fin 2 → ℝ => max (lo 1 - w 0) 0) (Measure.pi μ) :=
    ((integrable_const _).sub (h.integrable_eval 0)).pos_part
  have hi₂ : Integrable (fun w : Fin 2 → ℝ => max (w 1 - w 0) 0) (Measure.pi μ) :=
    ((h.integrable_eval 1).sub (h.integrable_eval 0)).pos_part
  -- For all values, the gain is at least the sum of the other two gains.
  have hle : ∀ w ∈ Icc lo hi,
      0 ≤ max (w 1 - w 0) 0 - (max (w 1 - hi 0) 0 + max (lo 1 - w 0) 0) := by
    intro w hw
    have h₁ := hw.1 1
    have h₂ := hw.2 0
    have h₃ := le_max_left (w 1 - w 0) 0
    have h₄ := le_max_right (w 1 - w 0) 0
    rcases max_cases (w 1 - hi 0) 0 with ⟨h₅, -⟩ | ⟨h₅, -⟩ <;>
      rcases max_cases (lo 1 - w 0) 0 with ⟨h₆, -⟩ | ⟨h₆, -⟩ <;> rw [h₅, h₆] <;> linarith
  -- The values can be in the common part of the two intervals.
  obtain ⟨m, hm₁, hm₂⟩ := exists_between (show max (lo 0) (lo 1) < min (hi 0) (hi 1) from
    max_lt (lt_min (hlt 0) hc₂) (lt_min hc₁ (hlt 1)))
  rw [max_lt_iff] at hm₁
  rw [lt_min_iff] at hm₂
  let I : Fin 2 → Set ℝ := ![Ioo (max (lo 0) (lo 1)) m, Ioo m (min (hi 0) (hi 1))]
  have hbox : 0 < Measure.pi μ (univ.pi I) := by
    rw [Measure.pi_pi, Fin.prod_univ_two]
    refine ENNReal.mul_pos (hpos 0 _ ⟨le_max_left _ _, ?_⟩ _ ⟨hm₁.1.le, hm₂.1.le⟩
      (max_lt hm₁.1 hm₁.2)).ne' (hpos 1 _ ⟨hm₁.2.le, hm₂.2.le⟩ _ ⟨?_, min_le_right _ _⟩
      (lt_min hm₂.1 hm₂.2)).ne'
    · exact max_le (h.le 0) hc₁.le
    · exact le_min hc₁.le (h.le 1)
  have hstrict : 0 < ∫ w, (max (w 1 - w 0) 0 - (max (w 1 - hi 0) 0 + max (lo 1 - w 0) 0))
      ∂Measure.pi μ := by
    refine (integral_pos_iff_support_of_nonneg_ae (h.ae_pi.mono hle)
      (hi₂.sub (hi₀.add hi₁))).2 (hbox.trans_le (measure_mono fun w hw => ?_))
    have h₀ : w 0 ∈ Ioo (max (lo 0) (lo 1)) m := hw 0 (mem_univ _)
    have h₁ : w 1 ∈ Ioo m (min (hi 0) (hi 1)) := hw 1 (mem_univ _)
    have h₂ := (max_lt_iff.1 h₀.1).2
    have h₃ := (lt_min_iff.1 h₁.2).1
    refine ne_of_gt ?_
    change 0 < max (w 1 - w 0) 0 - (max (w 1 - hi 0) 0 + max (lo 1 - w 0) 0)
    rw [max_eq_left (a := w 1 - w 0) (by linarith [h₀.2, h₁.1]),
      max_eq_right (a := w 1 - hi 0) (by linarith), max_eq_right (a := lo 1 - w 0) (by linarith)]
    linarith [h₀.2, h₁.1]
  have hi₃ : Integrable (fun w : Fin 2 → ℝ => max (w 1 - hi 0) 0 + max (lo 1 - w 0) 0)
      (Measure.pi μ) := hi₀.add hi₁
  rw [integral_sub hi₂ hi₃, integral_add hi₀ hi₁] at hstrict
  simp only [gain_tradeIfHigher] at hposs
  push_cast at hposs
  linarith

end

end GameTheoryLib
