module

public import GameTheoryLib.Information.Trade.Possible
public import GameTheoryLib.Information.Trade.TwoTraders
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import GameTheoryLib.MathlibExtras.ProductMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The best possible trade between a seller and a buyer

A seller and a buyer know only their own values. If both orders of the values are possible, then
efficient trade is not possible. So which trade is possible and gives the largest mean gain?

Let the values have positive densities. Change the value `b` of the buyer to
`b - α * (1 - G b) / g b` and the value `s` of the seller to `s + α * F s / f s`. For `α = 1`, these
are the virtual values. A rule for trade is possible if and only if higher values of the buyer and
lower values of the seller lead to more trade, and the mean gain for the virtual values is not
negative (`isPossibleTrade_iff`).

Now let them trade if and only if the changed value of the buyer is higher. If the changed values
grow, and the mean gain for the virtual values is zero, then no other possible rule has a larger
mean gain (`integral_gain_le_of_isPossibleTrade`).

## References

* `[ACD02]`, §2
-/

namespace GameTheoryLib

@[expose] public section

open Function MeasureTheory Set TradingMechanism

/-- The law `ν` has the positive density `f` on the interval from `a` to `b`. -/
structure HasPositiveDensity (ν : Measure ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop where
  /-- The density is measurable. -/
  measurable : Measurable f
  /-- The density is positive. -/
  pos : ∀ t ∈ Icc a b, 0 < f t
  /-- The law has this density. -/
  eq_withDensity : ν = (volume.restrict (Icc a b)).withDensity fun t => ENNReal.ofReal (f t)

namespace HasPositiveDensity

variable {ν : Measure ℝ} {a b : ℝ} {f : ℝ → ℝ}

/-- The values lie in the interval. -/
theorem ae_mem (hf : HasPositiveDensity ν a b f) : ∀ᵐ t ∂ν, t ∈ Icc a b := by
  rw [hf.eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

/-- To integrate against the length, divide by the density. -/
theorem integral_div (hf : HasPositiveDensity ν a b f) (g : ℝ → ℝ) :
    ∫ t, g t / f t ∂ν = ∫ t in Icc a b, g t := by
  rw [hf.eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    hf.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have h₁ := hf.pos t ht
  simp only [ENNReal.toReal_ofReal h₁.le, smul_eq_mul]
  field_simp

/-- A function that is integrable for the length is still integrable after the division. -/
theorem integrable_div (hf : HasPositiveDensity ν a b f) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc a b)) : Integrable (fun t => g t / f t) ν := by
  rw [hf.eq_withDensity, integrable_withDensity_iff_integrable_smul'
    hf.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hg.congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  have h₁ := hf.pos t ht
  simp only [ENNReal.toReal_ofReal h₁.le, smul_eq_mul]
  field_simp

variable [IsProbabilityMeasure ν] {Q : ℝ → ℝ}

/-- The mean of the integral up to the value. The order of the integrals is changed. -/
theorem integral_integral_left (hf : HasPositiveDensity ν a b f) (hQ : IntegrableOn Q (Icc a b)) :
    ∫ v, (∫ t in a..v, Q t) ∂ν = ∫ t, Q t * ν.real (Ici t) / f t ∂ν := by
  rw [hf.integral_div]
  have h₁ : ∫ v, (∫ t in a..v, Q t) ∂ν =
      ∫ v, (∫ t in Icc a b, {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => Q p.2) (v, t)) ∂ν := by
    refine integral_congr_ae (hf.ae_mem.mono fun v hv => ?_)
    change ∫ t in a..v, Q t = ∫ t in Icc a b, (Iic v).indicator Q t
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hv.1,
      ← integral_Icc_eq_integral_Ioc]
    congr 2
    ext t
    simp only [mem_Icc, mem_inter_iff, mem_Iic]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hv.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have h₂ : Integrable (uncurry fun v t : ℝ =>
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => Q p.2) (v, t))
      (ν.prod (volume.restrict (Icc a b))) :=
    (hQ.integrable.comp_snd ν).indicator (measurableSet_le measurable_snd measurable_fst)
  rw [h₁, integral_integral_swap h₂]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change ∫ v, (Ici t).indicator (fun _ => Q t) v ∂ν = _
  rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]

/-- The mean of the integral from the value up to the end. The order of the integrals is changed. -/
theorem integral_integral_right (hf : HasPositiveDensity ν a b f)
    (hQ : IntegrableOn Q (Icc a b)) :
    ∫ v, (∫ t in v..b, Q t) ∂ν = ∫ t, Q t * ν.real (Iic t) / f t ∂ν := by
  rw [hf.integral_div]
  have h₁ : ∫ v, (∫ t in v..b, Q t) ∂ν =
      ∫ v, (∫ t in Icc a b, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => Q p.2) (v, t)) ∂ν := by
    refine integral_congr_ae (hf.ae_mem.mono fun v hv => ?_)
    change ∫ t in v..b, Q t = ∫ t in Icc a b, (Ici v).indicator Q t
    rw [setIntegral_indicator measurableSet_Ici, intervalIntegral.integral_of_le hv.2,
      ← integral_Icc_eq_integral_Ioc]
    congr 2
    ext t
    simp only [mem_Icc, mem_inter_iff, mem_Ici]
    exact ⟨fun h => ⟨⟨hv.1.trans h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have h₂ : Integrable (uncurry fun v t : ℝ =>
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => Q p.2) (v, t))
      (ν.prod (volume.restrict (Icc a b))) :=
    (hQ.integrable.comp_snd ν).indicator (measurableSet_le measurable_fst measurable_snd)
  rw [h₁, integral_integral_swap h₂]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change ∫ v, (Iic t).indicator (fun _ => Q t) v ∂ν = _
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]

/-- The two corrections of the values are integrable. -/
theorem integrable_tails (hf : HasPositiveDensity ν a b f) :
    Integrable (fun t => ν.real (Ici t) / f t) ν ∧ Integrable (fun t => ν.real (Iic t) / f t) ν :=
  ⟨hf.integrable_div (AntitoneOn.integrableOn_isCompact isCompact_Icc fun _ _ _ _ h =>
      measureReal_mono (Ici_subset_Ici.2 h)),
    hf.integrable_div (MonotoneOn.integrableOn_isCompact isCompact_Icc fun _ _ _ _ h =>
      measureReal_mono (Iic_subset_Iic.2 h))⟩

end HasPositiveDensity

/-- The changed value of the buyer. For `α = 1`, this is the virtual value.

Reference: Ausubel, Cramton & Deneckere (2002), §2, the function `d`. -/
noncomputable def buyerValue (ν : Measure ℝ) (g : ℝ → ℝ) (α b : ℝ) : ℝ :=
  b - α * (ν.real (Ici b) / g b)

/-- The changed value of the seller. For `α = 1`, this is the virtual value.

Reference: Ausubel, Cramton & Deneckere (2002), §2, the function `c`. -/
noncomputable def sellerValue (ν : Measure ℝ) (f : ℝ → ℝ) (α s : ℝ) : ℝ :=
  s + α * (ν.real (Iic s) / f s)

/-- For the values `w`, they trade with the probability `p w`. -/
def tradeAmounts (p : (Fin 2 → ℝ) → ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-p w, p w]

/-- A rule for trade is possible if there are payments such that nobody wants to lie, both want to
take part, and no money comes from outside. -/
def IsPossibleTrade (μ : Fin 2 → Measure ℝ) (lo hi : Fin 2 → ℝ) (p : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ m, HasFiniteMoney ⟨tradeAmounts p, m⟩ μ lo hi ∧
    IsIncentiveCompatible ⟨tradeAmounts p, m⟩ μ lo hi ∧
    IsIndividuallyRational ⟨tradeAmounts p, m⟩ μ lo hi ∧ IsBudgetBalanced ⟨tradeAmounts p, m⟩ μ

/-- The rule `p` gives a probability for all values. -/
structure IsTradeRule (lo hi : Fin 2 → ℝ) (p : (Fin 2 → ℝ) → ℝ) : Prop where
  /-- The rule is measurable. -/
  measurable : Measurable p
  /-- The probabilities are correct. -/
  mem : ∀ w ∈ Icc lo hi, p w ∈ Icc (0 : ℝ) 1

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {lo hi : Fin 2 → ℝ}
  {f : Fin 2 → ℝ → ℝ} {p : (Fin 2 → ℝ) → ℝ}

/-- The gain is the difference of the values times the probability of trade. -/
theorem gain_tradeAmounts (p : (Fin 2 → ℝ) → ℝ) (w : Fin 2 → ℝ) :
    gain (tradeAmounts p) w = p w * (w 1 - w 0) := by
  simp only [gain, tradeAmounts, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Densities on intervals give values between the ends. -/
theorem areValuesBetween_of_hasPositiveDensity (hle : lo ≤ hi)
    (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i)) : AreValuesBetween μ lo hi :=
  ⟨hle, fun i => (hf i).ae_mem⟩

namespace IsTradeRule

variable (hp : IsTradeRule lo hi p)
include hp

private theorem measurable_tradeAmounts : Measurable (tradeAmounts p) := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact hp.measurable.neg
  · exact hp.measurable

private theorem abs_tradeAmounts_le : ∀ w ∈ Icc lo hi, ∀ i, |tradeAmounts p w i| ≤ 1 := by
  intro w hw i
  have h₁ := hp.mem w hw
  fin_cases i
  · change |-p w| ≤ 1
    rw [abs_neg, abs_of_nonneg h₁.1]
    exact h₁.2
  · change |p w| ≤ 1
    rw [abs_of_nonneg h₁.1]
    exact h₁.2

/-- The probability of trade times an integrable function of one value. -/
private theorem integrable_mul_comp (h : AreValuesBetween μ lo hi) (i : Fin 2) {g : ℝ → ℝ}
    (hg : Integrable g (μ i)) : Integrable (fun w => p w * g (w i)) (Measure.pi μ) := by
  refine ((measurePreserving_eval μ i).integrable_comp_of_integrable hg).bdd_mul (c := 1)
    hp.measurable.aestronglyMeasurable (h.ae_pi.mono fun w hw => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.mem w hw).1]
  exact (hp.mem w hw).2

/-- For a function of one value, only the mean probability of trade for this value matters. -/
private theorem integral_mul_comp (h : AreValuesBetween μ lo hi) (i : Fin 2) {g : ℝ → ℝ}
    (hg : Integrable g (μ i)) :
    ∫ w, p w * g (w i) ∂Measure.pi μ =
      ∫ v, (∫ w, p (update w i v) ∂Measure.pi μ) * g v ∂μ i := by
  have h₁ : Integrable (fun w => p w * g (w i)) (Measure.pi (update μ i (μ i))) := by
    rw [update_eq_self]
    exact hp.integrable_mul_comp h i hg
  have h₂ := MathlibExtras.integral_pi_update h₁
  rw [update_eq_self] at h₂
  rw [h₂]
  simp only [update_self, integral_mul_const]

private theorem mean_nonneg (h : AreValuesBetween μ lo hi) {i : Fin 2} {v : ℝ}
    (hv : v ∈ Icc (lo i) (hi i)) : 0 ≤ ∫ w, p (update w i v) ∂Measure.pi μ := by
  refine integral_nonneg_of_ae (h.ae_pi.mono fun w hw => (hp.mem _ ⟨fun j => ?_, fun j => ?_⟩).1)
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hv.1
    · simpa [hj] using hw.1 j
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hv.2
    · simpa [hj] using hw.2 j

end IsTradeRule

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem meanShare_zero (v : ℝ) :
    meanShare μ (tradeAmounts p) 0 v = -∫ w, p (update w 0 v) ∂Measure.pi μ := by
  rw [← integral_neg]
  rfl

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem meanShare_one (v : ℝ) :
    meanShare μ (tradeAmounts p) 1 v = ∫ w, p (update w 1 v) ∂Measure.pi μ := rfl

/-- **Which trades are possible?** Both values have positive densities. A rule for trade is possible
if and only if the seller sells less for higher own values, the buyer buys more for higher own
values, and the mean gain for the virtual values is not negative.

Reference: Ausubel, Cramton & Deneckere (2002), §2, the constraints of the maximization problem,
which are due to Myerson and Satterthwaite (1983). -/
theorem isPossibleTrade_iff (hle : lo ≤ hi)
    (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i)) (hp : IsTradeRule lo hi p) :
    IsPossibleTrade μ lo hi p ↔
      (∀ i, MonotoneOn (meanShare μ (tradeAmounts p) i) (Icc (lo i) (hi i))) ∧
        0 ≤ ∫ w, p w * (buyerValue (μ 1) (f 1) 1 (w 1) - sellerValue (μ 0) (f 0) 1 (w 0))
          ∂Measure.pi μ := by
  have h := areValuesBetween_of_hasPositiveDensity hle hf
  have hne (i : Fin 2) : Nonempty (Icc (lo i) (hi i)) := ⟨⟨lo i, le_rfl, h.le i⟩⟩
  rw [IsPossibleTrade, exists_money_iff_rent h hp.measurable_tradeAmounts hp.abs_tradeAmounts_le]
  refine and_congr_right fun hmono => ?_
  have hint (i : Fin 2) : IntegrableOn (meanShare μ (tradeAmounts p) i) (Icc (lo i) (hi i)) :=
    (hmono i).integrableOn_isCompact isCompact_Icc
  have hrent {i : Fin 2} {x y : ℝ} (hx : x ∈ Icc (lo i) (hi i)) (hy : y ∈ Icc (lo i) (hi i)) :
      IntervalIntegrable (meanShare μ (tradeAmounts p) i) volume x y :=
    ((hmono i).mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hlo (i : Fin 2) : lo i ∈ Icc (lo i) (hi i) := ⟨le_rfl, h.le i⟩
  have hhi (i : Fin 2) : hi i ∈ Icc (lo i) (hi i) := ⟨h.le i, le_rfl⟩
  -- The buyer with the lowest value has the smallest rent.
  have hbuyer : ∫ v, rent μ lo (tradeAmounts p) 1 v ∂μ 1 -
      ⨅ v : Icc (lo 1) (hi 1), rent μ lo (tradeAmounts p) 1 v =
        ∫ w, p w * ((μ 1).real (Ici (w 1)) / f 1 (w 1)) ∂Measure.pi μ := by
    have h₁ : ⨅ v : Icc (lo 1) (hi 1), rent μ lo (tradeAmounts p) 1 v = 0 := by
      have h₂ (v : Icc (lo 1) (hi 1)) : 0 ≤ rent μ lo (tradeAmounts p) 1 v :=
        intervalIntegral.integral_nonneg v.2.1 fun t ht =>
          hp.mean_nonneg h ⟨ht.1, ht.2.trans v.2.2⟩
      have h₃ : rent μ lo (tradeAmounts p) 1 (lo 1) = 0 := intervalIntegral.integral_same
      have h₄ : BddBelow (range fun v : Icc (lo 1) (hi 1) => rent μ lo (tradeAmounts p) 1 v) :=
        ⟨0, by rintro _ ⟨v, rfl⟩; exact h₂ v⟩
      exact le_antisymm ((ciInf_le h₄ ⟨lo 1, hlo 1⟩).trans_eq h₃) (le_ciInf h₂)
    rw [h₁, sub_zero, hp.integral_mul_comp h 1 (hf 1).integrable_tails.1]
    refine ((hf 1).integral_integral_left (hint 1)).trans ?_
    simp only [meanShare_one, mul_div_assoc]
  -- The seller with the highest value has the smallest rent.
  have hseller : ∫ v, rent μ lo (tradeAmounts p) 0 v ∂μ 0 -
      ⨅ v : Icc (lo 0) (hi 0), rent μ lo (tradeAmounts p) 0 v =
        ∫ w, p w * ((μ 0).real (Iic (w 0)) / f 0 (w 0)) ∂Measure.pi μ := by
    have h₂ (v : ℝ) (hv : v ∈ Icc (lo 0) (hi 0)) : rent μ lo (tradeAmounts p) 0 v -
        rent μ lo (tradeAmounts p) 0 (hi 0) =
          ∫ t in v..hi 0, ∫ w, p (update w 0 t) ∂Measure.pi μ := by
      have h₃ := intervalIntegral.integral_interval_sub_left (hrent (hlo 0) hv)
        (hrent (hlo 0) (hhi 0))
      rw [rent, rent, h₃, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      simp only [meanShare_zero, neg_neg]
    have h₁ : ⨅ v : Icc (lo 0) (hi 0), rent μ lo (tradeAmounts p) 0 v =
        rent μ lo (tradeAmounts p) 0 (hi 0) := by
      have h₃ (v : Icc (lo 0) (hi 0)) :
          rent μ lo (tradeAmounts p) 0 (hi 0) ≤ rent μ lo (tradeAmounts p) 0 v := by
        rw [← sub_nonneg, h₂ v v.2]
        exact intervalIntegral.integral_nonneg v.2.2 fun t ht =>
          hp.mean_nonneg h ⟨v.2.1.trans ht.1, ht.2⟩
      have h₄ : BddBelow (range fun v : Icc (lo 0) (hi 0) => rent μ lo (tradeAmounts p) 0 v) :=
        ⟨_, by rintro _ ⟨v, rfl⟩; exact h₃ v⟩
      exact le_antisymm (ciInf_le h₄ ⟨hi 0, hhi 0⟩) (le_ciInf h₃)
    have h₄ : IntegrableOn (fun t => ∫ w, p (update w 0 t) ∂Measure.pi μ) (Icc (lo 0) (hi 0)) := by
      have h₅ := (hint 0).neg
      refine h₅.congr (ae_of_all _ fun t => ?_)
      simp only [Pi.neg_apply, meanShare_zero, neg_neg]
    have h₆ : Integrable (rent μ lo (tradeAmounts p) 0) (μ 0) := by
      have h₇ := intervalIntegral.continuousOn_primitive_interval
        (show IntegrableOn (meanShare μ (tradeAmounts p) 0) (uIcc (lo 0) (hi 0)) by
          rw [uIcc_of_le (h.le 0)]
          exact hint 0)
      rw [uIcc_of_le (h.le 0)] at h₇
      have h₈ : IntegrableOn (rent μ lo (tradeAmounts p) 0) (Icc (lo 0) (hi 0)) (μ 0) :=
        h₇.integrableOn_compact isCompact_Icc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (h.ae_mem 0)] at h₈
    have h₉ : ∫ v, rent μ lo (tradeAmounts p) 0 v ∂μ 0 - rent μ lo (tradeAmounts p) 0 (hi 0) =
        ∫ v, (rent μ lo (tradeAmounts p) 0 v - rent μ lo (tradeAmounts p) 0 (hi 0)) ∂μ 0 := by
      rw [integral_sub h₆ (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h₁, h₉, integral_congr_ae ((h.ae_mem 0).mono fun v hv => h₂ v hv),
      (hf 0).integral_integral_right h₄, hp.integral_mul_comp h 0 (hf 0).integrable_tails.2]
    simp only [mul_div_assoc]
  rw [Fin.sum_univ_two, hbuyer, hseller]
  have h₁ (w : Fin 2 → ℝ) :
      p w * (buyerValue (μ 1) (f 1) 1 (w 1) - sellerValue (μ 0) (f 0) 1 (w 0)) =
        gain (tradeAmounts p) w - (p w * ((μ 0).real (Iic (w 0)) / f 0 (w 0)) +
          p w * ((μ 1).real (Ici (w 1)) / f 1 (w 1))) := by
    rw [gain_tradeAmounts, buyerValue, sellerValue]
    ring
  have h₂ := hp.integrable_mul_comp h 0 (hf 0).integrable_tails.2
  have h₃ := hp.integrable_mul_comp h 1 (hf 1).integrable_tails.1
  have h₄ : Integrable (gain (tradeAmounts p)) (Measure.pi μ) := by
    have h₅ := (h.integrable_eval 1).sub (h.integrable_eval 0)
    refine (h₅.bdd_mul (c := 1) hp.measurable.aestronglyMeasurable
      (h.ae_pi.mono fun w hw => ?_)).congr (ae_of_all _ fun w => (gain_tradeAmounts p w).symm)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.mem w hw).1]
    exact (hp.mem w hw).2
  have h₅ : Integrable (fun w => p w * ((μ 0).real (Iic (w 0)) / f 0 (w 0)) +
      p w * ((μ 1).real (Ici (w 1)) / f 1 (w 1))) (Measure.pi μ) := h₂.add h₃
  simp only [h₁]
  rw [integral_sub h₄ h₅, integral_add h₂ h₃, sub_nonneg]

open Classical in
/-- They trade if and only if the changed value of the buyer is higher.

Reference: Ausubel, Cramton & Deneckere (2002), §2. -/
noncomputable def changedValueTrade (μ : Fin 2 → Measure ℝ) (f : Fin 2 → ℝ → ℝ) (α : ℝ)
    (w : Fin 2 → ℝ) : ℝ :=
  if sellerValue (μ 0) (f 0) α (w 0) < buyerValue (μ 1) (f 1) α (w 1) then 1 else 0

/-- This is a rule for trade. -/
theorem isTradeRule_changedValueTrade (hf : ∀ i, Measurable (f i)) (α : ℝ) :
    IsTradeRule lo hi (changedValueTrade μ f α) where
  measurable := by
    have h₀ : Measurable fun s => (μ 0).real (Iic s) :=
      (Monotone.measurable fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h))
    have h₁ : Measurable fun b => (μ 1).real (Ici b) :=
      (Antitone.measurable fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h))
    refine Measurable.ite (measurableSet_lt ?_ ?_) measurable_const measurable_const
    · exact (measurable_id.add ((h₀.div (hf 0)).const_mul α)).comp (measurable_pi_apply 0)
    · exact (measurable_id.sub ((h₁.div (hf 1)).const_mul α)).comp (measurable_pi_apply 1)
  mem w _ := by
    unfold changedValueTrade
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- **When is this rule possible?** Let the virtual values grow, and let `α` lie between zero and
one. Then the rule is possible if and only if the mean gain for the virtual values is not negative.

Reference: Ausubel, Cramton & Deneckere (2002), §2, the regular case. -/
theorem isPossibleTrade_changedValueTrade_iff (hle : lo ≤ hi)
    (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hs : MonotoneOn (sellerValue (μ 0) (f 0) 1) (Icc (lo 0) (hi 0)))
    (hb : MonotoneOn (buyerValue (μ 1) (f 1) 1) (Icc (lo 1) (hi 1))) :
    IsPossibleTrade μ lo hi (changedValueTrade μ f α) ↔
      0 ≤ ∫ w, changedValueTrade μ f α w *
        (buyerValue (μ 1) (f 1) 1 (w 1) - sellerValue (μ 0) (f 0) 1 (w 0)) ∂Measure.pi μ := by
  have hp : IsTradeRule lo hi (changedValueTrade μ f α) :=
    isTradeRule_changedValueTrade (fun i => (hf i).measurable) α
  have h := areValuesBetween_of_hasPositiveDensity hle hf
  rw [isPossibleTrade_iff hle hf hp]
  refine and_iff_right fun i => ?_
  have hs' : MonotoneOn (sellerValue (μ 0) (f 0) α) (Icc (lo 0) (hi 0)) := by
    intro x hx y hy hxy
    have h₁ := mul_le_mul_of_nonneg_left (hs hx hy hxy) hα.1
    have h₂ := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hα.2)
    simp only [sellerValue] at h₁ ⊢
    linarith
  have hb' : MonotoneOn (buyerValue (μ 1) (f 1) α) (Icc (lo 1) (hi 1)) := by
    intro x hx y hy hxy
    have h₁ := mul_le_mul_of_nonneg_left (hb hx hy hxy) hα.1
    have h₂ := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hα.2)
    simp only [buyerValue] at h₁ ⊢
    linarith
  have hint (i : Fin 2) (z : ℝ) (hz : z ∈ Icc (lo i) (hi i)) :
      Integrable (fun w => changedValueTrade μ f α (update w i z)) (Measure.pi μ) := by
    refine h.integrable_update hp.measurable (C := 1) (fun w hw => ?_) hz
    rw [abs_of_nonneg (hp.mem w hw).1]
    exact (hp.mem w hw).2
  have hite {P R : Prop} [Decidable P] [Decidable R] (hPR : P → R) :
      (if P then (1 : ℝ) else 0) ≤ if R then 1 else 0 := by
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (hPR h₁) h₂
    · exact zero_le_one
    · exact le_rfl
  intro x hx y hy hxy
  fin_cases i
  · change meanShare μ _ 0 x ≤ meanShare μ _ 0 y
    rw [meanShare_zero, meanShare_zero, neg_le_neg_iff]
    refine integral_mono (hint 0 y hy) (hint 0 x hx) fun w => hite fun h₁ => ?_
    simp only [update_self, update_of_ne (one_ne_zero (α := Fin 2))] at h₁ ⊢
    exact (hs' hx hy hxy).trans_lt h₁
  · change meanShare μ _ 1 x ≤ meanShare μ _ 1 y
    rw [meanShare_one, meanShare_one]
    refine integral_mono (hint 1 x hx) (hint 1 y hy) fun w => hite fun h₁ => ?_
    simp only [update_self, update_of_ne (zero_ne_one (α := Fin 2))] at h₁ ⊢
    exact h₁.trans_le (hb' hx hy hxy)

/-- **The best possible trade.** Let `0 ≤ α < 1`. They trade if and only if the changed value of the
buyer is higher. Let the mean gain for the virtual values be zero. Then no possible rule has a
larger mean gain.

Reference: Ausubel, Cramton & Deneckere (2002), §2, which refers to Myerson and Satterthwaite
(1983). -/
theorem integral_gain_le_of_isPossibleTrade (hle : lo ≤ hi)
    (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i)) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hzero : ∫ w, changedValueTrade μ f α w *
      (buyerValue (μ 1) (f 1) 1 (w 1) - sellerValue (μ 0) (f 0) 1 (w 0)) ∂Measure.pi μ = 0)
    (hp : IsTradeRule lo hi p) (hposs : IsPossibleTrade μ lo hi p) :
    ∫ w, p w * (w 1 - w 0) ∂Measure.pi μ ≤
      ∫ w, changedValueTrade μ f α w * (w 1 - w 0) ∂Measure.pi μ := by
  have h := areValuesBetween_of_hasPositiveDensity hle hf
  have hq : IsTradeRule lo hi (changedValueTrade μ f α) :=
    isTradeRule_changedValueTrade (fun i => (hf i).measurable) α
  have hnonneg := ((isPossibleTrade_iff hle hf hp).1 hposs).2
  have hB (β : ℝ) : Integrable (buyerValue (μ 1) (f 1) β) (μ 1) := by
    have h₁ : Integrable (fun t : ℝ => t) (μ 1) := by
      have h₂ : IntegrableOn (fun t : ℝ => t) (Icc (lo 1) (hi 1)) (μ 1) :=
        continuous_id.continuousOn.integrableOn_compact isCompact_Icc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (h.ae_mem 1)] at h₂
    exact h₁.sub ((hf 1).integrable_tails.1.const_mul β)
  have hS (β : ℝ) : Integrable (sellerValue (μ 0) (f 0) β) (μ 0) := by
    have h₁ : Integrable (fun t : ℝ => t) (μ 0) := by
      have h₂ : IntegrableOn (fun t : ℝ => t) (Icc (lo 0) (hi 0)) (μ 0) :=
        continuous_id.continuousOn.integrableOn_compact isCompact_Icc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (h.ae_mem 0)] at h₂
    exact h₁.add ((hf 0).integrable_tails.2.const_mul β)
  have hint {r : (Fin 2 → ℝ) → ℝ} (hr : IsTradeRule lo hi r) (β : ℝ) :
      Integrable (fun w => r w * (buyerValue (μ 1) (f 1) β (w 1) -
        sellerValue (μ 0) (f 0) β (w 0))) (Measure.pi μ) := by
    refine ((hr.integrable_mul_comp h 1 (hB β)).sub
      (hr.integrable_mul_comp h 0 (hS β))).congr (ae_of_all _ fun w => ?_)
    exact (mul_sub _ _ _).symm
  -- The mean gain for the changed values is a mixture of two mean gains.
  have hmix {r : (Fin 2 → ℝ) → ℝ} (hr : IsTradeRule lo hi r) :
      ∫ w, r w * (buyerValue (μ 1) (f 1) α (w 1) - sellerValue (μ 0) (f 0) α (w 0)) ∂Measure.pi μ =
        (1 - α) * ∫ w, r w * (w 1 - w 0) ∂Measure.pi μ + α * ∫ w, r w *
          (buyerValue (μ 1) (f 1) 1 (w 1) - sellerValue (μ 0) (f 0) 1 (w 0)) ∂Measure.pi μ := by
    have h₁ : Integrable (fun w => r w * (w 1 - w 0)) (Measure.pi μ) := by
      refine (hint hr 0).congr (ae_of_all _ fun w => ?_)
      simp [buyerValue, sellerValue]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h₁.const_mul _) ((hint hr 1).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [buyerValue, sellerValue]
    ring
  -- For the changed values, no rule is better.
  have hbest : ∫ w, p w * (buyerValue (μ 1) (f 1) α (w 1) - sellerValue (μ 0) (f 0) α (w 0))
      ∂Measure.pi μ ≤ ∫ w, changedValueTrade μ f α w *
        (buyerValue (μ 1) (f 1) α (w 1) - sellerValue (μ 0) (f 0) α (w 0)) ∂Measure.pi μ := by
    refine integral_mono_ae (hint hp α) (hint hq α) (h.ae_pi.mono fun w hw => ?_)
    have h₁ := hp.mem w hw
    simp only [changedValueTrade]
    split_ifs with h₂
    · exact mul_le_mul_of_nonneg_right h₁.2 (sub_nonneg.2 h₂.le)
    · rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h₁.1 (sub_nonpos.2 (not_lt.1 h₂))
  rw [hmix hp, hmix hq, hzero, mul_zero, add_zero] at hbest
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hα₁)
  linarith [mul_nonneg hα₀ hnonneg]

end

end GameTheoryLib
