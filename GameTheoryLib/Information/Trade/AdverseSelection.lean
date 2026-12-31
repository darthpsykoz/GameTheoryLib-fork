module

public import GameTheoryLib.Information.Trade.BestTrade

import GameTheoryLib.MathlibExtras.SmallIncrements
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Monotone.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Trade when only the seller knows the quality

A seller has a good of the quality `s`. The good is worth `s` to the seller and `g s` to the buyer,
and only the seller knows `s`. A mechanism asks for `s`. The answer decides the probability of trade
and the payment. We ask for a mechanism such that the seller does not want to lie, all types of the
seller want to take part, and the buyer does not lose on average.

- `exists_payment_iff`: a rule for trade is possible if and only if higher qualities are sold less
  often and one integral is not negative.
- `exists_alwaysSell_iff`: all qualities can be sold with certainty if and only if the mean value
  for the buyer is at least the value of the best quality for the seller.
- `exists_sale_iff`: some trade is possible if and only if some trade is possible with one fixed
  price. So if the market breaks down for all prices, then no other mechanism can help.

## References

* `[ACD02]`, §2, Theorem 2
-/

namespace GameTheoryLib

@[expose] public section

open Function MeasureTheory Set

/-- For the quality `s`, the good is sold with the probability `p s` and the buyer pays `x s`. The
seller does not want to lie, all types of the seller want to take part, and the buyer does not lose
on average.

Reference: Ausubel, Cramton & Deneckere (2002), before Theorem 2. -/
structure IsPossibleSale (ν : Measure ℝ) (a b : ℝ) (g p x : ℝ → ℝ) : Prop where
  /-- The probabilities are correct. -/
  mem : ∀ s ∈ Icc a b, p s ∈ Icc (0 : ℝ) 1
  /-- The seller does not want to lie. -/
  honest : ∀ s ∈ Icc a b, ∀ z ∈ Icc a b, x z - s * p z ≤ x s - s * p s
  /-- The seller wants to take part. -/
  seller_nonneg : ∀ s ∈ Icc a b, 0 ≤ x s - s * p s
  /-- The buyer does not lose on average. -/
  buyer_nonneg : 0 ≤ ∫ s, (g s * p s - x s) ∂ν

variable {ν : Measure ℝ} {a b : ℝ} {f g p x : ℝ → ℝ}

/-- Higher qualities are sold less often.

Reference: Ausubel, Cramton & Deneckere (2002), Theorem 2. -/
theorem IsPossibleSale.antitoneOn (h : IsPossibleSale ν a b g p x) : AntitoneOn p (Icc a b) := by
  intro s hs z hz hsz
  rcases hsz.eq_or_lt with rfl | hlt
  · rfl
  have h₁ := h.honest s hs z hz
  have h₂ := h.honest z hz s hs
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hlt)
  linarith

private theorem intervalIntegrable_of_antitoneOn (hp : AntitoneOn p (Icc a b)) {s z : ℝ}
    (hs : s ∈ Icc a b) (hz : z ∈ Icc a b) : IntervalIntegrable p volume s z :=
  (hp.mono (uIcc_subset_Icc hs hz)).intervalIntegrable

/-- The integral of the probability of trade from the quality `s` to the best quality. The seller
gets this payoff only because the buyer does not know the quality. -/
noncomputable def qualityRent (p : ℝ → ℝ) (b s : ℝ) : ℝ :=
  ∫ t in s..b, p t

/-- The increments of this integral lie between two simple bounds. -/
private theorem mul_le_qualityRent_sub (hp : AntitoneOn p (Icc a b)) {s z : ℝ}
    (hs : s ∈ Icc a b) (hz : z ∈ Icc a b) :
    (s - z) * p s ≤ qualityRent p b z - qualityRent p b s := by
  have hb : b ∈ Icc a b := ⟨hs.1.trans hs.2, le_rfl⟩
  have h₁ : qualityRent p b z - qualityRent p b s = ∫ t in z..s, p t := by
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_antitoneOn hp hz hs) (intervalIntegrable_of_antitoneOn hp hs hb)
    rw [qualityRent, qualityRent, ← h₂, add_sub_cancel_right]
  rw [h₁]
  rcases le_total z s with hzs | hzs
  · have h₂ := intervalIntegral.integral_mono_on hzs intervalIntegrable_const
      (intervalIntegrable_of_antitoneOn hp hz hs) fun t ht =>
        hp ⟨hz.1.trans ht.1, ht.2.trans hs.2⟩ hs ht.2
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h₂
  · have h₂ := intervalIntegral.integral_mono_on hzs (intervalIntegrable_of_antitoneOn hp hs hz)
      intervalIntegrable_const fun t ht => hp hs ⟨hs.1.trans ht.1, ht.2.trans hz.2⟩ ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_symm]
    linarith

/-- The payoff of the seller is an integral of the probability of trade, plus a constant.

Reference: Ausubel, Cramton & Deneckere (2002), Theorem 2, the formula for the payment. -/
theorem IsPossibleSale.payoff_eq (h : IsPossibleSale ν a b g p x) {s : ℝ} (hs : s ∈ Icc a b) :
    x s - s * p s = x b - b * p b + qualityRent p b s := by
  have hp := h.antitoneOn
  have key := MathlibExtras.eq_of_abs_sub_le_sub_mul_sub
    (D := fun s => x s - s * p s - qualityRent p b s) (F := fun s => -p s) hs.2
    fun y hy z hz hyz => by
      have hy' : y ∈ Icc a b := ⟨hs.1.trans hy.1, hy.2⟩
      have hz' : z ∈ Icc a b := ⟨hs.1.trans hz.1, hz.2⟩
      have h₁ := h.honest y hy' z hz'
      have h₂ := h.honest z hz' y hy'
      have h₃ := mul_le_qualityRent_sub hp hy' hz'
      have h₄ := mul_le_qualityRent_sub hp hz' hy'
      rw [abs_le]
      constructor <;> linarith
  have h₀ : qualityRent p b b = 0 := intervalIntegral.integral_same
  simp only [h₀] at key
  linarith

variable [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- A probability that falls with the quality can be multiplied with an integrable function. -/
private theorem integrable_mul (hf : HasPositiveDensity ν a b f) {k : ℝ → ℝ}
    (hk : Integrable k ν) (hmem : ∀ s ∈ Icc a b, p s ∈ Icc (0 : ℝ) 1)
    (hp : AntitoneOn p (Icc a b)) : Integrable (fun s => k s * p s) ν := by
  have h₁ : AEMeasurable p ν := by
    have h₂ := aemeasurable_restrict_of_antitoneOn (μ := ν) measurableSet_Icc hp
    rwa [Measure.restrict_eq_self_of_ae_mem hf.ae_mem] at h₂
  refine hk.mul_bdd (c := 1) h₁.aestronglyMeasurable (hf.ae_mem.mono fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hmem s hs).1]
  exact (hmem s hs).2

private theorem integrable_sellerValue (hf : HasPositiveDensity ν a b f) :
    Integrable (sellerValue ν f 1) ν := by
  have h₁ : IntegrableOn (fun t : ℝ => t) (Icc a b) ν :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hf.ae_mem] at h₁
  exact h₁.add (hf.integrable_tails.2.const_mul 1)

/-- The mean of the rent, with the density of the quality. -/
private theorem integral_qualityRent (hf : HasPositiveDensity ν a b f)
    (hmem : ∀ s ∈ Icc a b, p s ∈ Icc (0 : ℝ) 1) (hp : AntitoneOn p (Icc a b)) :
    Integrable (qualityRent p b) ν ∧ ∫ s, qualityRent p b s ∂ν =
      ∫ s, (sellerValue ν f 1 s - s) * p s ∂ν := by
  have hint : IntegrableOn p (Icc a b) := hp.integrableOn_isCompact isCompact_Icc
  constructor
  · -- The rent is monotone and bounded.
    have h₁ : AntitoneOn (qualityRent p b) (Icc a b) := by
      intro s hs z hz hsz
      have h₂ := mul_le_qualityRent_sub hp hz hs
      linarith [mul_nonneg (sub_nonneg.2 hsz) (hmem z hz).1]
    have h₂ : IntegrableOn (qualityRent p b) (Icc a b) ν :=
      h₁.integrableOn_isCompact isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hf.ae_mem] at h₂
  · refine (hf.integral_integral_right hint).trans (integral_congr_ae (ae_of_all _ fun s => ?_))
    simp only [sellerValue]
    ring

/-- **Which rules for trade are possible?** There is a payment for the rule `p` if and only if
higher qualities are sold less often and the mean of `(g s - s - F s / f s) * p s` is not negative.

Reference: Ausubel, Cramton & Deneckere (2002), Theorem 2, which is due to Samuelson (1984) and
Myerson (1985). -/
theorem exists_payment_iff (hf : HasPositiveDensity ν a b f) (hg : Integrable g ν)
    (hmem : ∀ s ∈ Icc a b, p s ∈ Icc (0 : ℝ) 1) :
    (∃ x, IsPossibleSale ν a b g p x) ↔
      AntitoneOn p (Icc a b) ∧ 0 ≤ ∫ s, (g s - sellerValue ν f 1 s) * p s ∂ν := by
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := hf.ae_mem.exists
    exact ht.1.trans ht.2
  have hsplit (hp : AntitoneOn p (Icc a b)) (c : ℝ) :
      ∫ s, (g s * p s - (s * p s + (c + qualityRent p b s))) ∂ν =
        ∫ s, (g s - sellerValue ν f 1 s) * p s ∂ν - c := by
    obtain ⟨h₁, h₂⟩ := integral_qualityRent hf hmem hp
    have h₃ : Integrable (fun s => (g s - s) * p s) ν := by
      refine integrable_mul hf (hg.sub ?_) hmem hp
      have h₄ : IntegrableOn (fun t : ℝ => t) (Icc a b) ν :=
        continuous_id.continuousOn.integrableOn_compact isCompact_Icc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hf.ae_mem] at h₄
    have h₄ (s : ℝ) : g s * p s - (s * p s + (c + qualityRent p b s)) =
        (g s - s) * p s - (c + qualityRent p b s) := by ring
    have h₅ : Integrable (fun s => c + qualityRent p b s) ν := (integrable_const c).add h₁
    have h₆ : Integrable (fun s => (g s - sellerValue ν f 1 s) * p s) ν :=
      integrable_mul hf (hg.sub (integrable_sellerValue hf)) hmem hp
    have h₇ : ∫ s, (sellerValue ν f 1 s - s) * p s ∂ν =
        ∫ s, (g s - s) * p s ∂ν - ∫ s, (g s - sellerValue ν f 1 s) * p s ∂ν := by
      rw [← integral_sub h₃ h₆]
      exact integral_congr_ae (ae_of_all _ fun s => by ring)
    simp only [h₄]
    rw [integral_sub h₃ h₅, integral_add (integrable_const c) h₁, integral_const, probReal_univ,
      one_smul, h₂, h₇]
    ring
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨hx.antitoneOn, ?_⟩
    have h₁ : ∫ s, (g s * p s - x s) ∂ν =
        ∫ s, (g s * p s - (s * p s + (x b - b * p b + qualityRent p b s))) ∂ν :=
      integral_congr_ae (hf.ae_mem.mono fun s hs => by
        have := hx.payoff_eq hs
        simp only
        linarith)
    have h₂ := hx.buyer_nonneg
    rw [h₁, hsplit hx.antitoneOn] at h₂
    linarith [hx.seller_nonneg b ⟨hab, le_rfl⟩]
  · rintro ⟨hp, hK⟩
    refine ⟨fun s => s * p s + (0 + qualityRent p b s), hmem, fun s hs z hz => ?_, fun s hs => ?_,
      ?_⟩
    · have h₁ := mul_le_qualityRent_sub hp hz hs
      linarith
    · have h₁ : 0 ≤ qualityRent p b s :=
        intervalIntegral.integral_nonneg hs.2 fun t ht => (hmem t ⟨hs.1.trans ht.1, ht.2⟩).1
      linarith
    · rw [hsplit hp]
      linarith

omit [IsProbabilityMeasure ν] in
private theorem const_payment (h : IsPossibleSale ν a b g (fun _ => 1) x) {s z : ℝ}
    (hs : s ∈ Icc a b) (hz : z ∈ Icc a b) : x s = x z := by
  linarith [h.honest s hs z hz, h.honest z hz s hs]

/-- **When can all qualities be sold?** This is possible if and only if the mean value for the buyer
is at least the value of the best quality for the seller.

Reference: Ausubel, Cramton & Deneckere (2002), after Theorem 2. -/
theorem exists_alwaysSell_iff (hab : a ≤ b) (hmem : ∀ᵐ s ∂ν, s ∈ Icc a b) (hg : Integrable g ν) :
    (∃ x, IsPossibleSale ν a b g (fun _ => 1) x) ↔ b ≤ ∫ s, g s ∂ν := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hvalue (c : ℝ) : ∫ s, (g s * 1 - c) ∂ν = ∫ s, g s ∂ν - c := by
    simp only [mul_one]
    rw [integral_sub hg (integrable_const c), integral_const, probReal_univ, one_smul]
  constructor
  · rintro ⟨x, hx⟩
    have h₁ := hx.buyer_nonneg
    rw [integral_congr_ae (hmem.mono fun s hs => by
      simp only [const_payment hx hs hb]) (g := fun s => g s * 1 - x b), hvalue] at h₁
    linarith [hx.seller_nonneg b hb]
  · intro h
    refine ⟨fun _ => b, fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ => le_rfl, fun s hs => ?_, ?_⟩
    · linarith [hs.2]
    · rw [hvalue]
      linarith

/-- What the buyer gains on average for the fixed price `t`. All qualities up to `t` are sold. -/
noncomputable def priceGain (ν : Measure ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Iic t, (g s - t) ∂ν

omit [IsProbabilityMeasure ν] in
/-- A fixed price `t` is possible if the buyer does not lose. -/
theorem isPossibleSale_price {t : ℝ} (ht : 0 ≤ priceGain ν g t) :
    IsPossibleSale ν a b g ((Iic t).indicator fun _ => 1) ((Iic t).indicator fun _ => t) where
  mem s _ := by
    by_cases hs : s ∈ Iic t <;> simp [hs]
  honest s _ z _ := by
    by_cases hs : s ∈ Iic t <;> by_cases hz : z ∈ Iic t <;> simp only [indicator, hs, hz,
      ite_true, ite_false, mul_one, mul_zero, sub_zero, le_refl]
    · exact sub_nonneg.2 hs
    · exact sub_nonpos.2 (not_le.1 hs).le
  seller_nonneg s _ := by
    by_cases hs : s ∈ Iic t
    · rw [indicator_of_mem hs, indicator_of_mem hs, mul_one]
      exact sub_nonneg.2 hs
    · simp [hs]
  buyer_nonneg := by
    refine ht.trans_eq ?_
    rw [priceGain, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ Iic t <;> simp [hs]

/-- The gain for a fixed price, with the density of the quality. -/
private theorem priceGain_eq (hf : HasPositiveDensity ν a b f) (hg : Integrable g ν) {t : ℝ}
    (ht : t ∈ Icc a b) :
    priceGain ν g t = ∫ s, (Iic t).indicator (fun s => g s - sellerValue ν f 1 s) s ∂ν := by
  have h₁ (s : ℝ) : (Iic t).indicator (fun s => g s - sellerValue ν f 1 s) s =
      (Iic t).indicator g s - (Iic t).indicator (sellerValue ν f 1) s := by
    by_cases hs : s ∈ Iic t <;> simp [hs]
  simp only [h₁]
  rw [integral_sub (hg.indicator measurableSet_Iic)
    ((integrable_sellerValue hf).indicator measurableSet_Iic), integral_sellerValue_Iic hf ht,
    integral_indicator measurableSet_Iic, priceGain,
    integral_sub hg.integrableOn (integrable_const t), setIntegral_const, smul_eq_mul, mul_comm t]

/-- **If the market breaks down for all prices, then no mechanism can help.** For each price above
the worst quality, let the buyer lose on average. Then in each possible mechanism, only the worst
quality can be sold.

Reference: Ausubel, Cramton & Deneckere (2002), after Theorem 2, on the condition of Akerlof. -/
theorem IsPossibleSale.eq_zero (hf : HasPositiveDensity ν a b f) (hg : Integrable g ν)
    (hprice : ∀ t ∈ Ioc a b, priceGain ν g t < 0) (h : IsPossibleSale ν a b g p x) :
    ∀ s ∈ Ioc a b, p s = 0 := by
  have hatom := hf.nullSingletonClass
  have hpos := ((exists_payment_iff hf hg h.mem).1 ⟨x, h⟩).2
  let k : ℝ → ℝ := fun s => g s - sellerValue ν f 1 s
  have hk : Integrable k ν := hg.sub (integrable_sellerValue hf)
  obtain ⟨P, hP, hPp⟩ := h.antitoneOn.exists_antitone_extension
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (h.mem s hs).1⟩
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (h.mem s hs).2⟩
  -- Look at the qualities that are sold with a probability of at least `u`.
  let J (u : ℝ) : ℝ := ∫ s, {s | u ≤ P s}.indicator k s ∂ν
  have hJ (u : ℝ) : J u ≤ 0 ∧ ((∃ s ∈ Ioc a b, u ≤ P s) → J u < 0) := by
    by_cases hex : ∃ s ∈ Ioc a b, u ≤ P s
    · obtain ⟨s₀, hs₀, hu⟩ := hex
      let A : Set ℝ := {s | u ≤ P s} ∩ Icc a b
      have hA₀ : s₀ ∈ A := ⟨hu, hs₀.1.le, hs₀.2⟩
      have hbdd : BddAbove A := ⟨b, fun s hs => hs.2.2⟩
      have hT : sSup A ∈ Ioc a b :=
        ⟨hs₀.1.trans_le (le_csSup hbdd hA₀), csSup_le ⟨s₀, hA₀⟩ fun s hs => hs.2.2⟩
      have h₁ : J u = priceGain ν g (sSup A) := by
        rw [priceGain_eq hf hg ⟨hT.1.le, hT.2⟩]
        have h₂ : ∀ᵐ s ∂ν, s ≠ sSup A := compl_mem_ae_iff.2 (measure_singleton _)
        refine integral_congr_ae ?_
        filter_upwards [hf.ae_mem, h₂] with s hs hne
        have h₃ : u ≤ P s ↔ s ≤ sSup A := by
          refine ⟨fun h₄ => le_csSup hbdd ⟨h₄, hs⟩, fun h₄ => ?_⟩
          obtain ⟨z, hz, hsz⟩ := exists_lt_of_lt_csSup ⟨s₀, hA₀⟩ (lt_of_le_of_ne h₄ hne)
          exact hz.1.trans (hP hsz.le)
        simp only [indicator, mem_ofPred_eq, mem_Iic, h₃]
        rfl
      have h₂ := hprice _ hT
      rw [← h₁] at h₂
      exact ⟨h₂.le, fun _ => h₂⟩
    · refine ⟨le_of_eq (integral_eq_zero_of_ae ?_), fun h₁ => absurd h₁ hex⟩
      have h₂ : ∀ᵐ s ∂ν, s ≠ a := compl_mem_ae_iff.2 (measure_singleton a)
      filter_upwards [hf.ae_mem, h₂] with s hs hne
      refine indicator_of_notMem (fun h₃ => hex ⟨s, ⟨lt_of_le_of_ne hs.1 hne.symm, hs.2⟩, h₃⟩) _
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 ≤ P q.1} :=
    measurableSet_le measurable_snd (hP.measurable.comp measurable_fst)
  have hdouble : Integrable (uncurry fun s u : ℝ =>
      {q : ℝ × ℝ | q.2 ≤ P q.1}.indicator (fun q => k q.1) (s, u))
      (ν.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (hk.comp_fst _).indicator hset
  have hlayer : ∫ s, k s * p s ∂ν = ∫ u in Ioc (0 : ℝ) 1, J u := by
    have h₁ : ∫ s, k s * p s ∂ν = ∫ s, (∫ u in Ioc (0 : ℝ) 1,
        {q : ℝ × ℝ | q.2 ≤ P q.1}.indicator (fun q => k q.1) (s, u)) ∂ν := by
      refine integral_congr_ae (hf.ae_mem.mono fun s hs => ?_)
      change k s * p s = ∫ u in Ioc (0 : ℝ) 1, (Iic (P s)).indicator (fun _ => k s) u
      have h₂ := h.mem s hs
      rw [hPp hs] at h₂ ⊢
      rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right h₂.2,
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal h₂.1, mul_comm]
    rw [h₁, integral_integral_swap hdouble]
    rfl
  have hJint : IntegrableOn J (Ioc 0 1) := hdouble.integral_prod_right
  intro s₀ hs₀
  have hmem := h.mem s₀ ⟨hs₀.1.le, hs₀.2⟩
  by_contra hne
  have hp₀ : 0 < p s₀ := lt_of_le_of_ne hmem.1 (Ne.symm hne)
  have hneg : 0 < ∫ u in Ioc (0 : ℝ) 1, -J u := by
    refine (integral_pos_iff_support_of_nonneg (fun u => neg_nonneg.2 (hJ u).1) hJint.neg).2 ?_
    have h₁ : 0 < (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc 0 (p s₀)) := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.2 (Ioc_subset_Ioc_right hmem.2), Real.volume_Ioc]
      exact ENNReal.ofReal_pos.2 (by linarith)
    refine h₁.trans_le (measure_mono fun u hu => ne_of_gt (neg_pos.2 ((hJ u).2 ⟨s₀, hs₀, ?_⟩)))
    exact hu.2.trans_eq (hPp ⟨hs₀.1.le, hs₀.2⟩)
  rw [integral_neg, ← hlayer] at hneg
  linarith

/-- **When is some trade possible?** Some quality above the worst one can be sold with a positive
probability if and only if the buyer does not lose for some fixed price above the worst quality. -/
theorem exists_sale_iff (hf : HasPositiveDensity ν a b f) (hg : Integrable g ν) :
    (∃ p x, IsPossibleSale ν a b g p x ∧ ∃ s ∈ Ioc a b, p s ≠ 0) ↔
      ∃ t ∈ Ioc a b, 0 ≤ priceGain ν g t := by
  constructor
  · rintro ⟨p, x, h, s, hs, hne⟩
    by_contra! hprice
    exact hne (h.eq_zero hf hg hprice s hs)
  · rintro ⟨t, ht, hgain⟩
    exact ⟨_, _, isPossibleSale_price hgain, t, ht, by simp⟩

end

end GameTheoryLib
