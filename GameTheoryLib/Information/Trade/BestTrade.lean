module

public import GameTheoryLib.Information.Trade.SecondBest

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# The best possible trade exists

In `SecondBest`, a seller and a buyer trade if the value of the buyer is higher after a correction
of the size `α`. This rule is the best possible one if the mean gain for the virtual values is zero.
Here we show that there is such an `α` between zero and one.

The mean gain for the virtual values is a continuous function of `α`. For `α = 0`, the rule is
efficient. If both orders of the values are possible, then efficient trade is not possible, so the
mean gain is negative. For `α = 1`, the rule only uses pairs with a positive gain, and it is
positive (`integral_virtual_pos`).

## References

* `[ACD02]`, §2
-/

namespace GameTheoryLib

public section

open Filter Function MeasureTheory Set Topology

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ} {g : ℝ → ℝ}

omit [IsProbabilityMeasure ν] in
/-- A law with a density has no atoms. -/
theorem HasPositiveDensity.nullSingletonClass (hf : HasPositiveDensity ν a b g) :
    NullSingletonClass ν where
  measure_singleton x := by
    rw [hf.eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

omit [IsProbabilityMeasure ν] in
/-- Each interval of possible values has a positive probability. -/
theorem HasPositiveDensity.measure_Ioo_pos (hf : HasPositiveDensity ν a b g) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) : 0 < ν (Ioo x y) := by
  have hsub : Ioo x y ⊆ Icc a b := fun t ht => ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
  refine pos_iff_ne_zero.2 fun h₀ => ?_
  rw [hf.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub,
    setLIntegral_eq_zero_iff measurableSet_Ioo hf.measurable.ennreal_ofReal] at h₀
  have h₁ : volume (Ioo x y) = 0 := by
    have h₂ : ∀ᵐ t : ℝ, t ∉ Ioo x y := h₀.mono fun t h ht =>
      (ENNReal.ofReal_pos.2 (hf.pos t (hsub ht))).ne' (h ht)
    exact measure_eq_zero_iff_ae_notMem.2 h₂
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h₁
  linarith

/-- The own value has a finite mean. -/
private theorem integrable_id_of (hf : HasPositiveDensity ν a b g) :
    Integrable (fun t : ℝ => t) ν := by
  have h₂ : IntegrableOn (fun t : ℝ => t) (Icc a b) ν :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hf.ae_mem] at h₂

/-- If all buyers with values of at least `t` buy, then the mean virtual value is the revenue for
the price `t`. -/
theorem integral_buyerValue_Ici (hf : HasPositiveDensity ν a b g) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ v, (Ici t).indicator (buyerValue ν g 1) v ∂ν = t * ν.real (Ici t) := by
  have hint : IntegrableOn ((Ici t).indicator fun _ => (1 : ℝ)) (Icc a b) :=
    (integrableOn_const (by simp)).indicator measurableSet_Ici
  have h₁ := hf.integral_integral_left hint
  have h₂ : ∫ v, (∫ u in a..v, (Ici t).indicator (fun _ => (1 : ℝ)) u) ∂ν =
      ∫ v, (Ici t).indicator (fun v => v - t) v ∂ν := by
    refine integral_congr_ae (hf.ae_mem.mono fun v hv => ?_)
    beta_reduce
    rw [intervalIntegral.integral_of_le hv.1, setIntegral_indicator measurableSet_Ici,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    by_cases hvt : t ≤ v
    · have h₃ : volume (Ioc a v ∩ Ici t) = volume (Icc t v) := by
        refine measure_congr ?_
        have h₄ : ∀ᵐ x : ℝ, x ≠ a := compl_mem_ae_iff.2 (measure_singleton a)
        filter_upwards [h₄] with x hx
        refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
        exact lt_of_le_of_ne (ht.1.trans h.1) hx.symm
      rw [h₃, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hvt),
        indicator_of_mem (by exact hvt)]
    · have h₃ : Ioc a v ∩ Ici t = ∅ :=
        eq_empty_of_forall_notMem fun x hx => hvt (hx.2.trans hx.1.2)
      rw [h₃, measure_empty, ENNReal.toReal_zero, indicator_of_notMem (by exact hvt)]
  rw [h₂] at h₁
  have h₃ : Integrable ((Ici t).indicator fun v => v - t) ν :=
    ((integrable_id_of hf).sub (integrable_const t)).indicator measurableSet_Ici
  have h₄ : Integrable (fun v => (Ici t).indicator (fun _ => (1 : ℝ)) v * ν.real (Ici v) / g v)
      ν := by
    refine (hf.integrable_tails.1.indicator (measurableSet_Ici (a := t))).congr
      (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ Ici t <;> simp [hv]
  have h₅ : ∫ v, (Ici t).indicator (fun _ => t) v ∂ν = t * ν.real (Ici t) := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
  have h₆ : Integrable ((Ici t).indicator fun _ => t) ν :=
    (integrable_const t).indicator measurableSet_Ici
  have h₇ (v : ℝ) : (Ici t).indicator (buyerValue ν g 1) v = (Ici t).indicator (fun v => v - t) v -
      (Ici t).indicator (fun _ => (1 : ℝ)) v * ν.real (Ici v) / g v +
        (Ici t).indicator (fun _ => t) v := by
    by_cases hv : v ∈ Ici t
    · simp only [indicator_of_mem hv, buyerValue]
      ring
    · simp [hv]
  have h₈ : Integrable (fun v => (Ici t).indicator (fun v => v - t) v -
      (Ici t).indicator (fun _ => (1 : ℝ)) v * ν.real (Ici v) / g v) ν := h₃.sub h₄
  simp only [h₇]
  rw [integral_add h₈ h₆, integral_sub h₃ h₄, h₁, sub_self, zero_add, h₅]

/-- If all sellers with values of at most `t` sell, then the mean virtual value is what a buyer pays
for the price `t`. -/
theorem integral_sellerValue_Iic (hf : HasPositiveDensity ν a b g) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ v, (Iic t).indicator (sellerValue ν g 1) v ∂ν = t * ν.real (Iic t) := by
  have hint : IntegrableOn ((Iic t).indicator fun _ => (1 : ℝ)) (Icc a b) :=
    (integrableOn_const (by simp)).indicator measurableSet_Iic
  have h₁ := hf.integral_integral_right hint
  have h₂ : ∫ v, (∫ u in v..b, (Iic t).indicator (fun _ => (1 : ℝ)) u) ∂ν =
      ∫ v, (Iic t).indicator (fun v => t - v) v ∂ν := by
    refine integral_congr_ae (hf.ae_mem.mono fun v hv => ?_)
    beta_reduce
    rw [intervalIntegral.integral_of_le hv.2, setIntegral_indicator measurableSet_Iic,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Ioc_inter_Iic,
      min_eq_right ht.2, Real.volume_Ioc]
    by_cases hvt : v ≤ t
    · rw [ENNReal.toReal_ofReal (sub_nonneg.2 hvt), indicator_of_mem (by exact hvt)]
    · rw [ENNReal.ofReal_of_nonpos (by linarith [not_le.1 hvt]), ENNReal.toReal_zero,
        indicator_of_notMem (by exact hvt)]
  rw [h₂] at h₁
  have h₃ : Integrable ((Iic t).indicator fun v => t - v) ν :=
    ((integrable_const t).sub (integrable_id_of hf)).indicator measurableSet_Iic
  have h₄ : Integrable (fun v => (Iic t).indicator (fun _ => (1 : ℝ)) v * ν.real (Iic v) / g v)
      ν := by
    refine (hf.integrable_tails.2.indicator (measurableSet_Iic (a := t))).congr
      (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ Iic t <;> simp [hv]
  have h₅ : ∫ v, (Iic t).indicator (fun _ => t) v ∂ν = t * ν.real (Iic t) := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
  have h₆ : Integrable ((Iic t).indicator fun _ => t) ν :=
    (integrable_const t).indicator measurableSet_Iic
  have h₇ (v : ℝ) : (Iic t).indicator (sellerValue ν g 1) v = (Iic t).indicator (fun _ => t) v -
      ((Iic t).indicator (fun v => t - v) v -
        (Iic t).indicator (fun _ => (1 : ℝ)) v * ν.real (Iic v) / g v) := by
    by_cases hv : v ∈ Iic t
    · simp only [indicator_of_mem hv, sellerValue]
      ring
    · simp [hv]
  have h₈ : Integrable (fun v => (Iic t).indicator (fun v => t - v) v -
      (Iic t).indicator (fun _ => (1 : ℝ)) v * ν.real (Iic v) / g v) ν := h₃.sub h₄
  simp only [h₇]
  rw [integral_sub h₆ h₈, integral_sub h₃ h₄, h₁, sub_self, sub_zero, h₅]

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {lo hi : Fin 2 → ℝ}
  {f : Fin 2 → ℝ → ℝ}

/-- The gain for the virtual values. -/
private noncomputable def virtualGain (μ : Fin 2 → Measure ℝ) (f : Fin 2 → ℝ → ℝ) (w : Fin 2 → ℝ) :
    ℝ :=
  buyerValue (μ 1) (f 1) 1 (w 1) - sellerValue (μ 0) (f 0) 1 (w 0)

private theorem integrable_values (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i)) :
    Integrable (buyerValue (μ 1) (f 1) 1) (μ 1) ∧ Integrable (sellerValue (μ 0) (f 0) 1) (μ 0) :=
  ⟨(integrable_id_of (hf 1)).sub ((hf 1).integrable_tails.1.const_mul 1),
    (integrable_id_of (hf 0)).add ((hf 0).integrable_tails.2.const_mul 1)⟩

private theorem integrable_virtualGain
    (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i)) :
    Integrable (virtualGain μ f) (Measure.pi μ) :=
  ((measurePreserving_eval μ 1).integrable_comp_of_integrable (integrable_values hf).1).sub
    ((measurePreserving_eval μ 0).integrable_comp_of_integrable (integrable_values hf).2)

private theorem integrable_changed (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i))
    (α : ℝ) : Integrable (fun w => changedValueTrade μ f α w * virtualGain μ f w)
      (Measure.pi μ) := by
  refine (integrable_virtualGain hf).bdd_mul (c := 1) (isTradeRule_changedValueTrade (lo := lo)
    (hi := hi) (fun i => (hf i).measurable) α).measurable.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
  unfold changedValueTrade
  split_ifs <;> simp

/-- **With virtual values, some trade has a positive mean gain.** The highest value of the buyer is
higher than the lowest value of the seller. -/
theorem integral_virtual_pos (hle : lo ≤ hi)
    (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i)) (hgain : lo 0 < hi 1)
    (hlt : ∀ i, lo i < hi i) (hcross : lo 1 < hi 0) :
    0 < ∫ w, changedValueTrade μ f 1 w *
      (buyerValue (μ 1) (f 1) 1 (w 1) - sellerValue (μ 0) (f 0) 1 (w 0)) ∂Measure.pi μ := by
  -- Between two prices `x < y`, only low sellers and high buyers trade.
  obtain ⟨m, hm₁, hm₂⟩ := exists_between (show max (lo 0) (lo 1) < min (hi 0) (hi 1) from
    max_lt (lt_min (hlt 0) hgain) (lt_min hcross (hlt 1)))
  obtain ⟨y, hy₁, hy₂⟩ := exists_between hm₂
  rw [max_lt_iff] at hm₁
  rw [lt_min_iff] at hm₂ hy₂
  have hm : m ∈ Icc (lo 0) (hi 0) := ⟨hm₁.1.le, hm₂.1.le⟩
  have hy : y ∈ Icc (lo 1) (hi 1) := ⟨(hm₁.2.trans hy₁).le, hy₂.2.le⟩
  have hS : 0 < (μ 0).real (Iic m) :=
    ENNReal.toReal_pos (((hf 0).measure_Ioo_pos ⟨le_rfl, hle 0⟩ hm hm₁.1).trans_le
      (measure_mono fun t ht => ht.2.le)).ne' (measure_ne_top _ _)
  have hB : 0 < (μ 1).real (Ici y) :=
    ENNReal.toReal_pos (((hf 1).measure_Ioo_pos hy ⟨hle 1, le_rfl⟩ hy₂.2).trans_le
      (measure_mono fun t ht => ht.1.le)).ne' (measure_ne_top _ _)
  let S : ℝ → ℝ := (Iic m).indicator fun _ => 1
  let B : ℝ → ℝ := (Ici y).indicator fun _ => 1
  have hprod (F G : ℝ → ℝ) :
      ∫ w : Fin 2 → ℝ, F (w 0) * G (w 1) ∂Measure.pi μ = (∫ s, F s ∂μ 0) * ∫ b, G b ∂μ 1 := by
    have h₁ := integral_fintype_prod_eq_prod (μ := μ) (![F, G] : Fin 2 → ℝ → ℝ)
    simpa [Fin.prod_univ_two] using h₁
  have hone (s : Set ℝ) (hs : MeasurableSet s) (i : Fin 2) :
      ∫ t, s.indicator (fun _ => (1 : ℝ)) t ∂μ i = (μ i).real s := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  have hvalue : ∫ w : Fin 2 → ℝ, S (w 0) * B (w 1) * virtualGain μ f w ∂Measure.pi μ =
      (y - m) * ((μ 0).real (Iic m) * (μ 1).real (Ici y)) := by
    have h₁ (w : Fin 2 → ℝ) : S (w 0) * B (w 1) * virtualGain μ f w =
        S (w 0) * (Ici y).indicator (buyerValue (μ 1) (f 1) 1) (w 1) -
          (Iic m).indicator (sellerValue (μ 0) (f 0) 1) (w 0) * B (w 1) := by
      by_cases h₂ : w 0 ∈ Iic m <;> by_cases h₃ : w 1 ∈ Ici y <;>
        simp [S, B, virtualGain, indicator, h₂, h₃]
    have h₂ : Integrable (fun w : Fin 2 → ℝ =>
        S (w 0) * (Ici y).indicator (buyerValue (μ 1) (f 1) 1) (w 1)) (Measure.pi μ) := by
      refine (((measurePreserving_eval μ 1).integrable_comp_of_integrable
        ((integrable_values hf).1.indicator measurableSet_Ici)).bdd_mul (c := 1)
        ((measurable_const.indicator measurableSet_Iic).comp
          (measurable_pi_apply 0)).aestronglyMeasurable (ae_of_all _ fun w =>
          (norm_indicator_le_norm_self _ _).trans (by simp)))
    have h₃ : Integrable (fun w : Fin 2 → ℝ =>
        (Iic m).indicator (sellerValue (μ 0) (f 0) 1) (w 0) * B (w 1)) (Measure.pi μ) := by
      refine (((measurePreserving_eval μ 0).integrable_comp_of_integrable
        ((integrable_values hf).2.indicator measurableSet_Iic)).mul_bdd (c := 1)
        ((measurable_const.indicator measurableSet_Ici).comp
          (measurable_pi_apply 1)).aestronglyMeasurable (ae_of_all _ fun w =>
          (norm_indicator_le_norm_self _ _).trans (by simp)))
    simp only [h₁]
    rw [integral_sub h₂ h₃, hprod, hprod, integral_buyerValue_Ici (hf 1) hy,
      integral_sellerValue_Iic (hf 0) hm, hone _ measurableSet_Iic, hone _ measurableSet_Ici]
    ring
  have hpos : 0 < (y - m) * ((μ 0).real (Iic m) * (μ 1).real (Ici y)) :=
    mul_pos (sub_pos.2 hy₁) (mul_pos hS hB)
  rw [← hvalue] at hpos
  have hSB (w : Fin 2 → ℝ) : S (w 0) * B (w 1) ∈ Icc (0 : ℝ) 1 := by
    by_cases h₂ : w 0 ∈ Iic m <;> by_cases h₃ : w 1 ∈ Ici y <;> simp_all [S, B, indicator]
  have hSBm : Measurable fun w : Fin 2 → ℝ => S (w 0) * B (w 1) :=
    ((measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply 0)).mul
      ((measurable_const.indicator measurableSet_Ici).comp (measurable_pi_apply 1))
  refine hpos.trans_le (integral_mono ((integrable_virtualGain hf).bdd_mul (c := 1)
    hSBm.aestronglyMeasurable (ae_of_all _ fun w => ?_)) (integrable_changed hf 1) fun w => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (hSB w).1]
    exact (hSB w).2
  · change S (w 0) * B (w 1) * virtualGain μ f w ≤ changedValueTrade μ f 1 w * virtualGain μ f w
    unfold changedValueTrade
    split_ifs with h₁
    · exact mul_le_mul_of_nonneg_right (hSB w).2 (sub_nonneg.2 h₁.le)
    · rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hSB w).1 (sub_nonpos.2 (not_lt.1 h₁))

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The gain for the values with the correction `α` is a mixture of the two gains. -/
private theorem changed_sub (α : ℝ) (w : Fin 2 → ℝ) :
    buyerValue (μ 1) (f 1) α (w 1) - sellerValue (μ 0) (f 0) α (w 0) =
      (1 - α) * (w 1 - w 0) + α * virtualGain μ f w := by
  simp only [virtualGain, buyerValue, sellerValue]
  ring

/-- If the virtual value of the seller grows, then ties have probability zero for `α < 1`. -/
private theorem ae_ne (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i)) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hs : MonotoneOn (sellerValue (μ 0) (f 0) 1) (Icc (lo 0) (hi 0))) :
    ∀ᵐ w ∂Measure.pi μ,
      sellerValue (μ 0) (f 0) α (w 0) ≠ buyerValue (μ 1) (f 1) α (w 1) := by
  have hatom := (hf 0).nullSingletonClass
  have hS : Measurable (sellerValue (μ 0) (f 0) α) := by
    have h₀ : Measurable fun s => (μ 0).real (Iic s) :=
      Monotone.measurable fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)
    exact measurable_id.add ((h₀.div (hf 0).measurable).const_mul α)
  have hB : Measurable (buyerValue (μ 1) (f 1) α) := by
    have h₀ : Measurable fun s => (μ 1).real (Ici s) :=
      Antitone.measurable fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)
    exact measurable_id.sub ((h₀.div (hf 1).measurable).const_mul α)
  have hstrict : StrictMonoOn (sellerValue (μ 0) (f 0) α) (Icc (lo 0) (hi 0)) := by
    intro x hx y hy hxy
    have h₁ := mul_le_mul_of_nonneg_left (hs hx hy hxy.le) hα₀
    have h₂ := mul_lt_mul_of_pos_left hxy (sub_pos.2 hα₁)
    simp only [sellerValue] at h₁ ⊢
    linarith
  let T : Set (ℝ × ℝ) :=
    {p | sellerValue (μ 0) (f 0) α p.1 = buyerValue (μ 1) (f 1) α p.2}
  have hT : MeasurableSet T :=
    measurableSet_eq_fun (hS.comp measurable_fst) (hB.comp measurable_snd)
  have hnull : ((μ 0).prod (μ 1)) T = 0 := by
    rw [Measure.prod_apply_symm hT, lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)]
    have h₁ : ((fun x => (x, y)) ⁻¹' T ∩ Icc (lo 0) (hi 0)).Subsingleton := fun x hx z hz =>
      hstrict.injOn hx.2 hz.2 (hx.1.trans hz.1.symm)
    refine (measure_mono_null_ae ?_ (h₁.measure_zero _) : (μ 0) ((fun x => (x, y)) ⁻¹' T) = 0)
    exact (hf 0).ae_mem.mono fun x hx hxT => ⟨hxT, hx⟩
  have h₁ := (measurePreserving_piFinTwo μ).measure_preimage hT.nullMeasurableSet
  rw [hnull] at h₁
  exact ae_iff.2 (by simpa [T, preimage] using h₁)

/-- The mean gain for the virtual values changes continuously with `α`. -/
private theorem continuousOn_integral
    (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i))
    (hs : MonotoneOn (sellerValue (μ 0) (f 0) 1) (Icc (lo 0) (hi 0))) :
    ContinuousOn (fun α => ∫ w, changedValueTrade μ f α w * virtualGain μ f w ∂Measure.pi μ)
      (Icc 0 1) := by
  intro α hα
  refine continuousWithinAt_of_dominated (bound := fun w => |virtualGain μ f w|)
    (Eventually.of_forall fun β => (integrable_changed hf β).aestronglyMeasurable)
    (Eventually.of_forall fun β => ae_of_all _ fun w => ?_) (integrable_virtualGain hf).abs ?_
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    unfold changedValueTrade
    split_ifs <;> simp
  · have hcont (w : Fin 2 → ℝ) : Continuous fun β : ℝ =>
        (1 - β) * (w 1 - w 0) + β * virtualGain μ f w := by fun_prop
    have hrule (β : ℝ) (w : Fin 2 → ℝ) : changedValueTrade μ f β w =
        open Classical in
        if 0 < (1 - β) * (w 1 - w 0) + β * virtualGain μ f w then 1 else 0 := by
      rw [changedValueTrade, ← changed_sub]
      exact ite_congr (propext sub_pos.symm) (fun _ => rfl) fun _ => rfl
    have hloc (w : Fin 2 → ℝ) (hne : (1 - α) * (w 1 - w 0) + α * virtualGain μ f w ≠ 0) :
        ContinuousAt (fun β => changedValueTrade μ f β w * virtualGain μ f w) α := by
      have h₁ : (fun β => changedValueTrade μ f β w * virtualGain μ f w) =ᶠ[𝓝 α]
          fun _ => changedValueTrade μ f α w * virtualGain μ f w := by
        rcases hne.lt_or_gt with h₂ | h₂
        · filter_upwards [(hcont w).continuousAt.eventually_lt_const h₂] with β hβ
          rw [hrule, hrule, ite_eq_right (not_lt.2 hβ.le), ite_eq_right (not_lt.2 h₂.le)]
        · filter_upwards [(hcont w).continuousAt.eventually_const_lt h₂] with β hβ
          rw [hrule, hrule, ite_eq_left hβ, ite_eq_left h₂]
      exact continuousAt_const.congr h₁.symm
    rcases hα.2.lt_or_eq with hα₁ | rfl
    · filter_upwards [ae_ne hf hα.1 hα₁ hs] with w hw
      refine (hloc w ?_).continuousWithinAt
      rw [← changed_sub]
      exact sub_ne_zero.2 hw.symm
    · -- For `α = 1`, a tie means that the gain is zero.
      refine ae_of_all _ fun w => ?_
      by_cases h₁ : virtualGain μ f w = 0
      · simp only [h₁, mul_zero]
        exact continuousWithinAt_const
      · exact (hloc w (by simpa using h₁)).continuousWithinAt

/-- **The best possible trade exists.** Let the virtual values grow, and let both orders of the
values be possible. Then for some `α` between zero and one, it is possible that a seller and a buyer
trade if and only if the changed value of the buyer is higher, and no possible rule has a larger
mean gain.

Reference: Ausubel, Cramton & Deneckere (2002), §2, which refers to Myerson and Satterthwaite
(1983). There, the existence of such an `α` has no proof. -/
theorem exists_best_trade (hlt : ∀ i, lo i < hi i) (hgain : lo 0 < hi 1) (hcross : lo 1 < hi 0)
    (hf : ∀ i, HasPositiveDensity (μ i) (lo i) (hi i) (f i))
    (hs : MonotoneOn (sellerValue (μ 0) (f 0) 1) (Icc (lo 0) (hi 0)))
    (hb : MonotoneOn (buyerValue (μ 1) (f 1) 1) (Icc (lo 1) (hi 1))) :
    ∃ α ∈ Ioo (0 : ℝ) 1, IsPossibleTrade μ lo hi (changedValueTrade μ f α) ∧
      ∀ p, IsTradeRule lo hi p → IsPossibleTrade μ lo hi p →
        ∫ w, p w * (w 1 - w 0) ∂Measure.pi μ ≤
          ∫ w, changedValueTrade μ f α w * (w 1 - w 0) ∂Measure.pi μ := by
  have hle : lo ≤ hi := fun i => (hlt i).le
  have hval := areValuesBetween_of_hasPositiveDensity hle hf
  have hzero : ∫ w, changedValueTrade μ f 0 w * virtualGain μ f w ∂Measure.pi μ < 0 := by
    by_contra! hnonneg
    obtain ⟨m, hm⟩ := (isPossibleTrade_changedValueTrade_iff hle hf ⟨le_rfl, zero_le_one⟩ hs
      hb).2 hnonneg
    have h₁ : tradeAmounts (changedValueTrade μ f 0) = tradeIfHigher := by
      funext w
      simp only [tradeAmounts, changedValueTrade, sellerValue, buyerValue, zero_mul, add_zero,
        sub_zero, tradeIfHigher]
      split_ifs <;> simp
    rw [h₁] at hm
    have h₂ : IsEfficientTradePossible oneUnitTrades μ lo hi :=
      ⟨⟨tradeIfHigher, m⟩, isEfficientRule_tradeIfHigher, hm⟩
    rw [isEfficientTradePossible_oneUnit_iff hval hlt fun i x hx y hy hxy =>
      (hf i).measure_Ioo_pos hx hy hxy] at h₂
    exact h₂.elim hcross.not_ge hgain.not_ge
  obtain ⟨α, hα, hα'⟩ := intermediate_value_Ioo zero_le_one (continuousOn_integral hf hs)
    ⟨hzero, integral_virtual_pos hle hf hgain hlt hcross⟩
  refine ⟨α, hα, ?_, fun p hp hposs =>
    integral_gain_le_of_isPossibleTrade hle hf hα.1.le hα.2 hα' hp hposs⟩
  exact (isPossibleTrade_changedValueTrade_iff hle hf ⟨hα.1.le, hα.2.le⟩ hs hb).2 hα'.ge

end

end GameTheoryLib
