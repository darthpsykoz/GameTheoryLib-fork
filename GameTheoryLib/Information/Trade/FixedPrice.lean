module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GameTheoryLib.MathlibExtras.SmallIncrements
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Monotone.Extension
import Mathlib.Tactic.Linarith

/-!
# A seller cannot do better than one fixed price

A seller has a good without value to the seller. A buyer has the value `v` for the good, and only
the buyer knows `v`. The seller can offer lotteries, or a list of prices for different dates. No
such offer has a larger mean profit than the best fixed price.

- `IsPossibleOffer.integral_le`: this holds for each offer such that the buyer does not want to lie
  and wants to take part.
- `integral_discounted_price_le`: so it also holds if the seller fixes a list of prices in advance
  and the buyer waits for the best date.

There is no condition on the law of the value.

## References

* `[ACD02]`, §3.1.1, the result of Stokey, and of Riley and Zeckhauser
-/

namespace GameTheoryLib

@[expose] public section

open Function MeasureTheory Set

/-- A buyer with the value `v` gets the good with the probability `p v` and pays `x v`. The buyer
does not want to lie, and all types of the buyer want to take part. -/
structure IsPossibleOffer (a b : ℝ) (p x : ℝ → ℝ) : Prop where
  /-- The probabilities are correct. -/
  mem : ∀ v ∈ Icc a b, p v ∈ Icc (0 : ℝ) 1
  /-- The buyer does not want to lie. -/
  honest : ∀ v ∈ Icc a b, ∀ z ∈ Icc a b, v * p z - x z ≤ v * p v - x v
  /-- The buyer wants to take part. -/
  nonneg : ∀ v ∈ Icc a b, 0 ≤ v * p v - x v

variable {ν : Measure ℝ} {a b : ℝ} {p x : ℝ → ℝ}

/-- Buyers with higher values get the good more often. -/
theorem IsPossibleOffer.monotoneOn (h : IsPossibleOffer a b p x) : MonotoneOn p (Icc a b) := by
  intro v hv z hz hvz
  rcases hvz.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h₁ := h.honest v hv z hz
    have h₂ := h.honest z hz v hv
    have h₃ : 0 ≤ (z - v) * (p z - p v) := by linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h₃ (sub_pos.2 hlt))

/-- The payment is what the buyer would pay for the good, minus an integral and a constant. -/
theorem IsPossibleOffer.payment_eq (h : IsPossibleOffer a b p x) {v : ℝ} (hv : v ∈ Icc a b) :
    x v = v * p v - (∫ t in a..v, p t) - (a * p a - x a) := by
  have hp := h.monotoneOn
  have hint {y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) : IntervalIntegrable p volume y z :=
    (hp.mono (uIcc_subset_Icc hy hz)).intervalIntegrable
  have ha : a ∈ Icc a b := ⟨le_rfl, hv.1.trans hv.2⟩
  have hstep {y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
      (z - y) * p y ≤ (∫ t in a..z, p t) - ∫ t in a..y, p t := by
    rw [intervalIntegral.integral_interval_sub_left (hint ha hz) (hint ha hy)]
    rcases le_total y z with hyz | hyz
    · have h₂ := intervalIntegral.integral_mono_on hyz intervalIntegrable_const (hint hy hz)
        fun t ht => hp hy ⟨hy.1.trans ht.1, ht.2.trans hz.2⟩ ht.1
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h₂
    · have h₂ := intervalIntegral.integral_mono_on hyz (hint hz hy) intervalIntegrable_const
        fun t ht => hp ⟨hz.1.trans ht.1, ht.2.trans hy.2⟩ hy ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
      rw [intervalIntegral.integral_symm]
      linarith
  have key := MathlibExtras.eq_of_abs_sub_le_sub_mul_sub
    (D := fun v => v * p v - x v - ∫ t in a..v, p t) (F := p) hv.1
    fun y hy z hz hyz => by
      have hy' : y ∈ Icc a b := ⟨hy.1, hy.2.trans hv.2⟩
      have hz' : z ∈ Icc a b := ⟨hz.1, hz.2.trans hv.2⟩
      have h₁ := h.honest y hy' z hz'
      have h₂ := h.honest z hz' y hy'
      have h₃ := hstep hy' hz'
      have h₄ := hstep hz' hy'
      rw [abs_le]
      constructor <;> linarith
  simp only [intervalIntegral.integral_same] at key
  linarith

/-- The lowest value for which the good is sold with a probability of at least `u`. -/
private noncomputable def priceLevel (P : ℝ → ℝ) (a b u : ℝ) : ℝ :=
  sInf (insert b {v ∈ Icc a b | u ≤ P v})

private theorem priceLevel_mem (P : ℝ → ℝ) (hab : a ≤ b) (u : ℝ) :
    priceLevel P a b u ∈ Icc a b := by
  have h₁ : ∀ v ∈ insert b {v ∈ Icc a b | u ≤ P v}, a ≤ v := by
    rintro v (rfl | hv)
    · exact hab
    · exact hv.1.1
  exact ⟨le_csInf ⟨b, mem_insert _ _⟩ h₁, csInf_le ⟨a, h₁⟩ (mem_insert _ _)⟩

private theorem priceLevel_le {P : ℝ → ℝ} {u v : ℝ} (hv : v ∈ Icc a b) (hu : u ≤ P v) :
    priceLevel P a b u ≤ v := by
  refine csInf_le ⟨a, ?_⟩ (mem_insert_of_mem _ ⟨hv, hu⟩)
  rintro v (rfl | hv)
  · exact hv.1.trans hv.2
  · exact hv.1.1

private theorem le_of_priceLevel_lt {P : ℝ → ℝ} (hP : Monotone P) {u v : ℝ} (hv : v ∈ Icc a b)
    (hu : priceLevel P a b u < v) : u ≤ P v := by
  obtain ⟨z, hz, hzv⟩ := exists_lt_of_csInf_lt ⟨b, mem_insert _ _⟩ hu
  rcases hz with rfl | hz
  · exact absurd hv.2 hzv.not_ge
  · exact hz.2.trans (hP hzv.le)

private theorem monotone_priceLevel (P : ℝ → ℝ) (hab : a ≤ b) : Monotone (priceLevel P a b) := by
  intro u u' huu'
  refine csInf_le_csInf ⟨a, ?_⟩ ⟨b, mem_insert _ _⟩
    (insert_subset_insert fun v hv => ⟨hv.1, huu'.trans hv.2⟩)
  rintro v (rfl | hv)
  · exact hab
  · exact hv.1.1

/-- A payment is a mixture of fixed prices. -/
private theorem payment_eq_integral {P : ℝ → ℝ} (hP : Monotone P)
    (hmem : ∀ v ∈ Icc a b, P v ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Icc a b) :
    v * P v - ∫ t in a..v, P t =
      ∫ u in Ioc (0 : ℝ) 1, (if u ≤ P v then priceLevel P a b u else 0) := by
  have hlen (t : ℝ) (ht : t ∈ Icc a b) :
      ∫ u in Ioc (0 : ℝ) 1, (if u ≤ P t then (1 : ℝ) else 0) = P t := by
    change ∫ u in Ioc (0 : ℝ) 1, (Iic (P t)).indicator (fun _ => (1 : ℝ)) u = P t
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right (hmem t ht).2,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (hmem t ht).1]
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 ≤ P q.1} :=
    measurableSet_le measurable_snd (hP.measurable.comp measurable_fst)
  have hdouble : Integrable (uncurry fun t u : ℝ => if u ≤ P t then (1 : ℝ) else 0)
      ((volume.restrict (Ioc a v)).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (integrable_const (1 : ℝ)).indicator hset
  have h₁ : ∫ t in a..v, P t =
      ∫ u in Ioc (0 : ℝ) 1, (∫ t in Ioc a v, if u ≤ P t then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_of_le hv.1, ← integral_integral_swap hdouble]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      (hlen t ⟨ht.1.le, ht.2.trans hv.2⟩).symm
  have h₂ : Integrable (fun u => v * if u ≤ P v then (1 : ℝ) else 0)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul v
  have h₃ : v * P v = ∫ u in Ioc (0 : ℝ) 1, (v * if u ≤ P v then (1 : ℝ) else 0) := by
    rw [integral_const_mul, hlen v hv]
  have h₀ : Integrable (fun u => ∫ t in Ioc a v, if u ≤ P t then (1 : ℝ) else 0)
      (volume.restrict (Ioc (0 : ℝ) 1)) := hdouble.integral_prod_right
  rw [h₁, h₃, ← integral_sub h₂ h₀]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  beta_reduce
  have hab : a ≤ b := hv.1.trans hv.2
  have hT := priceLevel_mem P hab u
  split_ifs with hu
  · -- Up to a point, the values above the price level are the values with `u ≤ P t`.
    have h₄ : ∫ t in Ioc a v, (if u ≤ P t then (1 : ℝ) else 0) =
        ∫ t in Ioc a v, (Ioi (priceLevel P a b u)).indicator (fun _ => (1 : ℝ)) t := by
      have h₅ : ∀ᵐ t ∂volume.restrict (Ioc a v), t ≠ priceLevel P a b u :=
        compl_mem_ae_iff.2 (measure_singleton _)
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h₅] with t ht hne
      have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hv.2⟩
      refine ite_congr (propext ⟨fun h => ?_, le_of_priceLevel_lt hP ht'⟩) (fun _ => rfl)
        fun _ => rfl
      exact lt_of_le_of_ne (priceLevel_le ht' h) hne.symm
    rw [h₄, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hT.1,
      setIntegral_const, smul_eq_mul, mul_one, mul_one, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 (priceLevel_le hv hu)), sub_sub_cancel]
  · rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc fun t ht =>
      ite_eq_right fun h => hu (h.trans (hP ht.2))]
    simp

/-- **No offer is better than the best fixed price.** Let `R` be at least the mean profit for each
fixed price. Then `R` is at least the mean profit for each offer such that the buyer does not want
to lie and wants to take part.

Reference: Ausubel, Cramton & Deneckere (2002), §3.1.1, which refers to Stokey (1979) and to Riley
and Zeckhauser (1983). -/
theorem IsPossibleOffer.integral_le [IsProbabilityMeasure ν] (ha : 0 ≤ a)
    (hν : ∀ᵐ v ∂ν, v ∈ Icc a b) (h : IsPossibleOffer a b p x) {R : ℝ}
    (hR : ∀ t ∈ Icc a b, t * ν.real (Ici t) ≤ R) : ∫ v, x v ∂ν ≤ R := by
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := hν.exists
    exact ht.1.trans ht.2
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨P, hP, hPp⟩ := h.monotoneOn.exists_monotone_extension
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (h.mem s hs).1⟩
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (h.mem s hs).2⟩
  have hmem : ∀ v ∈ Icc a b, P v ∈ Icc (0 : ℝ) 1 := fun v hv => hPp hv ▸ h.mem v hv
  let G : ℝ → ℝ → ℝ := fun v u => if u ≤ P v then priceLevel P a b u else 0
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 ≤ P q.1} :=
    measurableSet_le measurable_snd (hP.measurable.comp measurable_fst)
  have hG : Integrable (uncurry G) (ν.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound (C := b) (Measurable.ite hset
      ((monotone_priceLevel P hab).measurable.comp measurable_snd)
      measurable_const).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    change ‖if q.2 ≤ P q.1 then priceLevel P a b q.2 else 0‖ ≤ b
    have hT := priceLevel_mem P hab q.2
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (ha.trans hT.1)]
      exact hT.2
    · simpa using ha.trans hab
  have hx : ∀ᵐ v ∂ν, x v = (∫ u in Ioc (0 : ℝ) 1, G v u) - (a * p a - x a) := by
    refine hν.mono fun v hv => ?_
    rw [← payment_eq_integral hP hmem hv, h.payment_eq hv, hPp hv]
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    exact hPp (uIcc_subset_Icc ha' hv ht)
  have hprice (u : ℝ) : ∫ v, G v u ∂ν ≤ R := by
    have hT := priceLevel_mem P hab u
    refine le_trans ?_ (hR _ hT)
    have h₁ : ∫ v, (Ici (priceLevel P a b u)).indicator (fun _ => priceLevel P a b u) v ∂ν =
        priceLevel P a b u * ν.real (Ici (priceLevel P a b u)) := by
      rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h₁]
    refine integral_mono_of_nonneg (ae_of_all _ fun v => ?_)
      ((integrable_const _).indicator measurableSet_Ici) (hν.mono fun v hv => ?_)
    · change 0 ≤ if u ≤ P v then priceLevel P a b u else 0
      split_ifs
      · exact ha.trans hT.1
      · exact le_rfl
    · change (if u ≤ P v then priceLevel P a b u else 0) ≤ _
      split_ifs with hu
      · rw [indicator_of_mem (priceLevel_le hv hu)]
      · exact indicator_nonneg (fun _ _ => ha.trans hT.1) v
  have h₀ : Integrable (fun v => ∫ u in Ioc (0 : ℝ) 1, G v u) ν := hG.integral_prod_left
  rw [integral_congr_ae hx, integral_sub h₀ (integrable_const _),
    integral_integral_swap hG, integral_const, probReal_univ, one_smul]
  have h₁ : ∫ u in Ioc (0 : ℝ) 1, (∫ v, G v u ∂ν) ≤ ∫ _ in Ioc (0 : ℝ) 1, R :=
    integral_mono hG.integral_prod_right (integrable_const R) hprice
  have h₂ : ∫ _ in Ioc (0 : ℝ) 1, R = R := by simp
  linarith [h.nonneg a ha']

/-! ### A list of prices -/

/-- What one unit of money at the date `n` is worth today. The date `none` means never. -/
def dateValue (δ : ℝ) : Option ℕ → ℝ
  | none => 0
  | some n => δ ^ n

/-- The price at the date `n`. Who never buys pays nothing. -/
def datePrice (q : ℕ → ℝ) : Option ℕ → ℝ
  | none => 0
  | some n => q n

/-- **Lower prices at later dates do not help the seller.** The seller fixes a price for each date
in advance. Each type `v` of the buyer selects the best date `τ v`. Then the mean discounted profit
is at most the best mean profit for one fixed price.

Reference: Ausubel, Cramton & Deneckere (2002), §3.1.1, which refers to Stokey (1979). -/
theorem integral_discounted_price_le [IsProbabilityMeasure ν] (ha : 0 ≤ a)
    (hν : ∀ᵐ v ∂ν, v ∈ Icc a b) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (q : ℕ → ℝ) (τ : ℝ → Option ℕ)
    (hτ : ∀ v ∈ Icc a b, ∀ m,
      dateValue δ m * (v - datePrice q m) ≤ dateValue δ (τ v) * (v - datePrice q (τ v)))
    {R : ℝ} (hR : ∀ t ∈ Icc a b, t * ν.real (Ici t) ≤ R) :
    ∫ v, dateValue δ (τ v) * datePrice q (τ v) ∂ν ≤ R := by
  refine IsPossibleOffer.integral_le (p := fun v => dateValue δ (τ v)) ha hν
    ⟨fun v _ => ?_, fun v hv z _ => ?_, fun v hv => ?_⟩ hR
  · cases τ v with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some n => exact ⟨pow_nonneg hδ.1 n, pow_le_one₀ hδ.1 hδ.2⟩
  · linarith [hτ v hv (τ z)]
  · have h₁ := hτ v hv none
    have h₂ : dateValue δ none = 0 := rfl
    rw [h₂, zero_mul] at h₁
    linarith

end

end GameTheoryLib
