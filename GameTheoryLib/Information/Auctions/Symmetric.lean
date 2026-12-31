module

public import GameTheoryLib.Information.Auctions.Winning
public import Mathlib.MeasureTheory.Integral.Average

import GameTheoryLib.Information.Auctions.RevenueEquivalence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibria of the first-price, second-price and all-pay auctions

All buyers draw their values from the same law `μ`. Let `Y` be the highest value of the other
buyers. This file finds an equilibrium of each auction.

* First price: a buyer with value `v` bids the mean of `Y`, given that `Y` is at most `v`.
* All pay: she bids the integral of `Y` over the event that `Y` is at most `v`.
* Second price: she bids `v`. Here the laws can differ between buyers.

The first two are the only equilibria in which all buyers use the same strictly increasing strategy.
All three auctions give the same revenue.

## Notes

The source assumes a positive density. Here `μ` has no atoms and gives positive weight to every
interval of possible values. The source proves only uniqueness for the all-pay auction.

## References

* `[MSZ20]`, §12.5.2 and §12.5.3
-/

namespace GameTheoryLib.SealedBidAuction

public section

open Function MeasureTheory Set

variable {N : Type*} [Fintype N] {win : (N → ℝ) → N → ℝ} {μ : N → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {V : Set ℝ} {b : ℝ → ℝ} {i : N}
  [Nontrivial N] [∀ i, NullSingletonClass (μ i)] [DecidableEq N]

/-! ### The payoffs -/

private theorem interimPayoff_firstPrice (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (v x : ℝ) :
    (firstPrice win).interimPayoff μ (fun _ => b) i v x =
      (v - x) * (rivalLaw μ i).real {y | y ∈ V ∧ b y < x} := by
  rw [← (integrable_win hwin h hb x).2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [firstPrice_win, firstPrice_pay, update_self]
  ring

private theorem interimPayoff_allPay (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (v x : ℝ) :
    (allPay win).interimPayoff μ (fun _ => b) i v x =
      v * (rivalLaw μ i).real {y | y ∈ V ∧ b y < x} - x := by
  obtain ⟨h₁, h₂⟩ := integrable_win (i := i) hwin h hb x
  simp only [interimPayoff, allPay_win, allPay_pay, update_self]
  rw [integral_sub (h₁.const_mul v) (integrable_const x), integral_const_mul, h₂, integral_const]
  simp

/-! ### The equilibria -/

private theorem integrable_win_mul (hwin : IsHighestBidRule win)
    (h : IsValueSpace μ V) (x : ℝ) :
    Integrable (fun w => win (update w i x) i * rivalMax i w) (Measure.pi μ) := by
  have hm : MeasurableSet (rivalMax i ⁻¹' {y | y ∈ V ∧ y < x} : Set (N → ℝ)) :=
    measurable_rivalMax i (h.ordConnected.measurableSet.inter measurableSet_Iio)
  have hg : Integrable ((rivalMax i ⁻¹' {y | y ∈ V ∧ y < x}).indicator (rivalMax i))
      (Measure.pi μ) := by
    refine .of_bound ((measurable_rivalMax i).indicator hm).aestronglyMeasurable |x|
      (.of_forall fun w => ?_)
    by_cases hw : w ∈ rivalMax i ⁻¹' {y | y ∈ V ∧ y < x}
    · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ hw.1)]
      exact hw.2.le.trans (le_abs_self x)
    · rw [indicator_of_notMem hw, norm_zero]
      exact abs_nonneg x
  refine hg.congr ?_
  filter_upwards [ae_win (b := id) (i := i) hwin h strictMonoOn_id x] with w hw
  simp only [id_eq] at hw
  rw [hw]
  by_cases hw' : w ∈ rivalMax i ⁻¹' {y | y ∈ V ∧ y < x}
  · rw [indicator_of_mem hw', indicator_of_mem hw', Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hw', indicator_of_notMem hw', zero_mul]

/-- **Second-price auctions.** All buyers bid their values. The laws can differ between buyers.

Reference: `[MSZ20]`, Theorem 12.9 and Corollary 12.20. For the stronger statement that this bid is
weakly dominant, see `Auction.SecondPrice.valuation_is_dominant` in EconCSLib. -/
theorem isEquilibrium_secondPrice (hwin : IsHighestBidRule win) (h : IsValueSpace μ V) :
    (secondPrice win).IsEquilibrium μ V fun _ v => v := by
  refine fun i v hv => ⟨h.nonneg v hv, fun x hx => ?_⟩
  have hint (x : ℝ) : Integrable (fun w => v * win (update w i x) i -
      win (update w i x) i * rivalMax i (update w i x)) (Measure.pi μ) := by
    simp only [rivalMax_update]
    exact ((integrable_win (b := id) (i := i) hwin h strictMonoOn_id x).1.const_mul v).sub
      (integrable_win_mul hwin h x)
  refine integral_mono (hint x) (hint v) fun w => ?_
  simp only [secondPrice_win, secondPrice_pay, rivalMax_update]
  rcases lt_trichotomy (rivalMax i w) v with hlt | heq | hlt
  · have : win (update w i v) i = 1 := hwin.eq_one _ _ fun j hj => by
      simpa [hj] using (rivalMax_lt_iff.1 hlt) j hj
    rw [this]
    nlinarith [hwin.le_one (update w i x) i]
  · rw [heq]; linarith
  · obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
    have : win (update w i v) i = 0 := hwin.eq_zero _ _ j (by simpa [hj, he] using hlt)
    rw [this]
    nlinarith [hwin.nonneg (update w i x) i]

/-- The mean of the highest value of the others, given that it is at most `v`.

Reference: `[MSZ20]`, equation (12.24). -/
@[expose]
noncomputable def firstPriceBid (μ : N → Measure ℝ) (i : N) (v : ℝ) : ℝ :=
  ⨍ y in Iic v, y ∂rivalLaw μ i

/-- The integral of the highest value of the others over the event that it is at most `v`.

Reference: `[MSZ20]`, equation (12.60). -/
@[expose]
noncomputable def allPayBid (μ : N → Measure ℝ) (i : N) (v : ℝ) : ℝ :=
  ∫ y in Iic v, y ∂rivalLaw μ i

omit [DecidableEq N] [Nontrivial N] [∀ i, NullSingletonClass (μ i)] in
/-- The bid in an all-pay auction is the bid in a first-price auction times the probability to win.

Reference: `[MSZ20]`, equation (12.60). -/
theorem measureReal_mul_firstPriceBid (i : N) (v : ℝ) :
    (rivalLaw μ i).real (Iic v) * firstPriceBid μ i v = allPayBid μ i v := by
  rw [firstPriceBid, allPayBid, setAverage_eq, smul_eq_mul]
  rcases eq_or_ne ((rivalLaw μ i).real (Iic v)) 0 with h0 | h0
  · have : (rivalLaw μ i).restrict (Iic v) = 0 :=
      Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff).1 h0)
    simp [this]
  · field_simp

section Symmetric

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [DecidableEq N] in
private theorem mul_lt_allPayBid (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : x < y) :
    x * ((rivalLaw (fun _ : N => μ) i).real (Iic y) - (rivalLaw (fun _ : N => μ) i).real (Iic x)) <
      allPayBid (fun _ => μ) i y - allPayBid (fun _ => μ) i x := by
  obtain ⟨m, hxm, hmy⟩ := exists_between hxy
  have hm : m ∈ V := h.ordConnected.out hx hy ⟨hxm.le, hmy.le⟩
  have h₁ := (h.mul_sub_le_integral (i := i) hxm.le).1
  have h₂ := (h.mul_sub_le_integral (i := i) hmy.le).1
  have h₃ := rivalLaw_real_Iic_lt (i := i) hpos hm hy hmy
  simp only [allPayBid]
  nlinarith

omit [DecidableEq N] in
/-- Higher values bid more in the all-pay auction. -/
theorem strictMonoOn_allPayBid (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (i : N) :
    StrictMonoOn (allPayBid (fun _ => μ) i) V := fun x hx y hy hxy => by
  have h₁ := mul_lt_allPayBid (i := i) h hpos hx hy hxy
  have h₂ := rivalLaw_real_Iic_lt (i := i) hpos hx hy hxy
  nlinarith [h.nonneg x hx]

omit [DecidableEq N] in
/-- Nobody bids above the own value in the first-price auction. -/
theorem firstPriceBid_le {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (h : IsValueSpace μ V) {v : ℝ} (hv : v ∈ V) (i : N) : firstPriceBid μ i v ≤ v := by
  rcases (measureReal_nonneg (μ := rivalLaw μ i) (s := Iic v)).eq_or_lt with h0 | h0
  · rw [firstPriceBid, setAverage_eq, ← h0]
    simpa using h.nonneg v hv
  · have h₁ := mul_sub_integral_nonneg (i := i) h hv
    have h₂ := measureReal_mul_firstPriceBid (μ := μ) i v
    rw [allPayBid] at h₂
    nlinarith

omit [DecidableEq N] in
/-- Higher values bid more in the first-price auction.

Reference: `[MSZ20]`, step 1 in the proof of Theorem 12.19. -/
theorem strictMonoOn_firstPriceBid (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (i : N) :
    StrictMonoOn (firstPriceBid (fun _ => μ) i) V := fun x hx y hy hxy => by
  have h₁ := mul_lt_allPayBid (i := i) h hpos hx hy hxy
  have h₂ := rivalLaw_real_Iic_lt (i := i) hpos hx hy hxy
  have h₃ := firstPriceBid_le h hx i
  rw [← measureReal_mul_firstPriceBid, ← measureReal_mul_firstPriceBid] at h₁
  have h₄ : 0 ≤ (rivalLaw (fun _ : N => μ) i).real (Iic x) := measureReal_nonneg
  by_contra! hle
  nlinarith

variable [NullSingletonClass μ]

/-- **First-price auctions.** All buyers draw their values from the same law. In an equilibrium, a
buyer with value `v` bids the mean of the highest value of the others, given that it is at most `v`.

Reference: `[MSZ20]`, Theorem 12.19. -/
theorem isEquilibrium_firstPrice (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) :
    (firstPrice win).IsEquilibrium (fun _ => μ) V (firstPriceBid fun _ => μ) := by
  intro i v hv
  have hβ : (firstPriceBid fun _ : N => μ) = fun _ => firstPriceBid (fun _ => μ) i :=
    funext₂ fun j v => by simp only [firstPriceBid, rivalLaw_const_eq μ j i]
  have hb := strictMonoOn_firstPriceBid h hpos i
  have hF (a : ℝ) := measureReal_mul_firstPriceBid (μ := fun _ : N => μ) i a
  rw [hβ]
  set b := firstPriceBid (fun _ : N => μ) i
  set ν := rivalLaw (fun _ : N => μ) i
  have hb0 : 0 ≤ b v := by
    have : b 0 = 0 := by
      have h0 := integral_Iic_zero (i := i) h
      simp only [b, firstPriceBid, setAverage_eq, h0, smul_zero]
    exact this ▸ hb.monotoneOn h.zero_mem hv (h.nonneg v hv)
  refine ⟨hb0, fun x hx => ?_⟩
  rw [interimPayoff_firstPrice hwin h hb, interimPayoff_firstPrice hwin h hb, real_setOf_lt h hb hv]
  have hW : (v - b v) * ν.real (Iic v) = v * ν.real (Iic v) - allPayBid (fun _ => μ) i v := by
    rw [← hF v]; ring
  have hW0 := mul_sub_integral_nonneg (i := i) h hv
  rw [hW]
  rcases le_or_gt v x with hvx | hxv
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg).trans hW0
  · rw [← le_div_iff₀' (by linarith)]
    refine real_lower_le h.ordConnected hb.monotoneOn (div_nonneg hW0 (by linarith))
      fun a _ hax => ?_
    rw [le_div_iff₀' (by linarith)]
    refine le_trans ?_ (mul_sub_integral_le h v a)
    have := hF a
    rw [allPayBid] at this
    rw [← this]
    nlinarith [measureReal_nonneg (μ := ν) (s := Iic a)]

/-- **All-pay auctions.** All buyers draw their values from the same law. In an equilibrium, a buyer
with value `v` bids the integral of the highest value of the others over the event that it is at
most `v`.

Reference: `[MSZ20]`, Theorem 12.26, which shows that no other strategy is possible. -/
theorem isEquilibrium_allPay (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) :
    (allPay win).IsEquilibrium (fun _ => μ) V (allPayBid fun _ => μ) := by
  intro i v hv
  have hβ : (allPayBid fun _ : N => μ) = fun _ => allPayBid (fun _ => μ) i :=
    funext₂ fun j v => by simp only [allPayBid, rivalLaw_const_eq μ j i]
  have hb := strictMonoOn_allPayBid h hpos i
  rw [hβ]
  set b := allPayBid (fun _ : N => μ) i with hbdef
  have hb0 : 0 ≤ b v :=
    (integral_Iic_zero (i := i) h).ge.trans (hb.monotoneOn h.zero_mem hv (h.nonneg v hv))
  refine ⟨hb0, fun x hx => ?_⟩
  rw [interimPayoff_allPay hwin h hb, interimPayoff_allPay hwin h hb, real_setOf_lt h hb hv]
  have hW0 := mul_sub_integral_nonneg (i := i) h hv
  rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
  · have := integral_Iic_zero (i := i) h
    simp only [hbdef, allPayBid, this]
    linarith
  · rw [sub_le_iff_le_add, ← le_div_iff₀' hv0]
    refine real_lower_le h.ordConnected hb.monotoneOn ?_ fun a _ hax => ?_
    · exact div_nonneg (add_nonneg hW0 hx) hv0.le
    · rw [le_div_iff₀' hv0]
      have := mul_sub_integral_le (i := i) h v a
      simp only [hbdef, allPayBid] at hax ⊢
      linarith

/-! ### Uniqueness -/

/-- The expected payment in a first-price auction is the bid times the probability to win. -/
theorem expectedPayment_firstPrice {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (i : N) {v : ℝ} (hv : v ∈ V) :
    Integrable (fun w => (firstPrice win).pay (update (fun j => b (w j)) i (b v)) i)
        (Measure.pi μ) ∧
      (firstPrice win).expectedPayment μ (fun _ => b) i v =
        (rivalLaw μ i).real (Iic v) * b v := by
  obtain ⟨h₁, h₂⟩ := integrable_win (i := i) hwin h hb (b v)
  simp only [expectedPayment, firstPrice_pay, update_self]
  exact ⟨h₁.mul_const _, by rw [integral_mul_const, h₂, real_setOf_lt h hb hv]⟩

/-- **Uniqueness in first-price auctions.** All buyers draw their values from the same law and use
the same strictly increasing strategy. In an equilibrium, this strategy is `firstPriceBid`.

Reference: `[MSZ20]`, Theorem 12.25. The source also assumes that a buyer with value zero bids zero.
This follows from the other assumptions. -/
theorem IsEquilibrium.eq_firstPriceBid (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hb : StrictMonoOn b V) (heq : (firstPrice win).IsEquilibrium (fun _ => μ) V fun _ => b)
    (i : N) {v : ℝ} (hv : v ∈ V) : b v = firstPriceBid (fun _ => μ) i v := by
  set ν := rivalLaw (fun _ : N => μ) i
  have hF {x : ℝ} (hx : x ∈ V) (hx0 : 0 < x) : 0 < ν.real (Iic x) :=
    measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt (i := i) hpos h.zero_mem hx hx0)
  -- nobody bids above a positive value, so a buyer with value zero bids zero
  have hle {x : ℝ} (hx : x ∈ V) (hx0 : 0 < x) : b x ≤ x := by
    have := (heq i x hx).2 0 le_rfl
    rw [interimPayoff_firstPrice hwin h hb, interimPayoff_firstPrice hwin h hb,
      real_setOf_lt h hb hx] at this
    have hempty : {y | y ∈ V ∧ b y < 0} = (∅ : Set ℝ) :=
      eq_empty_of_forall_notMem fun y hy => hy.2.not_ge (heq i y hy.1).1
    rw [hempty, measureReal_empty, mul_zero] at this
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this (hF hx hx0))
  have hb0 : b 0 = 0 := bid_zero_eq_zero i h hb (heq i 0 h.zero_mem).1 fun _ => hle
  rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
  · rw [hb0, firstPriceBid, setAverage_eq, integral_Iic_zero h, smul_zero]
  · have key := heq.expectedPayment_eq h (isEfficient_of_strictMonoOn hwin hb) i
      (fun z hz => (expectedPayment_firstPrice hwin h hb i hz).1) hv
    rw [(expectedPayment_firstPrice hwin h hb i hv).2,
      (expectedPayment_firstPrice hwin h hb i h.zero_mem).2, hb0, mul_zero, zero_add] at key
    refine mul_left_cancel₀ (hF hv hv0).ne' (key.trans ?_)
    exact (measureReal_mul_firstPriceBid (μ := fun _ : N => μ) i v).symm

/-- **Uniqueness in all-pay auctions.** In an equilibrium in which all buyers use the same strictly
increasing strategy, this strategy is `allPayBid`.

Reference: `[MSZ20]`, Theorem 12.26. The source also assumes that a buyer with value zero bids zero.
This follows from the other assumptions. -/
theorem IsEquilibrium.eq_allPayBid {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (heq : (allPay win).IsEquilibrium μ V fun _ => b) (i : N) {v : ℝ}
    (hv : v ∈ V) : b v = allPayBid μ i v := by
  have hpay (z : ℝ) : (allPay win).expectedPayment μ (fun _ => b) i z = b z := by
    simp [expectedPayment]
  have hb0 : b 0 = 0 := by
    refine le_antisymm ?_ (heq i 0 h.zero_mem).1
    have := (heq i 0 h.zero_mem).2 0 le_rfl
    rw [interimPayoff_allPay hwin h hb, interimPayoff_allPay hwin h hb] at this
    linarith
  have key := heq.expectedPayment_eq h (isEfficient_of_strictMonoOn hwin hb) i
    (fun z _ => by simp) hv
  rwa [hpay, hpay, hb0, zero_add] at key

/-! ### The revenue -/

omit [DecidableEq N] in
/-- The revenue of the second-price auction when all buyers bid their values. The laws can differ.

Reference: `[MSZ20]`, Corollaries 12.22 and 12.24. -/
theorem revenue_secondPrice {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hint : ∀ i, Integrable (fun v => v) (μ i)) :
    (secondPrice win).revenue μ (fun _ v => v) = ∑ i, ∫ v, allPayBid μ i v ∂μ i := by
  classical
  refine (isEquilibrium_secondPrice hwin h).revenue_eq h
    (isEfficient_of_strictMonoOn hwin strictMonoOn_id) (fun i => ?_) (fun i z _ => ?_) fun i => ?_
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [h.ae_pi] with w hw
    obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
    simp only [secondPrice_pay, rivalMax_update, Pi.zero_apply]
    rcases (h.nonneg _ (hw j)).eq_or_lt with h0 | h0
    · rw [← he, ← h0, mul_zero]
    · rw [hwin.eq_zero _ i j (by simpa [hj] using h0), zero_mul]
  · simpa using integrable_win_mul (i := i) hwin h z
  · refine integrable_win_mul_of_le (b := id) (i := i) hwin h strictMonoOn_id (hint i)
      (measurable_rivalMax i).aestronglyMeasurable fun w hw hlt => ?_
    obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
    rw [abs_of_nonneg (he ▸ h.nonneg _ (hw j))]
    exact hlt.le

omit [DecidableEq N] [NullSingletonClass μ] in
private theorem bid_bounds (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (i : N) {v : ℝ} (hv : v ∈ V) :
    0 ≤ firstPriceBid (fun _ => μ) i v ∧ 0 ≤ allPayBid (fun _ => μ) i v ∧
      allPayBid (fun _ => μ) i v ≤ v := by
  have h0 : firstPriceBid (fun _ => μ) i 0 = 0 := by
    rw [firstPriceBid, setAverage_eq, integral_Iic_zero h, smul_zero]
  have h₁ : 0 ≤ firstPriceBid (fun _ => μ) i v :=
    h0.ge.trans ((strictMonoOn_firstPriceBid h hpos i).monotoneOn h.zero_mem hv (h.nonneg v hv))
  refine ⟨h₁, ?_, ?_⟩ <;> rw [← measureReal_mul_firstPriceBid]
  · exact mul_nonneg measureReal_nonneg h₁
  · exact (mul_le_of_le_one_left h₁ measureReal_le_one).trans (firstPriceBid_le h hv i)

omit [DecidableEq N] in
/-- The revenue of a first-price auction in which all buyers use the same strictly increasing
strategy `b` and nobody bids above the own value. -/
theorem revenue_firstPrice_eq_sum {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (hle : ∀ v ∈ V, 0 ≤ b v ∧ b v ≤ v)
    (hint : ∀ i, Integrable (fun v => v) (μ i)) :
    (firstPrice win).revenue μ (fun _ => b) =
      ∑ i, ∫ v, (rivalLaw μ i).real (Iic v) * b v ∂μ i := by
  classical
  refine (revenue_eq_sum_integral fun i => ?_).trans
    (Finset.sum_congr rfl fun i _ => integral_congr_ae ?_)
  · refine integrable_win_mul_of_le (i := i) hwin h hb (hint i)
      (integrable_bid (i := i) h hb.monotoneOn (hint i) hle).aestronglyMeasurable fun w hw _ => ?_
    rw [abs_of_nonneg (hle _ (hw i)).1]
    exact (hle _ (hw i)).2
  · filter_upwards [h.ae_mem i] with v hv
    exact (expectedPayment_firstPrice hwin h hb i hv).2

omit [DecidableEq N] in
/-- The revenue of the first-price auction in equilibrium.

Reference: `[MSZ20]`, Corollaries 12.22 and 12.24. -/
theorem revenue_firstPrice (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hint : Integrable (fun v => v) μ) :
    (firstPrice win).revenue (fun _ => μ) (firstPriceBid fun _ => μ) =
      ∑ i, ∫ v, allPayBid (fun _ : N => μ) i v ∂μ := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty N)
  have hβ : (firstPriceBid fun _ : N => μ) = fun _ => firstPriceBid (fun _ => μ) i₀ :=
    funext₂ fun j v => by simp only [firstPriceBid, rivalLaw_const_eq μ j i₀]
  have hb := strictMonoOn_firstPriceBid h hpos i₀
  rw [hβ, revenue_firstPrice_eq_sum hwin h hb
    (fun v hv => ⟨(bid_bounds h hpos i₀ hv).1, firstPriceBid_le h hv i₀⟩) fun _ => hint]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun v => ?_)
  have : firstPriceBid (fun _ : N => μ) i₀ v = firstPriceBid (fun _ => μ) i v := by
    simp only [firstPriceBid, rivalLaw_const_eq μ i₀ i]
  simp only [this, measureReal_mul_firstPriceBid]

omit [DecidableEq N] [NullSingletonClass μ] in
/-- The revenue of the all-pay auction in equilibrium.

Reference: `[MSZ20]`, Corollary 12.24. -/
theorem revenue_allPay (win : (N → ℝ) → N → ℝ)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hint : Integrable (fun v => v) μ) :
    (allPay win).revenue (fun _ => μ) (allPayBid fun _ => μ) =
      ∑ i, ∫ v, allPayBid (fun _ : N => μ) i v ∂μ := by
  classical
  refine (revenue_eq_sum_integral fun i => ?_).trans ?_
  · exact integrable_bid (i := i) h (strictMonoOn_allPayBid h hpos i).monotoneOn hint
      fun v hv => (bid_bounds h hpos i hv).2
  · simp [expectedPayment]

omit [DecidableEq N] in
/-- **The three auctions give the same revenue.** All buyers draw their values from the same law and
play the equilibria above.

Reference: `[MSZ20]`, Corollary 12.24. -/
theorem revenue_firstPrice_eq (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hint : Integrable (fun v => v) μ) :
    (firstPrice win).revenue (fun _ => μ) (firstPriceBid fun _ => μ) =
        (secondPrice win).revenue (fun _ => μ) (fun _ v => v) ∧
      (firstPrice win).revenue (fun _ => μ) (firstPriceBid fun _ => μ) =
        (allPay win).revenue (fun _ => μ) (allPayBid fun _ => μ) := by
  rw [revenue_firstPrice hwin h hpos hint, revenue_secondPrice hwin h fun _ => hint,
    revenue_allPay win h hpos hint]
  exact ⟨rfl, rfl⟩

end Symmetric

end

end GameTheoryLib.SealedBidAuction
