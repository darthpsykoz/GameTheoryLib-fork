module

public import GameTheoryLib.Information.Auctions.Winning
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GameTheoryLib.Information.Auctions.RevenueEquivalence
import GameTheoryLib.MathlibExtras.SmallIncrements
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auctions with a reserve price

The seller sets a reserve price `ρ`. A bid below `ρ` is invalid and never wins. In a first-price
auction the winner still pays her own bid. In a second-price auction she pays the highest bid of the
others or `ρ`, whichever is higher.

Let `Y` be the highest value of the other buyers. A buyer with a value `v ≥ ρ` bids

* the mean of `max Y ρ`, given that `Y` is at most `v`, in the first-price auction;
* her value `v` in the second-price auction.

In both auctions she pays on average the integral of `max Y ρ` over the event that `Y` is at most
`v`. So the two auctions give the same revenue. The object is not always sold, so the revenue
equivalence theorem does not apply directly.

## Notes

A buyer with a value below `ρ` cannot win at an acceptable price. The strategy lets her bid her
value, which is invalid. The source makes the same choice.

The source treats two buyers with uniform values and finds the bids with the envelope theorem. Here
the law of the values is general, and no derivative is needed.

## References

* `[MSZ20]`, Example 12.34 and Exercises 12.14 and 12.15
-/

namespace GameTheoryLib.SealedBidAuction

public section

open Function MathlibExtras MeasureTheory Set

/-! ### The auctions -/

/-- With the reserve price `ρ`, a bid below `ρ` never wins.

Reference: `[MSZ20]`, §12.2. -/
@[expose]
noncomputable def reserveRule {N : Type*} (ρ : ℝ) (win : (N → ℝ) → N → ℝ) (b : N → ℝ) (i : N) : ℝ :=
  if ρ ≤ b i then win b i else 0

/-- In a second-price auction with the reserve price `ρ`, the winner pays the highest bid of the
others or `ρ`, whichever is higher. -/
@[expose]
noncomputable def secondPriceReserve {N : Type*} (ρ : ℝ) (win : (N → ℝ) → N → ℝ) :
    SealedBidAuction N where
  win := reserveRule ρ win
  pay b i := reserveRule ρ win b i * max (rivalMax i b) ρ

/-- The winning probabilities of a second-price auction with a reserve price. -/
@[simp]
theorem secondPriceReserve_win {N : Type*} (ρ : ℝ) (win : (N → ℝ) → N → ℝ) :
    (secondPriceReserve ρ win).win = reserveRule ρ win := rfl

/-- The payments of a second-price auction with a reserve price. -/
@[simp]
theorem secondPriceReserve_pay {N : Type*} (ρ : ℝ) (win : (N → ℝ) → N → ℝ) (b : N → ℝ) (i : N) :
    (secondPriceReserve ρ win).pay b i = reserveRule ρ win b i * max (rivalMax i b) ρ := rfl

variable {N : Type*} [Fintype N] {win : (N → ℝ) → N → ℝ} {μ : N → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {V : Set ℝ} {b : ℝ → ℝ} {i : N} {ρ : ℝ}

/-! ### The payment of a buyer -/

/-- The integral of the highest value of the others, or `ρ` if that is higher, over the event that
the highest value of the others is at most `v`. -/
@[expose]
noncomputable def reservePay (μ : N → Measure ℝ) (i : N) (ρ v : ℝ) : ℝ :=
  ∫ y in Iic v, max y ρ ∂rivalLaw μ i

variable [Nontrivial N]

/-- The maximum of `ρ` and the highest value of the others can be integrated up to any value. -/
theorem integrableOn_max (h : IsValueSpace μ V) (ρ v : ℝ) :
    IntegrableOn (fun y => max y ρ) (Iic v) (rivalLaw μ i) :=
  (h.integrableOn_id v).sup (integrable_const ρ)

/-- The increment of `reservePay` lies between the increments of the probability times the values at
the two ends. -/
theorem mul_sub_le_reservePay (h : IsValueSpace μ V) {x y : ℝ} (hxy : x ≤ y) :
    max x ρ * ((rivalLaw μ i).real (Iic y) - (rivalLaw μ i).real (Iic x)) ≤
        reservePay μ i ρ y - reservePay μ i ρ x ∧
      reservePay μ i ρ y - reservePay μ i ρ x ≤
        max y ρ * ((rivalLaw μ i).real (Iic y) - (rivalLaw μ i).real (Iic x)) := by
  have hint := integrableOn_max (i := i) h ρ y
  rw [← rivalLaw_real_Ioc hxy, reservePay, reservePay,
    ← setIntegral_sdiff measurableSet_Iic hint (Iic_subset_Iic.2 hxy), Iic_sdiff_Iic]
  have hint' := hint.mono_set (Ioc_subset_Iic_self (a := x))
  have hc (c : ℝ) : c * (rivalLaw μ i).real (Ioc x y) = ∫ _ in Ioc x y, c ∂rivalLaw μ i := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hc, hc]
  exact ⟨setIntegral_mono_on (integrable_const _) hint' measurableSet_Ioc fun t ht =>
      max_le_max_right _ ht.1.le,
    setIntegral_mono_on hint' (integrable_const _) measurableSet_Ioc fun t ht =>
      max_le_max_right _ ht.2⟩

/-- A buyer with a value `v ≥ ρ` who pays `reservePay` does not gain if she acts like a buyer with
another value. -/
theorem mul_sub_reservePay_le (h : IsValueSpace μ V) {v : ℝ} (hv : ρ ≤ v) (a : ℝ) :
    v * (rivalLaw μ i).real (Iic a) - reservePay μ i ρ a ≤
      v * (rivalLaw μ i).real (Iic v) - reservePay μ i ρ v := by
  rcases le_total a v with hav | hav
  · have := (mul_sub_le_reservePay (i := i) (ρ := ρ) h hav).2
    rw [max_eq_left hv] at this
    linarith
  · have := (mul_sub_le_reservePay (i := i) (ρ := ρ) h hav).1
    rw [max_eq_left hv] at this
    linarith

omit [Nontrivial N] in
/-- If all other values are at most `ρ`, then the price is `ρ`. -/
theorem reservePay_self (μ : N → Measure ℝ) (i : N) (ρ : ℝ) :
    reservePay μ i ρ ρ = ρ * (rivalLaw μ i).real (Iic ρ) := by
  have : reservePay μ i ρ ρ = ∫ _ in Iic ρ, ρ ∂rivalLaw μ i :=
    setIntegral_congr_fun measurableSet_Iic fun y hy => max_eq_right hy
  rw [this, setIntegral_const, smul_eq_mul, mul_comm]

/-- A buyer with a value `v ≥ ρ` who pays `reservePay` gets at least the payoff from winning at the
price `ρ` when all others have values up to `ρ`. -/
theorem mul_le_mul_sub_reservePay (h : IsValueSpace μ V) {v : ℝ} (hv : ρ ≤ v) :
    (v - ρ) * (rivalLaw μ i).real (Iic ρ) ≤
      v * (rivalLaw μ i).real (Iic v) - reservePay μ i ρ v := by
  refine le_trans (le_of_eq ?_) (mul_sub_reservePay_le h hv ρ)
  rw [reservePay_self]
  ring

/-- **The payment and the distribution function.** The payoff of a buyer with a value `v ≥ ρ` is the
integral from `ρ` to `v` of the probability to win.

Reference: `[MSZ20]`, equation (12.99), which computes it for two buyers with uniform values. -/
theorem mul_sub_reservePay_eq (h : IsValueSpace μ V) {v : ℝ} (hv : ρ ≤ v) :
    v * (rivalLaw μ i).real (Iic v) - reservePay μ i ρ v =
      ∫ t in ρ..v, (rivalLaw μ i).real (Iic t) := by
  set F : ℝ → ℝ := fun t => (rivalLaw μ i).real (Iic t)
  have hF : Monotone F := fun s t hst => measureReal_mono (Iic_subset_Iic.2 hst)
  have hFi (s t : ℝ) : IntervalIntegrable F volume s t := hF.intervalIntegrable
  have key := eq_of_abs_sub_le_sub_mul_sub (F := F)
    (D := fun t => t * F t - reservePay μ i ρ t - ∫ s in ρ..t, F s) hv
    fun x hx y hy hxy => by
      have h₁ := mul_sub_le_reservePay (i := i) (ρ := ρ) h hxy
      rw [max_eq_left hx.1, max_eq_left hy.1] at h₁
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hFi ρ x) (hFi x y)
      have h₂ : (y - x) * F x ≤ ∫ s in x..y, F s := by
        have := intervalIntegral.integral_mono_on hxy
          (intervalIntegrable_const (c := F x)) (hFi x y) fun s hs => hF hs.1
        simpa using this
      have h₃ : ∫ s in x..y, F s ≤ (y - x) * F y := by
        have := intervalIntegral.integral_mono_on hxy (hFi x y)
          (intervalIntegrable_const (c := F y)) fun s hs => hF hs.2
        simpa using this
      have h₄ : 0 ≤ F y - F x := sub_nonneg.2 (hF hxy)
      obtain ⟨h₁, h₁'⟩ := h₁
      simp only [F] at *
      rw [abs_le]
      constructor <;> nlinarith
  simp only [intervalIntegral.integral_same, reservePay_self, F, sub_self] at key
  linarith

/-! ### The first-price auction -/

/-- The bid of a buyer in a first-price auction with the reserve price `ρ`. A buyer with a value
`v ≥ ρ` bids the mean of `max Y ρ`, given that the highest value `Y` of the others is at most `v`. A
lower value bids itself, which is invalid.

Reference: `[MSZ20]`, equation (12.101), which has two buyers with uniform values. -/
@[expose]
noncomputable def reserveBid (μ : N → Measure ℝ) (i : N) (ρ v : ℝ) : ℝ :=
  if v < ρ then v else ⨍ y in Iic v, max y ρ ∂rivalLaw μ i

omit [Nontrivial N] in
/-- A value below the reserve price bids itself. -/
theorem reserveBid_of_lt (μ : N → Measure ℝ) (i : N) {v : ℝ} (hv : v < ρ) :
    reserveBid μ i ρ v = v := ite_eq_left hv

omit [Nontrivial N] in
/-- The bid in the first-price auction times the probability to win is `reservePay`. -/
theorem measureReal_mul_reserveBid (μ : N → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : N)
    {v : ℝ} (hv : ρ ≤ v) :
    (rivalLaw μ i).real (Iic v) * reserveBid μ i ρ v = reservePay μ i ρ v := by
  rw [reserveBid, ite_eq_right hv.not_gt, reservePay, setAverage_eq, smul_eq_mul]
  rcases eq_or_ne ((rivalLaw μ i).real (Iic v)) 0 with h0 | h0
  · have : (rivalLaw μ i).restrict (Iic v) = 0 :=
      Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff).1 h0)
    simp [this]
  · field_simp

variable [DecidableEq N] [∀ i, NullSingletonClass (μ i)]

private theorem interimPayoff_reserve (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (v x : ℝ) :
    (firstPrice (reserveRule ρ win)).interimPayoff μ (fun _ => b) i v x =
      if ρ ≤ x then (v - x) * (rivalLaw μ i).real {y | y ∈ V ∧ b y < x} else 0 := by
  simp only [interimPayoff, firstPrice_win, firstPrice_pay, reserveRule, update_self]
  split_ifs with hx
  · rw [← (integrable_win hwin h hb x).2, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w => by ring)
  · simp

section Symmetric

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [DecidableEq N] in
/-- Nobody bids above the own value, and an acceptable value bids at least the reserve price. -/
theorem reserveBid_mem (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (hρ : 0 ≤ ρ) (i : N) {v : ℝ} (hv : v ∈ V) :
    0 ≤ reserveBid (fun _ => μ) i ρ v ∧ reserveBid (fun _ => μ) i ρ v ≤ v ∧
      (ρ ≤ v → ρ ≤ reserveBid (fun _ => μ) i ρ v) := by
  rcases lt_or_ge v ρ with hvρ | hvρ
  · rw [reserveBid_of_lt _ _ hvρ]
    exact ⟨h.nonneg v hv, le_rfl, fun h' => absurd hvρ h'.not_gt⟩
  suffices hs : ρ ≤ reserveBid (fun _ => μ) i ρ v ∧ reserveBid (fun _ => μ) i ρ v ≤ v from
    ⟨hρ.trans hs.1, hs.2, fun _ => hs.1⟩
  have hmul := measureReal_mul_reserveBid (ρ := ρ) (fun _ : N => μ) i hvρ
  rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
  · obtain rfl : ρ = 0 := le_antisymm hvρ hρ
    have h0 : reservePay (fun _ : N => μ) i 0 0 = 0 := by rw [reservePay_self, zero_mul]
    rw [reservePay] at h0
    rw [reserveBid, ite_eq_right (lt_irrefl _), setAverage_eq, h0, smul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hF : 0 < (rivalLaw (fun _ : N => μ) i).real (Iic v) :=
      measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt hpos h.zero_mem hv hv0)
    have h₁ := mul_le_mul_sub_reservePay (i := i) h hvρ
    have h₂ : 0 ≤ (v - ρ) * (rivalLaw (fun _ : N => μ) i).real (Iic ρ) :=
      mul_nonneg (sub_nonneg.2 hvρ) measureReal_nonneg
    have h₃ : ρ * (rivalLaw (fun _ : N => μ) i).real (Iic v) ≤ reservePay (fun _ => μ) i ρ v := by
      have := (mul_sub_le_reservePay (i := i) (ρ := ρ) h hvρ).1
      rw [max_self, reservePay_self] at this
      linarith
    rw [← hmul] at h₁ h₃
    exact ⟨le_of_mul_le_mul_left (by linarith) hF, le_of_mul_le_mul_left (by linarith) hF⟩

omit [DecidableEq N] in
/-- Higher values bid more in the first-price auction with a reserve price.

Reference: `[MSZ20]`, equation (12.102). -/
theorem strictMonoOn_reserveBid (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (hρ : 0 ≤ ρ) (i : N) :
    StrictMonoOn (reserveBid (fun _ => μ) i ρ) V := fun x hx y hy hxy => by
  obtain ⟨-, hxle, -⟩ := reserveBid_mem h hpos hρ i hx
  rcases lt_or_ge y ρ with hyρ | hyρ
  · rwa [reserveBid_of_lt _ _ hyρ, reserveBid_of_lt _ _ (hxy.trans hyρ)]
  rcases lt_or_ge x ρ with hxρ | hxρ
  · rw [reserveBid_of_lt _ _ hxρ]
    exact hxρ.trans_le ((reserveBid_mem h hpos hρ i hy).2.2 hyρ)
  obtain ⟨m, hxm, hmy⟩ := exists_between hxy
  have hm : m ∈ V := h.ordConnected.out hx hy ⟨hxm.le, hmy.le⟩
  have h₁ := (mul_sub_le_reservePay (i := i) (ρ := ρ) h hxm.le).1
  have h₂ := (mul_sub_le_reservePay (i := i) (ρ := ρ) h hmy.le).1
  rw [max_eq_left hxρ] at h₁
  rw [max_eq_left (hxρ.trans hxm.le)] at h₂
  have h₃ := rivalLaw_real_Iic_lt (i := i) hpos hm hy hmy
  have h₄ := rivalLaw_real_Iic_lt (i := i) hpos hx hy hxy
  have h₅ : 0 ≤ (rivalLaw (fun _ : N => μ) i).real (Iic x) := measureReal_nonneg
  have h₆ : x * ((rivalLaw (fun _ : N => μ) i).real (Iic y) -
      (rivalLaw (fun _ : N => μ) i).real (Iic x)) <
      reservePay (fun _ => μ) i ρ y - reservePay (fun _ => μ) i ρ x := by nlinarith
  rw [← measureReal_mul_reserveBid _ i hyρ, ← measureReal_mul_reserveBid _ i hxρ] at h₆
  by_contra! hle
  nlinarith

omit [DecidableEq N] in
/-- If all values have the same law, then all buyers use the same bids. -/
theorem reserveBid_const_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : N) (ρ : ℝ) :
    reserveBid (fun _ => μ) i ρ = reserveBid (fun _ => μ) j ρ :=
  funext fun v => by simp only [reserveBid, rivalLaw_const_eq μ i j]

variable [NullSingletonClass μ]

/-- **First-price auctions with a reserve price.** All buyers draw their values from the same law.
In an equilibrium, a buyer with a value `v ≥ ρ` bids the mean of `max Y ρ`, given that the highest
value `Y` of the others is at most `v`.

Reference: `[MSZ20]`, Example 12.34, which has two buyers with uniform values. -/
theorem isEquilibrium_firstPriceReserve (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hρ : 0 ≤ ρ) :
    (firstPrice (reserveRule ρ win)).IsEquilibrium (fun _ => μ) V
      fun i => reserveBid (fun _ => μ) i ρ := by
  intro i v hv
  have hβ : (fun i => reserveBid (fun _ : N => μ) i ρ) = fun _ => reserveBid (fun _ => μ) i ρ :=
    funext fun j => reserveBid_const_eq μ j i ρ
  have hb := strictMonoOn_reserveBid h hpos hρ i
  have hmem {a : ℝ} (ha : a ∈ V) := reserveBid_mem h hpos hρ i ha
  have hF {a : ℝ} (ha : ρ ≤ a) := measureReal_mul_reserveBid (fun _ : N => μ) i ha
  rw [hβ]
  refine ⟨(hmem hv).1, fun x hx => ?_⟩
  beta_reduce
  rw [interimPayoff_reserve hwin h hb, interimPayoff_reserve hwin h hb, real_setOf_lt h hb hv]
  set b := reserveBid (fun _ : N => μ) i ρ
  set ν := rivalLaw (fun _ : N => μ) i
  rcases lt_or_ge v ρ with hvρ | hvρ
  · rw [ite_eq_right (((hmem hv).2.1.trans_lt hvρ).not_ge)]
    split_ifs with hxρ
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg
    · exact le_rfl
  have hW : (v - b v) * ν.real (Iic v) = v * ν.real (Iic v) - reservePay (fun _ => μ) i ρ v := by
    rw [← hF hvρ]; ring
  have hWρ := mul_le_mul_sub_reservePay (i := i) h hvρ
  have hW0 := (mul_nonneg (sub_nonneg.2 hvρ) (measureReal_nonneg (μ := ν) (s := Iic ρ))).trans hWρ
  rw [ite_eq_left ((hmem hv).2.2 hvρ), hW]
  split_ifs with hxρ
  swap
  · exact hW0
  rcases le_or_gt v x with hvx | hxv
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg).trans hW0
  · rw [← le_div_iff₀' (by linarith)]
    refine real_lower_le h.ordConnected hb.monotoneOn (div_nonneg hW0 (by linarith))
      fun a _ hax => ?_
    rw [le_div_iff₀' (by linarith)]
    rcases lt_or_ge a ρ with haρ | haρ
    · refine le_trans ?_ hWρ
      exact mul_le_mul (by linarith) (measureReal_mono (Iic_subset_Iic.2 haρ.le))
        measureReal_nonneg (by linarith)
    · refine le_trans ?_ (mul_sub_reservePay_le h hvρ a)
      rw [← hF haρ]
      nlinarith [measureReal_nonneg (μ := ν) (s := Iic a)]

end Symmetric

/-! ### The second-price auction -/

private theorem integrable_reserve_win (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hρ : 0 ≤ ρ) (x : ℝ) :
    Integrable (fun w => reserveRule ρ win (update w i x) i) (Measure.pi μ) ∧
      Integrable (fun w => reserveRule ρ win (update w i x) i * max (rivalMax i w) ρ)
        (Measure.pi μ) := by
  simp only [reserveRule, update_self]
  split_ifs with hx
  · refine ⟨(integrable_win (b := id) (i := i) hwin h strictMonoOn_id x).1, ?_⟩
    refine integrable_win_mul_of_bdd (b := id) (C := max x ρ) hwin h monotoneOn_id ?_
      (hρ.trans (le_max_right _ _))
      ((measurable_rivalMax i).max measurable_const).aestronglyMeasurable
      fun w hw hlt => ?_
    · filter_upwards [ae_pi_ne (μ := μ) x] with w hw j _ using hw j
    · rw [abs_of_nonneg (hρ.trans (le_max_right _ _))]
      exact max_le_max_right _ hlt.le
  · simp

/-- **Second-price auctions with a reserve price.** All buyers bid their values. The laws can differ
between buyers.

Reference: `[MSZ20]`, Exercise 12.14. -/
theorem isEquilibrium_secondPriceReserve (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hρ : 0 ≤ ρ) : (secondPriceReserve ρ win).IsEquilibrium μ V fun _ v => v := by
  refine fun i v hv => ⟨h.nonneg v hv, fun x hx => ?_⟩
  have hint (x : ℝ) : Integrable (fun w => v * reserveRule ρ win (update w i x) i -
      reserveRule ρ win (update w i x) i * max (rivalMax i (update w i x)) ρ) (Measure.pi μ) := by
    simp only [rivalMax_update]
    exact ((integrable_reserve_win hwin h hρ x).1.const_mul v).sub
      (integrable_reserve_win hwin h hρ x).2
  have hnn (y : ℝ) (w : N → ℝ) : 0 ≤ reserveRule ρ win (update w i y) i ∧
      reserveRule ρ win (update w i y) i ≤ 1 := by
    rw [reserveRule]
    split_ifs
    · exact ⟨hwin.nonneg _ _, hwin.le_one _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  refine integral_mono (hint x) (hint v) fun w => ?_
  simp only [secondPriceReserve_win, secondPriceReserve_pay, rivalMax_update]
  rcases lt_trichotomy (max (rivalMax i w) ρ) v with hlt | heq | hlt
  · have h₁ : reserveRule ρ win (update w i v) i = 1 := by
      rw [reserveRule, update_self, ite_eq_left ((le_max_right _ _).trans hlt.le)]
      exact hwin.eq_one _ _ fun j hj => by
        simpa [hj] using (rivalMax_lt_iff.1 ((le_max_left _ _).trans_lt hlt)) j hj
    rw [h₁]
    nlinarith [(hnn x w).2]
  · rw [heq]; linarith
  · have h₁ : reserveRule ρ win (update w i v) i = 0 := by
      rw [reserveRule, update_self]
      split_ifs with hvρ
      · obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
        refine hwin.eq_zero _ _ j ?_
        have := (lt_max_iff.1 hlt).resolve_right hvρ.not_gt
        simpa [hj, he] using this
      · rfl
    rw [h₁]
    nlinarith [(hnn x w).1]

/-! ### The revenue -/

/-- All buyers bid their values, and the winner pays the highest other value or `ρ`, whichever is
higher. Then a buyer with value `v` pays `reservePay` on average. -/
theorem integral_win_mul_max (hwin : IsHighestBidRule win) (h : IsValueSpace μ V) (i : N)
    (ρ v : ℝ) :
    ∫ w, win (update w i v) i * max (rivalMax i w) ρ ∂Measure.pi μ = reservePay μ i ρ v := by
  have hm : MeasurableSet (rivalMax i ⁻¹' Iic v : Set (N → ℝ)) :=
    measurable_rivalMax i measurableSet_Iic
  have hae : (fun w => win (update w i v) i * max (rivalMax i w) ρ) =ᵐ[Measure.pi μ]
      (rivalMax i ⁻¹' Iic v).indicator fun w => max (rivalMax i w) ρ := by
    filter_upwards [ae_win (b := id) (i := i) hwin h strictMonoOn_id v, h.ae_pi,
      ae_pi_ne (μ := μ) v] with w hw hwV hne
    simp only [id_eq] at hw
    obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
    rw [hw]
    by_cases hle : rivalMax i w ≤ v
    · rw [indicator_of_mem (by exact ⟨he ▸ hwV j, lt_of_le_of_ne hle (he ▸ hne j)⟩),
        indicator_of_mem (by exact hle), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (by exact fun hm => hle hm.2.le),
        indicator_of_notMem (by exact hle), zero_mul]
  rw [integral_congr_ae hae, integral_indicator hm, reservePay, rivalLaw,
    setIntegral_map (f := fun y => max y ρ) measurableSet_Iic
      (measurable_id.max measurable_const).aestronglyMeasurable
      (measurable_rivalMax i).aemeasurable]

/-- The expected payment in the second-price auction with a reserve price. -/
theorem expectedPayment_secondPriceReserve (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (ρ : ℝ) (i : N) (v : ℝ) :
    (secondPriceReserve ρ win).expectedPayment μ (fun _ v => v) i v =
      if ρ ≤ v then reservePay μ i ρ v else 0 := by
  simp only [expectedPayment, secondPriceReserve_pay, reserveRule, rivalMax_update, update_self]
  split_ifs
  · exact integral_win_mul_max hwin h i ρ v
  · simp

omit [DecidableEq N] in
/-- The revenue of the second-price auction with a reserve price. The laws can differ.

Reference: `[MSZ20]`, Exercise 12.14, which has two buyers with uniform values. -/
theorem revenue_secondPriceReserve (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hρ : 0 ≤ ρ) (hint : ∀ i, Integrable (fun v => v) (μ i)) :
    (secondPriceReserve ρ win).revenue μ (fun _ v => v) =
      ∑ i, ∫ v in Ici ρ, reservePay μ i ρ v ∂μ i := by
  classical
  refine (revenue_eq_sum_integral fun i => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · have := integrable_win_mul_of_le (b := id) (i := i) hwin h strictMonoOn_id (hint i)
      (f := {w : N → ℝ | ρ ≤ w i}.indicator fun w => max (rivalMax i w) ρ)
      (((measurable_rivalMax i).max measurable_const).indicator
        (measurableSet_le measurable_const (measurable_pi_apply i))).aestronglyMeasurable
      fun w hw hlt => ?_
    · refine this.congr (.of_forall fun w => ?_)
      simp only [secondPriceReserve_pay, reserveRule, id_eq, indicator_apply, mem_ofPred_eq]
      split_ifs <;> simp
    · rw [indicator_apply]
      split_ifs with hi
      · rw [abs_of_nonneg (hρ.trans (le_max_right _ _))]
        exact max_le hlt.le hi
      · rw [abs_zero]
        exact h.nonneg _ (hw i)
  · rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [expectedPayment_secondPriceReserve hwin h ρ, indicator_apply, mem_Ici]

omit [DecidableEq N] in
/-- The revenue of the first-price auction with a reserve price.

Reference: `[MSZ20]`, equation (12.104), which has two buyers with uniform values. -/
theorem revenue_firstPriceReserve {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hwin : IsHighestBidRule win) (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (hρ : 0 ≤ ρ)
    (hint : Integrable (fun v => v) μ) :
    (firstPrice (reserveRule ρ win)).revenue (fun _ => μ) (fun i => reserveBid (fun _ => μ) i ρ) =
      ∑ i, ∫ v in Ici ρ, reservePay (fun _ : N => μ) i ρ v ∂μ := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty N)
  have hβ : (fun i => reserveBid (fun _ : N => μ) i ρ) = fun _ => reserveBid (fun _ => μ) i₀ ρ :=
    funext fun j => reserveBid_const_eq μ j i₀ ρ
  have hb := strictMonoOn_reserveBid h hpos hρ i₀
  have hmem {a : ℝ} (ha : a ∈ V) := reserveBid_mem h hpos hρ i₀ ha
  have hiff {a : ℝ} (ha : a ∈ V) : ρ ≤ reserveBid (fun _ : N => μ) i₀ ρ a ↔ ρ ≤ a :=
    ⟨fun h' => h'.trans (hmem ha).2.1, (hmem ha).2.2⟩
  rw [hβ]
  refine (revenue_eq_sum_integral fun i => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · have hf := integrable_bid (i := i) h hb.monotoneOn hint fun v hv => ⟨(hmem hv).1, (hmem hv).2.1⟩
    have := integrable_win_mul_of_le (i := i) hwin h hb hint
      (f := {w : N → ℝ | ρ ≤ w i}.indicator fun w => reserveBid (fun _ : N => μ) i₀ ρ (w i))
      (hf.aestronglyMeasurable.indicator
        (measurableSet_le measurable_const (measurable_pi_apply i)))
      fun w hw _ => ?_
    · refine this.congr ?_
      filter_upwards [h.ae_pi] with w hw
      simp only [firstPrice_pay, reserveRule, indicator_apply, mem_ofPred_eq, hiff (hw i)]
      split_ifs <;> simp
    · rw [indicator_apply]
      split_ifs
      · rw [abs_of_nonneg (hmem (hw i)).1]
        exact (hmem (hw i)).2.1
      · rw [abs_zero]
        exact h.nonneg _ (hw i)
  · rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae ?_
    filter_upwards [h.ae_mem i] with v hv
    simp only [expectedPayment, firstPrice_pay, reserveRule, update_self, hiff hv, indicator_apply,
      mem_Ici]
    split_ifs with hvρ
    · rw [integral_mul_const, (integrable_win hwin h hb _).2, real_setOf_lt h hb hv,
        reserveBid_const_eq μ i₀ i, measureReal_mul_reserveBid _ i hvρ]
    · simp

omit [DecidableEq N] in
/-- **The two auctions with the same reserve price give the same revenue.** All buyers draw their
values from the same law and play the equilibria above.

Reference: `[MSZ20]`, Exercises 12.14 and 12.15 (d), which have uniform values. -/
theorem revenue_firstPriceReserve_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hwin : IsHighestBidRule win) (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (hρ : 0 ≤ ρ)
    (hint : Integrable (fun v => v) μ) :
    (firstPrice (reserveRule ρ win)).revenue (fun _ => μ) (fun i => reserveBid (fun _ => μ) i ρ) =
      (secondPriceReserve ρ win).revenue (fun _ => μ) fun _ v => v := by
  rw [revenue_firstPriceReserve hwin h hpos hρ hint,
    revenue_secondPriceReserve hwin h hρ fun _ => hint]

end

end GameTheoryLib.SealedBidAuction
