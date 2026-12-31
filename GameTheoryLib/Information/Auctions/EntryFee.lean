module

public import GameTheoryLib.Information.Auctions.Reserve

import GameTheoryLib.Information.Auctions.RevenueEquivalence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Second-price auctions with an entry fee

Every buyer who takes part pays the fee `l`, also if she does not win. The winner also pays the
highest bid of the others. A buyer can stay out, and then she pays nothing.

There is a lowest value `r` at which a buyer takes part. A buyer with value `r` wins only if all
others stay out. Then she pays only the fee. So `r` times the probability that all others have
values up to `r` equals `l`. In equilibrium, a buyer with a value of at least `r` bids her value,
and all others stay out.

An entry fee does the same as a reserve price: every value pays on average the same as with the
reserve price `r`, so the revenue is also the same.

## Notes

The source has the action "no" for a buyer who stays out. Here the bid zero means "no". So a buyer
who takes part has to bid more than zero.

## References

* `[MSZ20]`, §12.5.4
-/

namespace GameTheoryLib.SealedBidAuction

public section

open Function MeasureTheory Set

/-- In a second-price auction with the entry fee `l`, all buyers with a positive bid pay `l`, and
the winner also pays the highest bid of the others. A buyer who bids zero does not take part.

Reference: `[MSZ20]`, Example 12.28. -/
@[expose]
noncomputable def secondPriceFee {N : Type*} (l : ℝ) (win : (N → ℝ) → N → ℝ) :
    SealedBidAuction N where
  win b i := if 0 < b i then win b i else 0
  pay b i := if 0 < b i then win b i * rivalMax i b + l else 0

/-- The winning probabilities of a second-price auction with an entry fee. -/
@[simp]
theorem secondPriceFee_win {N : Type*} (l : ℝ) (win : (N → ℝ) → N → ℝ) (b : N → ℝ) (i : N) :
    (secondPriceFee l win).win b i = if 0 < b i then win b i else 0 := rfl

/-- The payments of a second-price auction with an entry fee. -/
@[simp]
theorem secondPriceFee_pay {N : Type*} (l : ℝ) (win : (N → ℝ) → N → ℝ) (b : N → ℝ) (i : N) :
    (secondPriceFee l win).pay b i = if 0 < b i then win b i * rivalMax i b + l else 0 := rfl

/-- A buyer with a value below `r` stays out. All others bid their values.

Reference: `[MSZ20]`, equation (12.70). -/
@[expose]
noncomputable def feeBid (r v : ℝ) : ℝ :=
  if v < r then 0 else v

variable {r : ℝ}

private theorem feeBid_of_lt {v : ℝ} (hv : v < r) : feeBid r v = 0 := ite_eq_left hv

private theorem feeBid_of_le {v : ℝ} (hv : r ≤ v) : feeBid r v = v := ite_eq_right hv.not_gt

private theorem monotoneOn_feeBid {V : Set ℝ} (hV : ∀ v ∈ V, 0 ≤ v) : MonotoneOn (feeBid r) V := by
  intro x hx y hy hxy
  rcases lt_or_ge x r with hxr | hxr
  · rw [feeBid_of_lt hxr]
    rcases lt_or_ge y r with hyr | hyr
    · rw [feeBid_of_lt hyr]
    · rw [feeBid_of_le hyr]; exact hV y hy
  · rwa [feeBid_of_le hxr, feeBid_of_le (hxr.trans hxy)]

private theorem measurable_feeBid (r : ℝ) : Measurable (feeBid r) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_id

private theorem feeBid_mem {v : ℝ} (hv : 0 ≤ v) : 0 ≤ feeBid r v ∧ feeBid r v ≤ v := by
  rcases lt_or_ge v r with h | h
  · rw [feeBid_of_lt h]; exact ⟨le_rfl, hv⟩
  · rw [feeBid_of_le h]; exact ⟨hv, le_rfl⟩

variable {N : Type*} [Fintype N] {win : (N → ℝ) → N → ℝ} {μ : N → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {V : Set ℝ} {i : N} {l : ℝ} [Nontrivial N]
  [∀ i, NullSingletonClass (μ i)]

/-- For every entry fee, there is a lowest value at which a buyer takes part. -/
theorem exists_mul_rivalLaw_eq (μ : N → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (i : N) (hl : 0 ≤ l) :
    ∃ r, 0 ≤ r ∧ r * (rivalLaw μ i).real (Iic r) = l := by
  set F : ℝ → ℝ := fun r => (rivalLaw μ i).real (Iic r)
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ l ≤ B * F B := by
    have hlim : Filter.Tendsto F Filter.atTop (nhds 1) := by
      have := tendsto_measure_Iic_atTop (rivalLaw μ i)
      rw [measure_univ] at this
      exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
    obtain ⟨B, hB, hB'⟩ := ((hlim.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).and
      (Filter.eventually_ge_atTop (2 * l))).exists
    exact ⟨B, by linarith, by nlinarith⟩
  have hcont : ContinuousOn (fun r => r * F r) (Icc 0 B) := by
    refine continuousOn_id.mul ?_
    have : ContinuousOn (fun r => ∫ _ in Iic r, (1 : ℝ) ∂rivalLaw μ i) (Iic B) :=
      (integrable_const _).integrableOn.continuousOn_Iic_primitive_Iic
    simp only [setIntegral_const, smul_eq_mul, mul_one] at this
    exact this.mono fun r hr => hr.2
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hB0 hcont (show l ∈ Icc (0 * F 0) (B * F B) from
    ⟨by rwa [zero_mul], hB⟩)
  exact ⟨r, hr.1, he⟩

variable [DecidableEq N]

/-- The payoff before the fee, if a buyer with value `v` wins exactly when this is good for her. -/
private noncomputable def gain (μ : N → Measure ℝ) (i : N) (r v : ℝ) : ℝ :=
  ∫ w, max (v - feeBid r (rivalMax i w)) 0 ∂Measure.pi μ

omit [∀ i, NullSingletonClass (μ i)] [DecidableEq N] in
private theorem integrable_gain (h : IsValueSpace μ V) (i : N) (r v : ℝ) :
    Integrable (fun w => max (v - feeBid r (rivalMax i w)) 0) (Measure.pi μ) := by
  refine .of_bound (((measurable_const.sub ((measurable_feeBid r).comp
    (measurable_rivalMax i))).max measurable_const).aestronglyMeasurable) |v| ?_
  filter_upwards [h.ae_pi] with w hw
  obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
  have := (feeBid_mem (r := r) (h.nonneg _ (hw j))).1
  rw [he] at this
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [le_abs_self v]) (abs_nonneg v)

omit [Nontrivial N] [DecidableEq N] in
private theorem ae_ne {x : ℝ} (hx : 0 < x) :
    ∀ᵐ w ∂Measure.pi μ, ∀ j, w j ∈ V → feeBid r (w j) ≠ x := by
  filter_upwards [ae_pi_ne (μ := μ) x] with w hw j _ he
  rcases lt_or_ge (w j) r with hj | hj
  · rw [feeBid_of_lt hj] at he; exact hx.ne he
  · rw [feeBid_of_le hj] at he; exact hw j he

private theorem integrable_fee (hwin : IsHighestBidRule win) (h : IsValueSpace μ V) {x : ℝ}
    (hx : 0 < x) :
    Integrable (fun w => win (update (fun j => feeBid r (w j)) i x) i) (Measure.pi μ) ∧
      Integrable (fun w => win (update (fun j => feeBid r (w j)) i x) i *
        feeBid r (rivalMax i w)) (Measure.pi μ) := by
  have hmono := monotoneOn_feeBid (r := r) h.nonneg
  constructor
  · simpa using integrable_win_mul_of_bdd (i := i) (f := fun _ => 1) (C := 1) hwin h hmono
      (ae_ne hx) zero_le_one measurable_const.aestronglyMeasurable fun w _ _ => by simp
  · refine integrable_win_mul_of_bdd (C := x) hwin h hmono (ae_ne hx) hx.le
      ((measurable_feeBid r).comp (measurable_rivalMax i)).aestronglyMeasurable fun w hw hlt => ?_
    rw [abs_of_nonneg (feeBid_mem (h.nonneg _ hw)).1]
    exact hlt.le

private theorem integrable_fee_sub (hwin : IsHighestBidRule win) (h : IsValueSpace μ V) (v : ℝ)
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun w => win (update (fun j => feeBid r (w j)) i x) i *
      (v - feeBid r (rivalMax i w))) (Measure.pi μ) := by
  obtain ⟨h₁, h₂⟩ := integrable_fee (r := r) (i := i) hwin h hx
  refine ((h₁.const_mul v).sub h₂).congr (.of_forall fun w => ?_)
  simp only [Pi.sub_apply]
  ring

/-- The payoff of a buyer who takes part. -/
private theorem interimPayoff_fee (hwin : IsHighestBidRule win) (h : IsValueSpace μ V) (v : ℝ)
    {x : ℝ} (hx : 0 < x) :
    (secondPriceFee l win).interimPayoff μ (fun _ => feeBid r) i v x =
      ∫ w, win (update (fun j => feeBid r (w j)) i x) i * (v - feeBid r (rivalMax i w))
        ∂Measure.pi μ - l := by
  have h₄ : ∫ _, l ∂Measure.pi μ = l := by simp
  rw [interimPayoff]
  conv_rhs => rw [← h₄]
  rw [← integral_sub (integrable_fee_sub hwin h v hx) (integrable_const l)]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_pi] with w hw
  simp only [secondPriceFee_win, secondPriceFee_pay, update_self, hx, ite_true, rivalMax_update,
    rivalMax_comp (monotoneOn_feeBid (r := r) h.nonneg) hw]
  ring

private theorem interimPayoff_fee_le (hwin : IsHighestBidRule win) (h : IsValueSpace μ V) (v : ℝ)
    {x : ℝ} (hx : 0 < x) :
    (secondPriceFee l win).interimPayoff μ (fun _ => feeBid r) i v x ≤ gain μ i r v - l := by
  rw [interimPayoff_fee hwin h v hx, gain]
  refine sub_le_sub_right (integral_mono (integrable_fee_sub hwin h v hx)
    (integrable_gain h i r v) fun w => ?_) _
  beta_reduce
  set p := win (update (fun j => feeBid r (w j)) i x) i
  have hp0 : 0 ≤ p := hwin.nonneg _ _
  have hp1 : p ≤ 1 := hwin.le_one _ _
  rcases le_total (v - feeBid r (rivalMax i w)) 0 with h0 | h0
  · exact (mul_nonpos_of_nonneg_of_nonpos hp0 h0).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h0 hp1).trans (le_max_left _ _)

private theorem interimPayoff_fee_self (hwin : IsHighestBidRule win) (h : IsValueSpace μ V) {v : ℝ}
    (hv : 0 < v) :
    (secondPriceFee l win).interimPayoff μ (fun _ => feeBid r) i v v = gain μ i r v - l := by
  rw [interimPayoff_fee hwin h v hv, gain]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_win_of_ne (i := i) hwin h (monotoneOn_feeBid (r := r) h.nonneg) (ae_ne hv),
    h.ae_pi] with w hw hwV
  obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
  rw [hw]
  by_cases hlt : feeBid r (rivalMax i w) < v
  · rw [indicator_of_mem (by exact ⟨he ▸ hwV j, hlt⟩), max_eq_left (sub_nonneg.2 hlt.le),
      Pi.one_apply, one_mul]
  · rw [indicator_of_notMem (by exact fun hm => hlt hm.2), zero_mul,
      max_eq_right (sub_nonpos.2 (not_lt.1 hlt))]

omit [Nontrivial N] [∀ i, NullSingletonClass (μ i)] [DecidableEq N] in
private theorem integral_threshold (i : N) (r : ℝ) :
    Integrable ((rivalMax i ⁻¹' Iic r : Set (N → ℝ)).indicator fun _ => r) (Measure.pi μ) ∧
      ∫ w, (rivalMax i ⁻¹' Iic r : Set (N → ℝ)).indicator (fun _ => r) w ∂Measure.pi μ =
        r * (rivalLaw μ i).real (Iic r) := by
  have hm : MeasurableSet (rivalMax i ⁻¹' Iic r : Set (N → ℝ)) :=
    measurable_rivalMax i measurableSet_Iic
  refine ⟨(integrable_const r).indicator hm, ?_⟩
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm, rivalLaw,
    map_measureReal_apply (measurable_rivalMax i) measurableSet_Iic]

omit [DecidableEq N] in
/-- The highest other value is not equal to `c`, almost surely. -/
private theorem ae_rivalMax_ne (i : N) (c : ℝ) : ∀ᵐ w ∂Measure.pi μ, rivalMax i w ≠ c := by
  filter_upwards [ae_pi_ne (μ := μ) c] with w hw
  obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
  exact he ▸ hw j

omit [∀ i, NullSingletonClass (μ i)] [DecidableEq N] in
private theorem gain_le (h : IsValueSpace μ V) {v : ℝ} (hv : v ∈ V) (hvr : v ≤ r) :
    gain μ i r v ≤ r * (rivalLaw μ i).real (Iic r) := by
  obtain ⟨h₁, h₂⟩ := integral_threshold (μ := μ) i r
  rw [gain, ← h₂]
  refine integral_mono (integrable_gain h i r v) h₁ fun w => ?_
  have hv0 := h.nonneg v hv
  rcases le_or_gt (rivalMax i w) r with hR | hR
  · rw [indicator_of_mem (by exact hR)]
    refine max_le ?_ (hv0.trans hvr)
    rcases hR.lt_or_eq with hR | hR
    · rw [feeBid_of_lt hR]; linarith
    · rw [feeBid_of_le hR.ge]; linarith
  · rw [indicator_of_notMem (by exact hR.not_ge), feeBid_of_le hR.le]
    exact max_le (by linarith) le_rfl

omit [DecidableEq N] in
private theorem le_gain (h : IsValueSpace μ V) {v : ℝ} (hvr : r ≤ v) :
    r * (rivalLaw μ i).real (Iic r) ≤ gain μ i r v := by
  obtain ⟨h₁, h₂⟩ := integral_threshold (μ := μ) i r
  rw [gain, ← h₂]
  refine integral_mono_ae h₁ (integrable_gain h i r v) ?_
  filter_upwards [ae_rivalMax_ne (μ := μ) i r] with w hne
  rcases le_or_gt (rivalMax i w) r with hR | hR
  · rw [indicator_of_mem (by exact hR), feeBid_of_lt (lt_of_le_of_ne hR hne)]
    exact le_max_of_le_left (by linarith)
  · rw [indicator_of_notMem (by exact hR.not_ge)]
    exact le_max_right _ _

/-- **Second-price auctions with an entry fee.** For every buyer, `r` times the probability that all
others have values up to `r` equals the fee. In an equilibrium, a buyer with a value of at least `r`
takes part and bids her value, and all others stay out. The laws can differ between buyers.

Reference: `[MSZ20]`, Example 12.28, which has two buyers with uniform values. -/
theorem isEquilibrium_secondPriceFee (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hr0 : 0 ≤ r) (hr : ∀ i, r * (rivalLaw μ i).real (Iic r) = l) :
    (secondPriceFee l win).IsEquilibrium μ V fun _ => feeBid r := by
  refine fun i v hv => ⟨(feeBid_mem (h.nonneg v hv)).1, fun x hx => ?_⟩
  have hzero : (secondPriceFee l win).interimPayoff μ (fun _ => feeBid r) i v 0 = 0 := by
    simp [interimPayoff]
  have hdev : (secondPriceFee l win).interimPayoff μ (fun _ => feeBid r) i v x ≤
      max (gain μ i r v - l) 0 := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hzero]; exact le_max_right _ _
    · exact (interimPayoff_fee_le hwin h v hx).trans (le_max_left _ _)
  refine hdev.trans ?_
  beta_reduce
  rcases lt_or_ge v r with hvr | hvr
  · rw [feeBid_of_lt hvr, hzero]
    exact max_le (by linarith [gain_le (i := i) h hv hvr.le, hr i]) le_rfl
  · rw [feeBid_of_le hvr]
    have h₁ := le_gain (i := i) h hvr
    rw [hr i] at h₁
    rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
    · rw [hzero]
      refine max_le ?_ le_rfl
      have h₂ : gain μ i r 0 ≤ 0 := by
        refine (integral_mono_ae (integrable_gain h i r 0) (integrable_zero _ _ _) ?_).trans_eq
          (integral_zero _ _)
        filter_upwards [h.ae_pi] with w hw
        obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
        have := (feeBid_mem (r := r) (h.nonneg _ (hw j))).1
        rw [he] at this
        exact max_le (show (0 : ℝ) - _ ≤ 0 by linarith) le_rfl
      have h₃ : 0 ≤ l := hr i ▸ mul_nonneg hr0 measureReal_nonneg
      linarith
    · rw [interimPayoff_fee_self hwin h hv0]
      exact max_le le_rfl (by linarith)

/-! ### An entry fee does the same as a reserve price -/

/-- **Equal payments.** A buyer with a value `v ≥ r` pays on average the same as in an auction with
the reserve price `r`. The lower values pay nothing. -/
theorem expectedPayment_secondPriceFee (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hr0 : 0 ≤ r) (i : N) (hr : r * (rivalLaw μ i).real (Iic r) = l) (v : ℝ) :
    (secondPriceFee l win).expectedPayment μ (fun _ => feeBid r) i v =
      if r ≤ v then reservePay μ i r v else 0 := by
  simp only [expectedPayment, secondPriceFee_pay, update_self, rivalMax_update]
  split_ifs with h₁ h₂ h₂
  · rw [feeBid_of_le h₂] at h₁ ⊢
    obtain ⟨h₃, h₄⟩ := integral_threshold (μ := μ) i r
    have h₅ : ∫ _, l ∂Measure.pi μ = l := by simp
    have h₆ := (integrable_fee (r := r) (i := i) hwin h h₁).2
    have h₇ : ∫ w, (win (update (fun j => feeBid r (w j)) i v) i *
        rivalMax i (fun j => feeBid r (w j)) + l) ∂Measure.pi μ =
        ∫ w, win (update (fun j => feeBid r (w j)) i v) i * feeBid r (rivalMax i w)
          ∂Measure.pi μ + l := by
      conv_rhs => rw [← h₅]
      rw [← integral_add h₆ (integrable_const l)]
      refine integral_congr_ae ?_
      filter_upwards [h.ae_pi] with w hw
      rw [rivalMax_comp (monotoneOn_feeBid (r := r) h.nonneg) hw]
    rw [h₇, ← integral_win_mul_max hwin h i r v, ← hr, ← h₄, ← integral_add h₆ h₃]
    refine integral_congr_ae ?_
    filter_upwards [ae_win_of_ne (i := i) hwin h (monotoneOn_feeBid (r := r) h.nonneg) (ae_ne h₁),
      ae_win (b := id) (i := i) hwin h strictMonoOn_id v, h.ae_pi, ae_rivalMax_ne (μ := μ) i r]
      with w hw hw' hwV hne
    obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
    have hR : rivalMax i w ∈ V := he ▸ hwV j
    rw [hw, show win (update w i v) i = _ from hw']
    classical
    simp only [indicator_apply, id_eq, mem_preimage, mem_ofPred_eq, hR, true_and,
      mem_Iic, Pi.one_apply]
    rcases hne.lt_or_gt with hlt | hlt
    · have h₈ : 0 < v := h₁
      simp [feeBid_of_lt hlt, hlt.le, h₈, hlt.trans_le h₂]
    · simp [feeBid_of_le hlt.le, hlt.not_ge, max_eq_left hlt.le]
  · exact absurd h₁ (by rw [feeBid_of_lt (not_le.1 h₂)]; exact lt_irrefl _)
  · rw [feeBid_of_le h₂, not_lt] at h₁
    obtain rfl : v = r := le_antisymm (h₁.trans hr0) h₂
    obtain rfl : v = 0 := le_antisymm h₁ hr0
    rw [reservePay_self, zero_mul, integral_zero]
  · exact integral_zero _ _

omit [DecidableEq N] in
private theorem integrable_pay_fee (hwin : IsHighestBidRule win) (h : IsValueSpace μ V) (i : N)
    (hint : Integrable (fun v => v) (μ i)) :
    Integrable (fun w => (secondPriceFee l win).pay (fun j => feeBid r (w j)) i)
      (Measure.pi μ) := by
  classical
  have hm₂ : MeasurableSet {w : N → ℝ | 0 < feeBid r (w i)} :=
    measurableSet_lt measurable_const ((measurable_feeBid r).comp (measurable_pi_apply i))
  have h₁ := integrable_win_mul_of_le (b := id) (i := i) hwin h strictMonoOn_id hint
    (f := {w : N → ℝ | 0 < feeBid r (w i)}.indicator fun w => feeBid r (rivalMax i w))
    (((measurable_feeBid r).comp (measurable_rivalMax i)).indicator hm₂).aestronglyMeasurable
    fun w hw hlt => ?_
  · refine (h₁.add ((integrable_const l).indicator hm₂)).congr ?_
    filter_upwards [h.ae_pi, ae_pi_ne_self (μ := μ) i] with w hw hne
    simp only [secondPriceFee_pay, Pi.add_apply, indicator_apply, mem_ofPred_eq, id_eq]
    split_ifs with hi
    · have hri : r ≤ w i := by
        by_contra! hlt
        rw [feeBid_of_lt hlt] at hi
        exact lt_irrefl _ hi
      rw [rivalMax_comp (monotoneOn_feeBid (r := r) h.nonneg) hw]
      congr 2
      obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
      rcases (hne j hj).lt_or_gt with hlt | hlt
      · have hall := rivalMax_lt_iff.1 (he ▸ hlt)
        rw [hwin.eq_one w i hall, hwin.eq_one _ i fun k hk => ?_]
        rw [feeBid_of_le hri]
        exact (feeBid_mem (h.nonneg _ (hw k))).2.trans_lt (hall k hk)
      · rw [hwin.eq_zero w i j hlt, hwin.eq_zero _ i j ?_]
        rwa [feeBid_of_le hri, feeBid_of_le (hri.trans hlt.le)]
    · simp
  · obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
    have := feeBid_mem (r := r) (h.nonneg _ (hw j))
    rw [he] at this
    rw [indicator_apply]
    split_ifs
    · rw [abs_of_nonneg this.1]
      exact this.2.trans hlt.le
    · rw [abs_zero]
      exact h.nonneg _ (hw i)

omit [DecidableEq N] in
/-- **Equal revenues.** The auction with the entry fee `r * P (Y ≤ r)` and the auction with the
reserve price `r` give the same revenue.

Reference: `[MSZ20]`, end of Example 12.34, which compares the best fee and the best reserve price
for two buyers with uniform values. -/
theorem revenue_secondPriceFee (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hr0 : 0 ≤ r) (hr : ∀ i, r * (rivalLaw μ i).real (Iic r) = l)
    (hint : ∀ i, Integrable (fun v => v) (μ i)) :
    (secondPriceFee l win).revenue μ (fun _ => feeBid r) =
      (secondPriceReserve r win).revenue μ fun _ v => v := by
  classical
  rw [revenue_secondPriceReserve hwin h hr0 hint,
    revenue_eq_sum_integral fun i => integrable_pay_fee hwin h i (hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [expectedPayment_secondPriceFee hwin h hr0 i (hr i), indicator_apply, mem_Ici]

end

end GameTheoryLib.SealedBidAuction
