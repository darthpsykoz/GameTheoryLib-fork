module

public import GameTheoryLib.Information.Auctions.Symmetric
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GameTheoryLib.MathlibExtras.SmallIncrements
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buyers who avoid risk

A buyer with the utility function `U` for money gets `U (v - p)` if she wins and pays `p`, and
`U 0 = 0` if she does not win. She avoids risk if `U` is concave, and seeks risk if `U` is convex.

In a second-price auction, it is still an equilibrium that all buyers bid their values. In a
first-price auction, buyers who avoid risk bid more than buyers who only look at the mean. So the
seller earns more than in the second-price auction, and revenue equivalence fails. For the utility
`x ^ c`, an equilibrium of the first-price auction is given by a formula.

## Notes

The source solves a differential equation. The proof here compares the payoffs of two buyers with
similar values and adds small steps. So neither `U` nor the strategy needs a derivative, and `U`
only needs to be concave for gains.

## References

* `[MSZ20]`, §12.7 and Exercises 12.25, 12.26 and 12.27
-/

namespace GameTheoryLib.SealedBidAuction

public section

open Function MathlibExtras MeasureTheory Set

variable {N : Type*} [Fintype N] [DecidableEq N] {win : (N → ℝ) → N → ℝ} {U : ℝ → ℝ} {V : Set ℝ}

/-- The expected utility of buyer `i` with value `v` when she bids `x` and the others follow `β`.
The winner pays `price b i` if the bids are `b`.

Reference: `[MSZ20]`, equation (12.107). -/
@[expose]
noncomputable def expectedUtility (win price : (N → ℝ) → N → ℝ) (U : ℝ → ℝ) (μ : N → Measure ℝ)
    (β : N → ℝ → ℝ) (i : N) (v x : ℝ) : ℝ :=
  ∫ w, win (update (fun j => β j (w j)) i x) i *
    U (v - price (update (fun j => β j (w j)) i x) i) ∂Measure.pi μ

/-- The strategies `β` form an equilibrium of buyers with the utility function `U`. -/
@[expose]
def IsUtilityEquilibrium (win price : (N → ℝ) → N → ℝ) (U : ℝ → ℝ) (μ : N → Measure ℝ) (V : Set ℝ)
    (β : N → ℝ → ℝ) : Prop :=
  ∀ i, ∀ v ∈ V, 0 ≤ β i v ∧ ∀ x, 0 ≤ x →
    expectedUtility win price U μ β i v x ≤ expectedUtility win price U μ β i v (β i v)

/-- In a first-price auction, the winner pays her own bid. -/
@[expose]
def ownBid (b : N → ℝ) (i : N) : ℝ :=
  b i

/-- In a second-price auction, the winner pays the highest bid of the others. -/
@[expose]
noncomputable def rivalBid (b : N → ℝ) (i : N) : ℝ :=
  rivalMax i b

/-- If the utility is the money itself, then these are the equilibria of the first-price auction. -/
theorem isUtilityEquilibrium_ownBid_id {μ : N → Measure ℝ} {β : N → ℝ → ℝ} :
    IsUtilityEquilibrium win ownBid (fun x => x) μ V β ↔ (firstPrice win).IsEquilibrium μ V β := by
  have (i : N) (v x : ℝ) : expectedUtility win ownBid (fun x => x) μ β i v x =
      (firstPrice win).interimPayoff μ β i v x :=
    integral_congr_ae (.of_forall fun w => by simp [ownBid]; ring)
  simp only [IsUtilityEquilibrium, IsEquilibrium, this]

/-- If the utility is the money itself, then these are the equilibria of the second-price
auction. -/
theorem isUtilityEquilibrium_rivalBid_id {μ : N → Measure ℝ} {β : N → ℝ → ℝ} :
    IsUtilityEquilibrium win rivalBid (fun x => x) μ V β ↔
      (secondPrice win).IsEquilibrium μ V β := by
  have (i : N) (v x : ℝ) : expectedUtility win rivalBid (fun x => x) μ β i v x =
      (secondPrice win).interimPayoff μ β i v x :=
    integral_congr_ae (.of_forall fun w => by simp [rivalBid]; ring)
  simp only [IsUtilityEquilibrium, IsEquilibrium, this]

variable [Nontrivial N]

/-! ### Second-price auctions -/

/-- **Second-price auctions.** All buyers bid their values, whether they avoid risk or not.

Reference: `[MSZ20]`, equation (12.108) and Exercise 12.25. -/
theorem isUtilityEquilibrium_secondPrice {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hU : Monotone U) (hU0 : U 0 = 0) :
    IsUtilityEquilibrium win rivalBid U μ V fun _ v => v := by
  refine fun i v hv => ⟨h.nonneg v hv, fun x _ => ?_⟩
  have hint (x : ℝ) : Integrable (fun w => win (update w i x) i *
      U (v - rivalBid (update w i x) i)) (Measure.pi μ) := by
    have hm : MeasurableSet (rivalMax i ⁻¹' {y | y ∈ V ∧ y < x} : Set (N → ℝ)) :=
      measurable_rivalMax i (h.ordConnected.measurableSet.inter measurableSet_Iio)
    have hg : Integrable ((rivalMax i ⁻¹' {y | y ∈ V ∧ y < x}).indicator
        fun w => U (v - rivalMax i w)) (Measure.pi μ) := by
      refine .of_bound (((hU.measurable.comp (measurable_const.sub
        (measurable_rivalMax i))).indicator hm).aestronglyMeasurable) (|U v| + |U (v - x)|)
        (.of_forall fun w => ?_)
      by_cases hw : w ∈ rivalMax i ⁻¹' {y | y ∈ V ∧ y < x}
      · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_le]
        have h₁ : U (v - rivalMax i w) ≤ U v := hU (by linarith [h.nonneg _ hw.1])
        have h₂ : U (v - x) ≤ U (v - rivalMax i w) := hU (by linarith [hw.2])
        constructor
        · linarith [neg_abs_le (U (v - x)), abs_nonneg (U v)]
        · linarith [le_abs_self (U v), abs_nonneg (U (v - x))]
      · rw [indicator_of_notMem hw, norm_zero]
        positivity
    refine hg.congr ?_
    filter_upwards [ae_win (b := id) (i := i) hwin h strictMonoOn_id x] with w hw
    simp only [id_eq] at hw
    rw [hw, rivalBid, rivalMax_update]
    by_cases hw' : w ∈ rivalMax i ⁻¹' {y | y ∈ V ∧ y < x}
    · rw [indicator_of_mem hw', indicator_of_mem hw', Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hw', indicator_of_notMem hw', zero_mul]
  refine integral_mono (hint x) (hint v) fun w => ?_
  simp only [rivalBid, rivalMax_update]
  rcases lt_trichotomy (rivalMax i w) v with hlt | heq | hlt
  · have h₁ : win (update w i v) i = 1 := hwin.eq_one _ _ fun j hj => by
      simpa [hj] using (rivalMax_lt_iff.1 hlt) j hj
    rw [h₁]
    exact mul_le_mul_of_nonneg_right (hwin.le_one _ _) (hU0 ▸ hU (by linarith))
  · simp [heq, hU0]
  · obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
    have h₁ : win (update w i v) i = 0 := hwin.eq_zero _ _ j (by simpa [hj, he] using hlt)
    rw [h₁, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hwin.nonneg _ _) (hU0 ▸ hU (by linarith))

/-! ### First-price auctions -/

private theorem expectedUtility_ownBid {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] {b : ℝ → ℝ} (hwin : IsHighestBidRule win)
    (h : IsValueSpace μ V) (hb : StrictMonoOn b V) (i : N) (v x : ℝ) :
    expectedUtility win ownBid U μ (fun _ => b) i v x =
      (rivalLaw μ i).real {y | y ∈ V ∧ b y < x} * U (v - x) := by
  rw [← (integrable_win hwin h hb x).2, ← integral_mul_const]
  simp only [expectedUtility, ownBid, update_self]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {b : ℝ → ℝ}

/-- A buyer with value `x` does not gain if she bids like a buyer with value `y`. -/
private theorem IsUtilityEquilibrium.prob_mul_le (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hb : StrictMonoOn b V)
    (heq : IsUtilityEquilibrium win ownBid U (fun _ => μ) V fun _ => b) (i : N) {x y : ℝ}
    (hx : x ∈ V) (hy : y ∈ V) :
    (rivalLaw (fun _ : N => μ) i).real (Iic y) * U (x - b y) ≤
      (rivalLaw (fun _ : N => μ) i).real (Iic x) * U (x - b x) := by
  have := (heq i x hx).2 (b y) (heq i y hy).1
  rwa [expectedUtility_ownBid hwin h hb, expectedUtility_ownBid hwin h hb, real_setOf_lt h hb hx,
    real_setOf_lt h hb hy] at this

/-- **Nobody bids above the own value.** This holds for every strictly increasing utility
function. -/
theorem IsUtilityEquilibrium.bid_le (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hU : StrictMono U) (hU0 : U 0 = 0) (hb : StrictMonoOn b V)
    (heq : IsUtilityEquilibrium win ownBid U (fun _ => μ) V fun _ => b) {v : ℝ} (hv : v ∈ V) :
    b v ≤ v := by
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  have hle : ∀ x ∈ V, 0 < x → b x ≤ x := fun x hx hx0 => by
    have h₀ := (heq i x hx).2 0 le_rfl
    rw [expectedUtility_ownBid hwin h hb, expectedUtility_ownBid hwin h hb,
      real_setOf_lt h hb hx] at h₀
    have hempty : {y | y ∈ V ∧ b y < 0} = (∅ : Set ℝ) :=
      eq_empty_of_forall_notMem fun y hy => hy.2.not_ge (heq i y hy.1).1
    rw [hempty, measureReal_empty, zero_mul] at h₀
    have hF := measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt (i := i) hpos h.zero_mem hx hx0)
    have h₁ : U 0 ≤ U (x - b x) := by
      rw [hU0]
      exact nonneg_of_mul_nonneg_right h₀ hF
    linarith [hU.le_iff_le.1 h₁]
  rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
  · exact (bid_zero_eq_zero i h hb (heq i 0 h.zero_mem).1 hle).le
  · exact hle v hv hv0

private theorem mul_le_mul_of_concaveOn (hU : ConcaveOn ℝ (Ici 0) U) (hU0 : U 0 = 0) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : U y * x ≤ U x * y := by
  have hy := hx.trans_le hxy
  have := hU.2 (mem_Ici.2 hy.le) (mem_Ici.2 le_rfl) (div_nonneg hx.le hy.le)
    (sub_nonneg.2 ((div_le_one hy).2 hxy)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, hU0, mul_zero, add_zero, div_mul_cancel₀ _ hy.ne'] at this
  rwa [div_mul_eq_mul_div, div_le_iff₀ hy, mul_comm x] at this

/-- The comparison of two buyers with values `x ≤ y`, for buyers who avoid risk. -/
private theorem mul_sub_le_mul_sub_of_concaveOn (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hU : StrictMono U) (hU0 : U 0 = 0) (hc : ConcaveOn ℝ (Ici 0) U) (hb : StrictMonoOn b V)
    (heq : IsUtilityEquilibrium win ownBid U (fun _ => μ) V fun _ => b) (i : N) {x y : ℝ}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≤ y) :
    (rivalLaw (fun _ : N => μ) i).real (Iic y) * (x - b y) ≤
      (rivalLaw (fun _ : N => μ) i).real (Iic x) * (x - b x) := by
  have hbx := heq.bid_le hwin h hpos hU hU0 hb hx
  rcases le_or_gt (x - b y) 0 with hle | hgt
  · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hle).trans
      (mul_nonneg measureReal_nonneg (sub_nonneg.2 hbx))
  · have hbxy := hb.monotoneOn hx hy hxy
    have hgt' : 0 < x - b x := by linarith
    have h₁ := heq.prob_mul_le hwin h hb i hx hy
    have h₂ := mul_le_mul_of_concaveOn hc hU0 hgt (by linarith : x - b y ≤ x - b x)
    have hUpos : 0 < U (x - b x) := hU0 ▸ hU hgt'
    have hF : 0 ≤ (rivalLaw (fun _ : N => μ) i).real (Iic y) := measureReal_nonneg
    refine le_of_mul_le_mul_right ?_ hUpos
    nlinarith [mul_le_mul_of_nonneg_left h₂ hF, mul_le_mul_of_nonneg_right h₁ hgt'.le]

/-- The payments of buyers who avoid risk grow at least as fast as the integral of the highest
other value. -/
private theorem allPayBid_sub_le (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hU : StrictMono U) (hU0 : U 0 = 0) (hc : ConcaveOn ℝ (Ici 0) U) (hb : StrictMonoOn b V)
    (heq : IsUtilityEquilibrium win ownBid U (fun _ => μ) V fun _ => b) (i : N) {x y : ℝ}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≤ y) :
    allPayBid (fun _ => μ) i y - (rivalLaw (fun _ : N => μ) i).real (Iic y) * b y ≤
      allPayBid (fun _ => μ) i x - (rivalLaw (fun _ : N => μ) i).real (Iic x) * b x := by
  refine le_of_sub_le_sub_mul_sub
    (D := fun t => allPayBid (fun _ => μ) i t - (rivalLaw (fun _ : N => μ) i).real (Iic t) * b t)
    (F := fun t => (rivalLaw (fun _ : N => μ) i).real (Iic t)) hxy fun s hs t ht hst => ?_
  have hsV := h.ordConnected.out hx hy hs
  have htV := h.ordConnected.out hx hy ht
  have h₁ := mul_sub_le_mul_sub_of_concaveOn hwin h hpos hU hU0 hc hb heq i hsV htV hst
  have h₂ := (h.mul_sub_le_integral (i := i) hst).2
  simp only [allPayBid]
  nlinarith

/-- **Buyers who avoid risk bid at least as much** as buyers who only look at the mean. All buyers
have the same concave utility function and use the same strictly increasing strategy.

Reference: `[MSZ20]`, Theorem 12.36. -/
theorem IsUtilityEquilibrium.firstPriceBid_le_bid (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hU : StrictMono U) (hU0 : U 0 = 0) (hc : ConcaveOn ℝ (Ici 0) U) (hb : StrictMonoOn b V)
    (heq : IsUtilityEquilibrium win ownBid U (fun _ => μ) V fun _ => b) (i : N) {v : ℝ}
    (hv : v ∈ V) : firstPriceBid (fun _ => μ) i v ≤ b v := by
  rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
  · exact (firstPriceBid_le h hv i).trans (heq i 0 hv).1
  · have hF := measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt (i := i) hpos h.zero_mem hv hv0)
    have key := allPayBid_sub_le hwin h hpos hU hU0 hc hb heq i h.zero_mem hv hv0.le
    have h0 := mul_nonneg (measureReal_nonneg (μ := rivalLaw (fun _ : N => μ) i) (s := Iic 0))
      (heq i 0 h.zero_mem).1
    rw [← measureReal_mul_firstPriceBid (μ := fun _ : N => μ) i v] at key
    have hz : allPayBid (fun _ : N => μ) i 0 = 0 := integral_Iic_zero h
    exact le_of_mul_le_mul_left (by linarith) hF

/-- A strictly concave function falls behind a line through zero, by an amount that is proportional
to the distance. -/
private theorem exists_mul_lt_of_strictConcaveOn (hU : StrictConcaveOn ℝ (Ici 0) U) (hU0 : U 0 = 0)
    {m v : ℝ} (hm : 0 < m) (hmv : m ≤ v) :
    ∃ q > 0, ∀ x y, m ≤ x → x ≤ y → x ≤ v → U y * x + q * (y - x) ≤ U x * y := by
  set p := m / 2 with hp
  have hp0 : 0 < p := by positivity
  have hpm : p < m := by linarith
  -- the function lies above the line through zero and its value at `m`
  have hκ : 0 < m * U p - p * U m := by
    have := hU.2 (mem_Ici.2 hm.le) (mem_Ici.2 le_rfl) hm.ne' (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hU0, mul_zero, add_zero] at this
    rw [show 1 / 2 * m = p by rw [hp]; ring] at this
    have hUp : U m / 2 < U p := by linarith
    have : p * U m < m * U p := by
      rw [hp] at hUp ⊢
      nlinarith
    linarith
  refine ⟨(m * U p - p * U m) / v, div_pos hκ (hm.trans_le hmv), fun x y hmx hxy hxv => ?_⟩
  have hx0 : 0 < x := hm.trans_le hmx
  have hpx : p < x := hpm.trans_le hmx
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hslope := hU.concaveOn.slope_anti_adjacent (mem_Ici.2 hp0.le)
    (mem_Ici.2 (hx0.le.trans hxy)) hpx hlt
  rw [div_le_div_iff₀ (sub_pos.2 hlt) (sub_pos.2 hpx)] at hslope
  -- the same line argument at `x`
  have hκx : m * U p - p * U m ≤ x * U p - p * U x := by
    have h₁ := mul_le_mul_of_concaveOn hU.concaveOn hU0 hm hmx
    have h₂ : 0 ≤ (x - m) * (m * U p - p * U m) := mul_nonneg (by linarith) hκ.le
    nlinarith
  have hxp : 0 < x - p := sub_pos.2 hpx
  have hdiv : (m * U p - p * U m) / v * (x - p) ≤ m * U p - p * U m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (hm.trans_le hmv)]
    exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
  refine le_of_mul_le_mul_right ?_ hxp
  nlinarith [mul_le_mul_of_nonneg_right (hdiv.trans hκx) (sub_nonneg.2 hxy)]

/-- **Buyers who avoid risk bid more.** If the utility function is strictly concave, then every
positive value bids more than in the auction of buyers who only look at the mean.

Reference: `[MSZ20]`, Theorem 12.36. The source assumes that `U` and `b` have derivatives. -/
theorem IsUtilityEquilibrium.firstPriceBid_lt_bid (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hU : StrictMono U) (hU0 : U 0 = 0) (hc : StrictConcaveOn ℝ (Ici 0) U) (hb : StrictMonoOn b V)
    (heq : IsUtilityEquilibrium win ownBid U (fun _ => μ) V fun _ => b) (i : N) {v : ℝ}
    (hv : v ∈ V) (hv0 : 0 < v) : firstPriceBid (fun _ => μ) i v < b v := by
  refine lt_of_le_of_ne (heq.firstPriceBid_le_bid hwin h hpos hU hU0 hc.concaveOn hb i hv)
    fun he => ?_
  set F : ℝ → ℝ := fun t => (rivalLaw (fun _ : N => μ) i).real (Iic t) with hFdef
  set G : ℝ → ℝ := allPayBid (fun _ : N => μ) i with hGdef
  have hFmono {x y : ℝ} (hxy : x ≤ y) : F x ≤ F y := measureReal_mono (Iic_subset_Iic.2 hxy)
  have hF1 (t : ℝ) : F t ≤ 1 := measureReal_le_one
  have hF0 (t : ℝ) : 0 ≤ F t := measureReal_nonneg
  have hG0 : G 0 = 0 := integral_Iic_zero h
  have hmem {t : ℝ} (ht : 0 ≤ t) (htv : t ≤ v) : t ∈ V := h.mem_of_le hv ht htv
  have hle {t : ℝ} (ht : t ∈ V) : b t ≤ t := heq.bid_le hwin h hpos hU hU0 hb ht
  -- the payments are equal for all values up to `v`
  have hpay {t : ℝ} (ht : 0 ≤ t) (htv : t ≤ v) : F t * b t = G t := by
    have h₁ := allPayBid_sub_le hwin h hpos hU hU0 hc.concaveOn hb heq i h.zero_mem (hmem ht htv) ht
    have h₂ := allPayBid_sub_le hwin h hpos hU hU0 hc.concaveOn hb heq i (hmem ht htv) hv htv
    have h₃ : F v * b v = G v := by
      rw [← he]
      exact measureReal_mul_firstPriceBid (μ := fun _ : N => μ) i v
    have h₄ := mul_nonneg (hF0 0) (heq i 0 h.zero_mem).1
    simp only [← hGdef] at h₁ h₂
    simp only [hFdef] at *
    linarith
  -- a lower bound for the gains of all values between `v / 2` and `v`
  set a := v / 4 with ha
  have ha0 : 0 < a := by positivity
  have hFa : 0 < F a :=
    measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt (i := i) hpos h.zero_mem
      (hmem ha0.le (by linarith)) ha0)
  set g := a * F a with hg
  have hg0 : 0 < g := mul_pos ha0 hFa
  have hgain {x : ℝ} (hx : 2 * a ≤ x) (hxv : x ≤ v) : g ≤ F x * (x - b x) := by
    have h₁ := mul_sub_integral_le (i := i) h x a
    have h₂ := mul_sub_integral_nonneg (i := i) h (hmem ha0.le (by linarith : a ≤ v))
    have h₃ := hpay (by linarith) hxv
    simp only [hGdef, allPayBid, hFdef] at h₃
    have h₄ : (x - a) * F a ≥ a * F a := mul_le_mul_of_nonneg_right (by linarith) hFa.le
    simp only [hFdef] at h₄ ⊢
    nlinarith
  obtain ⟨q, hq, hline⟩ := exists_mul_lt_of_strictConcaveOn hc hU0 (half_pos hg0)
    (by nlinarith [hF1 a] : g / 2 ≤ v)
  have hUv : 0 < U v := hU0 ▸ hU hv0
  set c := min (g / 2 / v) (F a * q / U v) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  -- the loss of a value `x` that bids like `y` is at least proportional to the change of the bid
  have hloss {x y : ℝ} (hx : 2 * a ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) :
      c * (b y - b x) ≤ F x * (x - b x) - F y * (x - b y) := by
    have hxV := hmem (by linarith) (hxy.trans hyv)
    have hyV := hmem (by linarith) hyv
    have hbxy : b x ≤ b y := hb.monotoneOn hxV hyV hxy
    have hbx0 : 0 ≤ b x := (heq i x hxV).1
    have hgx := hgain hx (hxy.trans hyv)
    rcases le_or_gt (x - b y) (g / 2) with hsmall | hlarge
    · have h₁ : F y * (x - b y) ≤ g / 2 := by
        rcases le_or_gt (x - b y) 0 with h0 | h0
        · exact (mul_nonpos_of_nonneg_of_nonpos (hF0 y) h0).trans (half_pos hg0).le
        · exact (mul_le_of_le_one_left h0.le (hF1 y)).trans hsmall
      have h₂ : c * (b y - b x) ≤ g / 2 / v * v :=
        mul_le_mul (min_le_left _ _) (by linarith [hle hyV]) (by linarith) (by positivity)
      rw [div_mul_cancel₀ _ hv0.ne'] at h₂
      linarith
    · have hxy' : x - b y ≤ x - b x := by linarith
      have hxv' : x - b y ≤ v := by linarith [(heq i y hyV).1]
      have h₁ := hline _ _ hlarge.le hxy' hxv'
      have h₂ := heq.prob_mul_le hwin h hb i hxV hyV
      have hx0 : 0 < x - b y := (half_pos hg0).trans hlarge
      have hUx : 0 < U (x - b y) := hU0 ▸ hU hx0
      have h₃ : c * U (x - b y) ≤ F x * q := by
        calc c * U (x - b y) ≤ F a * q / U v * U v :=
              mul_le_mul (min_le_right _ _) (hU.monotone hxv') hUx.le (by positivity)
          _ = F a * q := div_mul_cancel₀ _ hUv.ne'
          _ ≤ F x * q := mul_le_mul_of_nonneg_right (hFmono (by linarith)) hq.le
      refine le_of_mul_le_mul_right ?_ hUx
      have h₄ := mul_le_mul_of_nonneg_left h₁ (hF0 x)
      have h₅ := mul_le_mul_of_nonneg_right h₂ hx0.le
      have h₆ := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.2 hbxy)
      simp only [hFdef] at *
      nlinarith
  -- so the bids do not change between `v / 2` and `v`
  have hbv : b v ≤ b (2 * a) := by
    refine le_of_sub_le_sub_mul_sub (F := fun t => F t / c) (by linarith) fun x hx y hy hxy => ?_
    have h₁ := hloss hx.1 hxy hy.2
    have h₂ := (h.mul_sub_le_integral (i := i) hxy).2
    have h₃ := hpay (by linarith [hx.1]) (hxy.trans hy.2)
    have h₄ := hpay (by linarith [hx.1]) hy.2
    rw [← sub_div, div_mul_eq_mul_div, le_div_iff₀ hc0]
    simp only [hGdef, allPayBid, hFdef] at *
    nlinarith
  exact hbv.not_gt (hb (hmem (by linarith) (by linarith)) hv (by linarith))

/-- **Buyers who seek risk bid at most as much** as buyers who only look at the mean.

Reference: `[MSZ20]`, Exercise 12.26. -/
theorem IsUtilityEquilibrium.bid_le_firstPriceBid (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hU : StrictMono U) (hU0 : U 0 = 0) (hc : ConvexOn ℝ (Ici 0) U) (hb : StrictMonoOn b V)
    (heq : IsUtilityEquilibrium win ownBid U (fun _ => μ) V fun _ => b) (i : N) {v : ℝ}
    (hv : v ∈ V) : b v ≤ firstPriceBid (fun _ => μ) i v := by
  have hb0 : b 0 = 0 :=
    le_antisymm (heq.bid_le hwin h hpos hU hU0 hb h.zero_mem) (heq i 0 h.zero_mem).1
  rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
  · rw [hb0, firstPriceBid, setAverage_eq, integral_Iic_zero h, smul_zero]
  have hF := measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt (i := i) hpos h.zero_mem hv hv0)
  have key := le_of_sub_le_sub_mul_sub
    (D := fun t => (rivalLaw (fun _ : N => μ) i).real (Iic t) * b t - allPayBid (fun _ => μ) i t)
    (F := fun t => (rivalLaw (fun _ : N => μ) i).real (Iic t)) hv0.le fun x hx y hy hxy => by
      have hxV := h.mem_of_le hv hx.1 hx.2
      have hyV := h.mem_of_le hv hy.1 hy.2
      have hby := heq.bid_le hwin h hpos hU hU0 hb hyV
      have hbxy := hb.monotoneOn hxV hyV hxy
      have hFx : 0 ≤ (rivalLaw (fun _ : N => μ) i).real (Iic x) := measureReal_nonneg
      have hFy : 0 ≤ (rivalLaw (fun _ : N => μ) i).real (Iic y) := measureReal_nonneg
      have h₁ := heq.prob_mul_le hwin h hb i hyV hxV
      have h₂ : (rivalLaw (fun _ : N => μ) i).real (Iic x) * (y - b x) ≤
          (rivalLaw (fun _ : N => μ) i).real (Iic y) * (y - b y) := by
        rcases (by linarith : y - b y ≤ y - b x).eq_or_lt with he | hlt
        · rw [← he]
          exact mul_le_mul_of_nonneg_right (measureReal_mono (Iic_subset_Iic.2 hxy))
            (by linarith)
        · have hUpos : 0 < U (y - b x) := hU0 ▸ hU (by linarith)
          have h₃ : U (y - b y) * (y - b x) ≤ U (y - b x) * (y - b y) := by
            rcases (sub_nonneg.2 hby).eq_or_lt with h0 | h0
            · rw [← h0, hU0, zero_mul, mul_zero]
            · have := mul_le_mul_of_concaveOn (U := fun t => -U t) hc.neg (by simp [hU0]) h0 hlt.le
              linarith
          refine le_of_mul_le_mul_right ?_ hUpos
          nlinarith [mul_le_mul_of_nonneg_left h₃ hFy,
            mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ y - b x)]
      have h₄ := (h.mul_sub_le_integral (i := i) hxy).1
      simp only [allPayBid]
      nlinarith
  have hz : allPayBid (fun _ : N => μ) i 0 = 0 := integral_Iic_zero h
  rw [← measureReal_mul_firstPriceBid (μ := fun _ : N => μ) i v] at key
  simp only [hz, hb0, mul_zero, sub_zero] at key
  exact le_of_mul_le_mul_left (sub_nonpos.1 key) hF

/-! ### The revenue -/

omit [DecidableEq N] [Nontrivial N] [NullSingletonClass μ] in
private theorem integrable_payment (h : IsValueSpace (fun _ : N => μ) V) (hb : MonotoneOn b V)
    (hle : ∀ v ∈ V, 0 ≤ b v ∧ b v ≤ v) (hint : Integrable (fun v => v) μ) (i : N) :
    Integrable (fun v => (rivalLaw (fun _ : N => μ) i).real (Iic v) * b v) μ := by
  refine integrable_of_le_id (i := i) h (fun x hx y hy hxy => ?_) hint fun v hv => ⟨?_, ?_⟩
  · exact mul_le_mul (measureReal_mono (Iic_subset_Iic.2 hxy)) (hb hx hy hxy) (hle x hx).1
      measureReal_nonneg
  · exact mul_nonneg measureReal_nonneg (hle v hv).1
  · exact (mul_le_of_le_one_left (hle v hv).1 measureReal_le_one).trans (hle v hv).2

/-- **The seller prefers first prices.** If all buyers have the same strictly concave utility
function, then the first-price auction gives a higher expected revenue than the second-price
auction.

Reference: `[MSZ20]`, Corollary 12.37. -/
theorem IsUtilityEquilibrium.revenue_secondPrice_lt (hwin : IsHighestBidRule win)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hint : Integrable (fun v => v) μ) (hU : StrictMono U) (hU0 : U 0 = 0)
    (hc : StrictConcaveOn ℝ (Ici 0) U) (hb : StrictMonoOn b V)
    (heq : IsUtilityEquilibrium win ownBid U (fun _ => μ) V fun _ => b) :
    (secondPrice win).revenue (fun _ => μ) (fun _ v => v) <
      (firstPrice win).revenue (fun _ => μ) fun _ => b := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty N)
  have hle (v : ℝ) (hv : v ∈ V) : 0 ≤ b v ∧ b v ≤ v :=
    ⟨(heq i₀ v hv).1, heq.bid_le hwin h hpos hU hU0 hb hv⟩
  rw [← (revenue_firstPrice_eq hwin h hpos hint).1, revenue_firstPrice hwin h hpos hint,
    revenue_firstPrice_eq_sum hwin h hb hle fun _ => hint]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have hi := integrable_payment h hb.monotoneOn hle hint i
  have hi' : Integrable (allPayBid (fun _ : N => μ) i) μ := by
    have := integrable_payment h (strictMonoOn_firstPriceBid h hpos i).monotoneOn
      (fun v hv => ⟨?_, firstPriceBid_le h hv i⟩) hint i
    · simpa only [measureReal_mul_firstPriceBid] using this
    · have h0 : firstPriceBid (fun _ : N => μ) i 0 = 0 := by
        rw [firstPriceBid, setAverage_eq, integral_Iic_zero h, smul_zero]
      exact h0.ge.trans
        ((strictMonoOn_firstPriceBid h hpos i).monotoneOn h.zero_mem hv (h.nonneg v hv))
  have hlt : ∀ᵐ v ∂μ, allPayBid (fun _ : N => μ) i v <
      (rivalLaw (fun _ : N => μ) i).real (Iic v) * b v := by
    filter_upwards [h.ae_mem i, compl_mem_ae_iff.2 (measure_singleton (μ := μ) 0)] with v hv hne
    have hv0 : 0 < v := lt_of_le_of_ne (h.nonneg v hv) (Ne.symm hne)
    rw [← measureReal_mul_firstPriceBid]
    exact mul_lt_mul_of_pos_left (heq.firstPriceBid_lt_bid hwin h hpos hU hU0 hc hb i hv hv0)
      (measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt (i := i) hpos h.zero_mem hv hv0))
  refine lt_of_le_of_ne (integral_mono_ae hi' hi (hlt.mono fun v hv => hv.le)) fun he => ?_
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (hlt.mono fun v hv => (sub_pos.2 hv).le)
    (hi.sub hi')).1 (by rw [integral_sub hi hi', he, sub_self])
  obtain ⟨v, hv, hv'⟩ := (hlt.and h0).exists
  exact (sub_pos.2 hv).ne' hv'

/-! ### An equilibrium for power functions -/

/-- The equilibrium bid of a buyer with the utility `x ^ c`. Here `F` is the distribution function
of the highest other value.

Reference: `[MSZ20]`, equation (12.209). -/
@[expose]
noncomputable def powerBid (c : ℝ) (μ : N → Measure ℝ) (i : N) (v : ℝ) : ℝ :=
  v - (∫ t in (0)..v, (rivalLaw μ i).real (Iic t) ^ c⁻¹) / (rivalLaw μ i).real (Iic v) ^ c⁻¹

section Power

variable {c : ℝ}

omit [DecidableEq N] [Nontrivial N] [NullSingletonClass μ] in
private theorem monotone_rpow (hc : 0 < c) (i : N) :
    Monotone fun t => (rivalLaw (fun _ : N => μ) i).real (Iic t) ^ c⁻¹ := fun _ _ hst =>
  Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (Iic_subset_Iic.2 hst))
    (inv_nonneg.2 hc.le)

/-- The increment of the integral of an increasing function is at most the length of the interval
times the last value. -/
private theorem integral_sub_le {H : ℝ → ℝ} (hH : Monotone H) (x y : ℝ) :
    (∫ t in (0)..y, H t) - ∫ t in (0)..x, H t ≤ (y - x) * H y := by
  rw [intervalIntegral.integral_interval_sub_left hH.intervalIntegrable hH.intervalIntegrable]
  rcases le_total x y with hxy | hyx
  · calc ∫ t in x..y, H t ≤ ∫ _ in x..y, H y :=
          intervalIntegral.integral_mono_on hxy hH.intervalIntegrable
            intervalIntegrable_const fun t ht => hH ht.2
      _ = _ := by simp
  · rw [intervalIntegral.integral_symm]
    have : ∫ _ in y..x, H y ≤ ∫ t in y..x, H t :=
      intervalIntegral.integral_mono_on hyx intervalIntegrable_const
        hH.intervalIntegrable fun t ht => hH ht.1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

omit [DecidableEq N] [NullSingletonClass μ] in
private theorem rpow_mul_sub_powerBid (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (i : N) {v : ℝ} (hv : v ∈ V) :
    (rivalLaw (fun _ : N => μ) i).real (Iic v) ^ c⁻¹ * (v - powerBid c (fun _ => μ) i v) =
      ∫ t in (0)..v, (rivalLaw (fun _ : N => μ) i).real (Iic t) ^ c⁻¹ := by
  rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
  · simp [powerBid]
  · have hF := measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt (i := i) hpos h.zero_mem hv hv0)
    have := Real.rpow_pos_of_pos hF c⁻¹
    rw [powerBid]
    field_simp
    ring

omit [DecidableEq N] [NullSingletonClass μ] in
/-- The bid lies between zero and the value. -/
theorem powerBid_mem (hc : 0 < c) (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (i : N) {v : ℝ} (hv : v ∈ V) :
    0 ≤ powerBid c (fun _ => μ) i v ∧ powerBid c (fun _ => μ) i v ≤ v := by
  rcases (h.nonneg v hv).eq_or_lt with rfl | hv0
  · simp [powerBid]
  have hF := measureReal_nonneg.trans_lt (rivalLaw_real_Iic_lt (i := i) hpos h.zero_mem hv hv0)
  have hH := Real.rpow_pos_of_pos hF c⁻¹
  have h₁ := rpow_mul_sub_powerBid (c := c) h hpos i hv
  have h₂ := integral_sub_le (monotone_rpow (μ := μ) hc i) 0 v
  have h₃ : 0 ≤ ∫ t in (0)..v, (rivalLaw (fun _ : N => μ) i).real (Iic t) ^ c⁻¹ :=
    intervalIntegral.integral_nonneg hv0.le fun t _ => Real.rpow_nonneg measureReal_nonneg _
  rw [intervalIntegral.integral_same, sub_zero, sub_zero, ← h₁, mul_comm v] at h₂
  rw [← h₁] at h₃
  exact ⟨by linarith [le_of_mul_le_mul_left h₂ hH],
    sub_nonneg.1 (nonneg_of_mul_nonneg_right h₃ hH)⟩

omit [DecidableEq N] [NullSingletonClass μ] in
/-- Higher values bid more. -/
theorem strictMonoOn_powerBid (hc : 0 < c) (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (i : N) :
    StrictMonoOn (powerBid c (fun _ => μ) i) V := fun x hx y hy hxy => by
  obtain ⟨m, hxm, hmy⟩ := exists_between hxy
  have hm : m ∈ V := h.ordConnected.out hx hy ⟨hxm.le, hmy.le⟩
  have hrpow {s t : ℝ} (hs : s ∈ V) (ht : t ∈ V) (hst : s < t) :
      (rivalLaw (fun _ : N => μ) i).real (Iic s) ^ c⁻¹ <
        (rivalLaw (fun _ : N => μ) i).real (Iic t) ^ c⁻¹ :=
    Real.rpow_lt_rpow measureReal_nonneg (rivalLaw_real_Iic_lt (i := i) hpos hs ht hst)
      (inv_pos.2 hc)
  have h₁ := rpow_mul_sub_powerBid (c := c) h hpos i hx
  have h₂ := rpow_mul_sub_powerBid (c := c) h hpos i hy
  have h₃ := integral_sub_le (monotone_rpow (μ := μ) hc i) x m
  have h₄ := integral_sub_le (monotone_rpow (μ := μ) hc i) m y
  have h₅ := (powerBid_mem hc h hpos i hx).2
  have h₆ := hrpow hm hy hmy
  have h₇ := hrpow hx hm hxm
  have h₈ : 0 ≤ (rivalLaw (fun _ : N => μ) i).real (Iic x) ^ c⁻¹ :=
    Real.rpow_nonneg measureReal_nonneg _
  beta_reduce at h₃ h₄
  by_contra! hle
  nlinarith

/-- **An equilibrium for the utility `x ^ c`.** A buyer who gets `x ^ c` from the gain `x ≥ 0`, and
nothing or less from a loss, bids `powerBid c`. She avoids risk for `c < 1` and seeks it for
`c > 1`.

Reference: `[MSZ20]`, Exercise 12.27. -/
theorem isUtilityEquilibrium_powerBid (hwin : IsHighestBidRule win) (hc : 0 < c)
    (h : IsValueSpace (fun _ : N => μ) V) (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y))
    (hU : ∀ x, 0 ≤ x → U x = x ^ c) (hU' : ∀ x < 0, U x ≤ 0) :
    IsUtilityEquilibrium win ownBid U (fun _ => μ) V (powerBid c fun _ => μ) := by
  intro i v hv
  have hβ : (powerBid c fun _ : N => μ) = fun _ => powerBid c (fun _ => μ) i :=
    funext₂ fun j v => by simp only [powerBid, rivalLaw_const_eq μ j i]
  have hb := strictMonoOn_powerBid hc h hpos i
  have hmem := powerBid_mem hc h hpos i hv
  have hW := rpow_mul_sub_powerBid (c := c) h hpos i hv
  have hW' (a : ℝ) (ha : a ∈ V) := rpow_mul_sub_powerBid (c := c) h hpos i ha
  have hrpow (t : ℝ) (ht : 0 ≤ t) : (t ^ c⁻¹) ^ c = t := by
    rw [← Real.rpow_mul ht, inv_mul_cancel₀ hc.ne', Real.rpow_one]
  rw [hβ]
  set g := powerBid c (fun _ : N => μ) i
  set ν := rivalLaw (fun _ : N => μ) i
  have hF0 (t : ℝ) : 0 ≤ ν.real (Iic t) := measureReal_nonneg
  set W := ∫ t in (0)..v, ν.real (Iic t) ^ c⁻¹ with hWdef
  have hW0 : 0 ≤ W := intervalIntegral.integral_nonneg (h.nonneg v hv)
    fun t _ => Real.rpow_nonneg (hF0 t) _
  refine ⟨hmem.1, fun x _ => ?_⟩
  rw [expectedUtility_ownBid hwin h hb, expectedUtility_ownBid hwin h hb, real_setOf_lt h hb hv]
  -- in equilibrium, the buyer gets `W ^ c`
  have hval : ν.real (Iic v) * U (v - g v) = W ^ c := by
    rw [hU _ (sub_nonneg.2 hmem.2), ← hW,
      Real.mul_rpow (Real.rpow_nonneg (hF0 v) _) (sub_nonneg.2 hmem.2), hrpow _ (hF0 v)]
  rw [hval]
  rcases lt_trichotomy v x with hvx | rfl | hxv
  · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (hU' _ (by linarith))).trans
      (Real.rpow_nonneg hW0 c)
  · rw [sub_self, hU 0 le_rfl, Real.zero_rpow hc.ne', mul_zero]
    exact Real.rpow_nonneg hW0 c
  · have hvx : 0 < v - x := sub_pos.2 hxv
    have hpow : 0 < (v - x) ^ c := Real.rpow_pos_of_pos hvx c
    rw [hU _ hvx.le, ← le_div_iff₀ hpow, ← Real.div_rpow hW0 hvx.le]
    refine real_lower_le h.ordConnected hb.monotoneOn (by positivity) fun a ha hax => ?_
    rw [← hrpow _ (hF0 a)]
    refine Real.rpow_le_rpow (Real.rpow_nonneg (hF0 a) _) ?_ hc.le
    rw [le_div_iff₀ hvx]
    have h₁ := integral_sub_le (monotone_rpow (μ := μ) hc i) v a
    have h₂ := hW' a ha
    have h₃ : 0 ≤ ν.real (Iic a) ^ c⁻¹ := Real.rpow_nonneg (hF0 a) _
    beta_reduce at h₁
    nlinarith

end Power

end

end GameTheoryLib.SealedBidAuction
