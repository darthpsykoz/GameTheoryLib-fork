module

public import GameTheoryLib.Information.Auctions.Rivals

import GameTheoryLib.MathlibExtras.ProductMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# Who wins if all buyers use the same strategy

All buyers use the same strictly increasing strategy `b`. A buyer who bids `x` then wins if the
bid of the highest other value is below `x`. Ties have probability zero. This file computes the
probability to win, also for bids that no other buyer makes, and shows that the payments are
integrable.
-/

namespace GameTheoryLib.SealedBidAuction

public section

open Function MathlibExtras MeasureTheory Set

variable {N : Type*} [Fintype N] {win : (N → ℝ) → N → ℝ} {μ : N → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {V : Set ℝ} {b : ℝ → ℝ} {i : N}

/-! ### The highest value of the others -/

/-- The highest of the other values is at most `c` when all of them are. If all values have the law
`μ`, this has probability `μ (Iic c) ^ (n - 1)`.

Reference: `[MSZ20]`, equation (12.48). -/
theorem rivalLaw_const_Iic [Nontrivial N] (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : N) (c : ℝ) :
    rivalLaw (fun _ => μ) i (Iic c) = μ (Iic c) ^ (Fintype.card N - 1) := by
  classical
  have hset : rivalMax i ⁻¹' Iic c = univ.pi (update (fun _ => Iic c) i univ) := by
    ext w
    simp only [mem_preimage, mem_Iic, mem_univ_pi]
    refine ⟨fun h j => ?_, fun h => ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using (le_rivalMax hj).trans h
    · obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
      simpa [hj, he] using h j
  rw [rivalLaw, Measure.map_apply (measurable_rivalMax i) measurableSet_Iic, hset, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, measure_univ, one_mul,
    Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)],
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- If all values have the same law, then the highest value of the others has the same law for every
buyer. -/
theorem rivalLaw_const_eq [Nontrivial N] (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : N) :
    rivalLaw (fun _ => μ) i = rivalLaw (fun _ => μ) j :=
  Measure.ext_of_Iic _ _ fun c => by rw [rivalLaw_const_Iic, rivalLaw_const_Iic]

variable [Nontrivial N]

/-- The distribution function of the highest other value is strictly increasing on the possible
values, if every interval of possible values has a positive probability. -/
theorem rivalLaw_real_Iic_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : x < y) :
    (rivalLaw (fun _ : N => μ) i).real (Iic x) < (rivalLaw (fun _ : N => μ) i).real (Iic y) := by
  have hlt : μ.real (Iic x) < μ.real (Iic y) := by
    have h₁ : 0 < μ.real (Ioo x y) :=
      ENNReal.toReal_pos (hpos x hx y hy hxy).ne' (measure_ne_top _ _)
    have h₂ : μ.real (Iic x) + μ.real (Ioo x y) ≤ μ.real (Iic y) := by
      rw [← measureReal_union _ measurableSet_Ioo]
      · exact measureReal_mono (union_subset (Iic_subset_Iic.2 hxy.le) fun t ht => ht.2.le)
      · exact disjoint_left.2 fun t ht ht' => (not_lt.2 (mem_Iic.1 ht)) ht'.1
    linarith
  simp only [measureReal_def, rivalLaw_const_Iic, ENNReal.toReal_pow]
  exact pow_lt_pow_left₀ hlt measureReal_nonneg (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)

omit [Fintype N] [∀ i, IsProbabilityMeasure (μ i)] [Nontrivial N] in
private theorem ordConnected_lower (hV : V.OrdConnected) (hb : MonotoneOn b V) (x : ℝ) :
    ({y | y ∈ V ∧ b y < x} : Set ℝ).OrdConnected :=
  ⟨fun _ hp _ hq _ hr => ⟨hV.out hp.1 hq.1 hr,
    (hb (hV.out hp.1 hq.1 hr) hq.1 hr.2).trans_lt hq.2⟩⟩

/-- If `Y ≤ a` has probability at most `c` for every `a` with a bid below `x`, then the bid of `Y`
is below `x` with probability at most `c`. -/
theorem real_lower_le (hV : V.OrdConnected) (hb : MonotoneOn b V) {ν : Measure ℝ}
    [IsFiniteMeasure ν] {x c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ V, b a < x → ν.real (Iic a) ≤ c) :
    ν.real {y | y ∈ V ∧ b y < x} ≤ c := by
  set S : Set ℝ := {y | y ∈ V ∧ b y < x}
  -- a countable part of `S` that is cofinal in `S`
  obtain ⟨T, hTS, hTc, hT⟩ : ∃ T ⊆ S, T.Countable ∧ ∀ y ∈ S, ∃ t ∈ T, y ≤ t := by
    by_cases hmax : ∃ m ∈ S, ∀ y ∈ S, y ≤ m
    · obtain ⟨m, hm, hm'⟩ := hmax
      exact ⟨{m}, singleton_subset_iff.2 hm, countable_singleton m, fun y hy => ⟨m, rfl, hm' y hy⟩⟩
    · push Not at hmax
      refine ⟨S ∩ range ((↑) : ℚ → ℝ), inter_subset_left,
        (countable_range _).mono inter_subset_right, fun y hy => ?_⟩
      obtain ⟨z, hz, hyz⟩ := hmax y hy
      obtain ⟨q, hyq, hqz⟩ := exists_rat_btwn hyz
      exact ⟨q, ⟨(ordConnected_lower hV hb x).out hy hz ⟨hyq.le, hqz.le⟩, q, rfl⟩, hyq.le⟩
  have hsub : S ⊆ ⋃ t : T, Iic (t : ℝ) := fun y hy => by
    obtain ⟨t, ht, hyt⟩ := hT y hy
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hyt⟩
  have := hTc.to_subtype
  have hle : ν S ≤ ENNReal.ofReal c := by
    refine (measure_mono hsub).trans ?_
    rw [Directed.measure_iUnion]
    · refine iSup_le fun t => ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h t (hTS t.2).1 (hTS t.2).2)
    · intro s t
      rcases le_total s t with hst | hst
      · exact ⟨t, Iic_subset_Iic.2 hst, subset_rfl⟩
      · exact ⟨s, subset_rfl, Iic_subset_Iic.2 hst⟩
  exact ENNReal.toReal_le_of_le_ofReal hc hle

variable [∀ i, NullSingletonClass (μ i)]

/-- A buyer who bids like a buyer with value `v` wins if and only if all other values are below `v`,
up to probability zero. -/
theorem real_setOf_lt (h : IsValueSpace μ V) (hb : StrictMonoOn b V) {v : ℝ} (hv : v ∈ V) :
    (rivalLaw μ i).real {y | y ∈ V ∧ b y < b v} = (rivalLaw μ i).real (Iic v) := by
  refine measureReal_congr ?_
  filter_upwards [h.ae_rivalLaw, compl_mem_ae_iff.2 (measure_singleton (μ := rivalLaw μ i) v)]
    with y hy hne
  refine ⟨fun hlt => ((hb.lt_iff_lt hy hv).1 hlt.2).le, fun hle => ⟨hy, ?_⟩⟩
  exact (hb.lt_iff_lt hy hv).2 (lt_of_le_of_ne hle hne)

omit [∀ i, NullSingletonClass (μ i)] in
/-- All buyers use the same increasing strategy, and almost surely nobody bids `x`. Then a buyer who
bids `x` wins if and only if the bid of the highest other value is below `x`, almost surely. -/
theorem ae_win_of_ne [DecidableEq N] (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : MonotoneOn b V) {x : ℝ} (hne : ∀ᵐ w ∂Measure.pi μ, ∀ j, w j ∈ V → b (w j) ≠ x) :
    ∀ᵐ w ∂Measure.pi μ, win (update (fun j => b (w j)) i x) i =
      (rivalMax i ⁻¹' {y | y ∈ V ∧ b y < x}).indicator 1 w := by
  filter_upwards [h.ae_pi, hne] with w hw hne
  obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
  by_cases hlt : b (rivalMax i w) < x
  · rw [indicator_of_mem (by exact ⟨he ▸ hw j, hlt⟩)]
    refine hwin.eq_one _ _ fun k hk => ?_
    rw [update_self, update_of_ne hk]
    exact (hb (hw k) (he ▸ hw j) (le_rivalMax hk)).trans_lt hlt
  · rw [indicator_of_notMem (by exact fun hm => hlt hm.2)]
    refine hwin.eq_zero _ _ j ?_
    rw [update_self, update_of_ne hj]
    exact lt_of_le_of_ne (he ▸ not_lt.1 hlt) (hne j (hw j)).symm

/-- If higher values bid more, then a buyer who bids `x` wins if and only if the bid of the highest
other value is below `x`, almost surely. -/
theorem ae_win [DecidableEq N] (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (x : ℝ) :
    ∀ᵐ w ∂Measure.pi μ, win (update (fun j => b (w j)) i x) i =
      (rivalMax i ⁻¹' {y | y ∈ V ∧ b y < x}).indicator 1 w := by
  refine ae_win_of_ne hwin h hb.monotoneOn ?_
  by_cases hx : ∃ z ∈ V, b z = x
  · obtain ⟨z, hz, rfl⟩ := hx
    filter_upwards [ae_pi_ne (μ := μ) z] with w hw j hj he
    exact hw j (hb.injOn hj hz he)
  · exact .of_forall fun w j hj he => hx ⟨_, hj, he⟩

omit [Nontrivial N] [∀ i, NullSingletonClass (μ i)] in
private theorem integrable_indicator (hV : V.OrdConnected) (hb : MonotoneOn b V) (x : ℝ) :
    Integrable ((rivalMax i ⁻¹' {y | y ∈ V ∧ b y < x}).indicator (1 : (N → ℝ) → ℝ))
      (Measure.pi μ) ∧
    ∫ w, (rivalMax i ⁻¹' {y | y ∈ V ∧ b y < x}).indicator (1 : (N → ℝ) → ℝ) w ∂Measure.pi μ =
      (rivalLaw μ i).real {y | y ∈ V ∧ b y < x} := by
  have hS := (ordConnected_lower hV hb x).measurableSet
  have hm := measurable_rivalMax i hS
  exact ⟨(integrable_const (1 : ℝ)).indicator hm, by
    rw [integral_indicator_one hm, rivalLaw, map_measureReal_apply (measurable_rivalMax i) hS]⟩

/-- The probability to win with the bid `x` is the probability that the bid of the highest other
value is below `x`. -/
theorem integrable_win [DecidableEq N] (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (x : ℝ) :
    Integrable (fun w => win (update (fun j => b (w j)) i x) i) (Measure.pi μ) ∧
    ∫ w, win (update (fun j => b (w j)) i x) i ∂Measure.pi μ =
      (rivalLaw μ i).real {y | y ∈ V ∧ b y < x} := by
  obtain ⟨h₁, h₂⟩ := integrable_indicator (μ := μ) (i := i) h.ordConnected hb.monotoneOn x
  have hae := ae_win (i := i) hwin h hb x
  exact ⟨h₁.congr (Filter.EventuallyEq.symm hae), (integral_congr_ae hae).trans h₂⟩

omit [∀ i, NullSingletonClass (μ i)] in
/-- A payment that is made only by the winner is integrable, if it is bounded whenever the bid of
the highest other value is below `x`. -/
theorem integrable_win_mul_of_bdd [DecidableEq N] (hwin : IsHighestBidRule win)
    (h : IsValueSpace μ V) (hb : MonotoneOn b V) {x : ℝ}
    (hne : ∀ᵐ w ∂Measure.pi μ, ∀ j, w j ∈ V → b (w j) ≠ x) {f : (N → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hle : ∀ w, rivalMax i w ∈ V → b (rivalMax i w) < x → |f w| ≤ C) :
    Integrable (fun w => win (update (fun j => b (w j)) i x) i * f w) (Measure.pi μ) := by
  have hm : MeasurableSet (rivalMax i ⁻¹' {y | y ∈ V ∧ b y < x} : Set (N → ℝ)) :=
    measurable_rivalMax i (ordConnected_lower h.ordConnected hb x).measurableSet
  have hg : Integrable ((rivalMax i ⁻¹' {y | y ∈ V ∧ b y < x}).indicator f) (Measure.pi μ) := by
    refine .of_bound (hf.indicator hm) C (.of_forall fun w => ?_)
    by_cases hw : w ∈ rivalMax i ⁻¹' {y | y ∈ V ∧ b y < x}
    · rw [indicator_of_mem hw]
      exact hle w hw.1 hw.2
    · rwa [indicator_of_notMem hw, norm_zero]
  refine hg.congr ?_
  filter_upwards [ae_win_of_ne (i := i) hwin h hb hne] with w hw
  rw [hw]
  by_cases hw' : w ∈ rivalMax i ⁻¹' {y | y ∈ V ∧ b y < x}
  · rw [indicator_of_mem hw', indicator_of_mem hw', Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hw', indicator_of_notMem hw', zero_mul]

omit [Fintype N] [Nontrivial N] in
/-- If all buyers use the same strictly increasing strategy, then the highest value wins. -/
theorem isEfficient_of_strictMonoOn {A : SealedBidAuction N} (hwin : IsHighestBidRule A.win)
    (hb : StrictMonoOn b V) : A.IsEfficient V fun _ => b := fun _ hw i =>
  ⟨fun h => hwin.eq_one _ _ fun j hj => hb (hw j) (hw i) (h j hj),
    fun ⟨j, hj⟩ => hwin.eq_zero _ _ j (hb (hw i) (hw j) hj)⟩

/-! ### The integral of the highest other value -/

omit [∀ i, NullSingletonClass (μ i)] in
/-- The payoff at a value `v`, if the payment is the integral of the highest other value, is at
least the payoff of a buyer who acts like a buyer with value `a`. -/
theorem mul_sub_integral_le (h : IsValueSpace μ V) (v a : ℝ) :
    v * (rivalLaw μ i).real (Iic a) - ∫ y in Iic a, y ∂rivalLaw μ i ≤
      v * (rivalLaw μ i).real (Iic v) - ∫ y in Iic v, y ∂rivalLaw μ i := by
  rcases le_total a v with hav | hav
  · linarith [(h.mul_sub_le_integral (i := i) hav).2]
  · linarith [(h.mul_sub_le_integral (i := i) hav).1]

omit [∀ i, NullSingletonClass (μ i)] in
/-- The integral of the highest other value up to zero is zero. -/
theorem integral_Iic_zero (h : IsValueSpace μ V) : ∫ y in Iic 0, y ∂rivalLaw μ i = 0 := by
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h.ae_rivalLaw] with y hy hy0
  exact le_antisymm hy0 (h.nonneg y hy)

omit [∀ i, NullSingletonClass (μ i)] in
/-- The payoff of a buyer who pays the integral of the highest other value is nonnegative. -/
theorem mul_sub_integral_nonneg (h : IsValueSpace μ V) {v : ℝ} (hv : v ∈ V) :
    0 ≤ v * (rivalLaw μ i).real (Iic v) - ∫ y in Iic v, y ∂rivalLaw μ i := by
  refine le_trans ?_ (mul_sub_integral_le h v 0)
  rw [integral_Iic_zero h, sub_zero]
  exact mul_nonneg (h.nonneg v hv) measureReal_nonneg

/-! ### Integrable payments -/

omit [Nontrivial N] in
/-- The values of two buyers are different, almost surely. -/
theorem ae_pi_ne_self (i : N) :
    ∀ᵐ w ∂Measure.pi μ, ∀ j, j ≠ i → w j ≠ w i := by
  classical
  have hmap := map_update_prod_pi μ i (μ i)
  rw [update_eq_self] at hmap
  have hm : MeasurableSet {w : N → ℝ | ∀ j, j ≠ i → w j ≠ w i} := by
    simp only [ofPred_forall]
    exact .iInter fun j => .iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).compl
  rw [← hmap, ae_map_iff (measurable_update_prod i).aemeasurable hm]
  refine (Measure.ae_prod_iff_ae_ae (measurable_update_prod i hm)).2 (.of_forall fun v => ?_)
  filter_upwards [ae_pi_ne (μ := μ) v] with w hw j hj
  simpa [hj] using hw j

/-- A payment that is made only by the winner and lies between zero and her value is integrable. -/
theorem integrable_win_mul_of_le (hwin : IsHighestBidRule win) (h : IsValueSpace μ V)
    (hb : StrictMonoOn b V) (hint : Integrable (fun v => v) (μ i)) {f : (N → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hle : ∀ w : N → ℝ, (∀ j, w j ∈ V) → rivalMax i w < w i → |f w| ≤ w i) :
    Integrable (fun w => win (fun j => b (w j)) i * f w) (Measure.pi μ) := by
  have hm : MeasurableSet {w : N → ℝ | rivalMax i w < w i} :=
    measurableSet_lt (measurable_rivalMax i) (measurable_pi_apply i)
  have hint' : Integrable (fun w : N → ℝ => w i) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) hint
  have hg : Integrable ({w : N → ℝ | rivalMax i w < w i}.indicator f) (Measure.pi μ) := by
    refine hint'.mono (hf.indicator hm) ?_
    filter_upwards [h.ae_pi] with w hw
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ (hw i))]
    by_cases hlt : rivalMax i w < w i
    · rw [indicator_of_mem (by exact hlt)]
      exact hle w hw hlt
    · rw [indicator_of_notMem (by exact hlt), abs_zero]
      exact h.nonneg _ (hw i)
  refine hg.congr ?_
  filter_upwards [h.ae_pi, ae_pi_ne_self (μ := μ) i] with w hw hne
  have heff := isEfficient_of_strictMonoOn (A := firstPrice win) hwin hb w hw i
  by_cases hlt : rivalMax i w < w i
  · rw [indicator_of_mem (by exact hlt)]
    have := heff.1 (rivalMax_lt_iff.1 hlt)
    rw [firstPrice_win] at this
    rw [this, one_mul]
  · rw [indicator_of_notMem (by exact hlt)]
    obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
    have := heff.2 ⟨j, lt_of_le_of_ne (he ▸ not_lt.1 hlt) (hne j hj).symm⟩
    rw [firstPrice_win] at this
    rw [this, zero_mul]

omit [Fintype N] [Nontrivial N] [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, NullSingletonClass (μ i)] in
/-- An increasing function between zero and the value is integrable. -/
theorem integrable_of_le_id (h : IsValueSpace μ V) (hb : MonotoneOn b V)
    (hint : Integrable (fun v => v) (μ i)) (hle : ∀ v ∈ V, 0 ≤ b v ∧ b v ≤ v) :
    Integrable b (μ i) := by
  refine hint.mono ?_ ?_
  · have := aemeasurable_restrict_of_monotoneOn (μ := μ i) h.ordConnected.measurableSet hb
    rw [Measure.restrict_eq_self_of_ae_mem (h.ae_mem i)] at this
    exact this.aestronglyMeasurable
  · filter_upwards [h.ae_mem i] with v hv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hle v hv).1,
      abs_of_nonneg (h.nonneg v hv)]
    exact (hle v hv).2

omit [Nontrivial N] [∀ i, NullSingletonClass (μ i)] in
/-- A bid between zero and the value is integrable. -/
theorem integrable_bid (h : IsValueSpace μ V) (hb : MonotoneOn b V)
    (hint : Integrable (fun v => v) (μ i)) (hle : ∀ v ∈ V, 0 ≤ b v ∧ b v ≤ v) :
    Integrable (fun w : N → ℝ => b (w i)) (Measure.pi μ) :=
  integrable_comp_eval (μ := μ) (i := i) (f := b) (integrable_of_le_id h hb hint hle)

omit [Fintype N] [Nontrivial N] in
/-- Zero is not the only possible value. -/
theorem exists_pos_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (i : N) (h : IsValueSpace (fun _ : N => μ) V) : ∃ v ∈ V, 0 < v := by
  by_contra! hV
  have hae : ∀ᵐ v ∂μ, v ∈ ({0} : Set ℝ) := by
    filter_upwards [h.ae_mem i] with v hv
    exact le_antisymm (hV v hv) (h.nonneg v hv)
  have h0 : μ ({0} : Set ℝ)ᶜ = 0 := hae
  have h1 := measure_add_measure_compl (μ := μ) (measurableSet_singleton (0 : ℝ))
  rw [h0, measure_singleton, measure_univ] at h1
  simp at h1

omit [Fintype N] [Nontrivial N] in
/-- If higher values bid more and no positive value bids more than itself, then zero bids zero. -/
theorem bid_zero_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (i : N) (h : IsValueSpace (fun _ : N => μ) V) (hb : StrictMonoOn b V) (h0 : 0 ≤ b 0)
    (hle : ∀ v ∈ V, 0 < v → b v ≤ v) : b 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) h0
  obtain ⟨x, hx, hx0⟩ := exists_pos_mem i h
  have hmin : 0 < min x ε := lt_min hx0 hε
  have hmem := h.mem_of_le hx hmin.le (min_le_left x ε)
  linarith [hb h.zero_mem hmem hmin, hle _ hmem hmin, min_le_right x ε]

end

end GameTheoryLib.SealedBidAuction
