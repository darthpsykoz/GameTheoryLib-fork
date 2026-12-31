module

public import GameTheoryLib.Information.Search.ReservationValue
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The best rule accepts the first good offer

A searcher sees independent offers `X 0, X 1, …` with the same law, and pays the cost `k` for each
of them. A *stopping rule* says when to stop. It can use all offers up to now and other information,
but it does not know the later offers. If the rule stops with offer `n`, then the searcher gets this
offer. If old offers stay open (*recall*), then the searcher gets the best offer up to now.

Let `x` be the reservation value of the search. We prove that no stopping rule with a finite
expected cost earns more than `x` on average, also with recall (`integral_payoff_bestOffer_le`). The
rule
that accepts the first offer with the value `x` or more earns exactly `x`
(`integral_payoff_reservationRule`). So it is optimal, and recall is worth nothing.

Our proof does not use dynamic programming. For each offer that the searcher pays, compare the gain
`max (X n - x) 0` with its mean.

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, §2.
-/

namespace GameTheoryLib.Search

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ν : Measure ℝ}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {δ k x : ℝ}

/-- The offers `X 0, X 1, …` have the law `ν`. The searcher knows `ℱ n` when offer `n` is there.
This contains the offers up to `n`, and nothing about the next offer. -/
structure IsOfferSequence (μ : Measure Ω) (ν : Measure ℝ) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) : Prop where
  /-- The searcher sees the offers. -/
  adapted : Adapted ℱ X
  /-- All offers have the same law. -/
  map_eq : ∀ n, μ.map (X n) = ν
  /-- The next offer is independent of the information of the searcher. -/
  indep : ∀ n, Indep (MeasurableSpace.comap (X (n + 1)) inferInstance) (ℱ n) μ

/-- Independent offers with the same law are an offer sequence for a searcher who only sees them. -/
theorem isOfferSequence_natural (hX : ∀ n, StronglyMeasurable (X n)) (hind : iIndepFun X μ)
    (hmap : ∀ n, μ.map (X n) = ν) : IsOfferSequence μ ν (Filtration.natural X hX) X where
  adapted n := (Filtration.stronglyAdapted_natural hX n).measurable
  map_eq := hmap
  indep n := hind.indep_comap_natural_of_lt hX n.lt_succ_self

/-- The law of the offers is a probability measure. -/
theorem IsOfferSequence.isProbabilityMeasure [IsProbabilityMeasure μ]
    (hX : IsOfferSequence μ ν ℱ X) : IsProbabilityMeasure ν := by
  rw [← hX.map_eq 0]
  exact (Measure.isProbabilityMeasure_map_iff
    ((hX.adapted 0).mono (ℱ.le 0) le_rfl).aemeasurable).2 inferInstance

/-- The best offer up to now. -/
@[expose] noncomputable def bestOffer (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one fun i => X i ω

/-- The payoff if the searcher stops at `τ` and gets the value `Z n` for stopping with offer `n`.
The offer `n` comes after `n + 1` periods, and the searcher pays at the start of each period. If the
searcher never stops, then there are only costs. For `δ = 1`, a searcher who never stops has
infinite costs, and the value here has no meaning. -/
@[expose] noncomputable def payoff (δ k : ℝ) (Z : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  match τ ω with
  | ⊤ => -(k * ∑' i : ℕ, δ ^ i)
  | (n : ℕ) => δ ^ (n + 1) * Z n ω - k * ∑ i ∈ range (n + 1), δ ^ i

/-- The expected discounted number of offers is finite. This is always true for `δ < 1`
(`hasFiniteCost_of_lt_one`). For `δ = 1`, it says that the expected number of offers is finite. -/
@[expose] def HasFiniteCost (μ : Measure Ω) (δ : ℝ) (τ : Ω → WithTop ℕ) : Prop :=
  Summable fun n : ℕ => δ ^ n * μ.real {ω | (n : WithTop ℕ) ≤ τ ω}

/-- With discounting, each stopping rule has a finite expected cost. -/
theorem hasFiniteCost_of_lt_one [IsProbabilityMeasure μ] (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (τ : Ω → WithTop ℕ) : HasFiniteCost μ δ τ :=
  (summable_geometric_of_lt_one hδ₀ hδ₁).of_nonneg_of_le (fun n => by positivity) fun n =>
    mul_le_of_le_one_right (by positivity) measureReal_le_one

/-- The rule that accepts the first offer with the value `x` or more. -/
@[expose] noncomputable def reservationRule (X : ℕ → Ω → ℝ) (x : ℝ) : Ω → WithTop ℕ :=
  hittingAfter X (Set.Ici x) 0

/-- The reservation rule does not use later offers. -/
theorem IsOfferSequence.isStoppingTime_reservationRule (hX : IsOfferSequence μ ν ℱ X) (x : ℝ) :
    IsStoppingTime ℱ (reservationRule X x) :=
  hX.adapted.isStoppingTime_hittingAfter measurableSet_Ici

private theorem reservationRule_le_iff {n : ℕ} {ω : Ω} :
    reservationRule X x ω ≤ n ↔ ∃ j ≤ n, x ≤ X j ω := by
  refine (hittingAfter_le_iff (i := n)).trans ?_
  simp

/-! ### The gain from the offers that the searcher pays -/

private theorem succ_le_iff {a : WithTop ℕ} {n : ℕ} : ((n + 1 : ℕ) : WithTop ℕ) ≤ a ↔ ¬a ≤ n := by
  cases a with
  | top => simp
  | coe a =>
    change ((n + 1 : ℕ) : WithTop ℕ) ≤ (a : ℕ) ↔ ¬((a : ℕ) : WithTop ℕ) ≤ (n : ℕ)
    rw [Nat.cast_le, Nat.cast_le]
    lia

private theorem setOf_succ_le (τ : Ω → WithTop ℕ) (n : ℕ) :
    {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} = {ω | τ ω ≤ n}ᶜ := by
  ext ω
  exact succ_le_iff

private theorem measurableSet_le (hτ : IsStoppingTime ℱ τ) :
    ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) ≤ τ ω}
  | 0 => by simp
  | n + 1 => by
    rw [setOf_succ_le]
    exact (ℱ.le n _ (hτ n)).compl

private theorem IsOfferSequence.measurable (hX : IsOfferSequence μ ν ℱ X) (n : ℕ) :
    Measurable (X n) := (hX.adapted n).mono (ℱ.le n) le_rfl

private theorem IsOfferSequence.integrable (hX : IsOfferSequence μ ν ℱ X) {h : ℝ → ℝ}
    (hh : Integrable h ν) (n : ℕ) : Integrable (fun ω => h (X n ω)) μ := by
  rw [← hX.map_eq n] at hh
  exact hh.comp_measurable (hX.measurable n)

/-- The decision to pay for offer `n` is independent of its value. -/
private theorem IsOfferSequence.integral_indicator [IsProbabilityMeasure μ]
    (hX : IsOfferSequence μ ν ℱ X) (hτ : IsStoppingTime ℱ τ) {h : ℝ → ℝ} (hh : Integrable h ν)
    (hm : Measurable h) (n : ℕ) :
    ∫ ω, {ω | (n : WithTop ℕ) ≤ τ ω}.indicator (fun ω => h (X n ω)) ω ∂μ =
      μ.real {ω | (n : WithTop ℕ) ≤ τ ω} * ∫ y, h y ∂ν := by
  have hmap : ∫ ω, h (X n ω) ∂μ = ∫ y, h y ∂ν := by
    rw [← hX.map_eq n] at hh ⊢
    exact (integral_map (hX.measurable n).aemeasurable hh.aestronglyMeasurable).symm
  cases n with
  | zero => simpa using hmap
  | succ n =>
    set S := {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
    have hS : MeasurableSet[ℱ n] S := by
      rw [show S = _ from setOf_succ_le τ n]
      exact (hτ n).compl
    have hind : IndepFun (S.indicator fun _ => (1 : ℝ)) (fun ω => h (X (n + 1) ω)) μ := by
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hX.indep n).symm ?_) ?_
      · exact Measurable.comap_le (hm.comp (comap_measurable _))
      · exact Measurable.comap_le (Measurable.indicator measurable_const hS)
    have hprod := hind.integral_fun_mul_eq_mul_integral
      (Measurable.indicator measurable_const (ℱ.le n _ hS)).aestronglyMeasurable
      (hX.integrable hh _).aestronglyMeasurable
    rw [integral_indicator_const _ (ℱ.le n _ hS), hmap, smul_eq_mul, mul_one] at hprod
    rw [← hprod]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ S <;> simp [hω]

/-- A series of functions with a finite sum of the mean absolute values. -/
private theorem ae_summable_and_integrable {F : ℕ → Ω → ℝ} (hF : ∀ n, Integrable (F n) μ)
    (hsum : Summable fun n => ∫ ω, ‖F n ω‖ ∂μ) :
    (∀ᵐ ω ∂μ, Summable fun n => ‖F n ω‖) ∧ Integrable (fun ω => ∑' n, ‖F n ω‖) μ := by
  have hlt : ∫⁻ ω, ∑' n, ‖F n ω‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun n => (hF n).1.eNorm]
    have (n : ℕ) : ∫⁻ ω, ‖F n ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, ‖F n ω‖ ∂μ) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hF n)).symm
    simp only [this]
    exact hsum.tsum_ofReal_lt_top
  have hae : ∀ᵐ ω ∂μ, Summable fun n => ‖F n ω‖ := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n => (hF n).1.eNorm) hlt.ne] with ω hω
    have h := ENNReal.summable_toReal hω.ne
    simpa using h
  refine ⟨hae, ?_, ?_⟩
  · exact (AEMeasurable.tsum fun n => (hF n).1.norm.aemeasurable).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_mono_ae ?_).trans_lt hlt
    filter_upwards [hae] with ω hω
    rw [Real.eNorm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hω]
    exact tsum_le_tsum fun n => (ofReal_norm _).le

/-- The payoff as the value `x`, plus the gain at the end, minus the mean gains of all offers. -/
private theorem payoff_eq_add (hx : IsReservationValue ν δ k x) (z : ℝ) (n : ℕ) :
    δ ^ n * z - k * ∑ i ∈ range n, δ ^ i =
      x + δ ^ n * (z - x) - ∑ i ∈ range n, δ ^ (i + 1) * expectedGain ν x := by
  rw [IsReservationValue] at hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, pow_succ]
    linear_combination ih - δ ^ n * hx

/-- The discounted gain from offer `n`, compared with its mean, if the searcher pays for it. -/
private noncomputable def excess (ν : Measure ℝ) (δ x : ℝ) (X : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ)
    (n : ℕ) (ω : Ω) : ℝ :=
  δ ^ (n + 1) * {ω | (n : WithTop ℕ) ≤ τ ω}.indicator
    (fun ω => max (X n ω - x) 0 - expectedGain ν x) ω

private theorem excess_of_le {n : ℕ} {ω : Ω} (h : (n : WithTop ℕ) ≤ τ ω) :
    excess ν δ x X τ n ω = δ ^ (n + 1) * (max (X n ω - x) 0 - expectedGain ν x) := by
  rw [excess, Set.indicator_of_mem h]

private theorem tsum_excess {n : ℕ} {ω : Ω} (h : τ ω = n) :
    ∑' i, excess ν δ x X τ i ω =
      ∑ i ∈ range (n + 1), δ ^ (i + 1) * (max (X i ω - x) 0 - expectedGain ν x) := by
  rw [tsum_eq_sum (s := range (n + 1)) fun i hi => ?_]
  · refine sum_congr rfl fun i hi => excess_of_le ?_
    rw [h, Nat.cast_le]
    exact Nat.lt_succ_iff.1 (mem_range.1 hi)
  · rw [excess, Set.indicator_of_notMem, mul_zero]
    rw [Set.mem_ofPred_eq, h, Nat.cast_le]
    simpa [Nat.lt_succ_iff] using hi

section Expectation

variable [IsProbabilityMeasure μ]

/-- For each integrable function of the offers, the sum over all paid offers is integrable. -/
private theorem IsOfferSequence.integrable_weighted (hX : IsOfferSequence μ ν ℱ X)
    (hτ : IsStoppingTime ℱ τ) (hδ₀ : 0 ≤ δ) (hcost : HasFiniteCost μ δ τ) {h : ℝ → ℝ}
    (hh : Integrable h ν) (hm : Measurable h) :
    (∀ n : ℕ, Integrable (fun ω => δ ^ n * {ω | (n : WithTop ℕ) ≤ τ ω}.indicator
      (fun ω => h (X n ω)) ω) μ) ∧
    Summable fun n : ℕ => ∫ ω, ‖δ ^ n * {ω | (n : WithTop ℕ) ≤ τ ω}.indicator
      (fun ω => h (X n ω)) ω‖ ∂μ := by
  refine ⟨fun n => ((hX.integrable hh n).indicator (measurableSet_le hτ n)).const_mul _, ?_⟩
  have h₁ (n : ℕ) : ∫ ω, ‖δ ^ n * {ω | (n : WithTop ℕ) ≤ τ ω}.indicator
      (fun ω => h (X n ω)) ω‖ ∂μ =
        δ ^ n * μ.real {ω | (n : WithTop ℕ) ≤ τ ω} * ∫ y, ‖h y‖ ∂ν := by
    rw [mul_assoc, ← hX.integral_indicator hτ hh.norm hm.norm n, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hδ₀ n), norm_indicator_eq_indicator_norm]
  simp only [h₁]
  exact hcost.mul_right _

private theorem IsOfferSequence.integral_tsum_excess (hX : IsOfferSequence μ ν ℱ X)
    (hν : Integrable id ν) (hτ : IsStoppingTime ℱ τ) (hδ₀ : 0 ≤ δ) (hcost : HasFiniteCost μ δ τ) :
    (∀ᵐ ω ∂μ, Summable fun n => excess ν δ x X τ n ω) ∧
      Integrable (fun ω => ∑' n, excess ν δ x X τ n ω) μ ∧
        ∫ ω, ∑' n, excess ν δ x X τ n ω ∂μ = 0 := by
  have := hX.isProbabilityMeasure
  have hh : Integrable (fun y => max (y - x) 0 - expectedGain ν x) ν :=
    (integrable_gain hν x).sub (integrable_const _)
  have hm : Measurable fun y : ℝ => max (y - x) 0 - expectedGain ν x := by fun_prop
  obtain ⟨h₁, h₂⟩ := hX.integrable_weighted hτ hδ₀ hcost hh hm
  have hF : excess ν δ x X τ = fun (n : ℕ) ω => δ * (δ ^ n * {ω | (n : WithTop ℕ) ≤ τ ω}.indicator
      (fun ω => max (X n ω - x) 0 - expectedGain ν x) ω) := by
    funext n ω
    rw [excess, pow_succ']
    ring
  have h₃ (n : ℕ) : Integrable (excess ν δ x X τ n) μ := by
    rw [hF]
    exact (h₁ n).const_mul δ
  have h₄ : Summable fun n => ∫ ω, ‖excess ν δ x X τ n ω‖ ∂μ := by
    simp only [hF, norm_mul δ, integral_const_mul]
    exact h₂.mul_left _
  obtain ⟨h₅, h₆⟩ := ae_summable_and_integrable h₃ h₄
  refine ⟨h₅.mono fun ω hω => hω.of_norm,
    h₆.mono' ?_ (h₅.mono fun ω hω => norm_tsum_le_tsum_norm hω), ?_⟩
  · exact (AEMeasurable.tsum fun n => (h₃ n).1.aemeasurable).aestronglyMeasurable
  · rw [← integral_tsum_of_summable_integral_norm h₃ h₄]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [hF, integral_const_mul, integral_const_mul, hX.integral_indicator hτ hh hm,
      integral_sub (integrable_gain hν x) (integrable_const _)]
    simp [expectedGain]

/-- A searcher with finite expected costs stops, or the payoffs are discounted. -/
private theorem HasFiniteCost.ae_ne_top (hcost : HasFiniteCost μ 1 τ) : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by
  have h : Tendsto (fun n : ℕ => μ.real {ω | (n : WithTop ℕ) ≤ τ ω}) atTop (𝓝 0) := by
    simpa [HasFiniteCost] using Summable.tendsto_atTop_zero hcost
  have h₀ : μ.real {ω | τ ω = ⊤} ≤ 0 := ge_of_tendsto' h fun n =>
    measureReal_mono fun ω (hω : τ ω = ⊤) => by
      rw [Set.mem_ofPred_eq, hω]
      exact le_top
  have h₁ : μ {ω | τ ω = ⊤} = 0 :=
    (measureReal_eq_zero_iff).1 (le_antisymm h₀ measureReal_nonneg)
  simpa [ae_iff] using h₁

private theorem payoff_of_eq_top {Z : ℕ → Ω → ℝ} {ω : Ω} (h : τ ω = ⊤) :
    payoff δ k Z τ ω = -(k * ∑' i : ℕ, δ ^ i) := by
  simp only [payoff, h]

private theorem payoff_of_eq_coe {Z : ℕ → Ω → ℝ} {ω : Ω} {n : ℕ} (h : τ ω = n) :
    payoff δ k Z τ ω = δ ^ (n + 1) * Z n ω - k * ∑ i ∈ range (n + 1), δ ^ i := by
  rw [payoff, h]
  rfl

private theorem payoff_le_payoff_bestOffer (hδ₀ : 0 ≤ δ) (ω : Ω) :
    payoff δ k X τ ω ≤ payoff δ k (bestOffer X) τ ω := by
  cases h : τ ω with
  | top => rw [payoff_of_eq_top h, payoff_of_eq_top h]
  | coe n =>
    rw [payoff_of_eq_coe h, payoff_of_eq_coe h]
    gcongr
    exact le_sup' (fun i => X i ω) (self_mem_range_succ n)

/-- The payoff of a searcher who never stops. -/
private theorem payoff_top_eq (hx : IsReservationValue ν δ k x) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    -(k * ∑' i : ℕ, δ ^ i) = x + ∑' i : ℕ, -(δ ^ (i + 1) * expectedGain ν x) := by
  have h₁ : 1 - δ ≠ 0 := by linarith
  have h₂ : (fun i : ℕ => -(δ ^ (i + 1) * expectedGain ν x)) =
      fun i => -(δ * expectedGain ν x) * δ ^ i := by
    funext i
    ring
  rw [h₂, tsum_mul_left, tsum_geometric_of_lt_one hδ₀ hδ₁]
  rw [IsReservationValue] at hx
  field_simp
  linarith

/-- The payoff is at most `x` plus the sum of the excess gains. -/
private theorem payoff_bestOffer_le (hx : IsReservationValue ν δ k x) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {ω : Ω} (hω : δ = 1 → τ ω ≠ ⊤) (hsum : Summable fun n => excess ν δ x X τ n ω) :
    payoff δ k (bestOffer X) τ ω ≤ x + ∑' n, excess ν δ x X τ n ω := by
  cases h : τ ω with
  | top =>
    have hδ : δ < 1 := hδ₁.lt_of_ne fun h' => hω h' h
    rw [payoff_of_eq_top h, payoff_top_eq hx hδ₀ hδ]
    gcongr with n
    · have : (fun i : ℕ => -(δ ^ (i + 1) * expectedGain ν x)) =
          fun i => -(δ * expectedGain ν x) * δ ^ i := by
        funext i
        ring
      rw [this]
      exact (summable_geometric_of_lt_one hδ₀ hδ).mul_left _
    · rw [excess_of_le (by rw [h]; exact le_top)]
      have := mul_nonneg (pow_nonneg hδ₀ (n + 1)) (le_max_right (X n ω - x) 0)
      linarith
  | coe n =>
    rw [payoff_of_eq_coe h, payoff_eq_add hx, tsum_excess h]
    simp only [mul_sub, sum_sub_distrib]
    obtain ⟨j, hj, hmax⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := n)) fun i => X i ω
    have hbest : bestOffer X n ω = X j ω := hmax
    have h₁ : δ ^ (n + 1) * (X j ω - x) ≤ ∑ i ∈ range (n + 1), δ ^ (i + 1) * max (X i ω - x) 0 :=
      calc δ ^ (n + 1) * (X j ω - x) ≤ δ ^ (n + 1) * max (X j ω - x) 0 := by
            gcongr
            exact le_max_left _ _
        _ ≤ δ ^ (j + 1) * max (X j ω - x) 0 := by
            gcongr ?_ * _
            exact pow_le_pow_of_le_one hδ₀ hδ₁ (by simpa using hj)
        _ ≤ _ := single_le_sum (f := fun i => δ ^ (i + 1) * max (X i ω - x) 0)
            (fun i _ => by positivity) hj
    rw [hbest]
    linarith

/-- The payoff of the reservation rule is `x` plus the sum of the excess gains. -/
private theorem payoff_reservationRule (hx : IsReservationValue ν δ k x) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) {ω : Ω} (hω : δ = 1 → reservationRule X x ω ≠ ⊤) :
    payoff δ k X (reservationRule X x) ω =
      x + ∑' n, excess ν δ x X (reservationRule X x) n ω := by
  have hlt {i : ℕ} (hi : (i : WithTop ℕ) < reservationRule X x ω) : X i ω < x :=
    not_le.1 (notMem_of_lt_hittingAfter hi (Nat.zero_le i))
  cases h : reservationRule X x ω with
  | top =>
    have hδ : δ < 1 := hδ₁.lt_of_ne fun h' => hω h' h
    rw [payoff_of_eq_top h, payoff_top_eq hx hδ₀ hδ]
    congr 1
    refine tsum_congr fun n => ?_
    have h₁ := hlt (i := n) (by rw [h]; exact WithTop.coe_lt_top n)
    rw [excess_of_le (by rw [h]; exact le_top), max_eq_right (by linarith)]
    ring
  | coe n =>
    have hn : x ≤ X n ω := by
      have h₁ := hittingAfter_mem_set_of_ne_top (u := X) (s := Set.Ici x) (n := 0) (ω := ω)
        (by rw [← reservationRule, h]; exact WithTop.coe_ne_top)
      rw [← reservationRule, h] at h₁
      exact h₁
    rw [payoff_of_eq_coe h, payoff_eq_add hx, tsum_excess h]
    simp only [mul_sub, sum_sub_distrib]
    have h₁ : ∑ i ∈ range (n + 1), δ ^ (i + 1) * max (X i ω - x) 0 =
        δ ^ (n + 1) * (X n ω - x) := by
      rw [sum_range_succ, max_eq_left (by linarith), sum_eq_zero, zero_add]
      intro i hi
      have := hlt (i := i) (by rw [h]; exact Nat.cast_lt.2 (mem_range.1 hi))
      rw [max_eq_right (by linarith), mul_zero]
    rw [h₁]
    ring

private theorem HasFiniteCost.ae_eq_one_imp (hcost : HasFiniteCost μ δ τ) :
    ∀ᵐ ω ∂μ, δ = 1 → τ ω ≠ ⊤ := by
  by_cases hδ : δ = 1
  · subst hδ
    exact hcost.ae_ne_top.mono fun ω hω _ => hω
  · exact Eventually.of_forall fun ω h => absurd h hδ

/-- If each value is at most the sum of the absolute offers up to now, then the payoff is
integrable. -/
private theorem IsOfferSequence.integrable_payoff (hX : IsOfferSequence μ ν ℱ X)
    (hν : Integrable id ν) (hτ : IsStoppingTime ℱ τ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcost : HasFiniteCost μ δ τ) {Z : ℕ → Ω → ℝ} (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n ω, |Z n ω| ≤ ∑ i ∈ range (n + 1), |X i ω|) : Integrable (payoff δ k Z τ) μ := by
  have := hX.isProbabilityMeasure
  have hh : Integrable (fun y : ℝ => |y| + |k|) ν := hν.abs.add (integrable_const _)
  have hm : Measurable fun y : ℝ => |y| + |k| := by fun_prop
  obtain ⟨h₁, h₂⟩ := hX.integrable_weighted hτ hδ₀ hcost hh hm
  obtain ⟨h₃, h₄⟩ := ae_summable_and_integrable h₁ h₂
  refine h₄.mono' ?_ ?_
  · -- The payoff is measurable for each time at which the searcher stops.
    refine Measurable.aestronglyMeasurable ?_
    have hset (n : ℕ) : MeasurableSet {ω | τ ω = n} := by
      have : {ω | τ ω = n} = {ω | (n : WithTop ℕ) ≤ τ ω} ∩ {ω | τ ω ≤ n} := by
        ext ω
        exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
      rw [this]
      exact (measurableSet_le hτ n).inter (ℱ.le n _ (hτ n))
    have htop : MeasurableSet {ω | τ ω = ⊤} := by
      have : {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω = n})ᶜ := by
        ext ω
        cases h : τ ω with
        | top => simp [h]
        | coe n => simp [h]
      rw [this]
      exact (MeasurableSet.iUnion hset).compl
    intro s hs
    have : payoff δ k Z τ ⁻¹' s =
        ({ω | τ ω = ⊤} ∩ (fun _ => -(k * ∑' i : ℕ, δ ^ i)) ⁻¹' s) ∪
          ⋃ n : ℕ, {ω | τ ω = n} ∩
            (fun ω => δ ^ (n + 1) * Z n ω - k * ∑ i ∈ range (n + 1), δ ^ i) ⁻¹' s := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion]
      constructor
      · intro hω
        cases h : τ ω with
        | top => exact Or.inl ⟨rfl, by rwa [payoff_of_eq_top h] at hω⟩
        | coe n => exact Or.inr ⟨n, rfl, by rwa [payoff_of_eq_coe h] at hω⟩
      · rintro (⟨h, hω⟩ | ⟨n, h, hω⟩)
        · rwa [payoff_of_eq_top h]
        · rwa [payoff_of_eq_coe h]
    rw [this]
    refine (htop.inter (measurable_const hs)).union
      (MeasurableSet.iUnion fun n => (hset n).inter ?_)
    exact (((hZm n).const_mul _).sub_const _) hs
  · filter_upwards [h₃, hcost.ae_eq_one_imp] with ω hω hω'
    have hterm (i : ℕ) (hi : (i : WithTop ℕ) ≤ τ ω) :
        ‖δ ^ i * {ω | (i : WithTop ℕ) ≤ τ ω}.indicator (fun ω => |X i ω| + |k|) ω‖ =
          δ ^ i * (|X i ω| + |k|) := by
      rw [Set.indicator_of_mem (by exact hi), Real.norm_of_nonneg (by positivity)]
    cases h : τ ω with
    | top =>
      have hδ : δ < 1 := hδ₁.lt_of_ne fun h' => hω' h' h
      rw [payoff_of_eq_top h, norm_neg, norm_mul, Real.norm_of_nonneg
        (tsum_nonneg fun i => pow_nonneg hδ₀ i), ← tsum_mul_left]
      refine ((summable_geometric_of_lt_one hδ₀ hδ).mul_left _).tsum_le_tsum (fun i => ?_) hω
      rw [hterm i (by rw [h]; exact le_top), Real.norm_eq_abs]
      nlinarith [mul_nonneg (pow_nonneg hδ₀ i) (abs_nonneg (X i ω))]
    | coe n =>
      rw [payoff_of_eq_coe h]
      have h₅ : δ ^ (n + 1) * |Z n ω| ≤ ∑ i ∈ range (n + 1), δ ^ i * |X i ω| := by
        refine (mul_le_mul_of_nonneg_left (hZ n ω) (by positivity)).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact pow_le_pow_of_le_one hδ₀ hδ₁ (mem_range.1 hi).le
      calc ‖δ ^ (n + 1) * Z n ω - k * ∑ i ∈ range (n + 1), δ ^ i‖
          ≤ δ ^ (n + 1) * |Z n ω| + |k| * ∑ i ∈ range (n + 1), δ ^ i := by
            refine (norm_sub_le _ _).trans_eq ?_
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (r := ∑ i ∈ range (n + 1), δ ^ i)
                (sum_nonneg fun i _ => pow_nonneg hδ₀ i)]
            rfl
        _ ≤ ∑ i ∈ range (n + 1), δ ^ i * (|X i ω| + |k|) := by
            simp only [mul_add, sum_add_distrib, ← sum_mul]
            linarith
        _ = ∑ i ∈ range (n + 1),
              ‖δ ^ i * {ω | (i : WithTop ℕ) ≤ τ ω}.indicator (fun ω => |X i ω| + |k|) ω‖ := by
            refine sum_congr rfl fun i hi => (hterm i ?_).symm
            rw [h]
            exact Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hi))
        _ ≤ _ := hω.sum_le_tsum _ fun i _ => norm_nonneg _

private theorem abs_bestOffer_le (n : ℕ) (ω : Ω) :
    |bestOffer X n ω| ≤ ∑ i ∈ range (n + 1), |X i ω| := by
  obtain ⟨j, hj, hmax⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := n)) fun i => X i ω
  rw [show bestOffer X n ω = X j ω from hmax]
  exact single_le_sum (f := fun i => |X i ω|) (fun _ _ => abs_nonneg _) hj

private theorem measurable_bestOffer (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (bestOffer X n) := by
  have : bestOffer X n = (range (n + 1)).sup' nonempty_range_add_one X := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [this]
  exact Finset.measurable_sup' _ fun i _ => hX i

/-- The payoff of a stopping rule with a finite expected cost is integrable. -/
theorem IsOfferSequence.integrable_payoff_offer (hX : IsOfferSequence μ ν ℱ X)
    (hν : Integrable id ν) (hτ : IsStoppingTime ℱ τ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcost : HasFiniteCost μ δ τ) : Integrable (payoff δ k X τ) μ :=
  hX.integrable_payoff hν hτ hδ₀ hδ₁ hcost hX.measurable fun n ω =>
    single_le_sum (f := fun i => |X i ω|) (fun _ _ => abs_nonneg _) (self_mem_range_succ n)

/-- With recall, the payoff of a stopping rule with a finite expected cost is integrable. -/
theorem IsOfferSequence.integrable_payoff_bestOffer (hX : IsOfferSequence μ ν ℱ X)
    (hν : Integrable id ν) (hτ : IsStoppingTime ℱ τ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcost : HasFiniteCost μ δ τ) : Integrable (payoff δ k (bestOffer X) τ) μ :=
  hX.integrable_payoff hν hτ hδ₀ hδ₁ hcost (measurable_bestOffer hX.measurable) abs_bestOffer_le

/-- **No stopping rule earns more than the reservation value**, also if old offers stay open.

Reference: McMillan & Rothschild, *Search* (1994), the first theorem of §2. The source discusses the
case with recall in words. -/
theorem IsOfferSequence.integral_payoff_bestOffer_le (hX : IsOfferSequence μ ν ℱ X)
    (hν : Integrable id ν) (hx : IsReservationValue ν δ k x) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hτ : IsStoppingTime ℱ τ) (hcost : HasFiniteCost μ δ τ) :
    ∫ ω, payoff δ k (bestOffer X) τ ω ∂μ ≤ x := by
  obtain ⟨h₁, h₂, h₃⟩ := hX.integral_tsum_excess (x := x) hν hτ hδ₀ hcost
  calc ∫ ω, payoff δ k (bestOffer X) τ ω ∂μ
      ≤ ∫ ω, x + ∑' n, excess ν δ x X τ n ω ∂μ := by
        refine integral_mono_ae (hX.integrable_payoff_bestOffer hν hτ hδ₀ hδ₁ hcost)
          ((integrable_const x).add h₂) ?_
        filter_upwards [h₁, hcost.ae_eq_one_imp] with ω hω hω'
        exact payoff_bestOffer_le hx hδ₀ hδ₁ hω' hω
    _ = x := by
        rw [integral_add (integrable_const x) h₂, h₃]
        simp

/-- Without recall, no stopping rule earns more than the reservation value. -/
theorem IsOfferSequence.integral_payoff_le (hX : IsOfferSequence μ ν ℱ X) (hν : Integrable id ν)
    (hx : IsReservationValue ν δ k x) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hτ : IsStoppingTime ℱ τ)
    (hcost : HasFiniteCost μ δ τ) : ∫ ω, payoff δ k X τ ω ∂μ ≤ x := by
  refine (integral_mono (hX.integrable_payoff_offer hν hτ hδ₀ hδ₁ hcost)
    (hX.integrable_payoff_bestOffer hν hτ hδ₀ hδ₁ hcost) fun ω => ?_).trans
      (hX.integral_payoff_bestOffer_le hν hx hδ₀ hδ₁ hτ hcost)
  exact payoff_le_payoff_bestOffer hδ₀ ω

/-- The reservation rule has a finite expected cost. -/
theorem IsOfferSequence.hasFiniteCost_reservationRule (hX : IsOfferSequence μ ν ℱ X)
    (hx : IsReservationValue ν δ k x) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδk : δ < 1 ∨ 0 < k) :
    HasFiniteCost μ δ (reservationRule X x) := by
  rcases hδ₁.lt_or_eq with hδ | rfl
  · exact hasFiniteCost_of_lt_one hδ₀ hδ _
  have := hX.isProbabilityMeasure
  have hk : 0 < k := hδk.resolve_left (lt_irrefl _)
  have hgain := isReservationValue_one_iff.1 hx
  -- The probability of one more offer falls by the same factor each time.
  have hstep (n : ℕ) : μ.real {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ reservationRule X x ω} =
      μ.real {ω | (n : WithTop ℕ) ≤ reservationRule X x ω} * ν.real (Set.Iio x) := by
    have h := hX.integral_indicator (hX.isStoppingTime_reservationRule x)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
      (measurable_const.indicator (measurableSet_Iio (a := x))) n
    rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one] at h
    rw [← h, ← mul_one (μ.real _), ← smul_eq_mul, ← integral_indicator_const _
      (measurableSet_le (hX.isStoppingTime_reservationRule x) (n + 1))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hiff : ((n + 1 : ℕ) : WithTop ℕ) ≤ reservationRule X x ω ↔
        (n : WithTop ℕ) ≤ reservationRule X x ω ∧ X n ω < x := by
      rw [succ_le_iff, reservationRule_le_iff]
      cases n with
      | zero => simp
      | succ n =>
        rw [succ_le_iff, reservationRule_le_iff]
        push Not
        constructor
        · exact fun h => ⟨fun j hj => h j (by lia), h _ le_rfl⟩
        · rintro ⟨h₁, h₂⟩ j hj
          rcases hj.lt_or_eq with hlt | rfl
          · exact h₁ j (by lia)
          · exact h₂
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff, Set.mem_Iio]
    split_ifs <;> tauto
  have hpow (n : ℕ) : μ.real {ω | (n : WithTop ℕ) ≤ reservationRule X x ω} =
      ν.real (Set.Iio x) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [hstep, ih, pow_succ]
  have hlt : ν.real (Set.Iio x) < 1 := by
    refine measureReal_le_one.lt_of_ne fun h => ?_
    have hae : ∀ᵐ y ∂ν, y ∈ Set.Iio x := by
      refine (mem_ae_iff_prob_eq_one₀ measurableSet_Iio.nullMeasurableSet).2 ?_
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h
    have : expectedGain ν x = 0 := integral_eq_zero_of_ae (hae.mono fun y hy =>
      max_eq_right (sub_nonpos.2 (Set.mem_Iio.1 hy).le))
    linarith
  simp only [HasFiniteCost, one_pow, one_mul, hpow]
  exact summable_geometric_of_lt_one measureReal_nonneg hlt

/-- **The reservation rule earns the reservation value.** So it is an optimal stopping rule.

Reference: McMillan & Rothschild, *Search* (1994), the first theorem of §2. The source also assumes
that the second moment of the offers is finite. We do not need this. -/
theorem IsOfferSequence.integral_payoff_reservationRule (hX : IsOfferSequence μ ν ℱ X)
    (hν : Integrable id ν) (hx : IsReservationValue ν δ k x) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hδk : δ < 1 ∨ 0 < k) : ∫ ω, payoff δ k X (reservationRule X x) ω ∂μ = x := by
  have hcost := hX.hasFiniteCost_reservationRule hx hδ₀ hδ₁ hδk
  obtain ⟨-, h₂, h₃⟩ := hX.integral_tsum_excess (x := x) hν
    (hX.isStoppingTime_reservationRule x) hδ₀ hcost
  have h : payoff δ k X (reservationRule X x) =ᵐ[μ] fun ω =>
      x + ∑' n, excess ν δ x X (reservationRule X x) n ω :=
    hcost.ae_eq_one_imp.mono fun ω hω => payoff_reservationRule hx hδ₀ hδ₁ hω
  rw [integral_congr_ae h, integral_add (integrable_const x) h₂, h₃]
  simp

/-- **Recall is worth nothing.** Also if old offers stay open, the best expected payoff is the
reservation value, and the reservation rule reaches it.

Reference: McMillan & Rothschild, *Search* (1994), page 910. -/
theorem IsOfferSequence.integral_payoff_bestOffer_reservationRule (hX : IsOfferSequence μ ν ℱ X)
    (hν : Integrable id ν) (hx : IsReservationValue ν δ k x) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hδk : δ < 1 ∨ 0 < k) :
    ∫ ω, payoff δ k (bestOffer X) (reservationRule X x) ω ∂μ = x := by
  have hcost := hX.hasFiniteCost_reservationRule hx hδ₀ hδ₁ hδk
  have hτ := hX.isStoppingTime_reservationRule x
  refine le_antisymm (hX.integral_payoff_bestOffer_le hν hx hδ₀ hδ₁ hτ hcost) ?_
  refine (hX.integral_payoff_reservationRule hν hx hδ₀ hδ₁ hδk).ge.trans ?_
  exact integral_mono (hX.integrable_payoff_offer hν hτ hδ₀ hδ₁ hcost)
    (hX.integrable_payoff_bestOffer hν hτ hδ₀ hδ₁ hcost) fun ω => payoff_le_payoff_bestOffer hδ₀ ω

end Expectation

end

end GameTheoryLib.Search
