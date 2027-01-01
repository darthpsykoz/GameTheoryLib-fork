module

public import GameTheoryLib.Information.Search.SalesProfit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import GameTheoryLib.Information.Search.SeveralPrices
import GameTheoryLib.MathlibExtras.ProductMeasure
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Why shops have sales at different times

Some buyers know the prices of all shops and buy at the lowest price, and the others do not compare
prices. This is the game `salesGame`.

* There is exactly one law of the prices such that all shops draw their prices from it in a mixed
  equilibrium (`isNashEquilibrium_salesGame_iff`). So low prices come at random.
* All prices between the lowest price and `v` give the same profit
  (`mul_add_mul_salesLaw_pow`).

In `GameTheoryLib.Information.Search.SeveralPrices`, some buyers see two prices. Here they see the
prices of all shops. The lowest price of the other shops has the law from that model, and this gives
a short proof that there is only one law.

Reference: Bagwell & Wolinsky, *Game Theory and Industrial Organization*, Handbook of Game Theory 3
(2002), ch. 49, §5.1, after Varian (1980).
-/

namespace GameTheoryLib.Search

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {N : Type*} [Fintype N] {c v u m p : ℝ}

/-! ### The equilibrium -/

/-- The price of a shop at the rank `r`, if there are `n` rivals. The rank goes from `0` for the
highest price to `1` for the lowest price. It is the chance that one rival is more expensive. -/
@[expose] noncomputable def salesPrice (n : ℕ) (c v u m r : ℝ) : ℝ :=
  c + u * (v - c) / (u + m * r ^ n)

private theorem measurable_salesPrice (n : ℕ) : Measurable (salesPrice n c v u m) := by
  unfold salesPrice
  fun_prop

private theorem sub_mul_salesPrice (n : ℕ) (hu : 0 < u) (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    (salesPrice n c v u m r - c) * (u + m * r ^ n) = u * (v - c) := by
  have : 0 < u + m * r ^ n := by positivity
  rw [salesPrice, add_sub_cancel_left, div_mul_cancel₀ _ this.ne']

private theorem salesPrice_mem (n : ℕ) (hcv : c < v) (hu : 0 < u) (hm : 0 < m) {r : ℝ}
    (hr : 0 ≤ r) : salesPrice n c v u m r ∈ Ioc c v := by
  have h₁ := sub_pos.2 hcv
  have h₂ : 0 ≤ m * r ^ n := by positivity
  refine ⟨lt_add_of_pos_right c (by positivity), ?_⟩
  have : u * (v - c) / (u + m * r ^ n) ≤ v - c := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [salesPrice]
  linarith

private theorem salesPrice_lt_iff {n : ℕ} (hn : n ≠ 0) (hcv : c < v) (hu : 0 < u) (hm : 0 < m)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    salesPrice n c v u m r < salesPrice n c v u m s ↔ s < r := by
  have h₁ := sub_pos.2 hcv
  rw [salesPrice, salesPrice, add_lt_add_iff_left,
    div_lt_div_iff_of_pos_left (by positivity) (by positivity) (by positivity),
    add_lt_add_iff_left, mul_lt_mul_iff_right₀ hm, pow_lt_pow_iff_left₀ hs hr hn]

private theorem exists_salesPrice_eq {n : ℕ} (hn : n ≠ 0) (hu : 0 < u) (hm : 0 < m)
    (h₁ : salesPrice n c v u m 1 ≤ p) (h₂ : p ≤ v) :
    ∃ r ∈ Icc (0 : ℝ) 1, salesPrice n c v u m r = p := by
  have h₃ : ContinuousOn (salesPrice n c v u m) (Icc 0 1) := by
    unfold salesPrice
    refine continuousOn_const.add (continuousOn_const.div (by fun_prop) fun r hr => ?_)
    have := hr.1
    positivity
  have h₄ : salesPrice n c v u m 0 = v := by
    rw [salesPrice, zero_pow hn, mul_zero, add_zero, mul_div_cancel_left₀ _ hu.ne']
    ring
  exact intermediate_value_Icc' zero_le_one h₃ ⟨h₁, h₂.trans_eq h₄.symm⟩

private instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- The law of the prices on the real line. -/
private noncomputable def realLaw (n : ℕ) (c v u m : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).map (salesPrice n c v u m)

private instance (n : ℕ) : IsProbabilityMeasure (realLaw n c v u m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_salesPrice n).aemeasurable).2 inferInstance

/-- One rival is more expensive with the chance `r` if the own price has the rank `r`. -/
private theorem realLaw_Ioi {n : ℕ} (hn : n ≠ 0) (hcv : c < v) (hu : 0 < u) (hm : 0 < m) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    (realLaw n c v u m).real (Ioi (salesPrice n c v u m r)) = r := by
  rw [measureReal_def, realLaw, Measure.map_apply (measurable_salesPrice n) measurableSet_Ioi,
    Measure.restrict_apply (measurable_salesPrice n measurableSet_Ioi),
    show salesPrice n c v u m ⁻¹' Ioi (salesPrice n c v u m r) ∩ Icc 0 1 = Ico 0 r from ?_,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hr.1]
  ext s
  constructor
  · exact fun h => ⟨h.2.1, (salesPrice_lt_iff hn hcv hu hm hr.1 h.2.1).1 h.1⟩
  · exact fun h => ⟨(salesPrice_lt_iff hn hcv hu hm hr.1 h.1).2 h.2, h.1, h.2.le.trans hr.2⟩

private theorem realLaw_singleton {n : ℕ} (hn : n ≠ 0) (hcv : c < v) (hu : 0 < u) (hm : 0 < m)
    (p : ℝ) : (realLaw n c v u m).real {p} = 0 := by
  rw [measureReal_def, realLaw, Measure.map_apply (measurable_salesPrice n)
    (measurableSet_singleton p), Measure.restrict_apply
    (measurable_salesPrice n (measurableSet_singleton p)),
    Set.Subsingleton.measure_zero ?_, ENNReal.toReal_zero]
  rintro r ⟨hr, hr'⟩ s ⟨hs, hs'⟩
  have h : salesPrice n c v u m r = salesPrice n c v u m s := Eq.trans hr (Eq.symm hs)
  exact le_antisymm (not_lt.1 fun hlt => ((salesPrice_lt_iff hn hcv hu hm hr'.1 hs'.1).2 hlt).ne h)
    (not_lt.1 fun hlt => ((salesPrice_lt_iff hn hcv hu hm hs'.1 hr'.1).2 hlt).ne' h)

/-- The prices are optimal against `n` rivals with the same law. -/
private theorem realLaw_optimal {n : ℕ} (hn : n ≠ 0) (hcv : c < v) (hu : 0 < u) (hm : 0 < m)
    {p : ℝ} (hp : p ∈ Icc c v) :
    (p - c) * (u + m * (realLaw n c v u m).real (Ioi p) ^ n) ≤ u * (v - c) := by
  rcases le_total p (salesPrice n c v u m 1) with h | h
  · have h₁ := sub_mul_salesPrice (c := c) (v := v) n hu hm zero_le_one
    rw [one_pow] at h₁
    rw [← h₁]
    have h₂ : (realLaw n c v u m).real (Ioi p) ^ n ≤ 1 :=
      pow_le_one₀ measureReal_nonneg measureReal_le_one
    have := sub_nonneg.2 hp.1
    have := sub_nonneg.2 (hp.1.trans h)
    gcongr
  · obtain ⟨r, hr, rfl⟩ := exists_salesPrice_eq hn hu hm h hp.2
    rw [realLaw_Ioi hn hcv hu hm hr, sub_mul_salesPrice n hu hm hr.1]

section Lowest

variable {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The law of the lowest of `n` prices. -/
private noncomputable def lowestLaw (n : ℕ) (μ : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n => μ).map fun x => ⨅ j, x j

private theorem measurable_lowest (n : ℕ) : Measurable fun x : Fin n → ℝ => ⨅ j, x j :=
  .iInf fun j => measurable_pi_apply j

private instance : IsProbabilityMeasure (lowestLaw n μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_lowest n).aemeasurable).2 inferInstance

private theorem ae_lowestLaw (hn : n ≠ 0) {A : ℝ → Prop} (hA : ∀ᵐ p ∂μ, A p) :
    ∀ᵐ p ∂lowestLaw n μ, A p := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨s, hs, hsm, hμs⟩ := eventually_iff_exists_mem.1 hA |>.elim fun s hs =>
    (exists_measurable_superset_of_null (show μ sᶜ = 0 from hs.1)).elim fun t ht =>
      (⟨tᶜ, fun p hp => hs.2 p (not_not.1 fun h => hp (ht.1 h)), ht.2.1.compl, by
        rw [compl_compl]; exact ht.2.2⟩ : ∃ s : Set ℝ, (∀ p ∈ s, A p) ∧ MeasurableSet s ∧ μ sᶜ = 0)
  have h₁ : ∀ᵐ p ∂lowestLaw n μ, p ∈ s := by
    refine (ae_map_iff (measurable_lowest n).aemeasurable hsm).2 ?_
    have h₂ : ∀ᵐ x ∂Measure.pi fun _ : Fin n => μ, ∀ j, x j ∈ s := ae_all_iff.2 fun j =>
      (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae
        (show ∀ᵐ p ∂μ, p ∈ s from hμs)
    filter_upwards [h₂] with x hx
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := x)
    exact hj ▸ hx j
  exact h₁.mono hs

private theorem lowestLaw_Ioi (hn : n ≠ 0) (p : ℝ) :
    (lowestLaw n μ).real (Ioi p) = μ.real (Ioi p) ^ n := by
  have : NeZero n := ⟨hn⟩
  have h : (fun x : Fin n → ℝ => ⨅ j, x j) ⁻¹' Ioi p = Set.pi univ fun _ => Ioi p := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_univ_pi]
    refine ⟨fun h j => h.trans_le (ciInf_le (finite_range x).bddBelow j), fun h => ?_⟩
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := x)
    exact hj ▸ h j
  rw [measureReal_def, lowestLaw, Measure.map_apply (measurable_lowest n) measurableSet_Ioi, h,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rfl

/-- The lowest price of `n` shops has the law from the model in which buyers see two prices. -/
private theorem pow_eq_of_optimal (hn : n ≠ 0) (hcv : c < v) (hu : 0 < u) (hm : 0 < m)
    (h₀ : ∀ p, μ.real {p} = 0) (h : ∀ᵐ p ∂μ, p ∈ Icc c v ∧ ∀ a ∈ Icc c v,
      (a - c) * (u + m * μ.real (Ioi a) ^ n) ≤ (p - c) * (u + m * μ.real (Ioi p) ^ n)) (p : ℝ) :
    μ.real (Ioi p) ^ n = (priceLaw c v (2 * u / (2 * u + m))).real (Ioi p) := by
  set q := 2 * u / (2 * u + m) with hq
  have hq₀ : 0 < q := by positivity
  have hq₁ : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    linarith
  have h₁ (p : ℝ) : (lowestLaw n μ).real {p} = 0 := by
    have := ae_lowestLaw (μ := μ) hn (A := fun x => x ∉ ({p} : Set ℝ))
      (measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 (h₀ p)))
    exact (measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 this)
  have h₂ (p : ℝ) (hp : p ≤ v) : priceProfit (lowestLaw n μ) c v q p =
      2 / (2 * u + m) * ((p - c) * (u + m * μ.real (Ioi p) ^ n)) := by
    rw [priceProfit, ite_eq_left hp, sales, h₁, lowestLaw_Ioi hn, hq]
    field_simp
    ring
  have h₃ : IsPriceEquilibrium (lowestLaw n μ) c v q := by
    refine ae_lowestLaw hn (h.mono fun p hp a => ?_)
    have h₄ : 0 ≤ priceProfit (lowestLaw n μ) c v q p := by
      rw [h₂ p hp.1.2]
      have := sub_nonneg.2 hp.1.1
      positivity
    by_cases hav : a ≤ v
    · rcases le_total c a with hca | hca
      · rw [h₂ a hav, h₂ p hp.1.2]
        exact mul_le_mul_of_nonneg_left (hp.2 a ⟨hca, hav⟩) (by positivity)
      · refine le_trans ?_ h₄
        rw [h₂ a hav]
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hca) (by positivity))
    · rwa [priceProfit, ite_eq_right hav]
  rw [← (isPriceEquilibrium_iff hcv hq₀ hq₁).1 h₃, lowestLaw_Ioi hn]

end Lowest

section Game

variable [DecidableEq N] [Nontrivial N]

omit [DecidableEq N] in
private theorem rivals_ne_zero : Fintype.card N - 1 ≠ 0 :=
  (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'

/-- The prices of the shops on the real line. -/
private noncomputable def onLine (μ : ProbabilityMeasure (Icc c v)) : Measure ℝ :=
  (μ : Measure (Icc c v)).map (↑)

private instance (μ : ProbabilityMeasure (Icc c v)) : IsProbabilityMeasure (onLine μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance

omit [DecidableEq N] [Nontrivial N] in
private theorem measurable_payoff (i : N) :
    Measurable fun a : (∀ j, (salesGame N c v u m).strategy j) =>
      (salesGame N c v u m).payoff a i :=
  (measurable_salesProfit i).comp (measurable_pi_iff.2 fun j =>
    measurable_subtype_coe.comp (measurable_pi_apply (X := fun _ : N => Icc c v) j))

omit [DecidableEq N] [Nontrivial N] in
private theorem abs_payoff_le (i : N) (a : ∀ j, (salesGame N c v u m).strategy j) :
    |(salesGame N c v u m).payoff a i| ≤ (v - c) * (|u| + |m|) := by
  let z : N → Icc c v := a
  refine (abs_salesProfit_le (fun j => (z j : ℝ)) i).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h := (z i).2
  rw [abs_of_nonneg (by linarith [h.1])]
  linarith [h.2]

omit [Nontrivial N] in
private theorem integral_deviate (μ : ProbabilityMeasure (Icc c v)) (i : N) (a : Icc c v) :
    ∫ b, (salesGame N c v u m).payoff (StrategicGame.deviate b i a) i
      ∂(ProbabilityMeasure.pi fun _ : N => μ : Measure (N → Icc c v)) =
    ∫ b : N → ℝ, salesProfit c u m (update b i a) i ∂(Measure.pi fun _ => onLine μ) := by
  have h₁ : (Measure.pi fun _ : N => onLine μ) =
      (Measure.pi fun _ : N => (μ : Measure (Icc c v))).map fun b j => (b j : ℝ) :=
    (Measure.pi_map_pi (fun _ => measurable_subtype_coe.aemeasurable)).symm
  rw [h₁]
  refine Eq.trans ?_ (integral_map (f := fun b : N → ℝ => salesProfit c u m (update b i a) i)
    (measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp (measurable_pi_apply j)).aemeasurable
    ((measurable_salesProfit i).comp measurable_update_left).aestronglyMeasurable).symm
  refine integral_congr_ae (.of_forall fun b => ?_)
  change salesProfit c u m (fun j => ((update b i a : N → Icc c v) j : ℝ)) i =
    salesProfit c u m (update (fun j => (b j : ℝ)) i a) i
  refine congrArg (fun x : N → ℝ => salesProfit c u m x i) (funext fun j => ?_)
  exact apply_update (fun _ (b : Icc c v) => (b : ℝ)) b i a j

omit [Nontrivial N] in
/-- The common law is an equilibrium if and only if almost all prices are optimal. -/
private theorem isNashEquilibrium_iff_ae (μ : ProbabilityMeasure (Icc c v)) :
    (salesGame N c v u m).measureExtension.IsNashEquilibrium (fun _ => μ) ↔
      ∀ i : N, ∀ᵐ p ∂onLine μ, p ∈ Icc c v ∧ ∀ a ∈ Icc c v,
        ∫ b : N → ℝ, salesProfit c u m (update b i a) i ∂(Measure.pi fun _ => onLine μ) ≤
          ∫ b : N → ℝ, salesProfit c u m (update b i p) i ∂(Measure.pi fun _ => onLine μ) := by
  let E (i : N) (a : Icc c v) : ℝ :=
    ∫ b : N → ℝ, salesProfit c u m (update b i a) i ∂(Measure.pi fun _ => onLine μ)
  let V (i : N) : ℝ := (salesGame N c v u m).measureExtension.payoff (fun _ => μ) i
  have hpay (i : N) : Integrable (E i) (μ : Measure (Icc c v)) ∧
      V i = ∫ a, E i a ∂(μ : Measure (Icc c v)) := by
    have hself : StrategicGame.deviate (G := (salesGame N c v u m).measureExtension)
      (fun _ => μ) i μ = fun _ => μ := update_eq_self i _
    have hint : Integrable (fun a : N → Icc c v => (salesGame N c v u m).payoff a i)
        (ProbabilityMeasure.pi (fun _ : N => μ) : Measure (N → Icc c v)) :=
      .of_bound (measurable_payoff i).aestronglyMeasurable _ (.of_forall (abs_payoff_le i))
    have h₁ := StrategicGame.measureExtension_payoff_deviate (G := salesGame N c v u m)
      (μ := fun _ => μ) (i := i) (ν := μ) (by rw [hself]; exact hint)
    rw [hself] at h₁
    refine ⟨?_, h₁.trans (integral_congr_ae (.of_forall fun a => integral_deviate μ i a))⟩
    refine .of_bound (Measurable.aestronglyMeasurable ?_) ((v - c) * (|u| + |m|))
      (.of_forall fun a => ?_)
    · refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right'
        (f := fun p : Icc c v × (N → ℝ) => salesProfit c u m (update p.2 i p.1) i) ?_)
      refine ((measurable_salesProfit i).comp ((MathlibExtras.measurable_update_prod i).comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    · refine (norm_integral_le_of_norm_le_const (C := (v - c) * (|u| + |m|))
        (.of_forall fun b => ?_)).trans_eq (by simp)
      refine (abs_salesProfit_le _ i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [update_self, abs_of_nonneg (sub_nonneg.2 a.2.1)]
      linarith [a.2.2]
  have hlaw (i : N) : (∀ᵐ p ∂onLine μ, p ∈ Icc c v ∧ ∀ a ∈ Icc c v,
      ∫ b : N → ℝ, salesProfit c u m (update b i a) i ∂(Measure.pi fun _ => onLine μ) ≤
        ∫ b : N → ℝ, salesProfit c u m (update b i p) i ∂(Measure.pi fun _ => onLine μ)) ↔
      ∀ᵐ p ∂(μ : Measure (Icc c v)), ∀ a, E i a ≤ E i p := by
    rw [onLine, (MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff]
    refine eventually_congr (.of_forall fun p => ?_)
    exact ⟨fun h a => h.2 a a.2, fun h => ⟨p.2, fun a ha => h ⟨a, ha⟩⟩⟩
  refine (StrategicGame.isNashEquilibrium_measureExtension_iff (G := salesGame N c v u m)
    (μ := fun _ => μ) measurable_payoff fun i => ⟨_, abs_payoff_le i⟩).trans ?_
  refine forall_congr' fun i => ?_
  rw [hlaw i]
  have hV : (∀ a, ∫ b, (salesGame N c v u m).payoff (StrategicGame.deviate b i a) i
      ∂(ProbabilityMeasure.pi fun _ : N => μ : Measure (N → Icc c v)) ≤ V i) ↔
      ∀ a, E i a ≤ V i := forall_congr' fun a => by rw [integral_deviate μ i a]
  refine hV.trans ⟨fun h => ?_, fun h a => ?_⟩
  · have h₁ := (integral_eq_iff_of_ae_le (hpay i).1 (integrable_const (V i)) (.of_forall h)).1
      (by rw [← (hpay i).2]; simp)
    exact h₁.mono fun p hp a => (h a).trans_eq hp.symm
  · rw [(hpay i).2]
    have h₁ := integral_mono_ae (integrable_const (E i a)) (hpay i).1 (h.mono fun p hp => hp a)
    simpa using h₁

/-- **The law of the prices in the equilibrium.** The rank of each shop is uniform. -/
noncomputable def salesLaw (N : Type*) [Fintype N] (hcv : c ≤ v) (u m : ℝ) :
    ProbabilityMeasure (Icc c v) :=
  ⟨(volume.restrict (Icc (0 : ℝ) 1)).map fun r =>
    projIcc c v hcv (salesPrice (Fintype.card N - 1) c v u m r),
    (Measure.isProbabilityMeasure_map_iff (continuous_projIcc.measurable.comp
      (measurable_salesPrice _)).aemeasurable).2 inferInstance⟩

omit [DecidableEq N] [Nontrivial N] in
private theorem onLine_salesLaw (hcv : c < v) (hu : 0 < u) (hm : 0 < m) :
    onLine (salesLaw N hcv.le u m) = realLaw (Fintype.card N - 1) c v u m := by
  change ((volume.restrict (Icc (0 : ℝ) 1)).map fun r => projIcc c v hcv.le _).map _ = _
  rw [realLaw]
  refine (Measure.map_map measurable_subtype_coe
    (continuous_projIcc.measurable.comp (measurable_salesPrice _))).trans ?_
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have h := salesPrice_mem (Fintype.card N - 1) hcv hu hm hr.1
  simp only [comp_apply]
  rw [projIcc_of_mem hcv.le (Ioc_subset_Icc_self h)]

private theorem isNashEquilibrium_salesLaw (hcv : c < v) (hu : 0 < u) (hm : 0 < m) :
    (salesGame N c v u m).measureExtension.IsNashEquilibrium
      fun _ => salesLaw N hcv.le u m := by
  have hn : Fintype.card N - 1 ≠ 0 := rivals_ne_zero
  refine (isNashEquilibrium_iff_ae _).2 fun i => ?_
  rw [onLine_salesLaw hcv hu hm]
  have h₁ : ∀ᵐ p ∂realLaw (Fintype.card N - 1) c v u m,
      p ∈ Icc (salesPrice (Fintype.card N - 1) c v u m 1) v := by
    refine (ae_map_iff (measurable_salesPrice _).aemeasurable measurableSet_Icc).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    refine ⟨not_lt.1 fun h => ?_, (salesPrice_mem _ hcv hu hm hr.1).2⟩
    exact ((salesPrice_lt_iff hn hcv hu hm hr.1 zero_le_one).1 h).not_ge hr.2
  filter_upwards [h₁] with p hp
  obtain ⟨r, hr, rfl⟩ := exists_salesPrice_eq hn hu hm hp.1 hp.2
  have h₂ := Ioc_subset_Icc_self (salesPrice_mem (Fintype.card N - 1) hcv hu hm hr.1)
  refine ⟨h₂, fun a ha => ?_⟩
  rw [integral_salesProfit hm.le (realLaw_singleton hn hcv hu hm _) ha.1,
    integral_salesProfit hm.le (realLaw_singleton hn hcv hu hm _) h₂.1,
    realLaw_Ioi hn hcv hu hm hr, sub_mul_salesPrice _ hu hm hr.1]
  exact realLaw_optimal hn hcv hu hm ha

/-- In each equilibrium with one law for all shops, no price has a positive probability. -/
private theorem onLine_singleton {μ : ProbabilityMeasure (Icc c v)} (hcv : c < v) (hu : 0 < u)
    (hm : 0 < m) (h : (salesGame N c v u m).measureExtension.IsNashEquilibrium fun _ => μ)
    (p : ℝ) : (onLine μ).real {p} = 0 := by
  by_contra hne
  have hpos : 0 < (onLine μ).real {p} := measureReal_nonneg.lt_of_ne' hne
  obtain ⟨i⟩ : Nonempty N := inferInstance
  obtain ⟨hp, hopt⟩ : p ∈ Icc c v ∧ ∀ a ∈ Icc c v,
      ∫ b : N → ℝ, salesProfit c u m (update b i a) i ∂(Measure.pi fun _ => onLine μ) ≤
        ∫ b : N → ℝ, salesProfit c u m (update b i p) i ∂(Measure.pi fun _ => onLine μ) := by
    by_contra hnot
    refine hne ((measureReal_eq_zero_iff).2 (measure_mono_null ?_
      (ae_iff.1 ((isNashEquilibrium_iff_ae μ).1 h i))))
    rintro x rfl
    exact hnot
  have hle := integral_salesProfit_le (μ := onLine μ) (u := u) (i := i) hm.le hp.1
  have hpc : c < p := by
    refine hp.1.lt_of_ne fun hc => ?_
    have h₁ := (le_integral_salesProfit (μ := onLine μ) (u := u) (i := i) hm.le hcv.le).trans
      ((hopt v (right_mem_Icc.2 hcv.le)).trans hle)
    rw [← hc, sub_self, zero_mul] at h₁
    have h₂ := sub_pos.2 hcv
    have : 0 < (v - c) * (u + m * (onLine μ).real (Ioi v) ^ (Fintype.card N - 1)) := by positivity
    linarith
  set S := (onLine μ).real (Ici p) ^ (Fintype.card N - 1)
  have hlim : Tendsto (fun a => (a - c) * (u + m * S)) (𝓝[<] p) (𝓝 ((p - c) * (u + m * S))) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  have h₁ : (p - c) * (u + m * S) ≤ (p - c) * (u + m * S -
      m / 2 * (onLine μ).real {p} ^ (Fintype.card N - 1)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hpc] with a ha
    refine le_trans ?_ (((le_integral_salesProfit (μ := onLine μ) (u := u) (i := i) hm.le
      ha.1.le)).trans ((hopt a ⟨ha.1.le, ha.2.le.trans hp.2⟩).trans hle))
    have h₂ := sub_nonneg.2 ha.1.le
    have h₃ : (onLine μ).real (Ici p) ≤ (onLine μ).real (Ioi a) :=
      measureReal_mono fun x hx => ha.2.trans_le hx
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ measureReal_nonneg h₃ _) hm.le) _) h₂
  have h₂ : 0 < (p - c) * (m / 2 * (onLine μ).real {p} ^ (Fintype.card N - 1)) :=
    mul_pos (sub_pos.2 hpc) (by positivity)
  linarith

/-- **There is exactly one law of the prices such that all shops draw their prices from it in an
equilibrium.**

Reference: Bagwell & Wolinsky (2002), ch. 49, Proposition 5.1(B). -/
theorem isNashEquilibrium_salesGame_iff (hcv : c < v) (hu : 0 < u) (hm : 0 < m)
    (μ : ProbabilityMeasure (Icc c v)) :
    (salesGame N c v u m).measureExtension.IsNashEquilibrium (fun _ => μ) ↔
      μ = salesLaw N hcv.le u m := by
  refine ⟨fun h => ?_, fun h => h ▸ isNashEquilibrium_salesLaw hcv hu hm⟩
  obtain ⟨i⟩ : Nonempty N := inferInstance
  have hlaw {ν : ProbabilityMeasure (Icc c v)}
      (hν : (salesGame N c v u m).measureExtension.IsNashEquilibrium fun _ => ν) (p : ℝ) :
      (onLine ν).real (Ioi p) ^ (Fintype.card N - 1) =
        (priceLaw c v (2 * u / (2 * u + m))).real (Ioi p) := by
    have h₀ := onLine_singleton hcv hu hm hν
    refine pow_eq_of_optimal rivals_ne_zero hcv hu hm h₀
      (((isNashEquilibrium_iff_ae ν).1 hν i).mono fun p hp => ⟨hp.1, fun a ha => ?_⟩) p
    have := hp.2 a ha
    rwa [integral_salesProfit hm.le (h₀ a) ha.1, integral_salesProfit hm.le (h₀ p) hp.1.1] at this
  have hline : onLine μ = onLine (salesLaw N hcv.le u m) := by
    refine Measure.eq_of_cdf _ _ ?_
    ext p
    rw [cdf_eq_real, cdf_eq_real, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      probReal_compl_eq_one_sub measurableSet_Ioi]
    congr 1
    refine (pow_left_inj₀ measureReal_nonneg measureReal_nonneg (rivals_ne_zero (N := N))).1 ?_
    rw [hlaw h, hlaw (isNashEquilibrium_salesLaw hcv hu hm)]
  refine Subtype.ext ?_
  have h₁ (ν : ProbabilityMeasure (Icc c v)) :
      (ν : Measure (Icc c v)) = (onLine ν).comap (↑) :=
    ((MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_map _).symm
  exact (h₁ μ).trans ((congrArg _ hline).trans (h₁ _).symm)

end Game

section Law

/-- If the rank of a shop is uniform, then its price `salesPrice` has the law `salesLaw`. -/
theorem map_salesLaw (hcv : c < v) (hu : 0 < u) (hm : 0 < m) :
    (salesLaw N hcv.le u m : Measure (Icc c v)).map (↑) =
      (volume.restrict (Icc (0 : ℝ) 1)).map (salesPrice (Fintype.card N - 1) c v u m) :=
  onLine_salesLaw hcv hu hm

variable [Nontrivial N]

/-- **No price has a positive probability**, so two shops have the same price with probability
zero. -/
theorem salesLaw_singleton (hcv : c < v) (hu : 0 < u) (hm : 0 < m) (p : Icc c v) :
    (salesLaw N hcv.le u m : Measure (Icc c v)) {p} = 0 := by
  have h := realLaw_singleton (rivals_ne_zero (N := N)) hcv hu hm p
  rw [← onLine_salesLaw hcv hu hm, measureReal_eq_zero_iff, onLine,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_apply] at h
  exact measure_mono_null (by rintro _ rfl; rfl) h

/-- **The lowest price.** At this price, a shop gets all informed buyers and has the same profit as
with the price `v`. No shop asks less.

Reference: Bagwell & Wolinsky (2002), ch. 49, Proposition 5.1(B)(ii). -/
theorem salesLaw_lt_eq_zero (hcv : c < v) (hu : 0 < u) (hm : 0 < m) :
    (salesLaw N hcv.le u m : Measure (Icc c v)) {x | (x : ℝ) < c + u * (v - c) / (u + m)} = 0 := by
  have hn := rivals_ne_zero (N := N)
  have h : realLaw (Fintype.card N - 1) c v u m (Iio (c + u * (v - c) / (u + m))) = 0 := by
    have h₁ : c + u * (v - c) / (u + m) = salesPrice (Fintype.card N - 1) c v u m 1 := by
      rw [salesPrice, one_pow, mul_one]
    rw [h₁, realLaw, Measure.map_apply (measurable_salesPrice _) measurableSet_Iio,
      Measure.restrict_apply (measurable_salesPrice _ measurableSet_Iio)]
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro r ⟨hr, hr'⟩
    exact ((salesPrice_lt_iff hn hcv hu hm hr'.1 zero_le_one).1 hr).not_ge hr'.2
  rwa [← onLine_salesLaw hcv hu hm, onLine,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_apply] at h

/-- **All prices from the lowest price to `v` give the same profit** `u * (v - c)`. Each of the
other shops is more expensive with the chance in this formula. So the formula gives the law.

Reference: Bagwell & Wolinsky (2002), ch. 49, Proposition 5.1(B)(iii). -/
theorem mul_add_mul_salesLaw_pow (hcv : c < v) (hu : 0 < u) (hm : 0 < m)
    (h₁ : c + u * (v - c) / (u + m) ≤ p) (h₂ : p ≤ v) :
    (p - c) * (u + m * (salesLaw N hcv.le u m : Measure (Icc c v)).real {x | p < (x : ℝ)} ^
      (Fintype.card N - 1)) = u * (v - c) := by
  have hn := rivals_ne_zero (N := N)
  obtain ⟨r, hr, rfl⟩ := exists_salesPrice_eq hn hu hm
    (by rwa [salesPrice, one_pow, mul_one]) h₂
  have h := realLaw_Ioi hn hcv hu hm hr
  rw [← onLine_salesLaw hcv hu hm, measureReal_def, onLine,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_apply] at h
  change (salesLaw N hcv.le u m : Measure (Icc c v)).real {x | _ < (x : ℝ)} = r at h
  rw [h, sub_mul_salesPrice _ hu hm hr.1]

end Law

end

end GameTheoryLib.Search
