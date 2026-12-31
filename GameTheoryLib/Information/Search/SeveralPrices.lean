module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightLim

/-!
# Some buyers see two prices

Many equal sellers have the production cost `c`. Each buyer wants one unit and pays at most `v`. The
share `q` of the buyers sees the price of one seller, and the others see the prices of two sellers
and buy at the lower price.

* If each buyer sees only one price, then all sellers ask `v`
  (`isPriceEquilibrium_one_iff`).
* If each buyer sees two prices, then all sellers ask `c` (`isPriceEquilibrium_zero_iff`).
* If there are buyers of both kinds, then there is exactly one equilibrium law of the prices
  (`isPriceEquilibrium_iff`). It has no atoms, so all sellers ask different prices. High prices only
  sell to the buyers who see one price, and low prices sell more. All prices give the same profit.

`GameTheoryLib.Information.Search.SampleSize` treats buyers who choose how many prices they see.

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, §3, describe
this model of Burdett and Judd (1983) in words. The proofs are our own.
-/

namespace GameTheoryLib.Search

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {μ : Measure ℝ} {c v q p : ℝ}

/-- The mean number of sales of a seller with the price `p`, for one buyer per seller. The other
sellers have prices with the law `μ`. The share `q` of the buyers sees one price. The share `1 - q`
sees two prices, so each seller gets two visits from these buyers. Then the seller needs a lower
price than the other seller. If the prices are equal, then each seller has the chance one half. -/
@[expose] noncomputable def sales (μ : Measure ℝ) (q p : ℝ) : ℝ :=
  q + (1 - q) * (2 * μ.real (Ioi p) + μ.real {p})

/-- The profit of a seller with the price `p`. Nobody buys if the price is above `v`. -/
@[expose] noncomputable def priceProfit (μ : Measure ℝ) (c v q p : ℝ) : ℝ :=
  if p ≤ v then (p - c) * sales μ q p else 0

/-- The prices have the law `μ`, and almost no seller earns more with another price. -/
@[expose] def IsPriceEquilibrium (μ : Measure ℝ) (c v q : ℝ) : Prop :=
  ∀ᵐ p ∂μ, ∀ p', priceProfit μ c v q p' ≤ priceProfit μ c v q p

/-- The price of the seller at the rank `u`, if the sellers are sorted by their prices. The rank
goes from `0` for the highest price to `1` for the lowest price. -/
@[expose] noncomputable def rankPrice (c v q u : ℝ) : ℝ := c + q * (v - c) / (q + 2 * (1 - q) * u)

/-- The equilibrium law of the prices: the ranks of the sellers are uniform. -/
@[expose] noncomputable def priceLaw (c v q : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).map (rankPrice c v q)

/-- The rank that belongs to a price. -/
private noncomputable def priceRank (c v q p : ℝ) : ℝ := q * (v - p) / (2 * (1 - q) * (p - c))

private theorem eq_dirac_of_ae_eq [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, x = p) :
    μ = Measure.dirac p := by
  calc μ = μ.map id := Measure.map_id.symm
    _ = μ.map (fun _ => p) := Measure.map_congr h
    _ = Measure.dirac p := by simp

/-! ### If all buyers see one price, or all see two prices -/

/-- **If each buyer sees only one price, then all sellers ask the highest price `v`.**

Reference: McMillan & Rothschild, *Search* (1994), page 913, in words. -/
theorem isPriceEquilibrium_one_iff [IsProbabilityMeasure μ] (hcv : c < v) :
    IsPriceEquilibrium μ c v 1 ↔ μ = Measure.dirac v := by
  have hprofit (μ : Measure ℝ) (p : ℝ) : priceProfit μ c v 1 p = if p ≤ v then p - c else 0 := by
    simp [priceProfit, sales]
  have hbest (p : ℝ) : (∀ p', priceProfit μ c v 1 p' ≤ priceProfit μ c v 1 p) ↔ p = v := by
    simp only [hprofit]
    constructor
    · intro h
      have h₁ := h v
      rw [ite_eq_left le_rfl] at h₁
      split_ifs at h₁ <;> linarith
    · rintro rfl p'
      rw [ite_eq_left le_rfl]
      split_ifs <;> linarith
  rw [IsPriceEquilibrium]
  simp only [hbest]
  refine ⟨fun h => ?_, fun h => h ▸ (ae_dirac_iff (measurableSet_singleton v)).2 rfl⟩
  exact eq_dirac_of_ae_eq h

/-- A point with positive probability is an optimal price. -/
private theorem IsPriceEquilibrium.optimal (h : IsPriceEquilibrium μ c v q) (hp : μ.real {p} ≠ 0)
    (p' : ℝ) : priceProfit μ c v q p' ≤ priceProfit μ c v q p := by
  by_contra hlt
  refine hp ?_
  rw [measureReal_def, measure_mono_null (t := {p | ¬∀ p', priceProfit μ c v q p' ≤
    priceProfit μ c v q p}) (singleton_subset_iff.2 fun h => hlt (h p')) (ae_iff.1 h),
    ENNReal.toReal_zero]

/-- If almost all sellers earn something and some buyers see two prices, then no price has a
positive probability. A slightly lower price would win against all sellers with this price. -/
private theorem IsPriceEquilibrium.measureReal_singleton [IsProbabilityMeasure μ]
    (h : IsPriceEquilibrium μ c v q) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hpos : ∀ᵐ p ∂μ, 0 < priceProfit μ c v q p) (p : ℝ) : μ.real {p} = 0 := by
  by_contra hne
  have hopt := h.optimal hne
  have hm : 0 < μ.real {p} := measureReal_nonneg.lt_of_ne' hne
  have hp : 0 < priceProfit μ c v q p := by
    obtain ⟨p₀, hp₀⟩ := hpos.exists
    exact hp₀.trans_le (hopt p₀)
  have hpv : p ≤ v := by
    by_contra hpv
    rw [priceProfit, ite_eq_right hpv] at hp
    exact lt_irrefl _ hp
  have hsales : 0 ≤ sales μ q p := by
    have := measureReal_nonneg (μ := μ) (s := Ioi p)
    have h₁ : 0 < 1 - q := by linarith
    rw [sales]
    positivity
  rw [priceProfit, ite_eq_left hpv] at hp
  have hpc : 0 < p - c := pos_of_mul_pos_left hp hsales
  have hlim : Tendsto (fun p' => (p' - c) * (sales μ q p + (1 - q) * μ.real {p})) (𝓝[<] p)
      (𝓝 ((p - c) * (sales μ q p + (1 - q) * μ.real {p}))) :=
    (Continuous.tendsto (by fun_prop) p).mono_left nhdsWithin_le_nhds
  have hgain : (p - c) * sales μ q p < (p - c) * (sales μ q p + (1 - q) * μ.real {p}) := by
    have : 0 < (p - c) * ((1 - q) * μ.real {p}) := by
      have h₁ : 0 < 1 - q := by linarith
      positivity
    linarith
  obtain ⟨p', hp', hp'p, hp'c⟩ := ((hlim.eventually_const_lt hgain).and
    (Ioo_mem_nhdsLT (show c < p by linarith))).exists
  have h₁ := hopt p'
  rw [priceProfit, priceProfit, ite_eq_left hpv, ite_eq_left (hp'c.le.trans hpv)] at h₁
  refine h₁.not_gt (hp'.trans_le (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hp'p.le)))
  have h₂ : μ.real (Ioi p) + μ.real {p} ≤ μ.real (Ioi p') := by
    rw [← measureReal_union (by simp) (measurableSet_singleton p)]
    refine measureReal_mono ?_
    rintro x (hx | rfl)
    · exact hp'c.trans hx
    · exact hp'c
  rw [sales, sales]
  have h₃ := measureReal_nonneg (μ := μ) (s := {p'})
  nlinarith

/-- Without atoms, almost all points include points that are just below a given point `p`. -/
private theorem exists_measureReal_Ioc_lt [IsProbabilityMeasure μ] (h₀ : ∀ p, μ.real {p} = 0)
    {A : ℝ → Prop} (hA : ∀ᵐ p ∂μ, A p) (hp : 0 < μ.real (Iic p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p' ≤ p, A p' ∧ μ.real (Ioc p' p) < ε := by
  have hcont : Continuous (cdf μ) := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have h₁ := (cdf μ).measure_singleton a
    rw [measure_cdf] at h₁
    have h₂ := h₀ a
    rw [measureReal_def, h₁, ENNReal.toReal_ofReal
      (sub_nonneg.2 ((monotone_cdf μ).leftLim_le le_rfl))] at h₂
    linarith
  set d := min ε (μ.real (Iic p)) / 2
  have hd : 0 < d := half_pos (lt_min hε hp)
  have hdε : d < ε := (half_lt_self (lt_min hε hp)).trans_le (min_le_left _ _)
  have hdp : d < μ.real (Iic p) := (half_lt_self (lt_min hε hp)).trans_le (min_le_right _ _)
  have hF : μ.real (Iic p) = cdf μ p := (cdf_eq_real μ p).symm
  obtain ⟨t, ht⟩ : cdf μ p - d ∈ range (cdf μ) := by
    refine mem_range_of_exists_le_of_exists_ge hcont ?_ ⟨p, by linarith⟩
    exact ((tendsto_cdf_atBot μ).eventually_le_const (show 0 < cdf μ p - d by linarith)).exists
  have htp : t ≤ p := by
    by_contra! hlt
    linarith [monotone_cdf μ hlt.le]
  have hmass : μ.real (Ioc t p) = d := by
    rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 htp) measurableSet_Iic, hF,
      ← cdf_eq_real, ht]
    ring
  have hfreq : ∃ᵐ p' ∂μ, p' ∈ Ioc t p := by
    rw [frequently_ae_mem_iff]
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hmass
    exact hd.ne hmass
  obtain ⟨p', hp', hAp'⟩ := (hfreq.and_eventually hA).exists
  exact ⟨p', hp'.2, hAp', (measureReal_mono (Ioc_subset_Ioc_left hp'.1.le)).trans_lt
    (hmass.trans_lt hdε)⟩

/-- **If each buyer sees two prices, then all sellers ask the production cost `c`.** Here we suppose
that no seller asks less than the cost.

Reference: McMillan & Rothschild, *Search* (1994), page 913, in words. -/
theorem isPriceEquilibrium_zero_iff [IsProbabilityMeasure μ] (hcv : c < v) (hμ : ∀ᵐ p ∂μ, c ≤ p) :
    IsPriceEquilibrium μ c v 0 ↔ μ = Measure.dirac c := by
  constructor
  · intro h
    have hc : priceProfit μ c v 0 c = 0 := by simp [priceProfit]
    -- If a seller earns something, then all of them earn the same positive profit.
    have hzero : ∀ p, priceProfit μ c v 0 p ≤ 0 := by
      by_contra! hpos
      obtain ⟨p₀, hp₀⟩ := hpos
      have hprofit : ∀ᵐ p ∂μ, priceProfit μ c v 0 p₀ ≤ priceProfit μ c v 0 p :=
        h.mono fun p hp => hp p₀
      have h₀ := h.measureReal_singleton le_rfl one_pos (hprofit.mono fun p hp => hp₀.trans_le hp)
      have hle : ∀ᵐ p ∂μ, p ≤ v := hprofit.mono fun p hp => by
        by_contra hpv
        rw [priceProfit.eq_def _ _ _ _ p, ite_eq_right hpv] at hp
        exact hp.not_gt hp₀
      have hv : μ.real (Iic v) = 1 := by
        rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 (ae_iff.1 hle)]
        rfl
      have hε : 0 < priceProfit μ c v 0 p₀ / (2 * (v - c)) := div_pos hp₀ (by linarith)
      obtain ⟨p, hpv, ⟨hp, hcp⟩, hsmall⟩ := exists_measureReal_Ioc_lt h₀ (hprofit.and hμ)
        (by rw [hv]; exact one_pos) hε
      have hS : μ.real (Ioi p) = μ.real (Ioc p v) := by
        refine measureReal_congr ?_
        filter_upwards [hle] with x hx
        exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      rw [priceProfit.eq_def _ _ _ _ p, ite_eq_left hpv, sales, h₀ p, hS] at hp
      rw [lt_div_iff₀ (by linarith)] at hsmall
      nlinarith [measureReal_nonneg (μ := μ) (s := Ioc p v)]
    -- So nobody asks more than the cost.
    have hS {p : ℝ} (hcp : c < p) (hpv : p ≤ v) : μ (Ioi p) = 0 := by
      have h₁ := hzero p
      rw [priceProfit, ite_eq_left hpv, sales] at h₁
      have h₂ := nonpos_of_mul_nonpos_right h₁ (sub_pos.2 hcp)
      have h₃ := measureReal_nonneg (μ := μ) (s := Ioi p)
      have h₄ := measureReal_nonneg (μ := μ) (s := {p})
      exact (measureReal_eq_zero_iff).1 (by linarith)
    have hIoi : μ (Ioi c) = 0 := by
      have h₁ : Ioi c = ⋃ n : ℕ, Ioi (min v (c + 1 / ((n : ℝ) + 1))) := by
        ext x
        simp only [mem_Ioi, mem_iUnion]
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
          exact ⟨n, (min_le_right _ _).trans_lt (by linarith)⟩
        · rintro ⟨n, hn⟩
          exact (lt_min hcv (lt_add_of_pos_right c (by positivity))).trans hn
      rw [h₁]
      exact measure_iUnion_null fun n =>
        hS (lt_min hcv (lt_add_of_pos_right c (by positivity))) (min_le_left _ _)
    refine eq_dirac_of_ae_eq ?_
    have h₁ : ∀ᵐ p ∂μ, p ∉ Ioi c := measure_eq_zero_iff_ae_notMem.1 hIoi
    filter_upwards [hμ, h₁] with p hp hp'
    exact le_antisymm (not_lt.1 hp') hp
  · rintro rfl
    rw [IsPriceEquilibrium, ae_dirac_eq, eventually_pure]
    intro p
    have hc : priceProfit (Measure.dirac c) c v 0 c = 0 := by simp [priceProfit]
    rw [hc, priceProfit, sales]
    split_ifs
    · rcases le_or_gt p c with hpc | hpc
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by
          rw [sub_zero, one_mul, zero_add]
          positivity)
      · have h₁ : (Measure.dirac c).real (Ioi p) = 0 := by
          rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
            indicator_of_notMem (by simpa using hpc.le), ENNReal.toReal_zero]
        have h₂ : (Measure.dirac c).real {p} = 0 := by
          rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton p),
            indicator_of_notMem (by simpa using hpc.ne), ENNReal.toReal_zero]
        rw [h₁, h₂]
        simp
    · exact le_rfl

/-! ### Buyers of both kinds -/

private theorem mul_priceRank (hq : q < 1) (hp : c < p) :
    (p - c) * (q + 2 * (1 - q) * priceRank c v q p) = q * (v - c) := by
  have h₁ : p - c ≠ 0 := by linarith
  have h₂ : 1 - q ≠ 0 := by linarith
  rw [priceRank]
  field_simp
  ring

private theorem priceRank_nonneg (hq₀ : 0 < q) (hq : q < 1) (hp : p ∈ Ioc c v) :
    0 ≤ priceRank c v q p := by
  have h₁ : 0 < p - c := by linarith [hp.1]
  have h₂ : 0 < 1 - q := by linarith
  have h₃ : 0 ≤ v - p := by linarith [hp.2]
  rw [priceRank]
  positivity

/-- **The chance that another seller is more expensive**, in each equilibrium. -/
private theorem IsPriceEquilibrium.measureReal_Ioi [IsProbabilityMeasure μ]
    (h : IsPriceEquilibrium μ c v q) (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1)
    (hp : p ∈ Ioc c v) : μ.real (Ioi p) = min 1 (priceRank c v q p) := by
  have hq' : 0 < 1 - q := by linarith
  have hvprofit : q * (v - c) ≤ priceProfit μ c v q v := by
    rw [priceProfit, ite_eq_left le_rfl, sales, mul_comm q]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : 0 ≤ (1 - q) * (2 * μ.real (Ioi v) + μ.real {v}) := by positivity
    linarith
  have hmin : 0 < q * (v - c) := mul_pos hq₀ (by linarith)
  have hprofit : ∀ᵐ x ∂μ, q * (v - c) ≤ priceProfit μ c v q x :=
    h.mono fun x hx => hvprofit.trans (hx v)
  have h₀ := h.measureReal_singleton hq₀.le hq (hprofit.mono fun x hx => hmin.trans_le hx)
  have hle : ∀ᵐ x ∂μ, x ≤ v := hprofit.mono fun x hx => by
    by_contra hxv
    rw [priceProfit, ite_eq_right hxv] at hx
    exact hx.not_gt hmin
  have hS {x : ℝ} (y : ℝ) (hxy : x ≤ y) :
      μ.real (Ioi x) = μ.real (Ioc x y) + μ.real (Ioi y) := by
    rw [← measureReal_union (by
      rw [Set.disjoint_left]
      exact fun z hz hz' => hz.2.not_gt hz') measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hxy]
  have hSv : μ.real (Ioi v) = 0 := by
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2 (hle.mono fun x hx => not_lt.2 hx)]
    rfl
  have hprofit_eq {x : ℝ} (hx : x ≤ v) :
      priceProfit μ c v q x = (x - c) * (q + 2 * (1 - q) * μ.real (Ioi x)) := by
    rw [priceProfit, ite_eq_left hx, sales, h₀ x]
    ring
  -- The highest prices give the same profit as the price `v`.
  have hupper (x : ℝ) : priceProfit μ c v q x ≤ q * (v - c) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hv : μ.real (Iic v) = 1 := by
      rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 (ae_iff.1 hle)]
      rfl
    obtain ⟨y, hyv, hy, hsmall⟩ := exists_measureReal_Ioc_lt h₀ h (by rw [hv]; exact one_pos)
      (div_pos hε (show 0 < 2 * (1 - q) * (v - c) by
        have := sub_pos.2 hcv
        positivity))
    refine (hy x).trans ?_
    rw [hprofit_eq hyv, hS v hyv, hSv, add_zero]
    rw [lt_div_iff₀ (mul_pos (by positivity) (by linarith))] at hsmall
    have h₁ : 0 ≤ q + 2 * (1 - q) * μ.real (Ioc y v) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hyv c) h₁]
  have hSle {x : ℝ} (hx : x ∈ Ioc c v) : μ.real (Ioi x) ≤ priceRank c v q x := by
    have h₁ := hupper x
    rw [hprofit_eq hx.2, ← mul_priceRank hq hx.1] at h₁
    have h₂ := le_of_mul_le_mul_left h₁ (sub_pos.2 hx.1)
    have h₃ : 0 < 2 * (1 - q) := by linarith
    exact le_of_mul_le_mul_left (by linarith) h₃
  have hSeq : ∀ᵐ x ∂μ, x ∈ Ioc c v ∧ μ.real (Ioi x) = priceRank c v q x := by
    filter_upwards [hprofit, hle] with x hx hxv
    rw [hprofit_eq hxv] at hx
    have hxc : c < x := by
      have h₁ : 0 ≤ q + 2 * (1 - q) * μ.real (Ioi x) := by positivity
      linarith [pos_of_mul_pos_left (hmin.trans_le hx) h₁]
    refine ⟨⟨hxc, hxv⟩, (hSle ⟨hxc, hxv⟩).antisymm ?_⟩
    rw [← mul_priceRank (v := v) hq hxc] at hx
    have h₂ := le_of_mul_le_mul_left hx (sub_pos.2 hxc)
    have h₃ : 0 < 2 * (1 - q) := by linarith
    exact le_of_mul_le_mul_left (by linarith) h₃
  refine le_antisymm (le_min measureReal_le_one (hSle hp)) (le_of_not_gt fun hlt => ?_)
  obtain ⟨hlt₁, hlt₂⟩ := lt_min_iff.1 hlt
  have hIic : 0 < μ.real (Iic p) := by
    have h₁ := probReal_compl_eq_one_sub (μ := μ) (measurableSet_Ioi (a := p))
    rw [compl_Ioi] at h₁
    linarith
  -- There is a price just below `p`, and it is too good.
  obtain ⟨x, hxp, ⟨hx, hxS⟩, hsmall⟩ := exists_measureReal_Ioc_lt h₀ hSeq hIic (sub_pos.2 hlt₂)
  rw [hS p hxp] at hxS
  have hrank : priceRank c v q p ≤ priceRank c v q x := by
    have h₁ := mul_priceRank (v := v) hq hp.1
    have h₂ := mul_priceRank (v := v) hq hx.1
    have h₃ : 0 ≤ q + 2 * (1 - q) * priceRank c v q p := by
      have := priceRank_nonneg hq₀ hq hp
      positivity
    have h₄ : (x - c) * (q + 2 * (1 - q) * priceRank c v q p) ≤
        (x - c) * (q + 2 * (1 - q) * priceRank c v q x) := by
      rw [h₂, ← h₁]
      exact mul_le_mul_of_nonneg_right (by linarith) h₃
    have h₅ := le_of_mul_le_mul_left h₄ (sub_pos.2 hx.1)
    have h₆ : 0 < 2 * (1 - q) := by linarith
    exact le_of_mul_le_mul_left (by linarith) h₆
  linarith

/-- The price is a measurable function of the rank. -/
theorem measurable_rankPrice : Measurable (rankPrice c v q) := by
  unfold rankPrice
  fun_prop

/-- The prices have a probability law. -/
instance isProbabilityMeasure_priceLaw : IsProbabilityMeasure (priceLaw c v q) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_rankPrice.aemeasurable).2 this

/-- Prices at the ranks from zero to one are between the cost and the highest price. -/
theorem rankPrice_mem_Ioc (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1) {u : ℝ} (hu : 0 ≤ u) :
    rankPrice c v q u ∈ Ioc c v := by
  have h₁ : 0 < v - c := by linarith
  have h₂ : 0 < 1 - q := by linarith
  have h₃ : 0 ≤ 2 * (1 - q) * u := by positivity
  refine ⟨lt_add_of_pos_right c (by positivity), ?_⟩
  have h₄ : q * (v - c) / (q + 2 * (1 - q) * u) ≤ v - c := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [rankPrice]
  linarith

private theorem priceRank_rankPrice (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1) {u : ℝ}
    (hu : 0 ≤ u) : priceRank c v q (rankPrice c v q u) = u := by
  have hmem := rankPrice_mem_Ioc hcv hq₀ hq hu
  have h₁ := mul_priceRank (v := v) hq hmem.1
  have h₂ : 0 < 1 - q := by linarith
  have h₃ : 0 < q + 2 * (1 - q) * u := by positivity
  have h₄ : (rankPrice c v q u - c) * (q + 2 * (1 - q) * u) = q * (v - c) := by
    rw [rankPrice, add_sub_cancel_left, div_mul_cancel₀ _ h₃.ne']
  have h₅ := mul_left_cancel₀ (sub_pos.2 hmem.1).ne' (h₁.trans h₄.symm)
  have h₆ : 2 * (1 - q) ≠ 0 := by linarith
  exact mul_left_cancel₀ h₆ (by linarith)

private theorem rankPrice_lt_iff (hq₀ : 0 < q) (hq : q < 1) {u : ℝ} (hu : 0 ≤ u)
    (hp : p ∈ Ioc c v) : p < rankPrice c v q u ↔ u < priceRank c v q p := by
  have h₁ := mul_priceRank (v := v) hq hp.1
  have h₂ : 0 < 1 - q := by linarith
  have h₃ : 0 < q + 2 * (1 - q) * u := by positivity
  rw [rankPrice, ← sub_lt_iff_lt_add', lt_div_iff₀ h₃, ← h₁,
    mul_lt_mul_iff_right₀ (sub_pos.2 hp.1), add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ (by linarith)]

private theorem priceLaw_real_singleton (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1) (p : ℝ) :
    (priceLaw c v q).real {p} = 0 := by
  rw [measureReal_def, priceLaw, Measure.map_apply measurable_rankPrice (measurableSet_singleton p),
    Measure.restrict_apply (measurable_rankPrice (measurableSet_singleton p)),
    measure_mono_null (t := {priceRank c v q p}) ?_ (by simp), ENNReal.toReal_zero]
  rintro u ⟨hu, hu'⟩
  rw [← show rankPrice c v q u = p from hu]
  exact (priceRank_rankPrice hcv hq₀ hq hu'.1).symm

/-- The share of the sellers with a price above `p`, in the law `priceLaw`. -/
theorem priceLaw_real_Ioi (hq₀ : 0 < q) (hq : q < 1) (hp : p ∈ Ioc c v) :
    (priceLaw c v q).real (Ioi p) = min 1 (q * (v - p) / (2 * (1 - q) * (p - c))) := by
  change _ = min 1 (priceRank c v q p)
  have hrank := priceRank_nonneg hq₀ hq hp
  have h₁ : (rankPrice c v q ⁻¹' Ioi p) ∩ Icc 0 1 = Icc 0 1 ∩ Iio (priceRank c v q p) := by
    ext u
    constructor
    · exact fun h => ⟨h.2, (rankPrice_lt_iff hq₀ hq h.2.1 hp).1 h.1⟩
    · exact fun h => ⟨(rankPrice_lt_iff hq₀ hq h.1.1 hp).2 h.2, h.1⟩
  rw [measureReal_def, priceLaw, Measure.map_apply measurable_rankPrice measurableSet_Ioi,
    Measure.restrict_apply (measurable_rankPrice measurableSet_Ioi), h₁]
  rcases le_or_gt (priceRank c v q p) 1 with hle | hgt
  · have h₂ : Icc 0 1 ∩ Iio (priceRank c v q p) = Ico 0 (priceRank c v q p) := by
      ext u
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hle⟩, h.2⟩⟩
    rw [h₂, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hrank, min_eq_right hle]
  · have h₂ : Icc 0 1 ∩ Iio (priceRank c v q p) = Icc 0 1 :=
      inter_eq_left.2 fun u hu => hu.2.trans_lt hgt
    rw [h₂, Real.volume_Icc, min_eq_left hgt.le]
    simp

/-- The law `priceLaw` is an equilibrium. -/
theorem isPriceEquilibrium_priceLaw (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1) :
    IsPriceEquilibrium (priceLaw c v q) c v q := by
  have hq' : 0 < 1 - q := by linarith
  have hpos : 0 < q * (v - c) := mul_pos hq₀ (by linarith)
  have hprofit {p : ℝ} (hp : p ∈ Ioc c v) : priceProfit (priceLaw c v q) c v q p =
      (p - c) * (q + 2 * (1 - q) * min 1 (priceRank c v q p)) := by
    rw [priceProfit, ite_eq_left hp.2, sales, priceLaw_real_singleton hcv hq₀ hq,
      priceLaw_real_Ioi hq₀ hq hp, ← priceRank]
    ring
  have hupper (p : ℝ) : priceProfit (priceLaw c v q) c v q p ≤ q * (v - c) := by
    by_cases hpv : p ≤ v
    · rcases le_or_gt p c with hpc | hpc
      · rw [priceProfit, ite_eq_left hpv]
        refine (mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_).trans hpos.le
        rw [sales]
        positivity
      · rw [hprofit ⟨hpc, hpv⟩, ← mul_priceRank hq hpc]
        have := sub_pos.2 hpc
        gcongr
        exact min_le_right _ _
    · rw [priceProfit, ite_eq_right hpv]
      exact hpos.le
  -- All prices that belong to a rank give the same profit.
  have hsupport : ∀ᵐ p ∂priceLaw c v q, p ∈ Icc (rankPrice c v q 1) v := by
    refine (ae_map_iff measurable_rankPrice.aemeasurable measurableSet_Icc).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hmem := rankPrice_mem_Ioc hcv hq₀ hq hu.1
    refine ⟨not_lt.1 fun hlt => ?_, hmem.2⟩
    rw [rankPrice_lt_iff hq₀ hq zero_le_one hmem, priceRank_rankPrice hcv hq₀ hq hu.1] at hlt
    exact hlt.not_ge hu.2
  filter_upwards [hsupport] with p hp p'
  have hmem : p ∈ Ioc c v := ⟨(rankPrice_mem_Ioc hcv hq₀ hq zero_le_one).1.trans_le hp.1, hp.2⟩
  have hrank : priceRank c v q p ≤ 1 := by
    rw [← not_lt, ← rankPrice_lt_iff hq₀ hq zero_le_one hmem]
    exact hp.1.not_gt
  refine (hupper p').trans_eq ?_
  rw [hprofit hmem, min_eq_right hrank, mul_priceRank hq hmem.1]

/-- **There is exactly one equilibrium law of the prices** if some buyers see one price and some see
two.

Reference: McMillan & Rothschild, *Search* (1994), page 914, who refer to Burdett and Judd (1983)
for the proof. -/
theorem isPriceEquilibrium_iff [IsProbabilityMeasure μ] (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1) :
    IsPriceEquilibrium μ c v q ↔ μ = priceLaw c v q := by
  refine ⟨fun h => ?_, fun h => h ▸ isPriceEquilibrium_priceLaw hcv hq₀ hq⟩
  have h' := isPriceEquilibrium_priceLaw hcv hq₀ hq
  have hIoc {p : ℝ} (hp : p ∈ Ioc c v) : μ.real (Ioi p) = (priceLaw c v q).real (Ioi p) :=
    (h.measureReal_Ioi hcv hq₀ hq hp).trans (h'.measureReal_Ioi hcv hq₀ hq hp).symm
  have hlaw {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : IsPriceEquilibrium ν c v q) :
      (∀ p, v ≤ p → ν.real (Ioi p) = 0) ∧ ∀ p ≤ c, ν.real (Ioi p) = 1 := by
    constructor
    · intro p hp
      have h₁ := hν.measureReal_Ioi hcv hq₀ hq ⟨hcv, le_rfl⟩
      rw [priceRank, sub_self, mul_zero, zero_div, min_eq_right zero_le_one] at h₁
      exact le_antisymm ((measureReal_mono (Ioi_subset_Ioi hp)).trans_eq h₁) measureReal_nonneg
    · intro p hp
      have hmem := rankPrice_mem_Ioc hcv hq₀ hq zero_le_one
      have h₁ := hν.measureReal_Ioi hcv hq₀ hq hmem
      rw [priceRank_rankPrice hcv hq₀ hq zero_le_one, min_self] at h₁
      exact le_antisymm measureReal_le_one
        (h₁.symm.trans_le (measureReal_mono (Ioi_subset_Ioi (hp.trans hmem.1.le))))
  refine Measure.eq_of_cdf _ _ ?_
  ext p
  rw [cdf_eq_real, cdf_eq_real, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
    probReal_compl_eq_one_sub measurableSet_Ioi]
  congr 1
  rcases le_or_gt p c with hpc | hpc
  · rw [(hlaw h).2 p hpc, (hlaw h').2 p hpc]
  · rcases le_or_gt p v with hpv | hpv
    · exact hIoc ⟨hpc, hpv⟩
    · rw [(hlaw h).1 p hpv.le, (hlaw h').1 p hpv.le]

/-- **The prices are different.** Each price has the probability zero. -/
theorem priceLaw_singleton (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1) (p : ℝ) :
    priceLaw c v q {p} = 0 :=
  (measureReal_eq_zero_iff).1 (priceLaw_real_singleton hcv hq₀ hq p)

end

end GameTheoryLib.Search
