module

public import GameTheoryLib.Information.Search.Sales
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GameTheoryLib.MathlibExtras.Atomless
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Sales because of private costs

In `GameTheoryLib.Information.Search.Sales`, the shops draw their prices at random. Now each shop
knows its own cost `k t`, where its type `t` is uniform on the unit interval and unknown to the
other shops. The costs are nondecreasing in the type and lower than the highest price `v`.

* The price `privatePrice` increases strictly with the type (`strictMonoOn_privatePrice`).
* If the costs increase strictly, then each shop loses with each other price
  (`integral_salesProfit_lt_privatePrice`). So no shop makes a random choice.
* If all costs are close to a number `c`, then the law of the prices is close to the law of the
  mixed equilibrium for the cost `c` (`exists_abs_law_sub_lt`).

So small private differences between the shops explain prices that look random. This is the idea of
Harsanyi for mixed equilibria.

Reference: Bagwell & Wolinsky, *Game Theory and Industrial Organization*, Handbook of Game Theory 3
(2002), ch. 49, §5.2. The book gives a differential equation for the prices. Here we solve it, and
then we do not need a differentiable function `k`.
-/

namespace GameTheoryLib.Search

public section

open Function MeasureTheory Set
open scoped Interval

variable {k : ℝ → ℝ} {n : ℕ} {c v u m s t : ℝ}

/-- The density of the lowest type of `n` rivals, times the mass `m`. -/
private noncomputable def density (n : ℕ) (m x : ℝ) : ℝ := m * (n * (1 - x) ^ (n - 1))

/-- **The price of a shop with the type `t`** if it has `n` rivals. It is an average of `v` and of
the costs of the types above `t`. -/
@[expose] noncomputable def privatePrice (n : ℕ) (k : ℝ → ℝ) (v u m t : ℝ) : ℝ :=
  (v * u + ∫ x in t..1, k x * (m * (n * (1 - x) ^ (n - 1)))) / (u + m * (1 - t) ^ n)

private theorem continuous_density (n : ℕ) (m : ℝ) : Continuous (density n m) := by
  unfold density
  fun_prop

private theorem density_nonneg (hm : 0 < m) {x : ℝ} (hx : x ≤ 1) : 0 ≤ density n m x := by
  have := sub_nonneg.2 hx
  unfold density
  positivity

private theorem density_pos (hn : n ≠ 0) (hm : 0 < m) {x : ℝ} (hx : x < 1) :
    0 < density n m x := by
  have := sub_pos.2 hx
  have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold density
  positivity

private theorem integral_density (n : ℕ) (m s t : ℝ) :
    ∫ x in s..t, density n m x = (u + m * (1 - s) ^ n) - (u + m * (1 - t) ^ n) := by
  have h (x : ℝ) : HasDerivAt (fun x => -(m * (1 - x) ^ n)) (density n m x) x := by
    have h₁ := ((((hasDerivAt_id x).const_sub 1).pow n).const_mul m).neg
    refine h₁.congr_deriv ?_
    rw [density, id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((continuous_density n m).intervalIntegrable _ _)]
  ring

private theorem weight_pos (hu : 0 < u) (hm : 0 < m) (ht : t ≤ 1) :
    0 < u + m * (1 - t) ^ n := by
  have := sub_nonneg.2 ht
  positivity

private theorem weight_lt (hn : n ≠ 0) (hm : 0 < m) (hst : s < t) (ht : t ≤ 1) :
    u + m * (1 - t) ^ n < u + m * (1 - s) ^ n := by
  have := pow_lt_pow_left₀ (show 1 - t < 1 - s by linarith) (sub_nonneg.2 ht) hn
  nlinarith

private theorem intervalIntegrable_mul (hk : MonotoneOn k (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x => k x * density n m x) volume s t :=
  (MonotoneOn.intervalIntegrable (hk.mono (uIcc_subset_Icc hs ht))).mul_continuousOn
    (continuous_density n m).continuousOn

private theorem privatePrice_mul (hu : 0 < u) (hm : 0 < m) (ht : t ≤ 1) :
    privatePrice n k v u m t * (u + m * (1 - t) ^ n) =
      v * u + ∫ x in t..1, k x * density n m x :=
  div_mul_cancel₀ _ (weight_pos hu hm ht).ne'

private theorem privatePrice_mul_sub (hk : MonotoneOn k (Icc 0 1)) (hu : 0 < u) (hm : 0 < m)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    privatePrice n k v u m s * (u + m * (1 - s) ^ n) -
      privatePrice n k v u m t * (u + m * (1 - t) ^ n) = ∫ x in s..t, k x * density n m x := by
  rw [privatePrice_mul hu hm hs.2, privatePrice_mul hu hm ht.2, ←
    intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_mul hk hs ht)
      (intervalIntegrable_mul hk ht (right_mem_Icc.2 zero_le_one))]
  ring

/-- The shop with the highest type asks the highest price. -/
theorem privatePrice_one (hn : n ≠ 0) (hu : 0 < u) : privatePrice n k v u m 1 = v := by
  rw [privatePrice, intervalIntegral.integral_same, sub_self, zero_pow hn, mul_zero, add_zero,
    add_zero, mul_div_cancel_right₀ _ hu.ne']

/-- Each shop asks more than its cost. -/
theorem lt_privatePrice (hn : n ≠ 0) (hk : MonotoneOn k (Icc 0 1)) (hkv : k t < v) (hu : 0 < u)
    (hm : 0 < m) (ht : t ∈ Icc (0 : ℝ) 1) : k t < privatePrice n k v u m t := by
  have h₁ : k t * ((u + m * (1 - t) ^ n) - (u + m * (1 - 1) ^ n)) ≤
      ∫ x in t..1, k x * density n m x := by
    rw [← integral_density, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.2
      (((continuous_density n m).const_mul _).intervalIntegrable _ _)
      (intervalIntegrable_mul hk ht (right_mem_Icc.2 zero_le_one)) fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (hk ht ⟨ht.1.trans hx.1, hx.2⟩ hx.1) (density_nonneg hm hx.2)
  have h₂ := weight_pos (n := n) hu hm ht.2
  refine lt_of_mul_lt_mul_right ?_ h₂.le
  rw [privatePrice_mul hu hm ht.2]
  have h₃ : k t * u < v * u := mul_lt_mul_of_pos_right hkv hu
  rw [sub_self, zero_pow hn, mul_zero, add_zero] at h₁
  linarith

/-- **A shop with a higher type asks a higher price.** -/
theorem strictMonoOn_privatePrice (hn : n ≠ 0) (hk : MonotoneOn k (Icc 0 1))
    (hkv : ∀ t ∈ Icc (0 : ℝ) 1, k t < v) (hu : 0 < u) (hm : 0 < m) :
    StrictMonoOn (privatePrice n k v u m) (Icc 0 1) := by
  intro s hs t ht hst
  have h₁ := privatePrice_mul_sub (n := n) (v := v) hk hu hm hs ht
  have h₂ : ∫ x in s..t, k x * density n m x ≤
      k t * ((u + m * (1 - s) ^ n) - (u + m * (1 - t) ^ n)) := by
    rw [← integral_density, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hst.le (intervalIntegrable_mul hk hs ht)
      (((continuous_density n m).const_mul _).intervalIntegrable _ _) fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (hk ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩ ht hx.2)
      (density_nonneg hm (hx.2.trans ht.2))
  have h₃ := weight_lt (u := u) hn hm hst ht.2
  have h₄ := lt_privatePrice hn hk (hkv t ht) hu hm ht
  refine lt_of_mul_lt_mul_right (a := u + m * (1 - s) ^ n) ?_ (weight_pos hu hm hs.2).le
  nlinarith

private theorem continuousOn_privatePrice (hk : MonotoneOn k (Icc 0 1)) (hu : 0 < u)
    (hm : 0 < m) : ContinuousOn (privatePrice n k v u m) (Icc 0 1) := by
  have h₁ : ContinuousOn (fun t => ∫ x in t..1, k x * density n m x) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0 : ℝ)) (b := 1)
      (f := fun x => k x * density n m x) (μ := volume) ?_
    · rwa [uIcc_of_le zero_le_one] at h
    · rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_mul hk (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one)).1
  exact (continuousOn_const.add h₁).div (by fun_prop) fun t ht => (weight_pos hu hm ht.2).ne'

/-! ### The prices are an equilibrium -/

private instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- The law of the price of a rival. -/
private noncomputable def rivalLaw (n : ℕ) (k : ℝ → ℝ) (v u m : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).map (privatePrice n k v u m)

section Rival

variable (hn : n ≠ 0) (hk : MonotoneOn k (Icc 0 1)) (hkv : ∀ t ∈ Icc (0 : ℝ) 1, k t < v)
  (hu : 0 < u) (hm : 0 < m)

include hk hu hm in
private theorem aemeasurable_privatePrice :
    AEMeasurable (privatePrice n k v u m) (volume.restrict (Icc 0 1)) :=
  (continuousOn_privatePrice hk hu hm).aemeasurable measurableSet_Icc

include hk hu hm in
private theorem rivalLaw_apply {A : Set ℝ} (hA : MeasurableSet A) :
    (rivalLaw n k v u m).real A = (volume (privatePrice n k v u m ⁻¹' A ∩ Icc 0 1)).toReal := by
  rw [measureReal_def, rivalLaw, Measure.map_apply_of_aemeasurable
    (aemeasurable_privatePrice hk hu hm) hA, Measure.restrict_apply' measurableSet_Icc]

include hn hk hkv hu hm in
private theorem rivalLaw_Ioi (ht : t ∈ Icc (0 : ℝ) 1) :
    (rivalLaw n k v u m).real (Ioi (privatePrice n k v u m t)) = 1 - t := by
  have h := strictMonoOn_privatePrice hn hk hkv hu hm
  rw [rivalLaw_apply hk hu hm measurableSet_Ioi, show privatePrice n k v u m ⁻¹'
    Ioi (privatePrice n k v u m t) ∩ Icc 0 1 = Ioc t 1 from ?_, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht.2)]
  ext s
  constructor
  · exact fun hs => ⟨(h.lt_iff_lt ht hs.2).1 hs.1, hs.2.2⟩
  · exact fun hs => ⟨(h.lt_iff_lt ht ⟨ht.1.trans hs.1.le, hs.2⟩).2 hs.1,
      ht.1.trans hs.1.le, hs.2⟩

include hn hk hkv hu hm in
private theorem rivalLaw_singleton (p : ℝ) : (rivalLaw n k v u m).real {p} = 0 := by
  rw [rivalLaw_apply hk hu hm (measurableSet_singleton p), Set.Subsingleton.measure_zero ?_,
    ENNReal.toReal_zero]
  rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩
  exact (strictMonoOn_privatePrice hn hk hkv hu hm).injOn hs' ht' (Eq.trans hs (Eq.symm ht))

include hn hk hu hm in
/-- The type `t` earns more with its own price than with the price of another type `s`. -/
private theorem profit_lt (hk' : StrictMonoOn k (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≠ t) :
    (privatePrice n k v u m s - k t) * (u + m * (1 - s) ^ n) <
      (privatePrice n k v u m t - k t) * (u + m * (1 - t) ^ n) := by
  have hint {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      IntervalIntegrable (fun x => (k x - k t) * density n m x) volume a b := by
    simp only [sub_mul]
    exact (intervalIntegrable_mul hk ha hb).sub
      (((continuous_density n m).const_mul _).intervalIntegrable _ _)
  have h₁ : (privatePrice n k v u m t - k t) * (u + m * (1 - t) ^ n) -
      (privatePrice n k v u m s - k t) * (u + m * (1 - s) ^ n) =
      ∫ x in t..s, (k x - k t) * density n m x := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (intervalIntegrable_mul hk ht hs)
      (((continuous_density n m).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_density (u := u),
      ← privatePrice_mul_sub (v := v) hk hu hm ht hs]
    ring
  refine sub_pos.1 (h₁ ▸ ?_)
  rcases hst.lt_or_gt with h | h
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint hs ht).neg (fun x hx => ?_) h
    have h₂ := hk' ⟨hs.1.trans hx.1.le, hx.2.le.trans ht.2⟩ ht hx.2
    have h₃ := density_pos hn hm (hx.2.trans_le ht.2)
    nlinarith
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint ht hs) (fun x hx => ?_) h
    have h₂ := hk' ht ⟨ht.1.trans hx.1.le, hx.2.le.trans hs.2⟩ hx.1
    exact mul_pos (sub_pos.2 h₂) (density_pos hn hm (hx.2.trans_le hs.2))

end Rival

/-- **Each shop loses if it changes its price**, for each type `t`. So the prices are a strict
equilibrium without random choices. The other shops have independent uniform types.

Reference: Bagwell & Wolinsky (2002), ch. 49, Proposition 5.2, the first part. -/
theorem integral_salesProfit_lt_privatePrice {N : Type*} [Fintype N] [DecidableEq N] [Nontrivial N]
    (hk : StrictMonoOn k (Icc 0 1)) (hkv : ∀ t ∈ Icc (0 : ℝ) 1, k t < v) (hu : 0 < u) (hm : 0 < m)
    (ht : t ∈ Icc (0 : ℝ) 1) (i : N) {p : ℝ} (hp : p ≤ v)
    (hne : p ≠ privatePrice (Fintype.card N - 1) k v u m t) :
    ∫ τ : N → ℝ, salesProfit (k t) u m
        (update (fun j => privatePrice (Fintype.card N - 1) k v u m (τ j)) i p) i
        ∂(Measure.pi fun _ => volume.restrict (Icc 0 1)) <
      ∫ τ : N → ℝ, salesProfit (k t) u m
        (update (fun j => privatePrice (Fintype.card N - 1) k v u m (τ j)) i
          (privatePrice (Fintype.card N - 1) k v u m t)) i
        ∂(Measure.pi fun _ => volume.restrict (Icc 0 1)) := by
  have hn : Fintype.card N - 1 ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  set n := Fintype.card N - 1 with hN
  have hk' := hk.monotoneOn
  have hmeas := aemeasurable_privatePrice (n := n) (v := v) hk' hu hm
  have : IsProbabilityMeasure (rivalLaw n k v u m) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).2 inferInstance
  have hlaw (p : ℝ) : ∫ τ : N → ℝ, salesProfit (k t) u m
      (update (fun j => privatePrice n k v u m (τ j)) i p) i
      ∂(Measure.pi fun _ => volume.restrict (Icc 0 1)) =
      ∫ b : N → ℝ, salesProfit (k t) u m (update b i p) i
        ∂(Measure.pi fun _ => rivalLaw n k v u m) := by
    have h₁ : (Measure.pi fun _ : N => rivalLaw n k v u m) =
        (Measure.pi fun _ : N => volume.restrict (Icc (0 : ℝ) 1)).map
          fun τ j => privatePrice n k v u m (τ j) :=
      (Measure.pi_map_pi fun _ => hmeas).symm
    rw [h₁]
    refine (integral_map (f := fun b : N → ℝ => salesProfit (k t) u m (update b i p) i) ?_
      ((measurable_salesProfit i).comp measurable_update_left).aestronglyMeasurable).symm
    exact AEMeasurable.of_eval fun j => hmeas.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : N => volume.restrict (Icc (0 : ℝ) 1))
        j).quasiMeasurePreserving
  have hval {p : ℝ} (hp : k t ≤ p) := integral_salesProfit (c := k t) (u := u) hm.le
    (rivalLaw_singleton hn hk' hkv hu hm p) hp i
  have hown : ∫ b : N → ℝ, salesProfit (k t) u m (update b i (privatePrice n k v u m t)) i
      ∂(Measure.pi fun _ => rivalLaw n k v u m) =
      (privatePrice n k v u m t - k t) * (u + m * (1 - t) ^ n) := by
    rw [hval (lt_privatePrice hn hk' (hkv t ht) hu hm ht).le, rivalLaw_Ioi hn hk' hkv hu hm ht]
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hS : 0 < (privatePrice n k v u m t - k t) * (u + m * (1 - t) ^ n) :=
    mul_pos (sub_pos.2 (lt_privatePrice hn hk' (hkv t ht) hu hm ht)) (weight_pos hu hm ht.2)
  rw [hlaw, hlaw, hown]
  rcases lt_or_ge p (k t) with hpk | hpk
  · -- A price below the cost gives a loss.
    refine lt_of_le_of_lt (integral_nonpos fun b => ?_) hS
    rw [salesProfit, update_self]
    refine mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg hu.le ?_)
    split_ifs <;> positivity
  rw [hval hpk]
  rcases lt_or_ge p (privatePrice n k v u m 0) with hp₀ | hp₀
  · -- The lowest price already wins all informed buyers.
    have h₁ : (rivalLaw n k v u m).real (Ioi p) ^ n ≤ 1 :=
      pow_le_one₀ measureReal_nonneg measureReal_le_one
    have h₂ : (privatePrice n k v u m 0 - k t) * (u + m * (1 - 0) ^ n) ≤
        (privatePrice n k v u m t - k t) * (u + m * (1 - t) ^ n) := by
      by_cases h : 0 = t
      · rw [← h]
      · exact (profit_lt hn hk' hu hm hk h₀ ht h).le
    rw [sub_zero, one_pow, mul_one] at h₂
    refine lt_of_lt_of_le ?_ h₂
    have h₃ := sub_nonneg.2 hpk
    calc (p - k t) * (u + m * (rivalLaw n k v u m).real (Ioi p) ^ n) ≤ (p - k t) * (u + m * 1) := by
          gcongr
      _ < (privatePrice n k v u m 0 - k t) * (u + m) := by
          rw [mul_one]
          exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one
      (continuousOn_privatePrice (n := n) (v := v) hk' hu hm)
      ⟨hp₀, hp.trans_eq (privatePrice_one hn hu).symm⟩
    rw [rivalLaw_Ioi hn hk' hkv hu hm hs]
    exact profit_lt hn hk' hu hm hk hs ht fun h => hne (h ▸ rfl)

/-! ### Small differences between the costs -/

/-- If all shops have the cost `c`, then the prices are those of the mixed equilibrium. The type
`t` has the rank `1 - t`. -/
theorem privatePrice_const (hn : n ≠ 0) (hu : 0 < u) (hm : 0 < m) (ht : t ≤ 1) :
    privatePrice n (fun _ => c) v u m t = salesPrice n c v u m (1 - t) := by
  have h₁ := weight_pos (n := n) hu hm ht
  have h₂ := privatePrice_mul (n := n) (v := v) (k := fun _ => c) hu hm ht
  rw [intervalIntegral.integral_const_mul, integral_density (u := u), sub_self, zero_pow hn,
    mul_zero, add_zero] at h₂
  rw [salesPrice, ← sub_eq_iff_eq_add', eq_div_iff h₁.ne']
  linear_combination h₂

/-- If the costs change by at most `δ`, then so do the prices. -/
theorem abs_privatePrice_sub_le (hn : n ≠ 0) (hk : MonotoneOn k (Icc 0 1)) (hu : 0 < u)
    (hm : 0 < m) {δ : ℝ} (hδ : ∀ t ∈ Icc (0 : ℝ) 1, |k t - c| ≤ δ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |privatePrice n k v u m t - salesPrice n c v u m (1 - t)| ≤ δ := by
  have h₁ := weight_pos (n := n) hu hm ht.2
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hδ t ht)
  have h₂ : (privatePrice n k v u m t - salesPrice n c v u m (1 - t)) * (u + m * (1 - t) ^ n) =
      ∫ x in t..1, (k x - c) * density n m x := by
    rw [← privatePrice_const hn hu hm ht.2, sub_mul, privatePrice_mul hu hm ht.2,
      privatePrice_mul hu hm ht.2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_mul hk ht (right_mem_Icc.2 zero_le_one))
        (((continuous_density n m).const_mul _).intervalIntegrable _ _)]
    simp only [sub_mul]
  have h₃ : |∫ x in t..1, (k x - c) * density n m x| ≤ ∫ x in t..1, δ * density n m x := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.2 (.of_forall fun x hx => ?_)
      (((continuous_density n m).const_mul _).intervalIntegrable _ _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (density_nonneg hm hx.2)]
    exact mul_le_mul_of_nonneg_right (hδ x ⟨ht.1.trans hx.1.le, hx.2⟩) (density_nonneg hm hx.2)
  rw [intervalIntegral.integral_const_mul, integral_density (u := u), sub_self, zero_pow hn,
    mul_zero, add_zero, ← h₂, abs_mul, abs_of_pos h₁] at h₃
  refine le_of_mul_le_mul_right (h₃.trans ?_) h₁
  exact mul_le_mul_of_nonneg_left (by linarith) hδ₀

/-- **If all costs are close to `c`, then the law of the prices is close to the law of the mixed
equilibrium** for the cost `c`. So the equilibrium with random prices is almost the same as an
equilibrium in which each shop knows exactly what it does.

Reference: Bagwell & Wolinsky (2002), ch. 49, Proposition 5.2, the second part. -/
theorem exists_abs_law_sub_lt {N : Type*} [Fintype N] [Nontrivial N] (hcv : c < v) (hu : 0 < u)
    (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k : ℝ → ℝ, MonotoneOn k (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, |k t - c| ≤ δ) → ∀ x,
      |(volume.restrict (Icc (0 : ℝ) 1)).real
          {t | privatePrice (Fintype.card N - 1) k v u m t ≤ x} -
        (salesLaw N hcv.le u m : Measure (Icc c v)).real {p | (p : ℝ) ≤ x}| < ε := by
  have hn : Fintype.card N - 1 ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have hlaw := map_salesLaw (N := N) hcv hu hm
  set n := Fintype.card N - 1
  set L := (salesLaw N hcv.le u m : Measure (Icc c v)).map Subtype.val
  have hcoe := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := c) (b := v))
  have hL : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have hLr {A : Set ℝ} : L.real A =
      (salesLaw N hcv.le u m : Measure (Icc c v)).real (Subtype.val ⁻¹' A) := by
    rw [measureReal_def, hcoe.map_apply]
    rfl
  have h₀ (x : ℝ) : L.real {x} = 0 := by
    rw [hLr, measureReal_eq_zero_iff]
    by_cases hx : x ∈ Icc c v
    · exact measure_mono_null (fun p hp => Subtype.ext (show (p : ℝ) = x from hp))
        (salesLaw_singleton hcv hu hm ⟨x, hx⟩)
    · refine measure_mono_null (t := ∅) (fun p hp => hx ?_) measure_empty
      exact (show (p : ℝ) = x from hp) ▸ p.2
  -- The distribution function does not change outside of the interval.
  have hclamp (x : ℝ) : L.real (Iic x) = L.real (Iic (projIcc c v hcv.le x : ℝ)) := by
    rcases lt_or_ge x c with hx | hx
    · have h₁ : L.real (Iic x) ≤ L.real {c} := by
        rw [hLr, hLr]
        exact measureReal_mono fun p hp => absurd (p.2.1.trans hp) hx.not_ge
      have h₂ : L.real (Iic c) ≤ L.real {c} := by
        rw [hLr, hLr]
        exact measureReal_mono fun p hp => le_antisymm hp p.2.1
      rw [h₀] at h₁ h₂
      rw [projIcc_of_le_left hcv.le hx.le, le_antisymm h₁ measureReal_nonneg,
        le_antisymm h₂ measureReal_nonneg]
    · rcases le_or_gt x v with hx' | hx'
      · rw [projIcc_of_mem hcv.le ⟨hx, hx'⟩]
      · rw [projIcc_of_right_le hcv.le hx'.le, hLr, hLr]
        congr 1
        ext p
        exact ⟨fun _ => p.2.2, fun _ => p.2.2.trans hx'.le⟩
  have hunif : UniformContinuous fun x => L.real (Iic x) := by
    have h₁ : UniformContinuous fun p : Icc c v => L.real (Iic (p : ℝ)) :=
      CompactSpace.uniformContinuous_of_continuous
        ((MathlibExtras.continuous_measureReal_Iic h₀).comp continuous_subtype_val)
    rw [funext hclamp]
    exact h₁.comp (LipschitzWith.projIcc hcv.le).uniformContinuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 hunif ε hε
  refine ⟨δ / 2, half_pos hδ, fun k hk hkc x => ?_⟩
  have hrank (y : ℝ) : (volume.restrict (Icc (0 : ℝ) 1)).real
      {t | salesPrice n c v u m (1 - t) ≤ y} = L.real (Iic y) := by
    have h₁ : Measurable (salesPrice n c v u m) := by
      unfold salesPrice
      fun_prop
    have h₂ : MeasurableSet {r | salesPrice n c v u m r ≤ y} := measurableSet_le h₁ measurable_const
    rw [hlaw, measureReal_def, measureReal_def, Measure.map_apply h₁ measurableSet_Iic,
      Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
    have h₃ := (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
      (h₂.inter (measurableSet_Icc (a := (0 : ℝ)) (b := 1))).nullMeasurableSet
    rw [← show (fun t : ℝ => 1 - t) ⁻¹' ({r | salesPrice n c v u m r ≤ y} ∩ Icc 0 1) =
      {t | salesPrice n c v u m (1 - t) ≤ y} ∩ Icc 0 1 from ?_, h₃]
    · rfl
    · ext t
      simp only [mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, mem_Icc]
      refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]
  have hmono {P Q : ℝ → ℝ} (y z : ℝ) (h : ∀ t ∈ Icc (0 : ℝ) 1, P t ≤ y → Q t ≤ z) :
      (volume.restrict (Icc (0 : ℝ) 1)).real {t | P t ≤ y} ≤
        (volume.restrict (Icc (0 : ℝ) 1)).real {t | Q t ≤ z} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono fun t ht => ⟨h t ht.2 ht.1, ht.2⟩
  have hup := hmono (P := privatePrice n k v u m) (Q := fun t => salesPrice n c v u m (1 - t))
    x (x + δ / 2) fun t ht h => by
      have := (abs_le.1 (abs_privatePrice_sub_le (v := v) hn hk hu hm hkc ht)).1
      linarith
  have hlow := hmono (P := fun t => salesPrice n c v u m (1 - t)) (Q := privatePrice n k v u m)
    (x - δ / 2) x fun t ht h => by
      have := (abs_le.1 (abs_privatePrice_sub_le (v := v) hn hk hu hm hkc ht)).2
      linarith
  rw [hrank] at hup hlow
  have h₁ : |L.real (Iic (x + δ / 2)) - L.real (Iic x)| < ε := hclose (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have h₂ : |L.real (Iic (x - δ / 2)) - L.real (Iic x)| < ε := hclose (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  change |_ - (salesLaw N hcv.le u m : Measure (Icc c v)).real (Subtype.val ⁻¹' Iic x)| < ε
  rw [← hLr]
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end

end GameTheoryLib.Search
