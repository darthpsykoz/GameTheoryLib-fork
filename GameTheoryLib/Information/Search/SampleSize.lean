module

public import GameTheoryLib.Information.Search.SeveralPrices
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProductMeasure

import GameTheoryLib.Information.Search.ReservationValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How many prices does a buyer want to see?

A buyer decides at the start how many prices to see, and buys at the lowest of them. The first price
is free, and each other price costs `k`. Each new price helps less than the one before
(`expectedLowest_sub_antitone`). So a buyer who is indifferent between one price and two prices does
not want more (`isBestSampleSize_zero_and_one_iff`).

In an equilibrium (`IsSampleEquilibrium`), the sellers know that the share `q` of the buyers sees
one price and the others see two, and no buyer wants another number of prices.

* All sellers ask the highest price `v`, and nobody compares prices. This is always an equilibrium
  (`isSampleEquilibrium_monopoly`).
* If the search has a positive cost, then in each equilibrium some buyers see only one price
  (`IsSampleEquilibrium.share_pos`).
* If the cost is low, `k ≤ (v - c) / 10`, then there are at least two more equilibria, and in both
  of them the prices are different (`exists_two_isSampleEquilibrium`).

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, §3, describe
the results of Burdett and Judd (1983) in words. The proofs and the bound for `k` are our own.
-/

namespace GameTheoryLib.Search

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

variable {μ : Measure ℝ} {c v k q : ℝ}

/-- The lowest one of the first `n + 1` prices. -/
@[expose] noncomputable def lowest (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (range (n + 1)).inf' nonempty_range_add_one x

/-- The mean of the lowest one of `n + 1` independent prices with the law `μ`. -/
@[expose] noncomputable def expectedLowest (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : ℝ :=
  ∫ x, lowest n x ∂Measure.infinitePi fun _ : ℕ => μ

/-- It is optimal to pay for `n` more prices after the first one, if each of them costs `k`. -/
@[expose] def IsBestSampleSize (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, expectedLowest μ n + k * n ≤ expectedLowest μ m + k * m

/-- The mean gain from a second price. -/
@[expose] noncomputable def secondPriceGain (μ : Measure ℝ) : ℝ :=
  ∫ y, ∫ x, max (x - y) 0 ∂μ ∂μ

private theorem lowest_succ (n : ℕ) (x : ℕ → ℝ) :
    lowest (n + 1) x = min (lowest n x) (x (n + 1)) := by
  rw [lowest, lowest]
  simp only [range_add_one (n := n + 1)]
  rw [inf'_insert, inf_comm]

private theorem lowest_sub_lowest (n : ℕ) (x : ℕ → ℝ) :
    lowest n x - lowest (n + 1) x = max (lowest n x - x (n + 1)) 0 := by
  rw [lowest_succ]
  rcases le_total (lowest n x) (x (n + 1)) with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]

private theorem lowest_zero : lowest 0 = fun x => x 0 := by
  funext x
  simp [lowest]

private theorem measurable_lowest (n : ℕ) : Measurable (lowest n) := by
  induction n with
  | zero =>
    rw [lowest_zero]
    exact measurable_pi_apply 0
  | succ n ih =>
    simp only [funext (lowest_succ n)]
    exact ih.min (measurable_pi_apply _)

section Sample

variable [IsProbabilityMeasure μ]

private theorem integrable_eval (hμ : Integrable id μ) (n : ℕ) :
    Integrable (fun x : ℕ → ℝ => x n) (Measure.infinitePi fun _ => μ) := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n
  exact (h.integrable_comp hμ.aestronglyMeasurable).2 hμ

private theorem integrable_lowest (hμ : Integrable id μ) (n : ℕ) :
    Integrable (lowest n) (Measure.infinitePi fun _ => μ) := by
  induction n with
  | zero =>
    rw [lowest_zero]
    exact integrable_eval hμ 0
  | succ n ih =>
    simp only [funext (lowest_succ n)]
    exact ih.inf (integrable_eval hμ _)

/-- The lowest price up to now and a later price have a product law. -/
private theorem map_lowest_eval {n m : ℕ} (hnm : n < m) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun x => (lowest n x, x m)) =
      ((Measure.infinitePi fun _ : ℕ => μ).map (lowest n)).prod μ := by
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i) (Measure.infinitePi fun _ => μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have h₁ := hind.indepFun_finset (range (n + 1)) {m} (by simpa using hnm)
    fun i => measurable_pi_apply i
  have h₂ : IndepFun (lowest n) (fun x : ℕ → ℝ => x m) (Measure.infinitePi fun _ => μ) := by
    have hf : Measurable fun y : range (n + 1) → ℝ =>
        (range (n + 1)).attach.inf' (attach_nonempty_iff.2 nonempty_range_add_one) y := by
      have h₃ : (fun y : range (n + 1) → ℝ => (range (n + 1)).attach.inf'
          (attach_nonempty_iff.2 nonempty_range_add_one) y) =
            (range (n + 1)).attach.inf' (attach_nonempty_iff.2 nonempty_range_add_one)
              fun i (y : range (n + 1) → ℝ) => y i := by
        funext y
        rw [Finset.inf'_apply]
      rw [h₃]
      exact inf'_induction _ _ (fun f hf g hg => hf.inf hg) fun i _ => measurable_pi_apply i
    have hg : Measurable fun y : ({m} : Finset ℕ) → ℝ => y ⟨m, mem_singleton_self m⟩ :=
      measurable_pi_apply _
    have h₃ := h₁.comp hf hg
    have h₄ : lowest n = (fun y : range (n + 1) → ℝ => (range (n + 1)).attach.inf'
        (attach_nonempty_iff.2 nonempty_range_add_one) y) ∘ fun x i => x i := by
      funext x
      rw [lowest, Function.comp_apply]
      refine le_antisymm (le_inf' _ _ fun i _ => inf'_le _ i.2)
        (le_inf' _ _ fun i hi => inf'_le (fun j : range (n + 1) => x j) (mem_attach _ ⟨i, hi⟩))
    rw [h₄]
    exact h₃
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_lowest n).aemeasurable
    (measurable_pi_apply m).aemeasurable).1 h₂]
  congr 1
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) m).map_eq

private theorem integral_lowest_sub {n m : ℕ} (hnm : n < m) :
    ∫ x : ℕ → ℝ, max (lowest n x - x m) 0 ∂Measure.infinitePi (fun _ => μ) =
      ∫ z : ℝ × ℝ, max (z.1 - z.2) 0
        ∂((Measure.infinitePi fun _ : ℕ => μ).map (lowest n)).prod μ := by
  rw [← map_lowest_eval hnm, integral_map ((measurable_lowest n).prodMk
    (measurable_pi_apply m)).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]

private theorem expectedLowest_sub (hμ : Integrable id μ) (n : ℕ) :
    expectedLowest μ n - expectedLowest μ (n + 1) =
      ∫ x : ℕ → ℝ, max (lowest n x - x (n + 1)) 0 ∂Measure.infinitePi (fun _ => μ) := by
  rw [expectedLowest, expectedLowest, ← integral_sub (integrable_lowest hμ n)
    (integrable_lowest hμ (n + 1))]
  simp only [lowest_sub_lowest]

/-- **Each new price helps less than the one before.** -/
theorem expectedLowest_sub_antitone (hμ : Integrable id μ) :
    Antitone fun n => expectedLowest μ n - expectedLowest μ (n + 1) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hint (n m : ℕ) : Integrable (fun x : ℕ → ℝ => max (lowest n x - x m) 0)
      (Measure.infinitePi fun _ => μ) :=
    ((integrable_lowest hμ n).sub (integrable_eval hμ m)).pos_part
  rw [expectedLowest_sub hμ, expectedLowest_sub hμ, integral_lowest_sub n.lt_succ_self,
    ← integral_lowest_sub (show n < n + 1 + 1 by lia)]
  refine integral_mono (hint _ _) (hint _ _) fun x => max_le_max (sub_le_sub_right ?_ _) le_rfl
  rw [lowest_succ]
  exact min_le_left _ _

/-- The first gain is the mean gain from a second price. -/
theorem expectedLowest_zero_sub_one (hμ : Integrable id μ) :
    expectedLowest μ 0 - expectedLowest μ 1 = secondPriceGain μ := by
  rw [expectedLowest_sub hμ, zero_add, integral_lowest_sub zero_lt_one, lowest_zero,
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).map_eq, integral_prod_symm]
  · rfl
  · have h₁ : Integrable (fun z : ℝ × ℝ => z.1 - z.2) (μ.prod μ) :=
      (hμ.comp_fst μ).sub (hμ.comp_snd μ)
    exact h₁.pos_part

/-- A buyer wants to see only one price if and only if the second price costs at least as much as it
helps. -/
theorem isBestSampleSize_zero_iff (hμ : Integrable id μ) :
    IsBestSampleSize μ k 0 ↔ secondPriceGain μ ≤ k := by
  rw [← expectedLowest_zero_sub_one hμ]
  constructor
  · intro h
    have h₁ := h 1
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at h₁
    linarith
  · intro h m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have h₁ := expectedLowest_sub_antitone hμ (Nat.zero_le m)
      dsimp only at h₁
      rw [zero_add] at h₁
      push_cast at ih ⊢
      linarith

/-- A buyer is happy with one price and also with two prices if and only if the second price helps
exactly as much as it costs. Then no other number of prices is better. -/
theorem isBestSampleSize_zero_and_one_iff (hμ : Integrable id μ) :
    IsBestSampleSize μ k 0 ∧ IsBestSampleSize μ k 1 ↔ secondPriceGain μ = k := by
  have hgain := expectedLowest_zero_sub_one hμ
  constructor
  · rintro ⟨h₀, h₁⟩
    have h₂ := h₁ 0
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at h₂
    linarith [(isBestSampleSize_zero_iff hμ).1 h₀]
  · intro h
    have h₀ := (isBestSampleSize_zero_iff hμ).2 h.le
    refine ⟨h₀, fun m => le_trans (le_of_eq ?_) (h₀ m)⟩
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
    linarith

/-- The prices have the law `μ`, the share `q` of the buyers sees one price, and the others see two
prices. This is an *equilibrium* if almost no seller wants another price, and no buyer wants another
number of prices. -/
structure IsSampleEquilibrium (μ : Measure ℝ) [IsProbabilityMeasure μ] (c v k q : ℝ) : Prop where
  /-- The sellers ask the best prices. -/
  sellers : IsPriceEquilibrium μ c v q
  /-- The buyers who see one price do not want more. -/
  one : 0 < q → IsBestSampleSize μ k 0
  /-- The buyers who see two prices do not want another number. -/
  two : q < 1 → IsBestSampleSize μ k 1

/-- **All sellers ask the highest price, and nobody compares prices.** This is always an
equilibrium.

Reference: McMillan & Rothschild, *Search* (1994), page 914, in words. -/
theorem isSampleEquilibrium_monopoly (hcv : c < v) (hk : 0 ≤ k) :
    IsSampleEquilibrium (Measure.dirac v) c v k 1 where
  sellers := (isPriceEquilibrium_one_iff hcv).2 rfl
  one _ := (isBestSampleSize_zero_iff (integrable_dirac (by simp))).2 (by
    simpa [secondPriceGain] using hk)
  two h := absurd h (lt_irrefl _)

/-- **Some buyers see only one price**, if the search has a positive cost. If all buyers see two
prices, then all sellers ask the cost of production. But then nobody wants a second price.

Reference: McMillan & Rothschild, *Search* (1994), pages 913–914, in words. -/
theorem IsSampleEquilibrium.share_pos (h : IsSampleEquilibrium μ c v k q) (hcv : c < v)
    (hk : 0 < k) (hq : 0 ≤ q) (hμ : ∀ᵐ p ∂μ, c ≤ p) : 0 < q := by
  refine hq.lt_of_ne fun h₀ => ?_
  subst h₀
  have h₁ := (isPriceEquilibrium_zero_iff hcv hμ).1 h.sellers
  subst h₁
  have h₂ := h.two one_pos 0
  have h₃ := expectedLowest_zero_sub_one (μ := Measure.dirac c) (integrable_dirac (by simp))
  have h₄ : secondPriceGain (Measure.dirac c) = 0 := by simp [secondPriceGain]
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at h₂
  linarith

end Sample

/-! ### Two equilibria with different prices -/

/-- The mean gain from a second price for the equilibrium prices with `v - c = 1`. The number `a` is
`2 * (1 - q) / q`, where `q` is the share of the buyers who see one price. -/
@[expose] noncomputable def spreadGain (a : ℝ) : ℝ := ((a + 2) * Real.log (1 + a) - 2 * a) / a ^ 2

private theorem hasDerivAt_log_add {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s => Real.log (1 + a * s)) (a / (1 + a * s)) s := by
  have h₁ : HasDerivAt (fun s : ℝ => 1 + a * s) a s := by
    simpa using HasDerivAt.const_add 1 (HasDerivAt.const_mul a (hasDerivAt_id s))
  exact HasDerivAt.log h₁ (by positivity)

private theorem continuousOn_div_add {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun s => f s / (1 + a * s)) (Set.Ici 0) :=
  hf.continuousOn.div (by fun_prop) fun s hs => by
    have : 0 ≤ s := hs
    positivity

/-- The mean gain for a buyer who already has the price of the rank `s`. -/
private theorem integral_gain_rank {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..1, max (1 / (1 + a * u) - 1 / (1 + a * s)) 0 =
      Real.log (1 + a * s) / a - s / (1 + a * s) := by
  have hcont : ContinuousOn (fun u => max (1 / (1 + a * u) - 1 / (1 + a * s)) 0) (Set.Ici 0) :=
    ((continuousOn_div_add ha continuous_const).sub continuousOn_const).sup continuousOn_const
  have hint {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : IntervalIntegrable
      (fun u => max (1 / (1 + a * u) - 1 / (1 + a * s)) 0) volume x y :=
    (hcont.mono fun u (hu : u ∈ Set.uIcc x y) => (le_min hx hy).trans hu.1).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hs.1)
    (hint hs.1 zero_le_one)]
  have h₁ : ∫ u in s..1, max (1 / (1 + a * u) - 1 / (1 + a * s)) 0 = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hs.2] at hu
    have hs₀ := hs.1
    refine max_eq_right (sub_nonpos.2 (one_div_le_one_div_of_le (by positivity) ?_))
    have := mul_le_mul_of_nonneg_left hu.1.le ha.le
    linarith
  have h₂ : ∫ u in (0 : ℝ)..s, max (1 / (1 + a * u) - 1 / (1 + a * s)) 0 =
      ∫ u in (0 : ℝ)..s, (1 / (1 + a * u) - 1 / (1 + a * s)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hs.1] at hu
    have hu₀ := hu.1
    refine max_eq_left (sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) ?_))
    have := mul_le_mul_of_nonneg_left hu.2 ha.le
    linarith
  have h₃ : ∫ u in (0 : ℝ)..s, (1 / (1 + a * u) - 1 / (1 + a * s)) =
      (Real.log (1 + a * s) / a - s * (1 / (1 + a * s))) -
        (Real.log (1 + a * 0) / a - 0 * (1 / (1 + a * s))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => Real.log (1 + a * u) / a - u * (1 / (1 + a * s))) (fun u hu => ?_) ?_
    · rw [Set.uIcc_of_le hs.1] at hu
      have h := HasDerivAt.sub (HasDerivAt.div_const (hasDerivAt_log_add ha hu.1) a)
        (HasDerivAt.mul_const (hasDerivAt_id u) (1 / (1 + a * s)))
      refine h.congr_deriv ?_
      have := hu.1
      field_simp
    · refine ContinuousOn.intervalIntegrable ?_
      refine ((continuousOn_div_add ha continuous_const).mono
        fun u (hu : u ∈ Set.uIcc 0 s) => ?_).sub continuousOn_const
      rw [Set.uIcc_of_le hs.1] at hu
      exact hu.1
  rw [h₁, h₂, h₃]
  simp
  ring

private theorem integral_rank {a : ℝ} (ha : 0 < a) :
    ∫ s in (0 : ℝ)..1, (Real.log (1 + a * s) / a - s / (1 + a * s)) = spreadGain a := by
  have h : ∫ s in (0 : ℝ)..1, (Real.log (1 + a * s) / a - s / (1 + a * s)) =
      (((1 + a * 1) * Real.log (1 + a * 1) - a * 1) / a ^ 2 -
        (1 / a - Real.log (1 + a * 1) / a ^ 2)) -
      (((1 + a * 0) * Real.log (1 + a * 0) - a * 0) / a ^ 2 -
        (0 / a - Real.log (1 + a * 0) / a ^ 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => ((1 + a * s) * Real.log (1 + a * s) - a * s) / a ^ 2 -
        (s / a - Real.log (1 + a * s) / a ^ 2)) (fun s hs => ?_) ?_
    · rw [Set.uIcc_of_le zero_le_one] at hs
      have hs₀ := hs.1
      have h₁ := hasDerivAt_log_add ha hs.1
      have h₂ : HasDerivAt (fun s : ℝ => a * s) a s := by
        simpa using HasDerivAt.const_mul a (hasDerivAt_id s)
      have h := HasDerivAt.sub (HasDerivAt.div_const (HasDerivAt.sub (HasDerivAt.mul
        (HasDerivAt.const_add 1 h₂) h₁) h₂) (a ^ 2)) (HasDerivAt.sub (HasDerivAt.div_const
          (hasDerivAt_id s) a) (HasDerivAt.div_const h₁ (a ^ 2)))
      refine h.congr_deriv ?_
      field_simp
      ring
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.sub (ContinuousOn.div_const ?_ a)
        ((continuousOn_div_add ha continuous_id).mono fun s hs => ?_))
      · refine ContinuousOn.log (by fun_prop) fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        have := hs.1
        positivity
      · rw [Set.uIcc_of_le zero_le_one] at hs
        exact hs.1
  rw [h, spreadGain]
  simp
  field_simp
  ring

/-- The equilibrium prices have a finite mean. -/
theorem integrable_priceLaw (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1) :
    Integrable id (priceLaw c v q) := by
  rw [priceLaw, integrable_map_measure measurable_id.aestronglyMeasurable
    measurable_rankPrice.aemeasurable]
  refine Integrable.of_bound (C := max |c| |v|) measurable_rankPrice.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have h := rankPrice_mem_Ioc hcv hq₀ hq hu.1
  exact abs_le_max_abs_abs h.1.le h.2

/-- **The mean gain from a second price**, for the equilibrium prices. -/
theorem secondPriceGain_priceLaw (hcv : c < v) (hq₀ : 0 < q) (hq : q < 1) :
    secondPriceGain (priceLaw c v q) = (v - c) * spreadGain (2 * (1 - q) / q) := by
  set a := 2 * (1 - q) / q
  have ha : 0 < a := div_pos (by linarith) hq₀
  have hprice (u : ℝ) : rankPrice c v q u = c + (v - c) * (1 / (1 + a * u)) := by
    have h₁ : q + 2 * (1 - q) * u = q * (1 + a * u) := by
      simp only [a]
      field_simp
    rw [rankPrice, h₁, mul_div_mul_left _ _ hq₀.ne', mul_one_div]
  have hm (y : ℝ) : AEStronglyMeasurable (fun x : ℝ => max (x - y) 0) (priceLaw c v q) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hinner {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∫ x, max (x - rankPrice c v q s) 0 ∂priceLaw c v q =
        (v - c) * (Real.log (1 + a * s) / a - s / (1 + a * s)) := by
    rw [priceLaw, integral_map measurable_rankPrice.aemeasurable (hm _),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← integral_gain_rank ha hs, ← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    rw [mul_max_of_nonneg _ _ (sub_nonneg.2 hcv.le), mul_zero, hprice, hprice]
    congr 1
    ring
  have houter : AEStronglyMeasurable (fun y => ∫ x, max (x - y) 0 ∂priceLaw c v q)
      (priceLaw c v q) :=
    (continuous_expectedGain (integrable_priceLaw hcv hq₀ hq)).aestronglyMeasurable
  have h : secondPriceGain (priceLaw c v q) = ∫ s in Set.Icc 0 1,
      ∫ x, max (x - rankPrice c v q s) 0 ∂priceLaw c v q :=
    integral_map measurable_rankPrice.aemeasurable houter
  rw [h, ← integral_rank ha,
    setIntegral_congr_fun measurableSet_Icc fun s hs => hinner hs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]

/-- **Equilibria with buyers of both kinds.** The prices have the law `priceLaw`, and the second
price helps exactly as much as it costs. -/
theorem isSampleEquilibrium_iff [IsProbabilityMeasure μ] (hcv : c < v) (hq₀ : 0 < q)
    (hq : q < 1) : IsSampleEquilibrium μ c v k q ↔
      μ = priceLaw c v q ∧ (v - c) * spreadGain (2 * (1 - q) / q) = k := by
  have hint := integrable_priceLaw hcv hq₀ hq
  constructor
  · intro h
    have h₁ := (isPriceEquilibrium_iff hcv hq₀ hq).1 h.sellers
    subst h₁
    refine ⟨rfl, ?_⟩
    rw [← secondPriceGain_priceLaw hcv hq₀ hq]
    exact (isBestSampleSize_zero_and_one_iff hint).1 ⟨h.one hq₀, h.two hq⟩
  · rintro ⟨rfl, h⟩
    rw [← secondPriceGain_priceLaw hcv hq₀ hq] at h
    have h₁ := (isBestSampleSize_zero_and_one_iff hint).2 h
    exact ⟨isPriceEquilibrium_priceLaw hcv hq₀ hq, fun _ => h₁.1, fun _ => h₁.2⟩

private theorem continuousOn_spreadGain : ContinuousOn spreadGain (Set.Ioi 0) := by
  refine ContinuousOn.div ((ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop)
    fun a ha => ?_)).sub (by fun_prop)) (by fun_prop) fun a ha => ?_
  · have : 0 < a := ha
    positivity
  · exact pow_ne_zero 2 (ne_of_gt ha)

/-- If almost all buyers see one price, then almost all prices are high. -/
private theorem spreadGain_le {a : ℝ} (ha : 0 < a) : spreadGain a ≤ a := by
  rw [← integral_rank ha]
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, Real.log (1 + a * s) / a - s / (1 + a * s) ≤ a := by
    intro s hs
    have hs₀ := hs.1
    have h₁ : Real.log (1 + a * s) / a ≤ s := by
      rw [div_le_iff₀ ha]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + a * s by positivity)]
    have h₂ : s - s / (1 + a * s) ≤ a := by
      have h₃ : s - s / (1 + a * s) = a * s ^ 2 / (1 + a * s) := by
        field_simp
        ring
      rw [h₃, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg ha.le hs₀, mul_nonneg ha.le (mul_nonneg ha.le hs₀),
        pow_le_one₀ (n := 2) hs₀ hs.2]
    linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := a)
    (f := fun s => Real.log (1 + a * s) / a - s / (1 + a * s)) fun s hs => ?_
  · rw [sub_zero, abs_one, mul_one] at h
    exact (le_abs_self _).trans h
  · rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_of_nonneg ?_]
    · exact hle s hs'
    · rw [← integral_gain_rank ha hs']
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => le_max_right _ _

/-- If almost all buyers see two prices, then almost all prices are low. -/
private theorem spreadGain_sq_sub_one_le {t : ℝ} (ht : 1 < t) :
    spreadGain (t ^ 2 - 1) ≤ 2 / (t - 1) := by
  have h₁ : 0 < t - 1 := by linarith
  have h₂ : 0 < t ^ 2 - 1 := by nlinarith
  have h₃ : Real.log (1 + (t ^ 2 - 1)) ≤ 2 * (t - 1) := by
    rw [add_sub_cancel, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show 0 < t by linarith)]
  rw [spreadGain, div_le_div_iff₀ (by positivity) h₁]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ t ^ 2 - 1 + 2 by linarith)
  have h₅ := mul_le_mul_of_nonneg_right h₄ h₁.le
  nlinarith [mul_pos h₁ h₂, mul_pos h₁ (mul_pos h₁ h₂), pow_pos h₁ 2, mul_pos (pow_pos h₁ 2) h₂,
    mul_pos (pow_pos h₁ 2) (show 0 < t by linarith)]

/-- **Two equilibria with different prices.** If the search has a positive cost of at most a tenth
of `v - c`, then there are at least two equilibria in which some buyers see one price and some see
two. In both of them, each price has the probability zero
(`priceLaw_singleton`).

Reference: McMillan & Rothschild, *Search* (1994), page 914, who refer to Burdett and Judd (1983)
for the proof that such equilibria exist for low costs. -/
theorem exists_two_isSampleEquilibrium (hk : 0 < k) (hkv : k ≤ (v - c) / 10) :
    ∃ q₁ q₂, 0 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧ IsSampleEquilibrium (priceLaw c v q₁) c v k q₁ ∧
      IsSampleEquilibrium (priceLaw c v q₂) c v k q₂ := by
  have hw : 0 < v - c := by linarith
  have hcont : ContinuousOn (fun a => (v - c) * spreadGain a) (Set.Ioi 0) :=
    continuousOn_const.mul continuousOn_spreadGain
  have hmid : k < (v - c) * spreadGain 3 := by
    have h₁ : Real.log (1 + 3) = 2 * Real.log 2 := by
      rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h₂ : 1 / 10 < spreadGain 3 := by
      rw [spreadGain, h₁]
      linarith [Real.log_two_gt_d9]
    linarith [mul_lt_mul_of_pos_left h₂ hw]
  -- An equilibrium with many buyers who see one price.
  obtain ⟨a₂, ha₂, hka₂⟩ : ∃ a ∈ Set.Ioo (0 : ℝ) 3, (v - c) * spreadGain a = k := by
    have h₀ : 0 < min 1 (k / (v - c)) := lt_min one_pos (div_pos hk hw)
    have h₁ : min 1 (k / (v - c)) ≤ 3 := (min_le_left _ _).trans (by norm_num)
    have h₂ : (v - c) * spreadGain (min 1 (k / (v - c))) ≤ k := by
      refine (mul_le_mul_of_nonneg_left ((spreadGain_le h₀).trans (min_le_right _ _)) hw.le).trans
        (le_of_eq ?_)
      field_simp
    obtain ⟨a, ha, h⟩ := intermediate_value_Icc h₁
      (hcont.mono fun a ha => h₀.trans_le ha.1) ⟨h₂, hmid.le⟩
    exact ⟨a, ⟨h₀.trans_le ha.1, ha.2.lt_of_ne fun h₃ => hmid.ne (by rw [← h, h₃])⟩, h⟩
  -- An equilibrium with many buyers who see two prices.
  obtain ⟨a₁, ha₁, hka₁⟩ : ∃ a, 3 < a ∧ (v - c) * spreadGain a = k := by
    set t := 2 + 2 * (v - c) / k
    have h₀ : 0 < 2 * (v - c) / k := by positivity
    have ht : 2 < t := by linarith
    have h₁ : 3 ≤ t ^ 2 - 1 := by nlinarith
    have h₂ : (v - c) * spreadGain (t ^ 2 - 1) ≤ k := by
      have h₃ : 2 / (t - 1) ≤ k / (v - c) := by
        rw [div_le_div_iff₀ (by linarith) hw]
        have h₄ : k * (2 * (v - c) / k) = 2 * (v - c) := by field_simp
        nlinarith
      refine (mul_le_mul_of_nonneg_left ((spreadGain_sq_sub_one_le (by linarith)).trans h₃)
        hw.le).trans (le_of_eq ?_)
      field_simp
    obtain ⟨a, ha, h⟩ := intermediate_value_Icc' h₁
      (hcont.mono fun a ha => lt_of_lt_of_le (by norm_num) ha.1) ⟨h₂, hmid.le⟩
    exact ⟨a, ha.1.lt_of_ne fun h₃ => hmid.ne (by rw [← h, ← h₃]), h⟩
  have hshare {a : ℝ} (ha : 0 < a) (h : (v - c) * spreadGain a = k) :
      0 < 2 / (a + 2) ∧ 2 / (a + 2) < 1 ∧
        IsSampleEquilibrium (priceLaw c v (2 / (a + 2))) c v k (2 / (a + 2)) := by
    have h₁ : 0 < 2 / (a + 2) := by positivity
    have h₂ : 2 / (a + 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    refine ⟨h₁, h₂, (isSampleEquilibrium_iff (by linarith) h₁ h₂).2 ⟨rfl, ?_⟩⟩
    have h₃ : 2 * (1 - 2 / (a + 2)) / (2 / (a + 2)) = a := by
      field_simp
      ring
    rw [h₃, h]
  obtain ⟨h₁, -, h₂⟩ := hshare (by linarith) hka₁
  obtain ⟨-, h₃, h₄⟩ := hshare ha₂.1 hka₂
  exact ⟨_, _, h₁, div_lt_div_of_pos_left two_pos (by linarith [ha₂.1]) (by linarith [ha₂.2]), h₃,
    h₂, h₄⟩

end

end GameTheoryLib.Search
