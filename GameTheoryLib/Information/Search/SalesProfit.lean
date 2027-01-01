module

public import GameTheoryLib.NormalForm.ContinuousGames
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The prices of shops if some buyers compare them

Finitely many equal shops have the production cost `c`. Each buyer wants one unit and pays at most
`v`. Some buyers do not compare prices, and each shop has the mass `u` of them. The mass `m` of the
buyers knows all prices and buys at the lowest price.

* There is no equilibrium in pure strategies (`not_isNashEquilibrium_salesGame`). A shop wants to be
  a little cheaper than the others, or else it wants to take a higher price.
* `integral_salesProfit` gives the expected profit if the others draw their prices.

`GameTheoryLib.Information.Search.Sales` finds the equilibrium in mixed strategies.

Reference: Bagwell & Wolinsky, *Game Theory and Industrial Organization*, Handbook of Game Theory 3
(2002), ch. 49, §5.1, after Varian (1980).
-/

namespace GameTheoryLib.Search

public section

open Filter Function MeasureTheory Set
open scoped Topology

variable {N : Type*} [Fintype N] {c v u m p : ℝ}

/-- The profit of shop `i` if the shops have the prices `x`. Each shop sells to its `u` buyers who
do not compare prices. The cheapest shops share the `m` buyers who know all prices. -/
@[expose] noncomputable def salesProfit (c u m : ℝ) (x : N → ℝ) (i : N) : ℝ :=
  open scoped Classical in
  (x i - c) * (u + if ∀ j, x i ≤ x j then m / Fintype.card {j // x j = x i} else 0)

variable (N) in
/-- The game of the shops. The prices are between the cost `c` and the highest price `v`. -/
@[expose] noncomputable def salesGame (c v u m : ℝ) : StrategicGame N ℝ where
  strategy _ := Icc c v
  payoff x i := salesProfit c u m (fun j => x j) i

instance (i : N) : MeasurableSpace ((salesGame N c v u m).strategy i) :=
  inferInstanceAs (MeasurableSpace (Icc c v))

private theorem salesProfit_of_lt {x : N → ℝ} {i : N} (h : ∀ j, j ≠ i → x i < x j) :
    salesProfit c u m x i = (x i - c) * (u + m) := by
  classical
  have h₁ : ∀ j, x i ≤ x j := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · exact le_rfl
    · exact (h j hj).le
  have h₂ : Fintype.card {j // x j = x i} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨i, rfl⟩, fun j => Subtype.ext (by_contra fun hj => (h j hj).ne' j.2)⟩
  rw [salesProfit, ite_eq_left h₁, h₂, Nat.cast_one, div_one]

private theorem le_salesProfit (hm : 0 ≤ m) {x : N → ℝ} {i : N} (h : c ≤ x i) :
    (x i - c) * u ≤ salesProfit c u m x i := by
  rw [salesProfit]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h)
  split_ifs
  · have : 0 ≤ m / Fintype.card {j // x j = x i} := by positivity
    linarith
  · linarith

private theorem salesProfit_of_not (x : N → ℝ) {i j : N} (h : x j < x i) :
    salesProfit c u m x i = (x i - c) * u := by
  rw [salesProfit, ite_eq_right fun h' => (h' j).not_gt h, add_zero]

/-- A cheapest shop with a rival at the same price gets at most half of the informed buyers. -/
private theorem salesProfit_le_of_eq (hm : 0 ≤ m) {x : N → ℝ} {i j : N} (hc : c ≤ x i)
    (hj : j ≠ i) (h : x j = x i) : salesProfit c u m x i ≤ (x i - c) * (u + m / 2) := by
  classical
  rw [salesProfit]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hc)
  have h₁ : (2 : ℝ) ≤ Fintype.card {j // x j = x i} := by
    have : 1 < Fintype.card {j // x j = x i} :=
      Fintype.one_lt_card_iff.2 ⟨⟨i, rfl⟩, ⟨j, h⟩, fun h => hj (Subtype.ext_iff.1 h).symm⟩
    exact_mod_cast this
  split_ifs
  · gcongr
  · linarith [div_nonneg hm zero_le_two]

/-! ### No equilibrium in pure strategies -/

/-- **There is no equilibrium in pure strategies.**

Reference: Bagwell & Wolinsky (2002), ch. 49, Proposition 5.1(A). -/
theorem not_isNashEquilibrium_salesGame [Nontrivial N] [DecidableEq N] (hcv : c < v) (hu : 0 < u)
    (hm : 0 < m) (x : (salesGame N c v u m).Profile) :
    ¬ (salesGame N c v u m).IsNashEquilibrium x := by
  intro h
  let z : N → Icc c v := x
  let y : N → ℝ := fun j => z j
  have hy (j : N) : y j ∈ Icc c v := (z j).2
  have hdev (i : N) {a : ℝ} (ha : a ∈ Icc c v) :
      salesProfit c u m (update y i a) i ≤ salesProfit c u m y i := by
    have h₁ := h i (⟨a, ha⟩ : Icc c v)
    have h₂ : (fun j => ((update z i ⟨a, ha⟩ : N → Icc c v) j : ℝ)) = update y i a :=
      funext fun j => apply_update (fun _ (b : Icc c v) => (b : ℝ)) z i ⟨a, ha⟩ j
    change salesProfit c u m (fun j => ((update z i ⟨a, ha⟩ : N → Icc c v) j : ℝ)) i ≤
      salesProfit c u m y i at h₁
    rwa [h₂] at h₁
  obtain ⟨i, hi⟩ := Finite.exists_min y
  obtain ⟨k, hk⟩ := exists_ne i
  -- The cheapest shop earns something, because it can ask the highest price.
  have hpos : c < y i := by
    refine (hy i).1.lt_of_ne fun hc => ?_
    have h₁ := hdev i (right_mem_Icc.2 hcv.le)
    have h₂ := le_salesProfit (c := c) (u := u) hm.le (x := update y i v) (i := i)
      (by rw [update_self]; exact hcv.le)
    rw [update_self] at h₂
    have h₃ : salesProfit c u m y i = 0 := by rw [salesProfit, ← hc, sub_self, zero_mul]
    nlinarith [mul_pos (sub_pos.2 hcv) hu]
  by_cases htie : ∃ j ≠ i, y j = y i
  · -- A slightly lower price wins all informed buyers.
    obtain ⟨j, hj, hji⟩ := htie
    have h₁ := salesProfit_le_of_eq (u := u) hm.le hpos.le hj hji
    have hlim : Tendsto (fun a => (a - c) * (u + m)) (𝓝[<] y i) (𝓝 ((y i - c) * (u + m))) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    have h₂ : (y i - c) * (u + m) ≤ salesProfit c u m y i := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hpos] with a ha
      refine Eq.trans_le ?_ (hdev i ⟨ha.1.le, ha.2.le.trans (hy i).2⟩)
      rw [salesProfit_of_lt fun j hj => ?_, update_self]
      rw [update_self, update_of_ne hj]
      exact ha.2.trans_le (hi j)
    nlinarith [mul_pos (sub_pos.2 hpos) hm]
  · -- The only cheapest shop can take a slightly higher price.
    push Not at htie
    have hlt (j : N) (hj : j ≠ i) : y i < y j := (hi j).lt_of_ne' (htie j hj)
    obtain ⟨a, hia, ha⟩ : ∃ a, y i < a ∧ ∀ j, j ≠ i → a < y j := by
      have h₁ : ∀ᶠ a in 𝓝[>] y i, ∀ j, j ≠ i → a < y j :=
        eventually_all.2 fun j => by
          by_cases hj : j = i
          · exact .of_forall fun _ h => absurd hj h
          · exact (eventually_lt_nhds (hlt j hj)).filter_mono nhdsWithin_le_nhds |>.mono
              fun a ha _ => ha
      obtain ⟨a, ha, ha'⟩ := (h₁.and self_mem_nhdsWithin).exists
      exact ⟨a, ha', ha⟩
    have h₁ := hdev i ⟨(hy i).1.trans hia.le, (ha k hk).le.trans (hy k).2⟩
    rw [salesProfit_of_lt hlt, salesProfit_of_lt fun j hj => by
      rw [update_self, update_of_ne hj]; exact ha j hj, update_self] at h₁
    nlinarith

/-! ### The expected profit if the others draw their prices -/

section Expected

variable [DecidableEq N] {μ : Measure ℝ} [IsProbabilityMeasure μ] {i : N}

omit [DecidableEq N] in
/-- The profit is a measurable function of the prices. -/
theorem measurable_salesProfit (i : N) : Measurable fun x : N → ℝ => salesProfit c u m x i := by
  classical
  have h : (fun x : N → ℝ => salesProfit c u m x i) = fun x => (x i - c) *
      (u + if ∀ j, x i ≤ x j then m / ∑ j, (if x j = x i then (1 : ℝ) else 0) else 0) := by
    funext x
    rw [salesProfit, Fintype.card_subtype, Finset.sum_boole]
  rw [h]
  refine ((measurable_pi_apply i).sub measurable_const).mul (measurable_const.add
    (Measurable.ite ?_ ?_ measurable_const))
  · rw [show {x : N → ℝ | ∀ j, x i ≤ x j} = ⋂ j, {x | x i ≤ x j} by ext; simp]
    exact .iInter fun j => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · refine measurable_const.div (Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)) measurable_const
      measurable_const)

omit [DecidableEq N] in
/-- A bound for the profit. -/
theorem abs_salesProfit_le (x : N → ℝ) (i : N) :
    |salesProfit c u m x i| ≤ |x i - c| * (|u| + |m|) := by
  classical
  rw [salesProfit, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right ?_ _))
    (abs_nonneg _)
  split_ifs
  · rw [abs_div, Nat.abs_cast]
    have h₁ : (1 : ℝ) ≤ Fintype.card {j // x j = x i} := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨(⟨i, rfl⟩ : {j // x j = x i})⟩
    exact div_le_self (abs_nonneg _) h₁
  · simp

private theorem integrable_salesProfit (p : ℝ) :
    Integrable (fun b : N → ℝ => salesProfit c u m (update b i p) i) (Measure.pi fun _ => μ) := by
  refine .of_bound ((measurable_salesProfit i).comp (measurable_update_left)).aestronglyMeasurable
    (|p - c| * (|u| + |m|)) (.of_forall fun b => ?_)
  simpa using abs_salesProfit_le (c := c) (u := u) (m := m) (update b i p) i

omit [Fintype N] in
private theorem rivals_eq (s : Set ℝ) : {b : N → ℝ | ∀ j, j ≠ i → b j ∈ s} =
    Set.pi univ (update (fun _ => s) i univ) := by
  ext b
  simp only [Set.mem_ofPred_eq, mem_univ_pi]
  refine forall_congr' fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

omit [Fintype N] [DecidableEq N] in
private theorem measurableSet_rivals [Finite N] {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet {b : N → ℝ | ∀ j, j ≠ i → b j ∈ s} := by
  classical
  have := Fintype.ofFinite N
  rw [rivals_eq]
  refine .univ_pi fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simpa [hj] using hs

omit [DecidableEq N] in
/-- The chance that all others have a price in `s`. -/
private theorem measureReal_rivals (s : Set ℝ) :
    (Measure.pi fun _ : N => μ).real {b | ∀ j, j ≠ i → b j ∈ s} =
      μ.real s ^ (Fintype.card N - 1) := by
  classical
  rw [rivals_eq, measureReal_def, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    update_self, measure_univ, one_mul, Finset.prod_congr rfl (g := fun _ => μ s) fun j hj => by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)], Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ENNReal.toReal_pow]
  rfl

omit [DecidableEq N] in
private theorem integral_rivals {s : Set ℝ} (hs : MeasurableSet s) (k : ℝ) :
    Integrable ({b : N → ℝ | ∀ j, j ≠ i → b j ∈ s}.indicator fun _ => k) (Measure.pi fun _ => μ) ∧
    ∫ b, {b : N → ℝ | ∀ j, j ≠ i → b j ∈ s}.indicator (fun _ => k) b ∂(Measure.pi fun _ => μ) =
      k * μ.real s ^ (Fintype.card N - 1) := by
  refine ⟨(integrable_const k).indicator (measurableSet_rivals hs), ?_⟩
  rw [integral_indicator_const _ (measurableSet_rivals hs), measureReal_rivals, smul_eq_mul,
    mul_comm]

/-- The expected profit is at least the profit from the sales where all others are more
expensive. -/
theorem le_integral_salesProfit (hm : 0 ≤ m) (hp : c ≤ p) :
    (p - c) * (u + m * μ.real (Ioi p) ^ (Fintype.card N - 1)) ≤
      ∫ b : N → ℝ, salesProfit c u m (update b i p) i ∂(Measure.pi fun _ => μ) := by
  obtain ⟨h₁, h₂⟩ := integral_rivals (μ := μ) (i := i) (measurableSet_Ioi (a := p)) ((p - c) * m)
  have h₃ := integral_mono ((integrable_const ((p - c) * u)).add h₁)
    (integrable_salesProfit (c := c) (u := u) (m := m) (μ := μ) (i := i) p) fun b => ?_
  · rw [integral_add' (integrable_const _) h₁, h₂] at h₃
    refine Eq.trans_le ?_ h₃
    simp
    ring
  · simp only [Pi.add_apply, indicator, Set.mem_ofPred_eq, mem_Ioi]
    split_ifs with h
    · rw [salesProfit_of_lt fun j hj => by rw [update_self, update_of_ne hj]; exact h j hj,
        update_self]
      linarith
    · have := le_salesProfit (c := c) (u := u) hm (x := update b i p) (i := i) (by simpa)
      simpa using this

/-- If all others have the same price, then the shop loses at least half of the informed buyers. -/
theorem integral_salesProfit_le [Nontrivial N] (hm : 0 ≤ m) (hp : c ≤ p) :
    ∫ b : N → ℝ, salesProfit c u m (update b i p) i ∂(Measure.pi fun _ => μ) ≤
      (p - c) * (u + m * μ.real (Ici p) ^ (Fintype.card N - 1) -
        m / 2 * μ.real {p} ^ (Fintype.card N - 1)) := by
  obtain ⟨h₁, h₂⟩ := integral_rivals (μ := μ) (i := i) (measurableSet_Ici (a := p)) ((p - c) * m)
  obtain ⟨h₃, h₄⟩ := integral_rivals (μ := μ) (i := i) (measurableSet_singleton p)
    ((p - c) * (m / 2))
  have h₅ := integral_mono (integrable_salesProfit (c := c) (u := u) (m := m) (μ := μ) (i := i) p)
    (((integrable_const ((p - c) * u)).add h₁).sub h₃) fun b => ?_
  · rw [integral_sub' ((integrable_const _).add h₁) h₃, integral_add' (integrable_const _) h₁, h₂,
      h₄] at h₅
    refine h₅.trans_eq ?_
    simp
    ring
  · have hpc := sub_nonneg.2 hp
    simp only [Pi.add_apply, Pi.sub_apply, indicator, Set.mem_ofPred_eq, mem_Ici,
      mem_singleton_iff]
    obtain ⟨k, hk⟩ := exists_ne i
    split_ifs with h h' h'
    · have := salesProfit_le_of_eq (c := c) (u := u) hm (x := update b i p) (i := i) (by simpa) hk
        (by simp [hk, h' k hk])
      rw [update_self] at this
      linarith
    · by_cases hlt : ∀ j, j ≠ i → p < b j
      · rw [salesProfit_of_lt fun j hj => by rw [update_self, update_of_ne hj]; exact hlt j hj,
          update_self]
        linarith
      · push Not at hlt
        obtain ⟨j, hj, hjp⟩ := hlt
        have := salesProfit_le_of_eq (c := c) (u := u) hm (x := update b i p) (i := i) (by simpa) hj
          (by simpa [hj] using hjp.antisymm (h j hj))
        rw [update_self] at this
        nlinarith [mul_nonneg hpc hm]
    · exact absurd (fun j hj => (h' j hj).ge) h
    · push Not at h
      obtain ⟨j, hj, hjp⟩ := h
      rw [salesProfit_of_not (j := j) _ (by simpa [hj] using hjp), update_self]
      linarith

/-- **The expected profit** if the other shops draw their prices from a law without atoms. -/
theorem integral_salesProfit [Nontrivial N] (hm : 0 ≤ m) (h₀ : μ.real {p} = 0) (hp : c ≤ p)
    (i : N) : ∫ b : N → ℝ, salesProfit c u m (update b i p) i ∂(Measure.pi fun _ => μ) =
      (p - c) * (u + m * μ.real (Ioi p) ^ (Fintype.card N - 1)) := by
  refine le_antisymm ((integral_salesProfit_le hm hp).trans_eq ?_) (le_integral_salesProfit hm hp)
  have h₁ : Fintype.card N - 1 ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have h₂ : μ.real (Ici p) = μ.real (Ioi p) := by
    rw [← Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton p), h₀, add_zero]
  rw [h₀, zero_pow h₁, mul_zero, sub_zero, h₂]

end Expected

end

end GameTheoryLib.Search
