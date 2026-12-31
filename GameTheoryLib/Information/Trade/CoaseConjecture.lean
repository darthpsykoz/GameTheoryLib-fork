module

public import GameTheoryLib.Information.Trade.RepeatedOffers
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Coase conjecture

A buyer knows the own value of a good, and a seller names a new price at each date. We look at the
simple equilibria of `RepeatedOffers`. If the players are very patient, then the seller has no
power: the first price and the profit are close to the lowest value of the buyer, or below it
(`coase_conjecture`). This holds for each law of the values without atoms.

The idea of the proof:

- A buyer only accepts a high price if the price stays high for a long time.
- The seller can also go through all high prices in a few dates (`sweep_le_value`). This must not be
  better, so almost nothing can be left to gain after a short time (`mul_remaining_le`). We use this
  three times, and the rest is of a smaller order than `1 - δ`.
- But a price of `(1 - δ) * v` is always accepted by the types above `v`, so the rest is at least of
  the order `1 - δ` (`mul_le_value`).

## References

* `[ACD02]`, §§3.1 and 4.1, Theorems 6 and 9
-/

namespace GameTheoryLib

@[expose] public section

open MeasureTheory Set

variable {ν : Measure ℝ} {b δ : ℝ} {accept price value : ℝ → ℝ} {w p x : ℝ}

/-- A higher price leaves more types. -/
theorem nextState_le_nextState (hw : 0 ≤ w) {p' : ℝ} (h : p ≤ p') :
    nextState accept w p ≤ nextState accept w p' := by
  refine csSup_le_csSup ⟨w, ?_⟩ ⟨0, mem_insert _ _⟩
    (insert_subset_insert fun v hv => ⟨hv.1, hv.2.trans_le h⟩)
  rintro v (rfl | hv)
  · exact hw
  · exact hv.1.2

/-- If fewer types are left at the start, then the same types leave. -/
theorem nextState_eq_min (hmono : MonotoneOn accept (Icc 0 b)) (hw : w ∈ Icc 0 b) {a : ℝ}
    (ha : a ∈ Icc 0 w) : nextState accept a p = min a (nextState accept w p) := by
  refine le_antisymm (le_min (nextState_mem ha.1).2 ?_) (le_of_forall_lt fun t ht => ?_)
  · refine csSup_le ⟨0, mem_insert _ _⟩ ?_
    rintro v (rfl | hv)
    · exact (nextState_mem hw.1).1
    · exact le_nextState ⟨hv.1.1, hv.1.2.trans ha.2⟩ hv.2
  · rcases lt_or_ge t 0 with h₀ | h₀
    · exact h₀.trans_le (nextState_mem ha.1).1
    · obtain ⟨z, htz, hz⟩ := exists_between ht
      have hza := (hz.trans_le (min_le_left _ _)).le
      obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup ⟨0, mem_insert _ _⟩
        (hz.trans_le (min_le_right _ _))
      rcases hy with rfl | hy
      · exact absurd (h₀.trans htz.le) hzy.not_ge
      · refine htz.trans_le (le_nextState ⟨h₀.trans htz.le, hza⟩ ?_)
        exact (hmono ⟨h₀.trans htz.le, hza.trans (ha.2.trans hw.2)⟩
          ⟨hy.1.1, hy.1.2.trans hw.2⟩ hzy.le).trans_lt hy.2

theorem stateAfter_eq_min (hmono : MonotoneOn accept (Icc 0 b)) (hw : w ∈ Icc 0 b) {a : ℝ}
    (ha : a ∈ Icc 0 w) (q : ℕ → ℝ) (n : ℕ) :
    stateAfter accept a q n = min a (stateAfter accept w q n) := by
  induction n with
  | zero => exact (min_eq_left ha.2).symm
  | succ n ih =>
    have h₁ := stateAfter_mem (accept := accept) hw q n
    rw [stateAfter, ih, nextState_eq_min hmono h₁ ⟨le_min ha.1 h₁.1, min_le_right _ _⟩, min_assoc,
      min_eq_right (nextState_mem h₁.1).2, stateAfter]

theorem ownState_eq_stateAfter (accept price : ℝ → ℝ) (w : ℝ) (n : ℕ) :
    ownState accept price w n =
      stateAfter accept w (fun k => price (ownState accept price w k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ownState, stateAfter, ← ih]

theorem ownState_succ (accept price : ℝ → ℝ) (w : ℝ) (n : ℕ) :
    ownState accept price w (n + 1) =
      ownState accept price (nextState accept w (price w)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ownState, ih]
    rfl

theorem ownState_add (accept price : ℝ → ℝ) (w : ℝ) (n i : ℕ) :
    ownState accept price (ownState accept price w n) i = ownState accept price w (n + i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ownState, ih, ← Nat.add_assoc, ownState]

private theorem ownState_mem (hw : w ∈ Icc 0 b) (n : ℕ) :
    ownState accept price w n ∈ Icc 0 b := by
  rw [ownState_eq_stateAfter]
  exact stateAfter_mem hw _ n

private theorem ownState_succ_le (hw : w ∈ Icc 0 b) (n : ℕ) :
    ownState accept price w (n + 1) ≤ ownState accept price w n :=
  (nextState_mem (ownState_mem hw n).1).2

private theorem ownState_le (hw : w ∈ Icc 0 b) (n : ℕ) : ownState accept price w n ≤ w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (ownState_succ_le hw n).trans ih

/-- If all prices so far are at least `x`, then all types who wait at the price `x` are
still there. -/
theorem nextState_le_ownState (hmono : MonotoneOn accept (Icc 0 b)) (hw : w ∈ Icc 0 b) {n : ℕ}
    (hp : ∀ j < n, x ≤ price (ownState accept price w j)) :
    nextState accept w x ≤ ownState accept price w n := by
  induction n with
  | zero => exact (nextState_mem hw.1).2
  | succ n ih =>
    have hs := ownState_mem (accept := accept) (price := price) hw n
    have h₁ := nextState_le_nextState (accept := accept) hs.1 (hp n (Nat.lt_succ_self n))
    rw [nextState_eq_min hmono hw ⟨hs.1, ownState_le hw n⟩,
      min_eq_right (ih fun j hj => hp j (Nat.lt_succ_of_lt hj))] at h₁
    exact h₁

namespace IsStationaryEquilibrium

variable (h : IsStationaryEquilibrium ν b δ accept price value)
include h

theorem value_nonneg (hw : w ∈ Icc 0 b) : 0 ≤ value w := by
  simpa using h.seller_le w hw 0 0

/-- Nobody accepts a price above the own value. -/
theorem accept_le {v : ℝ} (hv : v ∈ Icc 0 b) : accept v ≤ v :=
  sub_nonneg.1 (h.buyer_accept v hv v ⟨hv.1, le_rfl⟩ _ le_rfl).1

/-- A buyer accepts at least the price that costs as much as one date of waiting. -/
theorem le_accept (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hprice : ∀ w ∈ Icc 0 b, 0 ≤ price w) {v : ℝ}
    (hv : v ∈ Icc 0 b) : (1 - δ) * v ≤ accept v := by
  by_contra! hlt
  obtain ⟨p, hp₁, hp₂⟩ := exists_between hlt
  have hδv : 0 ≤ δ * v := mul_nonneg hδ₀ hv.1
  rcases h.buyer_wait v hv v ⟨hv.1, le_rfl⟩ p hp₁ with h₁ | ⟨n, h₁⟩
  · linarith
  · have hz : nextState accept v p ∈ Icc 0 b :=
      ⟨(nextState_mem hv.1).1, (nextState_mem hv.1).2.trans hv.2⟩
    have h₂ := hprice _ (ownState_mem (accept := accept) (price := price) hz n)
    have h₃ : δ ^ (n + 1) * (v - price (ownState accept price (nextState accept v p) n)) ≤
        δ ^ (n + 1) * v := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hδ₀ _)
    have h₄ : δ ^ (n + 1) * v ≤ δ * v :=
      mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ₀ hδ₁.le (Nat.succ_ne_zero n)) hv.1
    linarith

/-- The seller cannot gain from one other price and then the own prices. -/
theorem add_value_nextState_le (hw : w ∈ Icc 0 b) (p : ℝ) :
    p * ν.real (Ioc (nextState accept w p) w) + δ * value (nextState accept w p) ≤ value w := by
  set z := nextState accept w p with hzdef
  have hz : z ∈ Icc 0 b := ⟨(nextState_mem hw.1).1, (nextState_mem hw.1).2.trans hw.2⟩
  let q : ℕ → ℝ := fun n => n.casesOn p fun k => price (ownState accept price z k)
  have hstate (n : ℕ) : stateAfter accept w q (n + 1) = ownState accept price z n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [stateAfter, ih, ownState]
  have h₁ := (h.seller_eq z hz).mul_left δ
  refine le_of_tendsto (h₁.tendsto_sum_nat.const_add _) (Filter.Eventually.of_forall fun n => ?_)
  have h₂ := h.seller_le w hw q (n + 1)
  rw [Finset.sum_range_succ'] at h₂
  refine le_trans (le_of_eq ?_) h₂
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hstate, hstate, pow_succ]
    change _ = δ ^ k * δ * (price (ownState accept price z k) * _)
    ring
  · rw [pow_zero, one_mul]
    rfl

/-- The profit is the profit today plus the discounted profit from the next date. -/
theorem value_eq (hw : w ∈ Icc 0 b) :
    value w = price w * ν.real (Ioc (nextState accept w (price w)) w) +
      δ * value (nextState accept w (price w)) := by
  have hz : nextState accept w (price w) ∈ Icc 0 b :=
    ⟨(nextState_mem hw.1).1, (nextState_mem hw.1).2.trans hw.2⟩
  have h₁ := (hasSum_nat_add_iff' 1).2 (h.seller_eq w hw)
  have h₂ := (h.seller_eq _ hz).mul_left δ
  have h₃ := h₁.unique (h₂.congr_fun fun k => by
    rw [ownState_succ, ownState_succ, pow_succ]
    ring)
  rw [Finset.sum_range_one, pow_zero, one_mul] at h₃
  change value w - price w * ν.real (Ioc (nextState accept w (price w)) w) = _ at h₃
  linarith

variable [IsProbabilityMeasure ν] (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
  (hmono : MonotoneOn accept (Icc 0 b)) (hprice : ∀ w ∈ Icc 0 b, 0 ≤ price w)
include hδ₀ hδ₁ hmono hprice

omit hδ₀ hδ₁ hprice h in
private theorem intervalIntegrable {y z : ℝ} (hy : y ∈ Icc 0 b) (hz : z ∈ Icc 0 b) :
    IntervalIntegrable accept ν y z :=
  (hmono.mono (uIcc_subset_Icc hy hz)).intervalIntegrable

omit [IsProbabilityMeasure ν] hmono in
private theorem integral_nonneg {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ b) :
    0 ≤ ∫ v in y..z, accept v ∂ν :=
  intervalIntegral.integral_nonneg hyz fun v hv =>
    have hv' : v ∈ Icc 0 b := ⟨hy.trans hv.1, hv.2.trans hz⟩
    (mul_nonneg (sub_nonneg.2 hδ₁.le) hv'.1).trans (h.le_accept hδ₀ hδ₁ hprice hv')

omit h hδ₀ hδ₁ hprice in
private theorem mul_le_integral {y z c : ℝ} (hy : y ∈ Icc 0 b) (hz : z ∈ Icc 0 b) (hyz : y ≤ z)
    (hc : ∀ v ∈ Ioc y z, c ≤ accept v) : c * ν.real (Ioc y z) ≤ ∫ v in y..z, accept v ∂ν := by
  rw [intervalIntegral.integral_of_le hyz, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrable_const c)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyz).1 (intervalIntegrable hmono hy hz))
    measurableSet_Ioc hc

/-- The profit is at most what the higher types accept, plus the profit from the lower types. -/
theorem value_le_integral_add (hw : w ∈ Icc 0 b) {u : ℝ} (hu : u ∈ Icc 0 w) :
    value w ≤ (∫ v in u..w, accept v ∂ν) + value u := by
  set s : ℕ → ℝ := ownState accept price w with hs
  let q : ℕ → ℝ := fun k => price (s k)
  have hu' : u ∈ Icc 0 b := ⟨hu.1, hu.2.trans hw.2⟩
  have hsmem (n : ℕ) : s n ∈ Icc 0 b := ownState_mem hw n
  have hmax (n : ℕ) : max u (s n) ∈ Icc 0 b :=
    ⟨hu.1.trans (le_max_left _ _), max_le hu'.2 (hsmem n).2⟩
  have hsplit (n : ℕ) : ν.real (Ioc (s (n + 1)) (s n)) =
      ν.real (Ioc (min u (s (n + 1))) (min u (s n))) +
        ν.real (Ioc (max u (s (n + 1))) (max u (s n))) := by
    have hle : s (n + 1) ≤ s n := ownState_succ_le hw n
    rw [← measureReal_union _ measurableSet_Ioc]
    · congr 1
      ext v
      simp only [mem_union, mem_Ioc, min_lt_iff, max_lt_iff, le_min_iff, le_max_iff]
      constructor
      · intro hv
        rcases le_or_gt v u with h₁ | h₁
        · exact .inl ⟨.inr hv.1, h₁, hv.2⟩
        · exact .inr ⟨⟨h₁, hv.1⟩, .inr hv.2⟩
      · rintro (⟨h₁ | h₁, h₂⟩ | ⟨h₁, h₂ | h₂⟩)
        · exact absurd h₂.1 h₁.not_ge
        · exact ⟨h₁, h₂.2⟩
        · exact absurd h₂ h₁.1.not_ge
        · exact ⟨h₁.2, h₂⟩
    · refine disjoint_left.2 fun v hv₁ hv₂ => ?_
      exact ((le_max_left _ _).trans_lt hv₂.1).not_ge (hv₁.2.trans (min_le_left _ _))
  refine le_of_tendsto (h.seller_eq w hw).tendsto_sum_nat (Filter.Eventually.of_forall fun n => ?_)
  have h₁ := h.seller_le u hu' q n
  have h₂ (k : ℕ) : stateAfter accept u q k = min u (s k) := by
    rw [stateAfter_eq_min hmono hw hu, hs, ownState_eq_stateAfter]
  simp only [h₂] at h₁
  have h₃ : ∑ k ∈ Finset.range n, δ ^ k * (q k *
      ν.real (Ioc (max u (s (k + 1))) (max u (s k)))) ≤
        ∫ v in max u (s n)..w, accept v ∂ν := by
    induction n with
    | zero =>
      have h₄ : max u (s 0) = w := max_eq_right hu.2
      simp [h₄]
    | succ n ih =>
      have h₄ : max u (s (n + 1)) ≤ max u (s n) := max_le_max le_rfl (ownState_succ_le hw n)
      have h₅ : δ ^ n * (q n * ν.real (Ioc (max u (s (n + 1))) (max u (s n)))) ≤
          ∫ v in max u (s (n + 1))..max u (s n), accept v ∂ν := by
        refine (mul_le_of_le_one_left (mul_nonneg (hprice _ (hsmem n)) measureReal_nonneg)
          (pow_le_one₀ hδ₀ hδ₁.le)).trans ?_
        refine mul_le_integral hmono (hmax _) (hmax _) h₄ fun v hv => ?_
        have h₆ : v ≤ s n := (le_max_iff.1 hv.2).resolve_left
          ((le_max_left _ _).trans_lt hv.1).not_ge
        by_contra! h₇
        exact ((le_max_right _ _).trans_lt hv.1).not_ge
          (le_nextState ⟨(hmax _).1.trans hv.1.le, h₆⟩ h₇)
      rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable hmono (hmax _) (hmax n)) (intervalIntegrable hmono (hmax n) hw)]
      have h₆ := h.seller_le u hu' q n
      simp only [h₂] at h₆
      linarith [ih h₆]
  have h₄ : ∫ v in max u (s n)..w, accept v ∂ν ≤ ∫ v in u..w, accept v ∂ν := by
    have h₅ : max u (s n) ≤ w := max_le hu.2 (ownState_le hw n)
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable hmono hu' (hmax n))
      (intervalIntegrable hmono (hmax n) hw)]
    linarith [h.integral_nonneg hδ₀ hδ₁ hprice hu.1 (le_max_left u (s n)) (hmax n).2]
  have h₅ : ∑ k ∈ Finset.range n, δ ^ k * (price (s k) * ν.real (Ioc (s (k + 1)) (s k))) =
      (∑ k ∈ Finset.range n, δ ^ k * (q k * ν.real (Ioc (min u (s (k + 1))) (min u (s k))))) +
        ∑ k ∈ Finset.range n, δ ^ k * (q k *
          ν.real (Ioc (max u (s (k + 1))) (max u (s k)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsplit]
    ring
  rw [h₅]
  linarith

/-- After `n` dates, the profit from the remaining types is discounted. -/
theorem value_le_integral_add_pow (hw : w ∈ Icc 0 b) (n : ℕ) :
    value w ≤ (∫ v in ownState accept price w n..w, accept v ∂ν) +
      δ ^ n * value (ownState accept price w n) := by
  induction n with
  | zero => simp [ownState]
  | succ n ih =>
    have hs := ownState_mem (accept := accept) (price := price) hw n
    have hs' := ownState_mem (accept := accept) (price := price) hw (n + 1)
    have hle := ownState_succ_le (accept := accept) (price := price) hw n
    have h₁ := h.value_eq hs
    have h₂ : price (ownState accept price w n) *
        ν.real (Ioc (ownState accept price w (n + 1)) (ownState accept price w n)) ≤
          ∫ v in ownState accept price w (n + 1)..ownState accept price w n, accept v ∂ν := by
      refine mul_le_integral hmono hs' hs hle fun v hv => ?_
      by_contra! h₇
      exact hv.1.not_ge (le_nextState ⟨hs'.1.trans hv.1.le, hv.2⟩ h₇)
    change value (ownState accept price w n) = price (ownState accept price w n) *
      ν.real (Ioc (ownState accept price w (n + 1)) (ownState accept price w n)) +
        δ * value (ownState accept price w (n + 1)) at h₁
    have h₃ := h.integral_nonneg hδ₀ hδ₁ hprice hs'.1 hle hs.2
    have h₄ : δ ^ n * (price (ownState accept price w n) *
        ν.real (Ioc (ownState accept price w (n + 1)) (ownState accept price w n))) ≤
          ∫ v in ownState accept price w (n + 1)..ownState accept price w n, accept v ∂ν :=
      (mul_le_of_le_one_left (mul_nonneg (hprice _ hs) measureReal_nonneg)
        (pow_le_one₀ hδ₀ hδ₁.le)).trans h₂
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable hmono hs' hs)
      (intervalIntegrable hmono hs hw), pow_succ]
    rw [h₁] at ih
    linarith

omit hmono in
/-- A price that is worth one date of waiting always gives some profit. -/
theorem mul_le_value (hw : w ∈ Icc 0 b) {v : ℝ} (hv : 0 ≤ v) :
    (1 - δ) * v * ν.real (Ioc v w) ≤ value w := by
  have hz : nextState accept w ((1 - δ) * v) ∈ Icc 0 b :=
    ⟨(nextState_mem hw.1).1, (nextState_mem hw.1).2.trans hw.2⟩
  have h₁ : nextState accept w ((1 - δ) * v) ≤ v := by
    refine csSup_le ⟨0, mem_insert _ _⟩ ?_
    rintro y (rfl | hy)
    · exact hv
    · exact (lt_of_mul_lt_mul_left ((h.le_accept hδ₀ hδ₁ hprice
        ⟨hy.1.1, hy.1.2.trans hw.2⟩).trans_lt hy.2) (sub_nonneg.2 hδ₁.le)).le
  have h₂ := h.add_value_nextState_le hw ((1 - δ) * v)
  have h₃ : ν.real (Ioc v w) ≤ ν.real (Ioc (nextState accept w ((1 - δ) * v)) w) :=
    measureReal_mono (Ioc_subset_Ioc_left h₁)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sub_nonneg.2 hδ₁.le) hv)
  linarith [mul_nonneg hδ₀ (h.value_nonneg hz)]

omit hprice in
/-- **The seller can go through all prices quickly.** With `m` equal steps, the seller gets almost
the highest price that each type accepts. -/
theorem sweep_le_value [NullSingletonClass ν] (hw : w ∈ Icc 0 b) (hx : 0 ≤ x) {m : ℕ}
    (hm : m ≠ 0) :
    δ ^ m * ((∫ v in nextState accept w x..w, accept v ∂ν) -
      b / m * ν.real (Ioc (nextState accept w x) w) + value (nextState accept w x)) ≤ value w := by
  have hb : 0 ≤ b := hw.1.trans hw.2
  have hd : 0 ≤ b / m := by positivity
  let z : ℕ → ℝ := fun j => nextState accept w (x + j * (b / m))
  have hz (j : ℕ) : z j ∈ Icc 0 b :=
    ⟨(nextState_mem hw.1).1, (nextState_mem hw.1).2.trans hw.2⟩
  have hzmono (j : ℕ) : z j ≤ z (j + 1) := by
    refine nextState_le_nextState hw.1 ?_
    push_cast
    linarith
  have hz₀ (j : ℕ) : z 0 ≤ z j := monotone_nat_of_le_succ hzmono (Nat.zero_le j)
  have key (j : ℕ) : δ ^ j * ((∫ v in z 0..z j, accept v ∂ν) -
      b / m * ν.real (Ioc (z 0) (z j)) + value (z 0)) ≤ value (z j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : nextState accept (z (j + 1)) (x + j * (b / m)) = z j := by
        rw [nextState_eq_min hmono hw (nextState_mem hw.1)]
        exact min_eq_right (hzmono j)
      have h₁ := h.add_value_nextState_le (hz (j + 1)) (x + j * (b / m))
      rw [hstep] at h₁
      have h₂ : (∫ v in z j..z (j + 1), accept v ∂ν) ≤
          (x + j * (b / m) + b / m) * ν.real (Ioc (z j) (z (j + 1))) := by
        rw [intervalIntegral.integral_of_le (hzmono j), mul_comm, ← smul_eq_mul,
          ← setIntegral_const]
        have h₃ : ∀ᵐ v ∂ν.restrict (Ioc (z j) (z (j + 1))), v ≠ z (j + 1) :=
          compl_mem_ae_iff.2 (measure_singleton _)
        refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hzmono j)).1
          (intervalIntegrable hmono (hz j) (hz (j + 1)))) (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, h₃] with v hv hne
        have hlt : v < z (j + 1) := lt_of_le_of_ne hv.2 hne
        obtain ⟨y, hy, hvy⟩ := exists_lt_of_lt_csSup ⟨0, mem_insert _ _⟩ hlt
        rcases hy with rfl | hy
        · exact absurd ((hz j).1.trans hv.1.le) hvy.not_ge
        · refine ((hmono ⟨(hz j).1.trans hv.1.le, hv.2.trans (hz _).2⟩
            ⟨hy.1.1, hy.1.2.trans hw.2⟩ hvy.le).trans_lt hy.2).le.trans (le_of_eq ?_)
          push_cast
          ring
      have h₄ : ν.real (Ioc (z 0) (z (j + 1))) =
          ν.real (Ioc (z 0) (z j)) + ν.real (Ioc (z j) (z (j + 1))) := by
        rw [← Ioc_union_Ioc_eq_Ioc (hz₀ j) (hzmono j),
          measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable hmono (hz 0) (hz j)) (intervalIntegrable hmono (hz j) (hz (j + 1))),
        h₄, pow_succ']
      have h₅ := mul_le_mul_of_nonneg_left ih hδ₀
      have h₆ : 0 ≤ (x + j * (b / m)) * ν.real (Ioc (z j) (z (j + 1))) :=
        mul_nonneg (by positivity) measureReal_nonneg
      have h₇ : δ * δ ^ j * ((∫ v in z j..z (j + 1), accept v ∂ν) -
          b / m * ν.real (Ioc (z j) (z (j + 1)))) ≤
            (x + j * (b / m)) * ν.real (Ioc (z j) (z (j + 1))) := by
        rw [← pow_succ']
        refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤ (x + j * (b / m)) *
          ν.real (Ioc (z j) (z (j + 1)))) (pow_nonneg hδ₀ _)).trans ?_
        exact mul_le_of_le_one_left h₆ (pow_le_one₀ hδ₀ hδ₁.le)
      linarith
  have hlast : z m = w := by
    refine le_antisymm (nextState_mem hw.1).2 (le_of_forall_lt fun t ht => ?_)
    obtain ⟨y, hty, hyw⟩ := exists_between ht
    rcases lt_or_ge y 0 with h₀ | h₀
    · exact (hty.trans h₀).trans_le (hz m).1
    · refine hty.trans_le (le_nextState ⟨h₀, hyw.le⟩ ?_)
      have h₁ : (m : ℝ) * (b / m) = b := by field_simp
      rw [h₁]
      linarith [h.accept_le ⟨h₀, hyw.le.trans hw.2⟩, hw.2]
  have h₀ : z 0 = nextState accept w x := by simp [z]
  have h₁ := key m
  rwa [hlast, h₀] at h₁

/-- **The value of the remaining types falls fast.** Let all prices before the date `n + i` be above
`x`. The seller could also go through all prices above `x` in `m` dates. This must not be better. -/
theorem mul_remaining_le [NullSingletonClass ν] (hw : w ∈ Icc 0 b) (hx : 0 < x) {m : ℕ}
    (hm : m ≠ 0) (n i : ℕ) (hp : ∀ j < n + i, x < price (ownState accept price w j)) :
    (1 - δ ^ i) * ((∫ v in nextState accept w x..ownState accept price w (n + i), accept v ∂ν) +
      value (nextState accept w x)) ≤
      (1 - δ ^ m * (1 - b / m / x)) *
        ((∫ v in nextState accept w x..ownState accept price w n, accept v ∂ν) +
          value (nextState accept w x)) := by
  set u := nextState accept w x with hu
  have hu' : u ∈ Icc 0 b := ⟨(nextState_mem hw.1).1, (nextState_mem hw.1).2.trans hw.2⟩
  have hb : 0 ≤ b := hw.1.trans hw.2
  have hs (k : ℕ) := ownState_mem (accept := accept) (price := price) hw k
  have hnext (k : ℕ) : nextState accept (ownState accept price w k) x =
      min (ownState accept price w k) u :=
    nextState_eq_min hmono hw ⟨(hs k).1, ownState_le hw k⟩
  have hus (k : ℕ) (hk : k ≤ n + i) : u ≤ ownState accept price w k :=
    nextState_le_ownState hmono hw fun j hj => (hp j (hj.trans_le hk)).le
  have hn := hus n (Nat.le_add_right _ _)
  have hni := hus (n + i) le_rfl
  have h₁ := h.sweep_le_value hδ₀ hδ₁ hmono (hs n) hx.le hm
  rw [hnext, min_eq_right hn] at h₁
  have h₂ := h.value_le_integral_add_pow hδ₀ hδ₁ hmono hprice (hs n) i
  rw [ownState_add] at h₂
  have h₃ := h.value_le_integral_add hδ₀ hδ₁ hmono hprice (hs (n + i)) ⟨hu'.1, hni⟩
  have h₄ : x * ν.real (Ioc u (ownState accept price w n)) ≤
      ∫ v in u..ownState accept price w n, accept v ∂ν := by
    refine mul_le_integral hmono hu' (hs n) hn fun v hv => ?_
    by_contra! h₇
    exact hv.1.not_ge (le_nextState ⟨hu'.1.trans hv.1.le, hv.2.trans (ownState_le hw n)⟩ h₇)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable (ν := ν) hmono hu' (hs (n + i)))
    (intervalIntegrable (ν := ν) hmono (hs (n + i)) (hs n))
  have hVu := h.value_nonneg hu'
  have hd : 0 ≤ b / m / x := by positivity
  have h₅ : b / m * ν.real (Ioc u (ownState accept price w n)) ≤
      b / m / x * ∫ v in u..ownState accept price w n, accept v ∂ν := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₄ hd)
    field_simp
  set I := ∫ v in u..ownState accept price w n, accept v ∂ν
  set I' := ∫ v in u..ownState accept price w (n + i), accept v ∂ν
  have h₆ : δ ^ m * ((1 - b / m / x) * (I + value u)) ≤ value (ownState accept price w n) :=
    (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hd hVu]) (pow_nonneg hδ₀ m)).trans h₁
  have h₇ := mul_le_mul_of_nonneg_left h₃ (pow_nonneg hδ₀ i)
  linarith

omit [IsProbabilityMeasure ν] hδ₁ hmono hprice in
/-- If a buyer accepts the first price, then the price can only fall slowly. -/
theorem pow_le_of_price_le (hw : w ∈ Icc 0 b) {e : ℝ} (he : 0 < e) (hx : 0 ≤ x)
    (hfirst : x + e < price w) {v : ℝ} (hv : v ∈ Icc 0 w) (haccept : price w ≤ accept v) {n : ℕ}
    (hn : price (ownState accept price w n) ≤ x) : δ ^ n ≤ 1 - e / b := by
  cases n with
  | zero => exact absurd hn (not_le.2 (by change x < price w; linarith))
  | succ n =>
    obtain ⟨h₁, h₂⟩ := h.buyer_accept w hw v hv _ haccept
    have h₃ := h₂ n
    rw [← ownState_succ] at h₃
    have hvx : 0 < v - x := by linarith
    have hvb : v - x ≤ b := by linarith [hv.2, hw.2]
    have hb : 0 < b := hvx.trans_le hvb
    have h₄ : δ ^ (n + 1) * (v - x) ≤ v - price w :=
      (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hδ₀ _)).trans h₃
    have h₅ : e / b * (v - x) ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      exact mul_le_mul_of_nonneg_left hvb he.le
    refine le_of_mul_le_mul_right ?_ hvx
    linarith

omit [IsProbabilityMeasure ν] hδ₀ hmono hprice in
/-- If the profit is positive, then somebody accepts the next price. -/
theorem exists_accept (hw : w ∈ Icc 0 b) (hpos : 0 < value w) :
    ∃ v ∈ Icc 0 w, price w ≤ accept v := by
  by_contra! hno
  have h₁ : nextState accept w (price w) = w :=
    le_antisymm (nextState_mem hw.1).2 (le_nextState ⟨hw.1, le_rfl⟩ (hno w ⟨hw.1, le_rfl⟩))
  have h₂ := h.value_eq hw
  rw [h₁, Ioc_self, measureReal_empty, mul_zero, zero_add] at h₂
  have h₃ := mul_pos (sub_pos.2 hδ₁) hpos
  linarith

/-- The value of all types is at most `b`. -/
private theorem integral_add_value_le (hw : w ∈ Icc 0 b) {u : ℝ} (hu : u ∈ Icc 0 w) :
    (∫ v in u..w, accept v ∂ν) + value u ≤ b := by
  have hb : 0 ≤ b := hw.1.trans hw.2
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  have hu' : u ∈ Icc 0 b := ⟨hu.1, hu.2.trans hw.2⟩
  have h₁ := h.value_le_integral_add hδ₀ hδ₁ hmono hprice hu' ⟨le_rfl, hu.1⟩
  have h₂ : value 0 = 0 := by
    have h₃ : nextState accept 0 (price 0) = 0 :=
      le_antisymm (nextState_mem le_rfl).2 (nextState_mem le_rfl).1
    have h₄ := h.value_eq h0
    rw [h₃, Ioc_self, measureReal_empty, mul_zero, zero_add] at h₄
    by_contra hne
    have h₅ : 0 < value 0 := lt_of_le_of_ne (h.value_nonneg h0) (Ne.symm hne)
    linarith [mul_pos (sub_pos.2 hδ₁) h₅]
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable (ν := ν) hmono h0 hu') (intervalIntegrable (ν := ν) hmono hu' hw)
  have h₄ : ∫ v in (0 : ℝ)..w, accept v ∂ν ≤ b := by
    rw [intervalIntegral.integral_of_le hw.1]
    refine (setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw.1).1
      (intervalIntegrable hmono h0 hw)) (integrable_const b) measurableSet_Ioc fun v hv =>
        (h.accept_le ⟨hv.1.le, hv.2.trans hw.2⟩).trans (hv.2.trans hw.2)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left hb measureReal_le_one
  linarith

end IsStationaryEquilibrium

/-- The numbers of dates for the proof. -/
private theorem exists_dates {δ g : ℝ} (hδ₁ : δ < 1) (hg₀ : 0 < g) (hg₁ : g ≤ 1)
    (hδ : 1 - δ ≤ g / 8) :
    (∃ m : ℕ, m ≠ 0 ∧ 1 ≤ m * √(1 - δ) ∧ 1 - δ ^ m ≤ 2 * √(1 - δ)) ∧
      ∃ i : ℕ, g / 16 ≤ 1 - δ ^ i ∧ 1 - g < δ ^ (3 * i) := by
  have hd : 0 < 1 - δ := sub_pos.2 hδ₁
  have hδ₀ : 0 ≤ δ := by linarith
  have hsq : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt hd.le
  have hs : 0 < √(1 - δ) := Real.sqrt_pos.2 hd
  have hs₁ : √(1 - δ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hbern (n : ℕ) : 1 - n * (1 - δ) ≤ δ ^ n := by
    have h₁ := one_add_mul_le_pow (a := δ - 1) (by linarith) n
    rw [add_sub_cancel] at h₁
    linarith
  constructor
  · have h₁ : 1 ≤ ⌈1 / √(1 - δ)⌉₊ * √(1 - δ) := (div_le_iff₀ hs).1 (Nat.le_ceil _)
    refine ⟨⌈1 / √(1 - δ)⌉₊, (Nat.ceil_pos.2 (by positivity)).ne', h₁, ?_⟩
    have h₂ := (Nat.ceil_lt_add_one (a := 1 / √(1 - δ)) (by positivity)).le
    have h₃ := mul_le_mul_of_nonneg_right h₂ hd.le
    have h₄ : (1 / √(1 - δ) + 1) * (1 - δ) = √(1 - δ) + √(1 - δ) ^ 2 := by
      nth_rewrite 2 [← hsq]
      field_simp
    have h₅ : √(1 - δ) ^ 2 ≤ √(1 - δ) := pow_le_of_le_one hs.le hs₁ two_ne_zero
    linarith [hbern ⌈1 / √(1 - δ)⌉₊]
  · refine ⟨⌊g / (4 * (1 - δ))⌋₊, ?_, ?_⟩
    · set i := ⌊g / (4 * (1 - δ))⌋₊
      have h₁ : g / (4 * (1 - δ)) ≤ i + 1 := (Nat.lt_floor_add_one _).le
      have h₂ : (i : ℝ) ≤ g / (4 * (1 - δ)) := Nat.floor_le (by positivity)
      have h₃ := (div_le_iff₀ (by positivity)).1 h₁
      have h₄ := (le_div_iff₀ (by positivity)).1 h₂
      have h₅ := one_add_mul_le_pow (a := 1 - δ) (by linarith) i
      have h₆ : δ ^ i * (1 + (1 - δ)) ^ i ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg hδ₀ (by linarith)) (by linarith [sq_nonneg (1 - δ)])
      have h₇ := mul_le_mul_of_nonneg_left h₅ (pow_nonneg hδ₀ i)
      have h₈ : g / 8 ≤ i * (1 - δ) := by linarith
      have h₉ : i * (1 - δ) ≤ 1 := by linarith
      have h₁₀ : δ ^ i ≤ 1 := pow_le_one₀ hδ₀ hδ₁.le
      nlinarith [mul_nonneg (sub_nonneg.2 h₁₀) (sub_nonneg.2 h₉)]
    · set i := ⌊g / (4 * (1 - δ))⌋₊
      have h₂ : (i : ℝ) ≤ g / (4 * (1 - δ)) := Nat.floor_le (by positivity)
      have h₄ := (le_div_iff₀ (by positivity)).1 h₂
      have h₅ := hbern (3 * i)
      push_cast at h₅
      linarith

/-- **The Coase conjecture.** Let `l` be the lowest value of the buyer. Let the discount factor be
close enough to one, and take any simple equilibrium with prices that are never negative. Then the
profit is at most `l + ε`, and the price is at most `l + ε` as long as higher values are possible.
In particular, this holds for the first price, with `w = b`. The bound for the discount factor only
depends on the law of the values.

Reference: Ausubel, Cramton & Deneckere (2002), Theorems 6 and 9, which refer to Gul, Sonnenschein
and Wilson (1986). -/
theorem coase_conjecture [IsProbabilityMeasure ν] [NullSingletonClass ν] {l : ℝ} (hl : 0 ≤ l)
    (hν : ∀ᵐ v ∂ν, v ∈ Icc l b) (hlow : ∀ t > l, 0 < ν (Iic t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ < 1, 0 ≤ δ₀ ∧ ∀ δ ∈ Ioo δ₀ 1, ∀ accept price value : ℝ → ℝ,
      IsStationaryEquilibrium ν b δ accept price value → MonotoneOn accept (Icc 0 b) →
        (∀ w ∈ Icc 0 b, 0 ≤ price w) →
          (∀ w ∈ Icc (l + ε) b, price w ≤ l + ε) ∧ ∀ w ∈ Icc 0 b, value w ≤ l + ε := by
  have hlb : l ≤ b := by
    obtain ⟨t, ht⟩ := hν.exists
    exact ht.1.trans ht.2
  let x := l + ε / 2
  have hx : 0 < x := by positivity
  -- Some types are below `x`, but not too close to zero.
  obtain ⟨y, hy₀, hy⟩ : ∃ y > 0, 0 < ν.real (Ioc y x) := by
    by_contra! hno
    have h₁ : ν (Ioc 0 x) = 0 := by
      have h₂ : Ioc 0 x ⊆ ⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) x := fun t ht => by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht.1
        exact mem_iUnion.2 ⟨n, hn, ht.2⟩
      refine measure_mono_null h₂ (measure_iUnion_null fun n => ?_)
      have h₃ := le_antisymm (hno (1 / ((n : ℝ) + 1)) (by positivity)) measureReal_nonneg
      exact (measureReal_eq_zero_iff).1 h₃
    have h₂ : ν (Iic x) = 0 := by
      refine measure_mono_null_ae ?_ h₁
      have h₃ : ∀ᵐ v ∂ν, v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton _)
      filter_upwards [hν, h₃] with v hv hne hvx
      exact ⟨lt_of_le_of_ne (hl.trans hv.1) hne.symm, hvx⟩
    exact (hlow x (by simp only [x]; linarith)).ne' h₂
  set c := ν.real (Ioc y x)
  rcases lt_or_ge b (l + ε) with hbε | hbε
  · -- All values are close to `l`.
    refine ⟨0, one_pos, le_rfl, fun δ hδ A σ V h hmono hprice =>
      ⟨fun w hw => absurd (hw.1.trans hw.2) hbε.not_ge, fun w hw => ?_⟩⟩
    have h₁ := h.integral_add_value_le hδ.1.le hδ.2 hmono hprice hw ⟨hw.1, le_rfl⟩
    rw [intervalIntegral.integral_same, zero_add] at h₁
    exact h₁.trans hbε.le
  have hb : 0 < b := by linarith
  let g := ε / 2 / b
  have hg₀ : 0 < g := by positivity
  have hg₁ : g ≤ 1 := (div_le_one hb).2 (by linarith)
  let C := 2 + b / x
  have hC : 0 < C := by positivity
  let κ := y * c * (g / 16) ^ 3 / (C ^ 3 * b)
  have hκ : 0 < κ := by positivity
  refine ⟨1 - min (g / 8) (κ ^ 2), by linarith [lt_min (by positivity : 0 < g / 8) (pow_pos hκ 2)],
    by linarith [min_le_left (g / 8) (κ ^ 2)], fun δ hδ A σ V h hmono hprice => ?_⟩
  have hδ₁ := hδ.2
  have hd : 0 < 1 - δ := sub_pos.2 hδ₁
  have hdg : 1 - δ ≤ g / 8 := by linarith [hδ.1, min_le_left (g / 8) (κ ^ 2)]
  have hδ₀ : 0 ≤ δ := by linarith
  have hroot : √(1 - δ) < κ :=
    (Real.sqrt_lt' hκ).2 (by linarith [hδ.1, min_le_right (g / 8) (κ ^ 2)])
  have hsq : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt hd.le
  have hs : 0 < √(1 - δ) := Real.sqrt_pos.2 hd
  have hfirst : ∀ w ∈ Icc (l + ε) b, σ w ≤ l + ε := by
    intro w hw
    by_contra! hgt
    have hw' : w ∈ Icc 0 b := ⟨by linarith [hw.1], hw.2⟩
    have hxw : x ≤ w := by
      have := hw.1
      simp only [x]
      linarith
    have hlower {z : ℝ} (hz : z ∈ Icc 0 b) (hxz : x ≤ z) : (1 - δ) * y * c ≤ V z :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (Ioc_subset_Ioc_right hxz))
        (mul_nonneg hd.le hy₀.le)).trans (h.mul_le_value hδ₀ hδ₁ hprice hz hy₀.le)
    have hpos : 0 < V w := (by positivity : 0 < (1 - δ) * y * c).trans_le (hlower hw' hxw)
    obtain ⟨v, hv, haccept⟩ := h.exists_accept hδ₁ hw' hpos
    obtain ⟨⟨m, hm, hm₁, hm₂⟩, i, hi₁, hi₂⟩ := exists_dates hδ₁ hg₀ hg₁ hdg
    -- The price stays above `x` for `3 * i` dates.
    have hhigh (j : ℕ) (hj : j < 3 * i) : x < σ (ownState A σ w j) := by
      by_contra! hle
      have h₁ := h.pow_le_of_price_le hδ₀ hw' (e := ε / 2) (by positivity) hx.le
        (by simp only [x]; linarith) hv haccept hle
      have h₂ := pow_le_pow_of_le_one hδ₀ hδ₁.le hj.le
      exact absurd (h₂.trans h₁) (not_le.2 hi₂)
    have hstate (k : ℕ) (hk : k ≤ 3 * i) : x ≤ ownState A σ w k := by
      induction k with
      | zero => exact hxw
      | succ k ih =>
        have hk' := ih (Nat.le_of_succ_le hk)
        have hmem := ownState_mem (accept := A) (price := σ) hw' k
        refine le_nextState ⟨hx.le, hk'⟩ ((h.accept_le ⟨hx.le, hk'.trans hmem.2⟩).trans_lt ?_)
        exact hhigh k hk
    let R : ℕ → ℝ := fun n => (∫ v in nextState A w x..ownState A σ w n, A v ∂ν) +
      V (nextState A w x)
    let η := 1 - δ ^ m * (1 - b / m / x)
    have hη : η ≤ C * √(1 - δ) := by
      have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
      have h₁ : b / m / x ≤ b / x * √(1 - δ) := by
        rw [div_div, mul_comm (m : ℝ), ← div_div, div_le_iff₀ hm']
        have h₂ := mul_le_mul_of_nonneg_left hm₁ (by positivity : 0 ≤ b / x)
        linarith
      have h₂ : δ ^ m * (b / m / x) ≤ b / m / x :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ hδ₀ hδ₁.le)
      simp only [η, C]
      linarith
    have hR (n : ℕ) (hn : n ≤ 3 * i) : V (ownState A σ w n) ≤ R n := by
      have hmem := ownState_mem (accept := A) (price := σ) hw' n
      exact h.value_le_integral_add hδ₀ hδ₁ hmono hprice hmem ⟨(nextState_mem hw'.1).1,
        nextState_le_ownState hmono hw' fun j hj => (hhigh j (hj.trans_le hn)).le⟩
    have hR₀ (n : ℕ) (hn : n ≤ 3 * i) : 0 ≤ R n :=
      (h.value_nonneg (ownState_mem hw' n)).trans (hR n hn)
    have hstep (n : ℕ) (hn : n + i ≤ 3 * i) : g / 16 * R (n + i) ≤ C * √(1 - δ) * R n := by
      have h₁ := h.mul_remaining_le hδ₀ hδ₁ hmono hprice hw' hx hm n i fun j hj =>
        hhigh j (hj.trans_le hn)
      exact (mul_le_mul_of_nonneg_right hi₁ (hR₀ _ hn)).trans
        (h₁.trans (mul_le_mul_of_nonneg_right hη (hR₀ n (by omega))))
    have hstart : R 0 ≤ b :=
      h.integral_add_value_le hδ₀ hδ₁ hmono hprice hw' (nextState_mem hw'.1)
    have h₁ := hstep 0 (by omega)
    have h₂ := hstep (0 + i) (by omega)
    have h₃ := hstep (0 + i + i) (by omega)
    have hend : 0 + i + i + i = 3 * i := by omega
    rw [hend] at h₃
    have hq : 0 ≤ g / 16 := by positivity
    have hq' : 0 ≤ C * √(1 - δ) := by positivity
    have h₄ : (g / 16) ^ 3 * R (3 * i) ≤ (C * √(1 - δ)) ^ 3 * b := by
      calc (g / 16) ^ 3 * R (3 * i) = (g / 16) ^ 2 * (g / 16 * R (3 * i)) := by ring
        _ ≤ (g / 16) ^ 2 * (C * √(1 - δ) * R (0 + i + i)) :=
          mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = g / 16 * (C * √(1 - δ)) * (g / 16 * R (0 + i + i)) := by ring
        _ ≤ g / 16 * (C * √(1 - δ)) * (C * √(1 - δ) * R (0 + i)) :=
          mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = (C * √(1 - δ)) ^ 2 * (g / 16 * R (0 + i)) := by ring
        _ ≤ (C * √(1 - δ)) ^ 2 * (C * √(1 - δ) * R 0) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = (C * √(1 - δ)) ^ 3 * R 0 := by ring
        _ ≤ (C * √(1 - δ)) ^ 3 * b := mul_le_mul_of_nonneg_left hstart (by positivity)
    have h₅ := (hlower (ownState_mem hw' (3 * i)) (hstate _ le_rfl)).trans (hR _ le_rfl)
    have h₆ : (g / 16) ^ 3 * ((1 - δ) * y * c) ≤ (C * √(1 - δ)) ^ 3 * b :=
      (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans h₄
    have h₇ : κ * (C ^ 3 * b) = y * c * (g / 16) ^ 3 := by
      simp only [κ]
      field_simp
    have h₈ : √(1 - δ) ^ 2 * (κ * (C ^ 3 * b)) ≤ √(1 - δ) ^ 2 * (√(1 - δ) * (C ^ 3 * b)) := by
      rw [h₇, hsq]
      refine le_trans (le_of_eq (by ring)) (h₆.trans (le_of_eq ?_))
      rw [mul_pow, pow_succ (√(1 - δ)) 2, hsq]
      ring
    have h₉ := le_of_mul_le_mul_right (le_of_mul_le_mul_left h₈ (by positivity)) (by positivity)
    exact h₉.not_gt hroot
  refine ⟨hfirst, fun w hw => ?_⟩
  refine le_of_tendsto (h.seller_eq w hw).tendsto_sum_nat (Filter.Eventually.of_forall fun n => ?_)
  have h₁ : ∑ k ∈ Finset.range n, δ ^ k * (σ (ownState A σ w k) *
      ν.real (Ioc (ownState A σ w (k + 1)) (ownState A σ w k))) ≤
        (l + ε) * ν.real (Ioc (ownState A σ w n) w) := by
    induction n with
    | zero => simp [ownState]
    | succ n ih =>
      have hmem := ownState_mem (accept := A) (price := σ) hw n
      have hle := ownState_succ_le (accept := A) (price := σ) hw n
      have h₂ : ν.real (Ioc (ownState A σ w (n + 1)) w) =
          ν.real (Ioc (ownState A σ w (n + 1)) (ownState A σ w n)) +
            ν.real (Ioc (ownState A σ w n) w) := by
        rw [← Ioc_union_Ioc_eq_Ioc hle (ownState_le hw n),
          measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
      have h₃ : σ (ownState A σ w n) * ν.real (Ioc (ownState A σ w (n + 1)) (ownState A σ w n)) ≤
          (l + ε) * ν.real (Ioc (ownState A σ w (n + 1)) (ownState A σ w n)) := by
        rcases hle.eq_or_lt with h₄ | h₄
        · rw [h₄, Ioc_self, measureReal_empty, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
          rcases le_or_gt (l + ε) (ownState A σ w n) with h₅ | h₅
          · exact hfirst _ ⟨h₅, hmem.2⟩
          · by_contra! h₆
            exact h₄.not_ge (le_nextState ⟨hmem.1, le_rfl⟩
              ((h.accept_le hmem).trans_lt (h₅.trans h₆)))
      have h₄ : δ ^ n * (σ (ownState A σ w n) *
          ν.real (Ioc (ownState A σ w (n + 1)) (ownState A σ w n))) ≤
            σ (ownState A σ w n) * ν.real (Ioc (ownState A σ w (n + 1)) (ownState A σ w n)) :=
        mul_le_of_le_one_left (mul_nonneg (hprice _ hmem) measureReal_nonneg)
          (pow_le_one₀ hδ₀ hδ₁.le)
      rw [Finset.sum_range_succ, h₂]
      linarith
  exact h₁.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)

end

end GameTheoryLib
