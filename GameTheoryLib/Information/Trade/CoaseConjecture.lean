module

public import GameTheoryLib.Information.Trade.CoaseBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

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

variable {ν : Measure ℝ} {b δ : ℝ} {accept price value : ℝ → ℝ}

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
