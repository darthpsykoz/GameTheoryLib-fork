module

public import GameTheoryLib.Information.Trade.RepeatedOffers
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A seller who sells at once

The value of the buyer is uniform on `[l, b]` with `0 < l < b ≤ 2 * l`. So the buyer always values
the good at `l` or more. The seller names a new price at each date.

There is a simple equilibrium in which the seller names the price `l`, and the buyer accepts at once
(`isStationaryEquilibrium`). This holds for each discount factor `δ < 1`, not only in the limit.

## References

* `[ACD02]`, §3.1.1, the case of a gap
-/

namespace GameTheoryLib.Examples.KnownGain

@[expose] public section

open MeasureTheory Set

/-- The uniform law on `[l, b]`. -/
noncomputable def law (l b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (b - l)) • volume.restrict (Icc l b)

/-- The highest price that a buyer with the value `v` accepts. The next price is at most `l`. -/
noncomputable def accept (l δ v : ℝ) : ℝ :=
  (1 - δ) * v + δ * min v l

/-- The next price if the value is at most `w`. -/
noncomputable def price (l w : ℝ) : ℝ :=
  min w l

/-- The discounted profit if the value is at most `w`. -/
noncomputable def profit (l b w : ℝ) : ℝ :=
  l * max (w - l) 0 / (b - l)

variable {l b δ w p v : ℝ}

theorem law_real_Ioc (hlb : l < b) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ b) :
    (law l b).real (Ioc x y) = (max (y - l) 0 - max (x - l) 0) / (b - l) := by
  have hd : 0 < b - l := sub_pos.2 hlb
  have h₁ : volume (Ioc x y ∩ Icc l b) = ENNReal.ofReal (max (y - l) 0 - max (x - l) 0) := by
    rcases le_total y l with h | h
    · have h₂ : volume (Ioc x y ∩ Icc l b) ≤ volume {l} :=
        measure_mono fun t ht => le_antisymm (ht.1.2.trans h) ht.2.1
      rw [Real.volume_singleton] at h₂
      rw [le_antisymm h₂ zero_le, max_eq_right (by linarith), max_eq_right (by linarith), sub_zero,
        ENNReal.ofReal_zero]
    · rw [max_eq_left (sub_nonneg.2 h)]
      rcases le_total x l with hx | hx
      · have h₂ : volume (Ioc x y ∩ Icc l b) = volume (Icc l y) := by
          refine le_antisymm (measure_mono fun t ht => ⟨ht.2.1, ht.1.2⟩) ?_
          rw [← measure_congr Ioc_ae_eq_Icc]
          exact measure_mono fun t ht => ⟨⟨hx.trans_lt ht.1, ht.2⟩, ht.1.le, ht.2.trans hy⟩
        rw [h₂, Real.volume_Icc, max_eq_right (sub_nonpos.2 hx), sub_zero]
      · have h₂ : Ioc x y ∩ Icc l b = Ioc x y :=
          inter_eq_left.2 fun t ht => ⟨hx.trans ht.1.le, ht.2.trans hy⟩
        rw [h₂, Real.volume_Ioc, max_eq_left (sub_nonneg.2 hx)]
        congr 1
        ring
  have h₂ : max (x - l) 0 ≤ max (y - l) 0 := max_le_max (by linarith) le_rfl
  rw [law, measureReal_def, smul_apply, Measure.restrict_apply measurableSet_Ioc, h₁,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 h₂))]
  ring

private theorem accept_mono (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) : Monotone (accept l δ) := fun _ _ h =>
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.2 hδ₁))
    (mul_le_mul_of_nonneg_left (min_le_min_right l h) hδ₀)

/-- Let the price make a buyer with the value `z` indifferent. Then `z` is the next state. -/
private theorem nextState_accept (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hw : 0 ≤ w) {z : ℝ} (hz : 0 ≤ z) :
    nextState (accept l δ) w (accept l δ z) = min w z := by
  refine le_antisymm (csSup_le ⟨0, mem_insert _ _⟩ ?_) (le_of_forall_lt fun t ht => ?_)
  · rintro v (rfl | hv)
    · exact le_min hw hz
    · refine le_min hv.1.2 (le_of_not_gt fun h => ?_)
      exact hv.2.not_ge (accept_mono hδ₀ hδ₁.le h.le)
  · obtain ⟨u, htu, hu⟩ := exists_between ht
    rcases lt_or_ge u 0 with h₀ | h₀
    · exact (htu.trans h₀).trans_le (nextState_mem hw).1
    · refine htu.trans_le (le_nextState ⟨h₀, (hu.trans_le (min_le_left _ _)).le⟩ ?_)
      exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (sub_pos.2 hδ₁))
        (mul_le_mul_of_nonneg_left (min_le_min_right l (hu.trans_le (min_le_right _ _)).le) hδ₀)

/-- Each price of at least zero makes some value indifferent. -/
private theorem exists_accept_eq (hl : 0 ≤ l) (hδ₁ : δ < 1) (hp : 0 ≤ p) :
    ∃ z, 0 ≤ z ∧ accept l δ z = p := by
  have hd : 0 < 1 - δ := sub_pos.2 hδ₁
  rcases le_total p l with h | h
  · refine ⟨p, hp, ?_⟩
    rw [accept, min_eq_left h]
    ring
  · have h₁ : l ≤ (p - δ * l) / (1 - δ) := by
      rw [le_div_iff₀ hd]
      linarith
    refine ⟨(p - δ * l) / (1 - δ), hl.trans h₁, ?_⟩
    rw [accept, min_eq_right h₁]
    field_simp
    ring

private theorem nextState_of_neg (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hp : p < 0) : nextState (accept l δ) w p = 0 := by
  refine le_antisymm (csSup_le ⟨0, mem_insert _ _⟩ ?_) (nextState_mem hw).1
  rintro v (rfl | hv)
  · exact le_rfl
  · refine absurd hv.2 (not_lt.2 (hp.le.trans ?_))
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hδ₁.le) hv.1.1) (mul_nonneg hδ₀ (le_min hv.1.1 hl))

/-- After the own price, no type with a positive probability is left. -/
theorem ownState_succ_eq (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hl : 0 ≤ l) (hw : 0 ≤ w) (n : ℕ) :
    ownState (accept l δ) (price l) w (n + 1) = min w l := by
  have hown {z : ℝ} : price l z = accept l δ (min z l) := by
    rw [price, accept, min_eq_left (min_le_right z l)]
    ring
  induction n with
  | zero =>
    change nextState (accept l δ) w (price l w) = _
    rw [hown, nextState_accept hδ₀ hδ₁ hw (le_min hw hl), min_eq_right (min_le_left _ _)]
  | succ n ih =>
    have h₀ : 0 ≤ min w l := le_min hw hl
    rw [ownState, ih, hown, nextState_accept hδ₀ hδ₁ h₀ (le_min h₀ hl),
      min_eq_left (min_le_right w l), min_self]

private theorem price_ownState (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hl : 0 ≤ l) (hw : 0 ≤ w) (n : ℕ) :
    price l (ownState (accept l δ) (price l) w n) = min w l := by
  cases n with
  | zero => rfl
  | succ n => rw [ownState_succ_eq hδ₀ hδ₁ hl hw, price, min_assoc, min_self]

/-- No single price is better. -/
private theorem step_le (hl : 0 < l) (hlb : l < b) (hbl : b ≤ 2 * l) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hw : w ∈ Icc 0 b) (p : ℝ) :
    p * (law l b).real (Ioc (nextState (accept l δ) w p) w) +
      δ * profit l b (nextState (accept l δ) w p) ≤ profit l b w := by
  have hd : 0 < b - l := sub_pos.2 hlb
  have hmem := nextState_mem (accept := accept l δ) (p := p) hw.1
  rw [law_real_Ioc hlb hmem.2 hw.2]
  have key {z : ℝ} (hzw : z ≤ w) (hp : z < w → p ≤ (1 - δ) * z + δ * min z l) :
      p * (max (w - l) 0 - max (z - l) 0) + δ * (l * max (z - l) 0) ≤ l * max (w - l) 0 := by
    rcases hzw.eq_or_lt with rfl | hlt
    · rw [sub_self, mul_zero, zero_add]
      exact mul_le_of_le_one_left (mul_nonneg hl.le (le_max_right _ _)) hδ₁.le
    have hp' := hp hlt
    rcases le_total w l with h₁ | h₁
    · rw [max_eq_right (sub_nonpos.2 h₁), max_eq_right (sub_nonpos.2 (hzw.trans h₁))]
      simp
    · rw [max_eq_left (sub_nonneg.2 h₁)]
      rcases le_total z l with h₂ | h₂
      · rw [max_eq_right (sub_nonpos.2 h₂)]
        rw [min_eq_left h₂] at hp'
        have h₃ := mul_le_mul_of_nonneg_right (show p ≤ l by linarith) (sub_nonneg.2 h₁)
        linarith
      · rw [max_eq_left (sub_nonneg.2 h₂)]
        rw [min_eq_right h₂] at hp'
        have h₃ := mul_le_mul_of_nonneg_right hp' (sub_nonneg.2 hzw)
        have h₄ : 0 ≤ (1 - δ) * ((z - l) * (z + l - w)) :=
          mul_nonneg (sub_nonneg.2 hδ₁.le) (mul_nonneg (sub_nonneg.2 h₂)
            (by linarith [hw.2]))
        linarith
  have h₁ := key hmem.2 fun hlt => by
    rcases lt_or_ge p 0 with h₀ | h₀
    · rw [nextState_of_neg hδ₀ hδ₁ hl.le hw.1 h₀, min_eq_left hl.le]
      simpa using h₀.le
    · obtain ⟨z, hz, rfl⟩ := exists_accept_eq hl.le hδ₁ h₀
      rw [nextState_accept hδ₀ hδ₁ hw.1 hz] at hlt ⊢
      rw [min_eq_right (le_of_not_ge fun h => hlt.ne (min_eq_left h))]
      exact le_rfl
  unfold profit
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right h₁ hd.le

/-- **The seller sells at once for the lowest value.** For each discount factor below one, there is
a simple equilibrium with the price `l`, and each type of the buyer accepts this price.

Reference: Ausubel, Cramton & Deneckere (2002), §3.1.1, for the general case of a gap. -/
theorem isStationaryEquilibrium (hl : 0 < l) (hlb : l < b) (hbl : b ≤ 2 * l) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) :
    IsStationaryEquilibrium (law l b) b δ (accept l δ) (price l) (profit l b) where
  seller_le w hw q n := by
    have hd : 0 < b - l := sub_pos.2 hlb
    refine sum_le_of_forall_nextState hδ₀ (fun w _ => ?_)
      (fun w hw p => step_le hl hlb hbl hδ₀ hδ₁ hw p) hw q n
    unfold profit
    positivity
  seller_eq w hw := by
    have h₁ (k : ℕ) (hk : k ≠ 0) : δ ^ k * (price l (ownState (accept l δ) (price l) w k) *
        (law l b).real (Ioc (ownState (accept l δ) (price l) w (k + 1))
          (ownState (accept l δ) (price l) w k))) = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Nat.succ_eq_add_one, ownState_succ_eq hδ₀ hδ₁ hl.le hw.1,
        ownState_succ_eq hδ₀ hδ₁ hl.le hw.1, Ioc_self, measureReal_empty, mul_zero, mul_zero]
    convert hasSum_single 0 h₁ using 1
    rw [ownState_succ_eq hδ₀ hδ₁ hl.le hw.1]
    change _ = δ ^ 0 * (min w l * (law l b).real (Ioc (min w l) w))
    rw [law_real_Ioc hlb (min_le_left _ _) hw.2, max_eq_right (sub_nonpos.2 (min_le_right w l)),
      profit]
    rcases le_total w l with h | h
    · rw [max_eq_right (sub_nonpos.2 h)]
      simp
    · rw [min_eq_right h]
      ring
  buyer_accept w hw v hv p hp := by
    have hp' : p ≤ (1 - δ) * v + δ * min v l := hp
    have h₁ : δ * min v l ≤ δ * v := mul_le_mul_of_nonneg_left (min_le_left _ _) hδ₀
    refine ⟨by linarith, fun n => ?_⟩
    have hz := nextState_mem (accept := accept l δ) (p := p) hw.1
    rw [price_ownState hδ₀ hδ₁ hl.le hz.1]
    have hpow : δ ^ (n + 1) ≤ δ := pow_le_of_le_one hδ₀ hδ₁.le (Nat.succ_ne_zero n)
    have hpow₀ : 0 ≤ δ ^ (n + 1) := pow_nonneg hδ₀ _
    rcases lt_or_ge p 0 with h₀ | h₀
    · rw [nextState_of_neg hδ₀ hδ₁ hl.le hw.1 h₀, min_eq_left hl.le, sub_zero]
      linarith [mul_le_of_le_one_left hv.1 (hpow.trans hδ₁.le)]
    · obtain ⟨z, hz₀, rfl⟩ := exists_accept_eq hl.le hδ₁ h₀
      rw [nextState_accept hδ₀ hδ₁ hw.1 hz₀]
      have hzv : z ≤ v := le_of_not_gt fun h => by
        have h₂ := mul_lt_mul_of_pos_left h (sub_pos.2 hδ₁)
        have h₃ := mul_le_mul_of_nonneg_left (min_le_min_right l h.le) hδ₀
        rw [accept] at hp'
        linarith
      rw [min_eq_right (hzv.trans hv.2)]
      have h₂ : 0 ≤ v - min z l := by linarith [min_le_left z l]
      have h₃ := mul_le_mul_of_nonneg_right hpow h₂
      have h₄ := mul_le_mul_of_nonneg_left hzv (sub_nonneg.2 hδ₁.le)
      rw [accept]
      linarith
  buyer_wait w hw v hv p hp := by
    have hp' : (1 - δ) * v + δ * min v l < p := hp
    rcases le_total v l with h | h
    · rw [min_eq_left h] at hp'
      exact .inl (by linarith)
    · refine .inr ⟨0, ?_⟩
      have hz := nextState_mem (accept := accept l δ) (p := p) hw.1
      rw [price_ownState hδ₀ hδ₁ hl.le hz.1, zero_add, pow_one]
      rw [min_eq_right h] at hp'
      have h₁ := mul_le_mul_of_nonneg_left (min_le_right (nextState (accept l δ) w p) l) hδ₀
      linarith

/-- The first price is `l`. -/
theorem price_eq (hlb : l < b) : price l b = l :=
  min_eq_right hlb.le

/-- The seller gets `l`. -/
theorem profit_eq (hlb : l < b) : profit l b b = l := by
  have h := sub_pos.2 hlb
  rw [profit, max_eq_left h.le, mul_div_cancel_right₀ _ h.ne']

/-- Each value of at least `l` accepts the price `l`. -/
theorem le_accept (hδ₁ : δ < 1) (hv : l ≤ v) : l ≤ accept l δ v := by
  rw [accept, min_eq_right hv]
  linarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hδ₁.le)]

end

end GameTheoryLib.Examples.KnownGain
