module

public import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Switching

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two players learn to share

Two players share the amount `v`. Each player asks for a part. The demands `a` and `b` are feasible
if they are not negative, at most `m₁` and `m₂`, and `a + b ≤ v`. Then the players get `u₁ a` and
`u₂ b`. If the demands are not feasible, then both get nothing. The players use fictitious play:
each one plays a best response to the past demands of the other.

Let the first demands be `a` and `b`. Then each player only asks for the first own demand or for
the rest that the first demand of the other leaves. So only two efficient agreements are possible,
`(a, v - a)` and `(v - b, b)`. In the end, the players always play the one with the larger product
of the payoffs, if the products are different. This is one step towards the
Nash solution. But the other agreements do not play a role, so the result depends on the first
demands. If both products are equal, then the players can fail to agree forever.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §5.6.2,
Theorem 156. The end of this theorem is not correct as printed.
-/

namespace GameTheoryLib.SharingGame

public section

open Finset StrategicGame TwoPlayerGame

/-- The own demand `a` and the demand `b` of the other are feasible for the limits `m` and `m'` and
the total amount `v`. -/
@[expose] def IsFeasible (m m' v a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a ≤ m ∧ b ≤ m' ∧ a + b ≤ v

open Classical in
/-- The payoff of the own demand `a` against `b`. It is zero if the demands are not feasible. -/
@[expose] noncomputable def share (u : ℝ → ℝ) (m m' v a b : ℝ) : ℝ :=
  if IsFeasible m m' v a b then u a else 0

/-- The game in which each of two players asks for a part of `v`. -/
@[expose] noncomputable def game (u₁ u₂ : ℝ → ℝ) (m₁ m₂ v : ℝ) : TwoPlayerGame ℝ ℝ ℝ where
  payoff₁ a b := share u₁ m₁ m₂ v a b
  payoff₂ a b := share u₂ m₂ m₁ v b a

variable {u u₁ u₂ : ℝ → ℝ} {m m' m₁ m₂ v a b : ℝ}

/-! ### Best responses -/

/-- The assumptions on the first demands: `a` and `b` are feasible, and each player may ask for the
rest that the other one leaves. The payoff rises strictly with the own share. -/
structure IsStart (u : ℝ → ℝ) (m m' v a b : ℝ) : Prop where
  strictMonoOn : StrictMonoOn u (Set.Ici 0)
  zero : u 0 = 0
  nonneg : 0 ≤ a
  nonneg' : 0 ≤ b
  add_le : a + b ≤ v
  lt : b < v
  rest_le : v - b ≤ m
  rest_le' : v - a ≤ m'

namespace IsStart

/-- The number of rounds before `t` in which the demand was `b`. -/
private noncomputable def count (y : ℕ → ℝ) (b : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ range t, if y k = b then (1 : ℝ) else 0

private theorem count_succ (y : ℕ → ℝ) (b : ℝ) (t : ℕ) :
    count y b (t + 1) = count y b t + if y t = b then (1 : ℝ) else 0 :=
  sum_range_succ _ _

private theorem count_one {y : ℕ → ℝ} {b : ℝ} (h : y 0 = b) : count y b 1 = 1 := by
  rw [count, sum_range_one, ite_eq_left h]

variable (h : IsStart u m m' v a b) {y : ℕ → ℝ} {t : ℕ}
include h

private theorem rest_pos : 0 < u (v - b) := by
  have := h.strictMonoOn Set.self_mem_Ici (Set.mem_Ici.2 (sub_pos.2 h.lt).le) (sub_pos.2 h.lt)
  rwa [h.zero] at this

private theorem le_rest : u a ≤ u (v - b) :=
  h.strictMonoOn.monotoneOn (Set.mem_Ici.2 h.nonneg) (Set.mem_Ici.2 (sub_pos.2 h.lt).le)
    (by linarith [h.add_le])

private theorem apply_nonneg : 0 ≤ u a :=
  h.zero ▸ h.strictMonoOn.monotoneOn Set.self_mem_Ici (Set.mem_Ici.2 h.nonneg) h.nonneg

private theorem share_start {z : ℝ} (hz : z = b ∨ z = v - a) : share u m m' v a z = u a := by
  have h₁ := h.add_le
  have h₂ := h.rest_le
  have h₃ := h.rest_le'
  have h₄ := h.nonneg
  have h₅ := h.nonneg'
  refine ite_eq_left ?_
  rcases hz with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem share_rest {z : ℝ} (hz : z = b ∨ z = v - a) :
    share u m m' v (v - b) z = (if z = b then (1 : ℝ) else 0) * u (v - b) := by
  have h₁ := h.add_le
  have h₂ := h.rest_le
  have h₃ := h.rest_le'
  have h₄ := h.nonneg
  have h₅ := h.nonneg'
  by_cases hb : z = b
  · subst hb
    rw [ite_eq_left rfl, one_mul]
    refine ite_eq_left ?_
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [ite_eq_right hb, zero_mul]
    obtain rfl := hz.resolve_left hb
    refine ite_eq_right fun hf => hb ?_
    linarith [hf.2.2.2.2]

private theorem sum_start (hy : ∀ k < t, y k = b ∨ y k = v - a) :
    ∑ k ∈ range t, share u m m' v a (y k) = t * u a := by
  rw [sum_congr rfl fun k hk => h.share_start (hy k (mem_range.1 hk)), sum_const, card_range,
    nsmul_eq_mul]

private theorem sum_rest (hy : ∀ k < t, y k = b ∨ y k = v - a) :
    ∑ k ∈ range t, share u m m' v (v - b) (y k) = count y b t * u (v - b) := by
  rw [sum_congr rfl fun k hk => h.share_rest (hy k (mem_range.1 hk)), ← sum_mul, count]

omit h in
private theorem one_le_count (h₀ : y 0 = b) (ht : 0 < t) : 1 ≤ count y b t := by
  have := single_le_sum (f := fun k => if y k = b then (1 : ℝ) else 0)
    (fun k _ => by split_ifs <;> norm_num) (mem_range.2 ht)
  exact (ite_eq_left h₀).ge.trans this

/-- All other demands are worse than the first own demand or than the rest. -/
private theorem sum_lt (h₀ : y 0 = b) (ht : 0 < t) (hy : ∀ k < t, y k = b ∨ y k = v - a) {c : ℝ}
    (h₁ : c ≠ a) (h₂ : c ≠ v - b) : ∑ k ∈ range t, share u m m' v c (y k) <
      max (∑ k ∈ range t, share u m m' v a (y k))
        (∑ k ∈ range t, share u m m' v (v - b) (y k)) := by
  have hc := one_le_count h₀ ht
  have hpos := h.rest_pos
  have hT : (0 : ℝ) < t := by exact_mod_cast ht
  rw [h.sum_start hy, h.sum_rest hy]
  by_cases hf : 0 ≤ c ∧ c ≤ v - b
  · obtain ⟨hc₀, hc₁⟩ := hf
    rcases lt_or_gt_of_ne h₁ with hlt | hgt
    · refine lt_max_of_lt_left ?_
      have hu := h.strictMonoOn (Set.mem_Ici.2 hc₀) (Set.mem_Ici.2 h.nonneg) hlt
      have h₀' : 0 ≤ u c := h.zero ▸
        h.strictMonoOn.monotoneOn Set.self_mem_Ici (Set.mem_Ici.2 hc₀) hc₀
      calc ∑ k ∈ range t, share u m m' v c (y k) ≤ ∑ k ∈ range t, u c :=
            sum_le_sum fun k _ => by unfold share; split_ifs <;> [exact le_rfl; exact h₀']
        _ = t * u c := by rw [sum_const, card_range, nsmul_eq_mul]
        _ < t * u a := mul_lt_mul_of_pos_left hu hT
    · refine lt_max_of_lt_right ?_
      have hu := h.strictMonoOn (Set.mem_Ici.2 hc₀) (Set.mem_Ici.2 (sub_pos.2 h.lt).le)
        (lt_of_le_of_ne hc₁ h₂)
      have h₀' : 0 ≤ u c := h.zero ▸
        h.strictMonoOn.monotoneOn Set.self_mem_Ici (Set.mem_Ici.2 hc₀) hc₀
      calc ∑ k ∈ range t, share u m m' v c (y k)
          ≤ ∑ k ∈ range t, (if y k = b then (1 : ℝ) else 0) * u c := by
            refine sum_le_sum fun k hk => ?_
            by_cases hb : y k = b
            · rw [ite_eq_left hb, one_mul]
              unfold share; split_ifs <;> [exact le_rfl; exact h₀']
            · rw [ite_eq_right hb, zero_mul]
              refine (ite_eq_right fun hf => ?_).le
              have := hf.2.2.2.2
              rw [(hy k (mem_range.1 hk)).resolve_left hb] at this
              linarith
        _ = count y b t * u c := by rw [← sum_mul, count]
        _ < count y b t * u (v - b) := mul_lt_mul_of_pos_left hu (by linarith)
  · refine lt_max_of_lt_right ?_
    calc ∑ k ∈ range t, share u m m' v c (y k) ≤ ∑ k ∈ range t, 0 := by
          refine sum_le_sum fun k hk => (ite_eq_right fun hf' => hf ⟨hf'.1, ?_⟩).le
          have h₃ := hf'.2.2.2.2
          have h₄ := h.add_le
          rcases hy k (mem_range.1 hk) with h₅ | h₅ <;> rw [h₅] at h₃ <;> linarith
      _ = 0 := sum_const_zero
      _ < _ := by positivity

/-- The sum of the payoffs of the best of the two demands is the largest one. -/
private theorem sum_le_of_best (h₀ : y 0 = b) (ht : 0 < t) (hy : ∀ k < t, y k = b ∨ y k = v - a)
    {c : ℝ} (hc : (c = a ∧ count y b t * u (v - b) ≤ t * u a) ∨
      (c = v - b ∧ t * u a ≤ count y b t * u (v - b))) (d : ℝ) :
    ∑ k ∈ range t, share u m m' v d (y k) ≤ ∑ k ∈ range t, share u m m' v c (y k) := by
  have key : ∑ k ∈ range t, share u m m' v d (y k) ≤ max (t * u a) (count y b t * u (v - b)) := by
    rw [← h.sum_start hy, ← h.sum_rest hy]
    by_cases h₁ : d = a
    · exact h₁ ▸ le_max_left _ _
    by_cases h₂ : d = v - b
    · exact h₂ ▸ le_max_right _ _
    · exact (h.sum_lt h₀ ht hy h₁ h₂).le
  rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · rwa [max_eq_left hc, ← h.sum_start hy] at key
  · rwa [max_eq_right hc, ← h.sum_rest hy] at key

/-- A best demand is the first own demand or the rest, and it is the better one of these two. -/
private theorem best (h₀ : y 0 = b) (ht : 0 < t) (hy : ∀ k < t, y k = b ∨ y k = v - a) {c : ℝ}
    (hc : ∀ d, ∑ k ∈ range t, share u m m' v d (y k) ≤ ∑ k ∈ range t, share u m m' v c (y k)) :
    (c = a ∧ count y b t * u (v - b) ≤ t * u a) ∨
      (c = v - b ∧ t * u a ≤ count y b t * u (v - b)) := by
  have h₁ := hc a
  have h₂ := hc (v - b)
  by_cases ha : c = a
  · rw [ha, h.sum_start hy, h.sum_rest hy] at h₂
    exact .inl ⟨ha, h₂⟩
  by_cases hb : c = v - b
  · rw [hb, h.sum_start hy, h.sum_rest hy] at h₁
    exact .inr ⟨hb, h₁⟩
  · exact absurd (h.sum_lt h₀ ht hy ha hb) (max_le h₁ h₂).not_gt

end IsStart

/-! ### The rule of the two counts -/

/-- Two counts `p` and `q` start with the same value. If the thresholds are different, then in the
end `p` always grows and `q` stays. -/
private theorem exists_forall_grow {x y l n : ℝ} (hx : 0 < x) (hy : 0 < y) (hn : 0 ≤ n)
    (hl : l ≤ x) (hlt : x * n < l * y) {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {p q : ℕ → ℝ} (hpq : p 1 = q 1)
    (hp : ∀ t ≥ 1, p (t + 1) = p t + if P t then (1 : ℝ) else 0)
    (hq : ∀ t ≥ 1, q (t + 1) = q t + if Q t then (1 : ℝ) else 0)
    (hP : ∀ t ≥ 1, if P t then q t * x ≤ t * l else t * l ≤ q t * x)
    (hQ : ∀ t ≥ 1, if Q t then p t * y ≤ t * n else t * n ≤ p t * y) :
    ∃ T, ∀ t ≥ T, P t ∧ ¬Q t := by
  -- In this region, the first count grows and the second one stays.
  let R (t : ℕ) : Prop := t * n < p t * y ∧ q t * x < t * l
  have hl₀ : 0 < l := by
    by_contra! h
    nlinarith [mul_nonneg hx.le hn]
  have hny : n < y := by nlinarith
  have hR {t : ℕ} (ht : 1 ≤ t) (h : R t) : P t ∧ ¬Q t := by
    refine ⟨by_contra fun h' => ?_, fun h' => ?_⟩
    · have := hP t ht
      rw [ite_eq_right h'] at this
      exact this.not_gt h.2
    · have := hQ t ht
      rw [ite_eq_left h'] at this
      exact this.not_gt h.1
  have hstep {t : ℕ} (ht : 1 ≤ t) (h : R t) : R (t + 1) := by
    obtain ⟨h₁, h₂⟩ := hR ht h
    constructor
    · rw [hp t ht, ite_eq_left h₁]
      push_cast
      linarith [h.1]
    · rw [hq t ht, ite_eq_right h₂]
      push_cast
      linarith [h.2]
  by_cases hex : ∃ T ≥ 1, R T
  · obtain ⟨T, hT, h⟩ := hex
    have (t : ℕ) (ht : T ≤ t) : R t := by
      induction t, ht using Nat.le_induction with
      | base => exact h
      | succ t ht ih => exact hstep (hT.trans ht) ih
    exact ⟨T, fun t ht => hR (hT.trans ht) (this t ht)⟩
  · exfalso
    push Not at hex
    -- Outside of the region, both counts are the same.
    have heq (t : ℕ) (ht : 1 ≤ t) : p t = q t := by
      induction t, ht using Nat.le_induction with
      | base => exact hpq
      | succ t ht ih =>
        have h₀ := hex t ht
        have h₁ := hex (t + 1) (by omega)
        have h₂ := hP t ht
        have h₃ := hQ t ht
        simp only [R, not_and, not_lt] at h₀ h₁
        have ht₀ : (0 : ℝ) < t := by exact_mod_cast ht
        rw [hp t ht, hq t ht, ih]
        by_cases hPt : P t <;> by_cases hQt : Q t
        · simp only [hPt, hQt]
        · rw [ite_eq_left hPt] at h₂
          rw [ite_eq_right hQt, ih] at h₃
          rw [hp t ht, hq t ht, ih, ite_eq_left hPt, ite_eq_right hQt] at h₁
          push_cast at h₁
          have := h₁ (by linarith)
          linarith
        · rw [ite_eq_right hPt] at h₂
          rw [ite_eq_left hQt, ih] at h₃
          have h₄ := mul_le_mul_of_nonneg_right h₂ hy.le
          have h₅ := mul_le_mul_of_nonneg_right h₃ hx.le
          have h₆ := mul_lt_mul_of_pos_left hlt ht₀
          linarith
        · simp only [hPt, hQt]
    have hd : 0 < l * y - x * n := sub_pos.2 hlt
    obtain ⟨T, hT⟩ := exists_nat_gt (x * y / (l * y - x * n))
    rw [div_lt_iff₀ hd] at hT
    have hbig (t : ℕ) (ht : T ≤ t) : x * y < t * (l * y - x * n) :=
      hT.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hd.le)
    have hT₁ : 1 ≤ T := by
      by_contra h
      obtain rfl : T = 0 := by omega
      have := mul_pos hx hy
      simp only [Nat.cast_zero, zero_mul] at hT
      linarith
    by_cases hlow : ∃ t₀ ≥ T, q t₀ * y ≤ t₀ * n
    · -- Both players always ask for the first demand. Then the count grows too fast.
      obtain ⟨t₀, ht₀, h₀⟩ := hlow
      have hall (t : ℕ) (ht : t₀ ≤ t) : q t * y ≤ t * n ∧ q t = q t₀ + (t - t₀) := by
        induction t, ht using Nat.le_induction with
        | base => exact ⟨h₀, by ring⟩
        | succ t ht ih =>
          have ht₁ : 1 ≤ t := by omega
          have hb := hbig t (ht₀.trans ht)
          have h₁ := mul_le_mul_of_nonneg_right ih.1 hx.le
          have hPt : P t := by
            by_contra h
            have h₂ := hP t ht₁
            rw [ite_eq_right h] at h₂
            have h₃ := mul_le_mul_of_nonneg_right h₂ hy.le
            linarith [mul_pos hx hy]
          have hs : q (t + 1) = q t + 1 := by
            rw [← heq (t + 1) (by omega), hp t ht₁, ite_eq_left hPt, heq t ht₁]
          refine ⟨?_, by rw [hs, ih.2]; push_cast; ring⟩
          by_contra! h
          have h₂ := hex (t + 1) (by omega)
          simp only [R, not_and, not_lt] at h₂
          have h₃ := mul_le_mul_of_nonneg_right (h₂ ((heq (t + 1) (by omega)).symm ▸ h)) hy.le
          rw [hs] at h₃
          push_cast at h₃
          linarith [mul_pos hl₀ hy]
      obtain ⟨t, ht⟩ := exists_nat_gt ((t₀ - q t₀) * y / (y - n))
      rw [div_lt_iff₀ (sub_pos.2 hny)] at ht
      obtain ⟨h₁, h₂⟩ := hall (max t t₀) (le_max_right _ _)
      have h₃ : (t : ℝ) ≤ (max t t₀ : ℕ) := by exact_mod_cast le_max_left _ _
      have h₄ := mul_le_mul_of_nonneg_right h₃ (sub_pos.2 hny).le
      rw [h₂] at h₁
      linarith
    · -- Nobody asks for the first demand. Then the count stays, but it has to grow.
      push Not at hlow
      have hall (t : ℕ) (ht : T ≤ t) : q t = q T := by
        induction t, ht using Nat.le_induction with
        | base => rfl
        | succ t ht ih =>
          have ht₁ : 1 ≤ t := by omega
          have hQt : ¬Q t := fun h => by
            have h₂ := hQ t ht₁
            rw [ite_eq_left h, heq t ht₁] at h₂
            exact h₂.not_gt (hlow t ht)
          rw [hq t ht₁, ite_eq_right hQt, add_zero, ih]
      obtain ⟨t, ht⟩ := exists_nat_gt (q T * x / l)
      rw [div_lt_iff₀ hl₀] at ht
      have hm : 1 ≤ max t T := hT₁.trans (le_max_right _ _)
      have h₁ := hex (max t T) hm
      simp only [R, not_and, not_lt] at h₁
      have h₂ := h₁ ((heq _ hm).symm ▸ hlow _ (le_max_right _ _))
      rw [hall _ (le_max_right _ _)] at h₂
      have h₃ : (t : ℝ) ≤ (max t T : ℕ) := by exact_mod_cast le_max_left _ _
      have h₄ := mul_le_mul_of_nonneg_right h₃ hl₀.le
      linarith

/-! ### Fictitious play -/

variable {s : ℕ → (game u₁ u₂ m₁ m₂ v).toStrategicGame.Profile}

/-- **Only two demands.** Each player only asks for the first own demand or for the rest that the
first demand of the other player leaves.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 156.
There, it is not said that `v - b ≤ m₁` and `v - a ≤ m₂` are necessary. -/
theorem demand_eq_or (h₁ : IsStart u₁ m₁ m₂ v a b) (h₂ : IsStart u₂ m₂ m₁ v b a)
    (hs : (game u₁ u₂ m₁ m₂ v).toStrategicGame.IsFictitiousPlay s)
    (ha : s 0 .row = a) (hb : s 0 .col = b) (t : ℕ) :
    (s t .row = a ∨ s t .row = v - b) ∧ (s t .col = b ∨ s t .col = v - a) := by
  rw [isFictitiousPlay_iff_sum_le] at hs
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => exact ⟨.inl ha, .inl hb⟩
    | succ t =>
      have h₃ := h₁.best (y := fun k => s k .col) hb t.succ_pos (fun k hk => (ih k hk).2)
        (hs t).1
      have h₄ := h₂.best (y := fun k => s k .row) ha t.succ_pos (fun k hk => (ih k hk).1)
        (hs t).2
      exact ⟨h₃.imp And.left And.left, h₄.imp And.left And.left⟩

/-- In the second round, each player asks for the rest that the first demand of the other leaves.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem
156, where the limits of the demands are not considered. -/
theorem demand_one (h₁ : IsStart u₁ m₁ m₂ v a b) (h₂ : IsStart u₂ m₂ m₁ v b a)
    (hs : (game u₁ u₂ m₁ m₂ v).toStrategicGame.IsFictitiousPlay s)
    (ha : s 0 .row = a) (hb : s 0 .col = b) : s 1 .row = v - b ∧ s 1 .col = v - a := by
  have key {u : ℝ → ℝ} {m m' a b c : ℝ} (h : IsStart u m m' v a b) {y : ℕ → ℝ} (hy : y 0 = b)
      (hc : ∀ d, ∑ k ∈ range 1, share u m m' v d (y k) ≤ ∑ k ∈ range 1, share u m m' v c (y k)) :
      c = v - b := by
    have hy' : ∀ k < 1, y k = b ∨ y k = v - a := fun k hk => by
      obtain rfl : k = 0 := by omega
      exact .inl hy
    refine (h.best hy one_pos hy' hc).elim (fun h' => ?_) And.left
    rw [IsStart.count_one hy, Nat.cast_one, one_mul, one_mul] at h'
    exact h'.1.trans (h.strictMonoOn.injOn (Set.mem_Ici.2 h.nonneg)
      (Set.mem_Ici.2 (sub_pos.2 h.lt).le) (h.le_rest.antisymm h'.2))
  rw [isFictitiousPlay_iff_sum_le] at hs
  exact ⟨key h₁ (y := fun k => s k .col) hb (hs 0).1, key h₂ (y := fun k => s k .row) ha (hs 0).2⟩

/-- **The better agreement wins, first case.** Two efficient agreements contain one of the first
demands. If the product of the payoffs is larger at `(a, v - a)` than at `(v - b, b)`, then the
players always play `(a, v - a)` from some round on. -/
theorem exists_forall_eq_left (h₁ : IsStart u₁ m₁ m₂ v a b) (h₂ : IsStart u₂ m₂ m₁ v b a)
    (hs : (game u₁ u₂ m₁ m₂ v).toStrategicGame.IsFictitiousPlay s)
    (ha : s 0 .row = a) (hb : s 0 .col = b)
    (hlt : u₁ (v - b) * u₂ b < u₁ a * u₂ (v - a)) :
    ∃ T, ∀ t ≥ T, s t .row = a ∧ s t .col = v - a := by
  classical
  have hmem := demand_eq_or h₁ h₂ hs ha hb
  have hne : a ≠ v - b := fun h => by
    rw [← h, show v - a = b by linarith] at hlt
    exact lt_irrefl _ hlt
  rw [isFictitiousPlay_iff_sum_le] at hs
  have hr (t : ℕ) (ht : t ≥ 1) : if s t .row = a
      then IsStart.count (fun k => s k .col) b t * u₁ (v - b) ≤ t * u₁ a
      else t * u₁ a ≤ IsStart.count (fun k => s k .col) b t * u₁ (v - b) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have h₃ := h₁.best (y := fun k => s k .col) hb t.succ_pos (fun k _ => (hmem k).2) (hs t).1
    split_ifs with h
    · exact (h₃.resolve_right fun h₄ => hne (h.symm.trans h₄.1)).2
    · exact (h₃.resolve_left fun h₄ => h h₄.1).2
  have hc (t : ℕ) (ht : t ≥ 1) : if s t .col = b
      then IsStart.count (fun k => s k .row) a t * u₂ (v - a) ≤ t * u₂ b
      else t * u₂ b ≤ IsStart.count (fun k => s k .row) a t * u₂ (v - a) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have h₃ := h₂.best (y := fun k => s k .row) ha t.succ_pos (fun k _ => (hmem k).1) (hs t).2
    split_ifs with h
    · exact (h₃.resolve_right fun h₄ => hne (by
        have h₅ : b = v - a := h.symm.trans h₄.1
        linarith)).2
    · exact (h₃.resolve_left fun h₄ => h h₄.1).2
  obtain ⟨T, hT⟩ := exists_forall_grow (P := fun t => s t .row = a) (Q := fun t => s t .col = b)
    (p := IsStart.count (fun k => s k .row) a) (q := IsStart.count (fun k => s k .col) b)
    h₁.rest_pos h₂.rest_pos h₂.apply_nonneg h₁.le_rest hlt
    ((IsStart.count_one ha).trans (IsStart.count_one hb).symm)
    (fun t _ => IsStart.count_succ _ _ t) (fun t _ => IsStart.count_succ _ _ t)
    hr hc
  exact ⟨T, fun t ht => ⟨(hT t ht).1, (hmem t).2.resolve_left (hT t ht).2⟩⟩

/-- **The better agreement wins, second case.** If the product of the payoffs is larger at
`(v - b, b)` than at `(a, v - a)`, then the players always play `(v - b, b)` from some round on. -/
theorem exists_forall_eq_right (h₁ : IsStart u₁ m₁ m₂ v a b) (h₂ : IsStart u₂ m₂ m₁ v b a)
    (hs : (game u₁ u₂ m₁ m₂ v).toStrategicGame.IsFictitiousPlay s)
    (ha : s 0 .row = a) (hb : s 0 .col = b)
    (hlt : u₁ a * u₂ (v - a) < u₁ (v - b) * u₂ b) :
    ∃ T, ∀ t ≥ T, s t .row = v - b ∧ s t .col = b := by
  classical
  have hmem := demand_eq_or h₁ h₂ hs ha hb
  have hne : a ≠ v - b := fun h => by
    rw [← h, show v - a = b by linarith] at hlt
    exact lt_irrefl _ hlt
  rw [isFictitiousPlay_iff_sum_le] at hs
  have hr (t : ℕ) (ht : t ≥ 1) : if s t .row = a
      then IsStart.count (fun k => s k .col) b t * u₁ (v - b) ≤ t * u₁ a
      else t * u₁ a ≤ IsStart.count (fun k => s k .col) b t * u₁ (v - b) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have h₃ := h₁.best (y := fun k => s k .col) hb t.succ_pos (fun k _ => (hmem k).2) (hs t).1
    split_ifs with h
    · exact (h₃.resolve_right fun h₄ => hne (h.symm.trans h₄.1)).2
    · exact (h₃.resolve_left fun h₄ => h h₄.1).2
  have hc (t : ℕ) (ht : t ≥ 1) : if s t .col = b
      then IsStart.count (fun k => s k .row) a t * u₂ (v - a) ≤ t * u₂ b
      else t * u₂ b ≤ IsStart.count (fun k => s k .row) a t * u₂ (v - a) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have h₃ := h₂.best (y := fun k => s k .row) ha t.succ_pos (fun k _ => (hmem k).1) (hs t).2
    split_ifs with h
    · exact (h₃.resolve_right fun h₄ => hne (by
        have h₅ : b = v - a := h.symm.trans h₄.1
        linarith)).2
    · exact (h₃.resolve_left fun h₄ => h h₄.1).2
  obtain ⟨T, hT⟩ := exists_forall_grow (P := fun t => s t .col = b) (Q := fun t => s t .row = a)
    (p := IsStart.count (fun k => s k .col) b) (q := IsStart.count (fun k => s k .row) a)
    h₂.rest_pos h₁.rest_pos h₁.apply_nonneg h₂.le_rest (by linarith)
    ((IsStart.count_one hb).trans (IsStart.count_one ha).symm)
    (fun t _ => IsStart.count_succ _ _ t) (fun t _ => IsStart.count_succ _ _ t)
    hc hr
  exact ⟨T, fun t ht => ⟨(hmem t).1.resolve_left (hT t ht).2, (hT t ht).1⟩⟩

/-- A rule for ties: a player asks for the first own demand if this is one of the best demands. The
state has the demand of each player in the round `t`, and how often each of them asked for the first
own demand so far. -/
private noncomputable def play (u₁ u₂ : ℝ → ℝ) (v a b : ℝ) : ℕ → (ℝ × ℝ) × ℝ × ℝ
  | 0 => ((a, 1), (b, 1))
  | t + 1 =>
    let z := play u₁ u₂ v a b t
    let c := if z.2.2 * u₁ (v - b) ≤ (t + 1 : ℕ) * u₁ a then a else v - b
    let d := if z.1.2 * u₂ (v - a) ≤ (t + 1 : ℕ) * u₂ b then b else v - a
    ((c, z.1.2 + if c = a then 1 else 0), (d, z.2.2 + if d = b then 1 else 0))

private theorem isFictitiousPlay_play (h₁ : IsStart u₁ m₁ m₂ v a b) (h₂ : IsStart u₂ m₂ m₁ v b a) :
    (game u₁ u₂ m₁ m₂ v).toStrategicGame.IsFictitiousPlay fun t =>
      (game u₁ u₂ m₁ m₂ v).profile (play u₁ u₂ v a b t).1.1 (play u₁ u₂ v a b t).2.1 := by
  let x (t : ℕ) : ℝ := (play u₁ u₂ v a b t).1.1
  let y (t : ℕ) : ℝ := (play u₁ u₂ v a b t).2.1
  have hx (t : ℕ) : x t = a ∨ x t = v - b := by
    cases t with
    | zero => exact .inl rfl
    | succ t =>
      simp only [x, play]
      split_ifs <;> simp
  have hy (t : ℕ) : y t = b ∨ y t = v - a := by
    cases t with
    | zero => exact .inl rfl
    | succ t =>
      simp only [y, play]
      split_ifs <;> simp
  have hcx (t : ℕ) : IsStart.count x a (t + 1) = (play u₁ u₂ v a b t).1.2 := by
    induction t with
    | zero => exact IsStart.count_one rfl
    | succ t ih =>
      rw [IsStart.count_succ, ih]
      rfl
  have hcy (t : ℕ) : IsStart.count y b (t + 1) = (play u₁ u₂ v a b t).2.2 := by
    induction t with
    | zero => exact IsStart.count_one rfl
    | succ t ih =>
      rw [IsStart.count_succ, ih]
      rfl
  rw [isFictitiousPlay_iff_sum_le]
  refine fun t => ⟨h₁.sum_le_of_best (y := y) rfl t.succ_pos (fun k _ => hy k) ?_,
    h₂.sum_le_of_best (y := x) rfl t.succ_pos (fun k _ => hx k) ?_⟩
  · rw [hcy]
    simp only [profile_row, play]
    split_ifs with h
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨rfl, (not_le.1 h).le⟩
  · rw [hcx]
    simp only [profile_col, play]
    split_ifs with h
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨rfl, (not_le.1 h).le⟩

/-- There is a fictitious play with these first demands. -/
theorem exists_isFictitiousPlay (h₁ : IsStart u₁ m₁ m₂ v a b) (h₂ : IsStart u₂ m₂ m₁ v b a) :
    ∃ s : ℕ → (game u₁ u₂ m₁ m₂ v).toStrategicGame.Profile,
      (game u₁ u₂ m₁ m₂ v).toStrategicGame.IsFictitiousPlay s ∧ s 0 .row = a ∧ s 0 .col = b :=
  ⟨_, isFictitiousPlay_play h₁ h₂, rfl, rfl⟩

/-- **No agreement.** Let both players have the same payoff function and the same limit, and let
both ask for the same amount `a` first. If `a` is less than the half of `v`, then there is a
fictitious play in which both players always ask for the same amount, and they never share all of
`v`. -/
theorem exists_isFictitiousPlay_forall_ne (h : IsStart u m m v a a) (ha : a + a < v) :
    ∃ s : ℕ → (game u u m m v).toStrategicGame.Profile,
      (game u u m m v).toStrategicGame.IsFictitiousPlay s ∧ s 0 .row = a ∧
        ∀ t, ∃ d, s t = (game u u m m v).profile d d ∧ (d = a ∨ d = v - a) ∧ d + d ≠ v := by
  have heq (t : ℕ) : (play u u v a a t).2 = (play u u v a a t).1 := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [play, ih]
  refine ⟨_, isFictitiousPlay_play h h, rfl, fun t => ⟨(play u u v a a t).1.1, ?_, ?_⟩⟩
  · rw [heq]
  · have h' := (demand_eq_or h h (isFictitiousPlay_play h h) rfl rfl t).1
    rw [profile_row] at h'
    refine ⟨h', ?_⟩
    rcases h' with h' | h' <;> rw [h'] <;> intro h'' <;> linarith

end

end GameTheoryLib.SharingGame
