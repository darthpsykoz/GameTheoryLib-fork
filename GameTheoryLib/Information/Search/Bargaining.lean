module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Bargaining with other partners in the market

Many sellers and buyers look for partners. A pair that meets can share one unit. In each period, one
of the two makes an offer, and each of them has the same chance to make it. After a rejection, both
wait for the next period, but they also look for others. An agent of the type `i` meets a new
partner with the probability `m i` per period and then drops the old partner. So waiting is risky:
the partner can leave, and then an agent is alone. Later payoffs are multiplied by `δ < 1` per
period.

All agents of one type use the same plan in all periods.

* In each equilibrium, the first offer is accepted, and the expected shares are the same
  (`IsMarketEquilibrium.eq_marketShare`). There is an equilibrium
  (`isMarketEquilibrium_marketPlan`).
* If the periods are short, so that `δ` is close to one, then the unit is divided in the ratio of
  the numbers `m i` (`tendsto_marketShare`).
* Let there be `n i` agents of the type `i`, and let the same number of agents of both types find a
  partner in each period. Then the type `i` gets the share `n j / (n i + n j)`, where `j` is the
  other type (`tendsto_marketShare_of_number`). The smaller side of the market gets more, but not
  all.

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, page 920,
describe this model of Rubinstein and Wolinsky (1985) and the limit in words. The equations and the
proofs are our own.
-/

namespace GameTheoryLib.Search

public section

open Filter Set
open scoped Topology

/-- The plans of the two types. They do not depend on the period. -/
structure MarketPlan where
  /-- The share that the type `i` offers to the partner. -/
  offer : Bool → ℝ
  /-- The offers that the type `i` accepts. -/
  accept : Bool → Set ℝ

/-- The payoff of an agent without a partner at the start of a period, if an agent of this type
with a partner expects `w i`. See `aloneValue_eq`. -/
@[expose] noncomputable def aloneValue (δ : ℝ) (m w : Bool → ℝ) (i : Bool) : ℝ :=
  m i * w i / (1 - (1 - m i) * δ)

/-- The payoff after a rejection. In the next period, the type `i` is alone with the probability
`(1 - m i) * m j`, where `j` is the partner, and then waits for one more period. Otherwise, the type
`i` has the old partner or a new one. -/
@[expose] noncomputable def waitValue (δ : ℝ) (m w : Bool → ℝ) (i : Bool) : ℝ :=
  δ * ((1 - (1 - m i) * m !i) * w i + (1 - m i) * (m !i) * (δ * aloneValue δ m w i))

open Classical in
/-- What the type `i` gets by the offer `y`. -/
@[expose] noncomputable def offerValue (σ : MarketPlan) (δ : ℝ) (m w : Bool → ℝ) (i : Bool)
    (y : ℝ) : ℝ :=
  if y ∈ σ.accept !i then 1 - y else waitValue δ m w i

open Classical in
/-- What the type `i` gets if the partner offers `y`. -/
@[expose] noncomputable def answerValue (σ : MarketPlan) (δ : ℝ) (m w : Bool → ℝ) (i : Bool)
    (y : ℝ) : ℝ :=
  if y ∈ σ.accept i then y else waitValue δ m w i

/-- A stationary equilibrium. The number `w i` is the expected payoff of the type `i` with a
partner, before it is clear who makes the offer. No agent gains by another offer or by another
answer in one period. -/
structure IsMarketEquilibrium (σ : MarketPlan) (δ : ℝ) (m w : Bool → ℝ) : Prop where
  /-- An offer is a share of the unit. -/
  offer_mem : ∀ i, σ.offer i ∈ Icc (0 : ℝ) 1
  /-- Both types make the offer with the same probability. -/
  value_eq : ∀ i, w i = (offerValue σ δ m w i (σ.offer i) +
    answerValue σ δ m w i (σ.offer !i)) / 2
  /-- No other offer is better. -/
  offer_le : ∀ i, ∀ y ∈ Icc (0 : ℝ) 1, offerValue σ δ m w i y ≤ offerValue σ δ m w i (σ.offer i)
  /-- An agent answers each offer in the best way. -/
  answer_eq : ∀ i, ∀ y ∈ Icc (0 : ℝ) 1, answerValue σ δ m w i y = max y (waitValue δ m w i)

/-- The expected share of the type `i` in the equilibrium. -/
@[expose] noncomputable def marketShare (δ : ℝ) (m : Bool → ℝ) (i : Bool) : ℝ :=
  (1 - (1 - m i) * δ) / (2 - (2 - m i - m !i) * δ)

/-- The equilibrium plans: offer as much as the partner gets by waiting, and accept if an offer is
at least as good as waiting. -/
@[expose] noncomputable def marketPlan (δ : ℝ) (m : Bool → ℝ) : MarketPlan where
  offer i := waitValue δ m (marketShare δ m) !i
  accept i := Ici (waitValue δ m (marketShare δ m) i)

variable {σ : MarketPlan} {δ : ℝ} {m w : Bool → ℝ}

section Values

variable (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hm₀ : ∀ i, 0 ≤ m i) (hm₁ : ∀ i, m i ≤ 1)
include hδ₀ hδ₁ hm₀ hm₁

omit hm₁ in
private theorem denom_pos (i : Bool) : 0 < 1 - (1 - m i) * δ := by
  nlinarith [mul_nonneg (hm₀ i) hδ₀]

omit hm₁ in
/-- An agent who is alone finds a partner now with the probability `m i`, or waits. -/
theorem aloneValue_eq (i : Bool) :
    aloneValue δ m w i = m i * w i + (1 - m i) * (δ * aloneValue δ m w i) := by
  have := (denom_pos hδ₀ hδ₁ hm₀ i).ne'
  rw [aloneValue]
  field_simp
  ring

omit hm₁ in
/-- What an agent loses by waiting. -/
private theorem sub_waitValue (i : Bool) : (w i - waitValue δ m w i) * (1 - (1 - m i) * δ) =
    w i * ((1 - δ) * (1 - (1 - m i) * (1 - m !i) * δ)) := by
  have h : aloneValue δ m w i * (1 - (1 - m i) * δ) = m i * w i :=
    div_mul_cancel₀ _ (denom_pos hδ₀ hδ₁ hm₀ i).ne'
  rw [waitValue]
  linear_combination -(δ ^ 2 * (1 - m i) * m (!i)) * h

/-- The payoff after a rejection is a fixed part of the payoff before. -/
private theorem exists_waitValue_eq (i : Bool) :
    ∃ κ, 0 ≤ κ ∧ κ < 1 ∧ ∀ w : Bool → ℝ, waitValue δ m w i = κ * w i := by
  have hd := denom_pos hδ₀ hδ₁ hm₀ i
  have h₁ : 0 ≤ (1 - m i) * m !i := mul_nonneg (sub_nonneg.2 (hm₁ i)) (hm₀ _)
  have h₂ : (1 - m i) * m (!i) ≤ 1 :=
    (mul_le_of_le_one_left (hm₀ _) (by linarith [hm₀ i])).trans (hm₁ _)
  have h₃ : 0 ≤ m i / (1 - (1 - m i) * δ) := div_nonneg (hm₀ i) hd.le
  have h₄ : m i / (1 - (1 - m i) * δ) ≤ 1 := by
    rw [div_le_one hd]
    nlinarith [hm₁ i]
  set u := m i / (1 - (1 - m i) * δ)
  have h₅ : 0 ≤ δ * u := mul_nonneg hδ₀ h₃
  have h₆ : δ * u ≤ 1 := (mul_le_of_le_one_left h₃ hδ₁.le).trans h₄
  refine ⟨δ * ((1 - (1 - m i) * m !i) + (1 - m i) * (m !i) * (δ * u)), ?_, ?_, fun w => ?_⟩
  · exact mul_nonneg hδ₀ (add_nonneg (sub_nonneg.2 h₂) (mul_nonneg h₁ h₅))
  · refine (mul_le_of_le_one_right hδ₀ ?_).trans_lt hδ₁
    linarith [mul_le_of_le_one_right h₁ h₆]
  · rw [waitValue, aloneValue]
    simp only [u]
    ring

end Values

section Equilibrium

variable (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hm₀ : ∀ i, 0 < m i) (hm₁ : ∀ i, m i ≤ 1)
include hδ₀ hδ₁ hm₀ hm₁

omit hm₁ in
private theorem denom_share_pos (i : Bool) : 0 < 2 - (2 - m i - m !i) * δ := by
  have h₁ := denom_pos hδ₀ hδ₁ (fun i => (hm₀ i).le) i
  have h₂ := denom_pos hδ₀ hδ₁ (fun i => (hm₀ i).le) !i
  linarith

omit hm₁ in
/-- Both types get something. -/
theorem marketShare_pos (i : Bool) : 0 < marketShare δ m i :=
  div_pos (denom_pos hδ₀ hδ₁ (fun i => (hm₀ i).le) i) (denom_share_pos hδ₀ hδ₁ hm₀ i)

omit hm₁ in
/-- The two types share the whole unit. -/
theorem marketShare_add (i : Bool) : marketShare δ m i + marketShare δ m (!i) = 1 := by
  have h := (denom_share_pos hδ₀ hδ₁ hm₀ i).ne'
  have h' : 2 - (2 - m (!i) - m i) * δ = 2 - (2 - m i - m !i) * δ := by ring
  rw [marketShare, marketShare, Bool.not_not, h', ← add_div, div_eq_one_iff_eq h]
  ring

/-- Two shares with the sum one that lose the same by waiting are the shares of the equilibrium. -/
private theorem eq_marketShare_iff : (∀ i, w i = marketShare δ m i) ↔ (∀ i, w i + w (!i) = 1) ∧
    ∀ i, w i - waitValue δ m w i = w (!i) - waitValue δ m w !i := by
  have hm₀' := fun i => (hm₀ i).le
  have hd := denom_pos hδ₀ hδ₁ hm₀'
  have hK (i : Bool) : 0 < (1 - δ) * (1 - (1 - m i) * (1 - m !i) * δ) := by
    refine mul_pos (sub_pos.2 hδ₁) (sub_pos.2 ?_)
    have h₁ : (1 - m i) * (1 - m !i) ≤ 1 :=
      (mul_le_of_le_one_left (sub_nonneg.2 (hm₁ _)) (by linarith [hm₀ i])).trans
        (by linarith [hm₀ !i])
    exact (mul_le_of_le_one_left hδ₀ h₁).trans_lt hδ₁
  have hsub (w : Bool → ℝ) (i : Bool) := sub_waitValue (w := w) hδ₀ hδ₁ hm₀' i
  -- Equal losses mean that the shares are proportional to the denominators.
  have hprop (w : Bool → ℝ) (i : Bool) : w i - waitValue δ m w i = w (!i) - waitValue δ m w (!i) ↔
      w i * (1 - (1 - m !i) * δ) = w (!i) * (1 - (1 - m i) * δ) := by
    have h₁ := hsub w i
    have h₂ := hsub w !i
    rw [Bool.not_not, show (1 - m !i) * (1 - m i) = (1 - m i) * (1 - m !i) by ring] at h₂
    have h₃ := hd i
    have h₄ := hd !i
    set K := (1 - δ) * (1 - (1 - m i) * (1 - m !i) * δ) with hKdef
    have hK' : 0 < K := hK i
    rw [← eq_div_iff h₃.ne'] at h₁
    rw [← eq_div_iff h₄.ne'] at h₂
    rw [h₁, h₂, div_eq_div_iff h₃.ne' h₄.ne']
    constructor <;> intro h
    · refine mul_left_cancel₀ hK'.ne' ?_
      linarith
    · linear_combination K * h
  constructor
  · intro h
    obtain rfl : w = marketShare δ m := funext h
    refine ⟨marketShare_add hδ₀ hδ₁ hm₀, fun i => (hprop _ i).2 ?_⟩
    have h' : 2 - (2 - m (!i) - m i) * δ = 2 - (2 - m i - m !i) * δ := by ring
    rw [marketShare, marketShare, Bool.not_not, h']
    ring
  · rintro ⟨hsum, h⟩ i
    have h₁ := (hprop w i).1 (h i)
    rw [marketShare, eq_div_iff (denom_share_pos hδ₀ hδ₁ hm₀ i).ne']
    have h₂ : w (!i) = 1 - w i := by linarith [hsum i]
    rw [h₂] at h₁
    linarith

/-- **The equilibrium shares.** In each equilibrium, the expected shares are `marketShare`, the
first offer is accepted, and it gives the partner as much as waiting. -/
theorem IsMarketEquilibrium.eq_marketShare (h : IsMarketEquilibrium σ δ m w) (i : Bool) :
    w i = marketShare δ m i ∧ σ.offer i ∈ σ.accept (!i) ∧ σ.offer i = waitValue δ m w !i := by
  have hκ (i : Bool) : ∃ κ, 0 ≤ κ ∧ κ < 1 ∧ waitValue δ m w i = κ * w i := by
    obtain ⟨κ, h₀, h₁, h₂⟩ := exists_waitValue_eq hδ₀ hδ₁ (fun i => (hm₀ i).le) hm₁ i
    exact ⟨κ, h₀, h₁, h₂ w⟩
  have hanswer (i : Bool) := h.answer_eq i (σ.offer !i) (h.offer_mem _)
  -- No payoff is negative.
  have hw₀ (i : Bool) : 0 ≤ w i := by
    by_contra! hlt
    obtain ⟨κ, h₀, h₁, h₂⟩ := hκ i
    have h₃ : w i ≤ waitValue δ m w i := by rw [h₂]; nlinarith
    have h₄ : w i ≤ offerValue σ δ m w i (σ.offer i) := by
      refine le_trans ?_ (h.offer_le i 0 ⟨le_rfl, zero_le_one⟩)
      rw [offerValue]
      split_ifs
      · linarith
      · exact h₃
    have h₅ := h.value_eq i
    rw [hanswer] at h₅
    linarith [(h.offer_mem !i).1, le_max_left (σ.offer !i) (waitValue δ m w i)]
  have hc₀ (i : Bool) : 0 ≤ waitValue δ m w i := by
    obtain ⟨κ, h₀, -, h₂⟩ := hκ i
    rw [h₂]
    exact mul_nonneg h₀ (hw₀ i)
  have hcw (i : Bool) : waitValue δ m w i ≤ w i := by
    obtain ⟨κ, -, h₁, h₂⟩ := hκ i
    rw [h₂]
    exact mul_le_of_le_one_left (hw₀ i) h₁.le
  -- After a rejection, there is less than one unit to share.
  have hround (i : Bool) : offerValue σ δ m w i (σ.offer i) + answerValue σ δ m w (!i) (σ.offer i) =
      1 ∨ offerValue σ δ m w i (σ.offer i) + answerValue σ δ m w (!i) (σ.offer i) =
        waitValue δ m w i + waitValue δ m w !i := by
    rw [offerValue, answerValue]
    split_ifs
    · left; ring
    · right; rfl
  have hlt (i : Bool) : waitValue δ m w i + waitValue δ m w (!i) < 1 := by
    by_contra! hge
    have h₁ := h.value_eq i
    have h₂ := h.value_eq !i
    rw [Bool.not_not] at h₂
    have h₃ := hround i
    have h₄ := hround !i
    rw [Bool.not_not] at h₄
    have h₅ : w i + w (!i) ≤ waitValue δ m w i + waitValue δ m w !i := by
      rcases h₃ with h₃ | h₃ <;> rcases h₄ with h₄ | h₄ <;> linarith
    have hstrict (i : Bool) (hi : 0 < w i) : waitValue δ m w i < w i := by
      obtain ⟨κ, -, h₁, h₂⟩ := hκ i
      rw [h₂]
      exact mul_lt_of_lt_one_left hi h₁
    rcases (hw₀ i).eq_or_lt with h₆ | h₆
    · have h₇ : 0 < w !i := by linarith [hcw i, hcw !i]
      linarith [hstrict _ h₇, hcw i]
    · linarith [hstrict _ h₆, hcw !i]
  -- So it is best to offer as much as the partner gets by waiting.
  have hoffer (i : Bool) : σ.offer i ∈ σ.accept (!i) ∧ σ.offer i = waitValue δ m w !i := by
    have hbest : 1 - waitValue δ m w (!i) ≤ offerValue σ δ m w i (σ.offer i) := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      set c := waitValue δ m w !i
      have hc : c < 1 := by linarith [hlt i, hc₀ i]
      set y := c + min ε (1 - c) / 2
      have hmin : 0 < min ε (1 - c) := lt_min hε (sub_pos.2 hc)
      have hy : c < y := by simp only [y]; linarith
      have hy₁ : y ≤ 1 := by simp only [y]; linarith [min_le_right ε (1 - c)]
      have hyε : y < c + ε := by simp only [y]; linarith [min_le_left ε (1 - c)]
      have hmem : y ∈ Icc (0 : ℝ) 1 := ⟨(hc₀ _).trans hy.le, hy₁⟩
      have hacc : y ∈ σ.accept !i := by
        by_contra hnot
        have h₁ := h.answer_eq (!i) y hmem
        rw [answerValue, ite_eq_right hnot, max_eq_left hy.le] at h₁
        exact hy.ne h₁
      have h₁ := h.offer_le i y hmem
      rw [offerValue, ite_eq_left hacc] at h₁
      linarith
    have hacc : σ.offer i ∈ σ.accept !i := by
      by_contra hnot
      rw [offerValue, ite_eq_right hnot] at hbest
      linarith [hlt i]
    refine ⟨hacc, le_antisymm ?_ ?_⟩
    · rw [offerValue, ite_eq_left hacc] at hbest
      linarith
    · have h₁ := h.answer_eq (!i) _ (h.offer_mem i)
      rw [answerValue, ite_eq_left hacc] at h₁
      rw [h₁]
      exact le_max_right _ _
  have hvalue (i : Bool) : w i = (1 - waitValue δ m w (!i) + waitValue δ m w i) / 2 := by
    have h₁ := h.value_eq i
    have h₂ := hoffer !i
    rw [Bool.not_not] at h₂
    rwa [offerValue, answerValue, ite_eq_left (hoffer i).1, ite_eq_left h₂.1, (hoffer i).2, h₂.2]
      at h₁
  refine ⟨(eq_marketShare_iff hδ₀ hδ₁ hm₀ hm₁).2 ⟨fun i => ?_, fun i => ?_⟩ i, hoffer i⟩
  · have h₁ := hvalue i
    have h₂ := hvalue !i
    rw [Bool.not_not] at h₂
    linarith
  · have h₁ := hvalue i
    have h₂ := hvalue !i
    rw [Bool.not_not] at h₂
    linarith

/-- **There is an equilibrium.** -/
theorem isMarketEquilibrium_marketPlan :
    IsMarketEquilibrium (marketPlan δ m) δ m (marketShare δ m) := by
  have hpos := marketShare_pos hδ₀ hδ₁ hm₀
  have hsum := marketShare_add hδ₀ hδ₁ hm₀
  have hloss := ((eq_marketShare_iff hδ₀ hδ₁ hm₀ hm₁).1 fun _ => rfl).2
  have hwait (i : Bool) : 0 ≤ waitValue δ m (marketShare δ m) i ∧
      waitValue δ m (marketShare δ m) i < marketShare δ m i := by
    obtain ⟨κ, h₀, h₁, h₂⟩ := exists_waitValue_eq hδ₀ hδ₁ (fun i => (hm₀ i).le) hm₁ i
    rw [h₂]
    exact ⟨mul_nonneg h₀ (hpos i).le, mul_lt_of_lt_one_left (hpos i) h₁⟩
  have hofferValue (i : Bool) (y : ℝ) :
      offerValue (marketPlan δ m) δ m (marketShare δ m) i y =
        if waitValue δ m (marketShare δ m) (!i) ≤ y then 1 - y
        else waitValue δ m (marketShare δ m) i := by
    simp only [offerValue, marketPlan, mem_Ici]
  have hanswerValue (i : Bool) (y : ℝ) :
      answerValue (marketPlan δ m) δ m (marketShare δ m) i y =
        max y (waitValue δ m (marketShare δ m) i) := by
    simp only [answerValue, marketPlan, mem_Ici]
    split_ifs with h
    · exact (max_eq_left h).symm
    · exact (max_eq_right (not_le.1 h).le).symm
  have hoffer (i : Bool) : (marketPlan δ m).offer i = waitValue δ m (marketShare δ m) !i := rfl
  refine ⟨fun i => ⟨(hwait _).1, ?_⟩, fun i => ?_, fun i y _ => ?_, fun i y _ => hanswerValue i y⟩
  · rw [hoffer]
    linarith [(hwait !i).2, hsum i, hpos i]
  · rw [hofferValue, hanswerValue, hoffer, hoffer, Bool.not_not, ite_eq_left le_rfl, max_self]
    linarith [hsum i, hloss i]
  · rw [hofferValue, hofferValue, hoffer, ite_eq_left le_rfl]
    split_ifs with hy
    · linarith
    · linarith [(hwait i).2, (hwait !i).2, hsum i]

omit hm₁ in
/-- An agent who meets partners more often than the other type gets more than one half. -/
theorem one_half_lt_marketShare_iff (hδ : 0 < δ) (i : Bool) :
    1 / 2 < marketShare δ m i ↔ m (!i) < m i := by
  rw [marketShare, div_lt_div_iff₀ two_pos (denom_share_pos hδ₀ hδ₁ hm₀ i)]
  constructor <;> intro h
  · refine lt_of_mul_lt_mul_right (a := δ) ?_ hδ.le
    linarith
  · linarith [mul_lt_mul_of_pos_right h hδ]

omit hm₁ in
/-- In the equilibrium, agents without a partner expect a bit less than agents with a partner. -/
theorem aloneValue_marketShare (i : Bool) :
    aloneValue δ m (marketShare δ m) i = m i / (2 - (2 - m i - m !i) * δ) := by
  have h₁ := (denom_pos hδ₀ hδ₁ (fun i => (hm₀ i).le) i).ne'
  rw [aloneValue, marketShare]
  field_simp

end Equilibrium

/-- **Short periods.** If `δ` goes to one, then the unit is divided in the ratio of the
probabilities to meet a partner. -/
theorem tendsto_marketShare (hm₀ : ∀ i, 0 < m i) (i : Bool) :
    Tendsto (fun δ => marketShare δ m i) (𝓝 1) (𝓝 (m i / (m i + m !i))) := by
  have h : ContinuousAt (fun δ => marketShare δ m i) 1 := by
    unfold marketShare
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    linarith [hm₀ i, hm₀ !i]
  convert h.tendsto using 2
  rw [marketShare]
  congr 1 <;> ring

/-- **The numbers of the two types.** Let there be `n i` agents of the type `i`, and let `k` agents
of each type meet a new partner per period. If `δ` goes to one, then the share of a type is
proportional to the number of agents of the *other* type.

Reference: McMillan & Rothschild, *Search* (1994), page 920. -/
theorem tendsto_marketShare_of_number {n : Bool → ℝ} {k : ℝ} (hn : ∀ i, 0 < n i) (hk : 0 < k)
    (i : Bool) : Tendsto (fun δ => marketShare δ (fun i => k / n i) i) (𝓝 1)
      (𝓝 (n (!i) / (n i + n !i))) := by
  convert tendsto_marketShare (m := fun i => k / n i) (fun i => div_pos hk (hn i)) i using 2
  have h₁ := hn i
  have h₂ := hn !i
  field_simp
  ring

end

end GameTheoryLib.Search
