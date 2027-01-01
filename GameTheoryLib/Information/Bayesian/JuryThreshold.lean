module

public import GameTheoryLib.Information.Bayesian.Jury
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Juries where a share of the votes is enough

How many votes should be needed for a conviction? Under unanimity, even a large jury makes mistakes.
We show that unanimity is special. If a fixed share of the votes is enough, for example two thirds,
then both errors vanish in a large jury. This is a theorem of Feddersen and Pesendorfer.

For each number of votes, there is exactly one equilibrium in which all jurors have the same
strategy and the votes depend on the signals. There are `a + b + 1` jurors, and `a + 1` votes are
needed. So the vote of a juror decides if exactly `a` of the other jurors vote for conviction and
`b` of them do not.

If `a` and `b` differ by at most one, then all jurors follow their signals. This is the case for the
simple majority. If `b + 1 < a`, then the rule is strict, and the jurors sometimes vote for
conviction against their own signal. If `a + 1 < b`, then the rule is weak, and they sometimes vote
for an acquittal against their own signal. This corrects the rule.
-/

open Finset Function Filter Topology

namespace GameTheoryLib

namespace Jury

public section

variable {N : Type*} [Fintype N] [DecidableEq N] {q : ℝ} {a b : ℕ} {x : Bool → unitInterval}

/-- The probability of a vote against the own signal, if this vote is as good as the other one and
the evidence from each vote for it is `(q / (1 - q)) ^ e`. -/
@[expose] noncomputable def voteAgainst (q e : ℝ) : ℝ :=
  (q - (q / (1 - q)) ^ e * (1 - q)) / ((q / (1 - q)) ^ e * q - (1 - q))

/-- The probability of a vote for conviction after a signal for innocence. There are `a + b + 1`
jurors, and `a + 1` votes are needed. -/
@[expose] noncomputable def innocentVote (q : ℝ) (a b : ℕ) : ℝ :=
  if b < a then voteAgainst q ((b + 1) / a) else 0

/-- The probability of a vote for conviction after a signal for guilt. There are `a + b + 1` jurors,
and `a + 1` votes are needed. -/
@[expose] noncomputable def guiltyVote (q : ℝ) (a b : ℕ) : ℝ :=
  if a < b then 1 - voteAgainst q ((a + 1) / b) else 1

section Evidence

private theorem one_lt_odds (hq : 1 / 2 < q) (hq₁ : q < 1) : 1 < q / (1 - q) :=
  (one_lt_div (sub_pos.2 hq₁)).2 (by linarith)

private theorem one_lt_ratio (hq : 1 / 2 < q) (hq₁ : q < 1) {e : ℝ} (he : 0 < e) :
    1 < (q / (1 - q)) ^ e :=
  Real.one_lt_rpow (one_lt_odds hq hq₁) he

private theorem denominator_pos (hq : 1 / 2 < q) {r : ℝ} (hr : 1 < r) : 0 < r * q - (1 - q) := by
  nlinarith

private theorem voteAgainst_lt_one (hq : 1 / 2 < q) (hq₁ : q < 1) {e : ℝ} (he : 0 < e) :
    voteAgainst q e < 1 := by
  have hr := one_lt_ratio hq hq₁ he
  rw [voteAgainst, div_lt_one (denominator_pos hq hr)]
  linarith

private theorem voteAgainst_nonneg (hq : 1 / 2 < q) (hq₁ : q < 1) {e : ℝ} (he : 0 < e)
    (he₁ : e ≤ 1) : 0 ≤ voteAgainst q e := by
  have hr := one_lt_ratio hq hq₁ he
  have h := Real.rpow_le_rpow_of_exponent_le (one_lt_odds hq hq₁).le he₁
  rw [Real.rpow_one] at h
  exact div_nonneg (sub_nonneg.2 ((le_div_iff₀ (sub_pos.2 hq₁)).1 h)) (denominator_pos hq hr).le

private theorem eq_voteAgainst_iff (hq : 1 / 2 < q) (hq₁ : q < 1) {e u : ℝ} (he : 0 < e) :
    u = voteAgainst q e ↔ q + (1 - q) * u = (q / (1 - q)) ^ e * (q * u + (1 - q)) := by
  rw [voteAgainst, eq_div_iff (denominator_pos hq (one_lt_ratio hq hq₁ he)).ne']
  constructor <;> intro h <;> linarith

private theorem ratio_pow (hq : 1 / 2 < q) (hq₁ : q < 1) (ha : a ≠ 0) (b : ℕ) :
    ((q / (1 - q)) ^ (((b : ℝ) + 1) / a)) ^ a = (q / (1 - q)) ^ (b + 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (one_pos.trans (one_lt_odds hq hq₁)).le,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 ha), ← Real.rpow_natCast]
  push_cast
  rfl

/-- The advantage of a vote against the own signal. Here `u` is the probability of such a vote, and
all votes that follow the other signal are certain. -/
private theorem advantage_eq (u : ℝ) :
    (1 - q) * ((q + (1 - q) * u) ^ a * (1 - (q + (1 - q) * u)) ^ b) -
      q * ((q * u + (1 - q)) ^ a * (1 - (q * u + (1 - q))) ^ b) =
    (1 - u) ^ b * ((1 - q) ^ (b + 1) * (q + (1 - q) * u) ^ a -
      q ^ (b + 1) * (q * u + (1 - q)) ^ a) := by
  rw [show 1 - (q + (1 - q) * u) = (1 - q) * (1 - u) by ring,
    show 1 - (q * u + (1 - q)) = q * (1 - u) by ring, mul_pow, mul_pow]
  ring

private theorem lt_of_advantage_nonneg (hq : 1 / 2 < q) (hq₁ : q < 1) {u : ℝ} (hu : 0 ≤ u)
    (h : q ^ (b + 1) * (q * u + (1 - q)) ^ a ≤ (1 - q) ^ (b + 1) * (q + (1 - q) * u) ^ a) :
    b < a := by
  by_contra! hab
  have hq₀ : 0 < q := by linarith
  have hq' : 0 < 1 - q := sub_pos.2 hq₁
  have hW : 0 < q * u + (1 - q) := by positivity
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h₁ : ((1 - q) * (q + (1 - q) * u)) ^ a ≤ (q * (q * u + (1 - q))) ^ a := by
    refine pow_le_pow_left₀ (by positivity) ?_ a
    nlinarith [mul_nonneg hu (by linarith : 0 ≤ 2 * q - 1)]
  have h₂ : (1 - q) ^ (c + 1) < q ^ (c + 1) :=
    pow_lt_pow_left₀ (by linarith) hq'.le (Nat.succ_ne_zero c)
  have h₃ : (1 - q) ^ (a + c + 1) * (q + (1 - q) * u) ^ a =
      (1 - q) ^ (c + 1) * ((1 - q) * (q + (1 - q) * u)) ^ a := by
    rw [mul_pow]
    ring
  have h₄ : q ^ (a + c + 1) * (q * u + (1 - q)) ^ a =
      q ^ (c + 1) * (q * (q * u + (1 - q))) ^ a := by
    rw [mul_pow]
    ring
  rw [h₃, h₄] at h
  have h₅ : 0 < (q * (q * u + (1 - q))) ^ a := by positivity
  have h₆ := mul_le_mul_of_nonneg_left h₁ (pow_pos hq' (c + 1)).le
  have h₇ := mul_lt_mul_of_pos_right h₂ h₅
  linarith

private theorem advantage_eq_zero_iff (hq : 1 / 2 < q) (hq₁ : q < 1) (ha : a ≠ 0) {u : ℝ}
    (hu : 0 ≤ u) :
    (1 - q) ^ (b + 1) * (q + (1 - q) * u) ^ a = q ^ (b + 1) * (q * u + (1 - q)) ^ a ↔
      u = voteAgainst q ((b + 1) / a) := by
  have hq₀ : 0 < q := by linarith
  have hq' : 0 < 1 - q := sub_pos.2 hq₁
  have he : 0 < ((b : ℝ) + 1) / a := by positivity
  have hr := one_pos.trans (one_lt_ratio hq hq₁ he)
  rw [eq_voteAgainst_iff hq hq₁ he,
    ← pow_left_inj₀ (a := q + (1 - q) * u) (by positivity) (by positivity) ha, mul_pow,
    ratio_pow hq hq₁ ha, div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity),
    mul_comm ((1 - q) ^ (b + 1))]

/-- The two cases in which the vote after one of the signals is certain. -/
private theorem one_sided (hq : 1 / 2 < q) (hq₁ : q < 1) {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1)
    (hle : (1 - q) * ((q + (1 - q) * u) ^ a * (1 - (q + (1 - q) * u)) ^ b) -
      q * ((q * u + (1 - q)) ^ a * (1 - (q * u + (1 - q))) ^ b) ≤ 0)
    (hpos : 0 < u → 0 ≤ (1 - q) * ((q + (1 - q) * u) ^ a * (1 - (q + (1 - q) * u)) ^ b) -
      q * ((q * u + (1 - q)) ^ a * (1 - (q * u + (1 - q))) ^ b)) :
    u = innocentVote q a b := by
  have hpow : 0 < (1 - u) ^ b := pow_pos (sub_pos.2 hu₁) b
  rw [advantage_eq] at hle hpos
  have hle' := sub_nonpos.1 (nonpos_of_mul_nonpos_right hle hpow)
  have hpos' (h : 0 < u) := sub_nonneg.1 (nonneg_of_mul_nonneg_right (hpos h) hpow)
  rw [innocentVote]
  split_ifs with hab
  · refine (advantage_eq_zero_iff hq hq₁ (by omega) hu).1 (hle'.antisymm ?_)
    rcases hu.eq_or_lt with rfl | h
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have hq' : 0 < 1 - q := sub_pos.2 hq₁
      have hq₀ : 0 < q := by linarith
      have h₁ : (1 - q) ^ c ≤ q ^ c := pow_le_pow_left₀ hq'.le (by linarith) c
      have h₂ := mul_le_mul_of_nonneg_left h₁
        (mul_nonneg (pow_nonneg hq₀.le (b + 1)) (pow_nonneg hq'.le (b + 1)))
      simp only [mul_zero, zero_add, add_zero]
      calc q ^ (b + 1) * (1 - q) ^ (b + c + 1) = q ^ (b + 1) * (1 - q) ^ (b + 1) * (1 - q) ^ c := by
            ring
        _ ≤ _ := h₂
        _ = _ := by ring
    · exact hpos' h
  · rcases hu.eq_or_lt with h | h
    · exact h.symm
    · exact absurd (lt_of_advantage_nonneg hq hq₁ hu (hpos' h)) hab

end Evidence

theorem innocentVote_mem (hq : 1 / 2 < q) (hq₁ : q < 1) (a b : ℕ) :
    0 ≤ innocentVote q a b ∧ innocentVote q a b < 1 := by
  rw [innocentVote]
  split_ifs with h
  · have ha : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
    have he : 0 < ((b : ℝ) + 1) / a := by positivity
    exact ⟨voteAgainst_nonneg hq hq₁ he ((div_le_one ha).2 (by exact_mod_cast h)),
      voteAgainst_lt_one hq hq₁ he⟩
  · simp

/-- The strategies for conviction and for acquittal are symmetric. -/
theorem guiltyVote_eq (q : ℝ) (a b : ℕ) : guiltyVote q a b = 1 - innocentVote q b a := by
  rw [guiltyVote, innocentVote]
  split_ifs <;> simp

/-- The condition for an equilibrium. The two factors are the advantages of a vote for conviction
after the two signals, up to one factor. -/
private theorem isNashEquilibrium_iff (hN : Fintype.card N = a + b + 1) :
    (game N q (a + 1)).IsNashEquilibrium (fun _ => x) ↔ ∀ y z : unitInterval,
      y * (q * (voteProb q x true ^ a * (1 - voteProb q x true) ^ b) -
          (1 - q) * (voteProb q x false ^ a * (1 - voteProb q x false) ^ b)) +
        z * ((1 - q) * (voteProb q x true ^ a * (1 - voteProb q x true) ^ b) -
          q * (voteProb q x false ^ a * (1 - voteProb q x false) ^ b)) ≤
      x true * (q * (voteProb q x true ^ a * (1 - voteProb q x true) ^ b) -
          (1 - q) * (voteProb q x false ^ a * (1 - voteProb q x false) ^ b)) +
        x false * ((1 - q) * (voteProb q x true ^ a * (1 - voteProb q x true) ^ b) -
          q * (voteProb q x false ^ a * (1 - voteProb q x false) ^ b)) := by
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  have hC : (0 : ℝ) < (a + b).choose a := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have key (z : Bool → unitInterval) (i : N) :
      (game N q (a + 1)).payoff (StrategicGame.deviate (fun _ => x) i z) i ≤
        (game N q (a + 1)).payoff (fun _ => x) i ↔
      z true * (q * (voteProb q x true ^ a * (1 - voteProb q x true) ^ b) -
          (1 - q) * (voteProb q x false ^ a * (1 - voteProb q x false) ^ b)) +
        z false * ((1 - q) * (voteProb q x true ^ a * (1 - voteProb q x true) ^ b) -
          q * (voteProb q x false ^ a * (1 - voteProb q x false) ^ b)) ≤
      x true * (q * (voteProb q x true ^ a * (1 - voteProb q x true) ^ b) -
          (1 - q) * (voteProb q x false ^ a * (1 - voteProb q x false) ^ b)) +
        x false * ((1 - q) * (voteProb q x true ^ a * (1 - voteProb q x true) ^ b) -
          q * (voteProb q x false ^ a * (1 - voteProb q x false) ^ b)) := by
    change (convictionProb q (a + 1) (update (fun _ : N => x) i z) true + (1 -
      convictionProb q (a + 1) (update (fun _ : N => x) i z) false)) / 2 ≤
        (convictionProb q (a + 1) (fun _ : N => x) true + (1 -
          convictionProb q (a + 1) (fun _ : N => x) false)) / 2 ↔ _
    obtain ⟨c, hc⟩ := convictionProb_update (N := N) q a x i true
    obtain ⟨d, hd⟩ := convictionProb_update (N := N) q a x i false
    have hc' := hc x
    have hd' := hd x
    rw [update_eq_self_iff.2 rfl] at hc' hd'
    rw [hc, hd, hc', hd', hN, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    have h₁ := voteProb_eq q x true
    have h₂ := voteProb_eq q x false
    rw [voteProb_eq q z, voteProb_eq q z]
    simp only [Bool.not_true, Bool.not_false] at h₁ h₂ ⊢
    generalize hA : voteProb q x true ^ a * (1 - voteProb q x true) ^ b = A
    generalize hB : voteProb q x false ^ a * (1 - voteProb q x false) ^ b = B
    rw [mul_assoc (((a + b).choose a : ℕ) : ℝ), mul_assoc (((a + b).choose a : ℕ) : ℝ), hA, hB,
      h₁, h₂]
    refine Iff.trans ?_ (mul_le_mul_iff_right₀ hC)
    constructor <;> intro h <;> linarith
  constructor
  · intro h y z
    obtain ⟨i⟩ := this
    simpa using (key (fun t => if t then y else z) i).1 (h i _)
  · exact fun h i z => (key z i).2 (h _ _)

/-- **The equilibrium for each voting rule.** There are `a + b + 1` jurors, and `a + 1` votes are
needed for a conviction. There is exactly one equilibrium in which all jurors have the same strategy
and the votes depend on the signals. The probabilities of a vote for conviction are
`innocentVote q a b` and `guiltyVote q a b`.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 12, after Feddersen
and Pesendorfer (1998). -/
theorem isNashEquilibrium_threshold_iff (hq : 1 / 2 < q) (hq₁ : q < 1)
    (hN : Fintype.card N = a + b + 1) :
    (game N q (a + 1)).IsNashEquilibrium (fun _ => x) ∧ x true ≠ x false ↔
      (x false : ℝ) = innocentVote q a b ∧ (x true : ℝ) = guiltyVote q a b := by
  have hq₀ : 0 < q := by linarith
  have hq' : 0 < 1 - q := sub_pos.2 hq₁
  have hV := voteProb_eq q x true
  have hW := voteProb_eq q x false
  rw [isNashEquilibrium_iff hN]
  simp only [Bool.not_true, Bool.not_false] at hV hW
  set V := voteProb q x true
  set W := voteProb q x false
  have ht := (x true).2
  have hf := (x false).2
  set A := V ^ a * (1 - V) ^ b with hA
  set B := W ^ a * (1 - W) ^ b with hB
  constructor
  · rintro ⟨h, hne⟩
    have hne' : (x true : ℝ) ≠ x false := fun h => hne (Subtype.ext h)
    -- The advantages have the right signs.
    have t₁ := h 1 (x false)
    have t₀ := h 0 (x false)
    have f₁ := h (x true) 1
    have f₀ := h (x true) 0
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, one_mul, add_zero, zero_add,
      add_le_add_iff_right, add_le_add_iff_left, le_add_iff_nonneg_left,
      le_add_iff_nonneg_right] at t₁ t₀ f₁ f₀
    have hlt : (x false : ℝ) < x true := by
      by_contra! hle
      have hlt := lt_of_le_of_ne hle hne'
      have hV₀ : 0 < V := by rw [hV]; nlinarith [mul_pos hq' (ht.1.trans_lt hlt), ht.1]
      have hV₁ : V < 1 := by rw [hV]; nlinarith [hf.2]
      have hA₀ : 0 < A := mul_pos (pow_pos hV₀ a) (pow_pos (sub_pos.2 hV₁) b)
      have h₁ : 0 ≤ (1 - q) * A - q * B := nonneg_of_mul_nonneg_right f₀ (ht.1.trans_lt hlt)
      have h₂ : 0 < q * A - (1 - q) * B := by nlinarith
      have h₃ := le_of_mul_le_mul_right ((one_mul _).trans_le t₁) h₂
      linarith [hf.2]
    have hV₀ : 0 < V := by rw [hV]; nlinarith [mul_pos hq₀ (hf.1.trans_lt hlt), hf.1]
    have hV₁ : V < 1 := by rw [hV]; nlinarith [ht.2]
    have hA₀ : 0 < A := mul_pos (pow_pos hV₀ a) (pow_pos (sub_pos.2 hV₁) b)
    have hCt : 0 ≤ q * A - (1 - q) * B := nonneg_of_mul_nonneg_right t₀ (hf.1.trans_lt hlt)
    have hCf : (1 - q) * A - q * B ≤ 0 := by
      by_contra! h'
      have := le_of_mul_le_mul_right ((one_mul _).trans_le f₁) h'
      linarith [ht.2]
    -- One of the two votes is certain.
    have hone : (x true : ℝ) = 1 ∨ (x false : ℝ) = 0 := by
      by_contra! h'
      have hx₁ := lt_of_le_of_ne ht.2 h'.1
      have hx₀ := lt_of_le_of_ne hf.1 h'.2.symm
      have h₁ : q * A - (1 - q) * B ≤ 0 := by
        by_contra! h''
        have := le_of_mul_le_mul_right ((one_mul _).trans_le t₁) h''
        linarith
      have h₂ := nonneg_of_mul_nonneg_right f₀ hx₀
      nlinarith
    have hfalse (h₁ : (x true : ℝ) = 1) : (x false : ℝ) = innocentVote q a b := by
      rw [h₁] at hV hW hlt
      have hV' : V = q + (1 - q) * x false := by rw [hV]; ring
      have hW' : W = q * x false + (1 - q) := by rw [hW]; ring
      refine one_sided hq hq₁ hf.1 hlt ?_ fun h₀ => ?_
      · rw [← hV', ← hW']
        exact hCf
      · rw [← hV', ← hW']
        exact nonneg_of_mul_nonneg_right f₀ h₀
    have htrue (h₀ : (x false : ℝ) = 0) : 1 - (x true : ℝ) = innocentVote q b a := by
      rw [h₀] at hV hW hlt
      have hV' : V = 1 - (q * (1 - x true) + (1 - q)) := by rw [hV]; ring
      have hW' : W = 1 - (q + (1 - q) * (1 - x true)) := by rw [hW]; ring
      have hA' : A = (q * (1 - x true) + (1 - q)) ^ b *
          (1 - (q * (1 - (x true : ℝ)) + (1 - q))) ^ a := by rw [hA, hV']; ring
      have hB' : B = (q + (1 - q) * (1 - x true)) ^ b *
          (1 - (q + (1 - q) * (1 - (x true : ℝ)))) ^ a := by rw [hB, hW']; ring
      refine one_sided hq hq₁ (sub_nonneg.2 ht.2) (by linarith) ?_ fun h₀ => ?_
      · rw [← hA', ← hB']
        linarith
      · rw [← hA', ← hB']
        by_contra! h''
        have := le_of_mul_le_mul_right ((one_mul _).trans_le t₁) (by linarith)
        linarith
    rw [guiltyVote_eq]
    rcases hone with h₁ | h₀
    · refine ⟨hfalse h₁, ?_⟩
      by_cases hab : a < b
      · -- This is impossible unless the signals are followed.
        have h := hfalse h₁
        rw [innocentVote, ite_eq_right (by omega)] at h
        linarith [htrue h]
      · rw [innocentVote, ite_eq_right hab, h₁, sub_zero]
    · refine ⟨?_, by linarith [htrue h₀]⟩
      by_cases hab : b < a
      · have h := htrue h₀
        rw [innocentVote, ite_eq_right (by omega)] at h
        exact hfalse (by linarith)
      · rw [innocentVote, ite_eq_right hab, h₀]
  · rintro ⟨h₀, h₁⟩
    have hlt : (x false : ℝ) < x true := by
      rw [h₀, h₁, guiltyVote_eq]
      rcases lt_or_ge b a with hab | hab
      · have := (innocentVote_mem hq hq₁ a b).2
        rw [show innocentVote q b a = 0 by rw [innocentVote, ite_eq_right (by omega)]]
        linarith
      · have := (innocentVote_mem hq hq₁ b a).2
        rw [show innocentVote q a b = 0 by rw [innocentVote, ite_eq_right (by omega)]]
        linarith
    refine ⟨fun y z => ?_, fun h => hlt.ne' (congrArg Subtype.val h)⟩
    have hW₀ : 0 < W := by rw [hW]; nlinarith [mul_pos hq' (hf.1.trans_lt hlt), hf.1]
    have hW₁ : W < 1 := by rw [hW]; nlinarith [ht.2]
    have hV₀ : 0 < V := by rw [hV]; nlinarith [mul_pos hq₀ (hf.1.trans_lt hlt), hf.1]
    have hV₁ : V < 1 := by rw [hV]; nlinarith [ht.2]
    have hA₀ : 0 < A := mul_pos (pow_pos hV₀ a) (pow_pos (sub_pos.2 hV₁) b)
    have hB₀ : 0 < B := mul_pos (pow_pos hW₀ a) (pow_pos (sub_pos.2 hW₁) b)
    rcases lt_trichotomy a b with hab | rfl | hab
    · have hz : (x false : ℝ) = 0 := by rw [h₀, innocentVote, ite_eq_right (by omega)]
      have hu : 1 - (x true : ℝ) = voteAgainst q ((a + 1) / b) := by
        rw [h₁, guiltyVote, ite_eq_left hab]
        ring
      have h := (advantage_eq_zero_iff hq hq₁ (a := b) (b := a) (by omega)
        (sub_nonneg.2 ht.2)).2 hu
      have h' := advantage_eq (q := q) (a := b) (b := a) (1 - (x true : ℝ))
      rw [h, sub_self, mul_zero] at h'
      have hV' : V = 1 - (q * (1 - x true) + (1 - q)) := by rw [hV, hz]; ring
      have hW' : W = 1 - (q + (1 - q) * (1 - x true)) := by rw [hW, hz]; ring
      have hzero : q * A - (1 - q) * B = 0 := by
        rw [hA, hB, hV', hW', sub_sub_cancel, sub_sub_cancel]
        linarith
      rw [hzero, hz]
      have : (1 - q) * A - q * B ≤ 0 := by nlinarith
      nlinarith [z.2.1]
    · have hz : (x false : ℝ) = 0 := by rw [h₀, innocentVote, ite_eq_right (by omega)]
      have ho : (x true : ℝ) = 1 := by rw [h₁, guiltyVote, ite_eq_right (by omega)]
      have hAB : A = B := by
        rw [hA, hB, hV, hW, hz, ho]
        ring
      rw [hz, ho, hAB]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 y.2.2) hB₀.le)
        (by linarith : 0 ≤ 2 * q - 1), mul_nonneg (mul_nonneg z.2.1 hB₀.le)
          (by linarith : 0 ≤ 2 * q - 1)]
    · have ho : (x true : ℝ) = 1 := by rw [h₁, guiltyVote, ite_eq_right (by omega)]
      have hu : (x false : ℝ) = voteAgainst q ((b + 1) / a) := by
        rw [h₀, innocentVote, ite_eq_left hab]
      have h := (advantage_eq_zero_iff hq hq₁ (a := a) (b := b) (by omega) hf.1).2 hu
      have h' := advantage_eq (q := q) (a := a) (b := b) (x false : ℝ)
      rw [h, sub_self, mul_zero] at h'
      have hV' : V = q + (1 - q) * x false := by rw [hV, ho]; ring
      have hW' : W = q * x false + (1 - q) := by rw [hW, ho]; ring
      have hzero : (1 - q) * A - q * B = 0 := by rw [hA, hB, hV', hW']; exact h'
      rw [hzero, ho]
      have : 0 ≤ q * A - (1 - q) * B := by nlinarith
      nlinarith [y.2.2]

/-- The equilibrium exists. -/
theorem existsUnique_isNashEquilibrium_threshold (hq : 1 / 2 < q) (hq₁ : q < 1)
    (hN : Fintype.card N = a + b + 1) :
    ∃! x : Bool → unitInterval,
      (game N q (a + 1)).IsNashEquilibrium (fun _ => x) ∧ x true ≠ x false := by
  have h₀ := innocentVote_mem hq hq₁ a b
  have h₁ := innocentVote_mem hq hq₁ b a
  have hg := guiltyVote_eq q a b
  refine ⟨fun t => if t then ⟨guiltyVote q a b, by constructor <;> linarith⟩
    else ⟨innocentVote q a b, h₀.1, h₀.2.le⟩,
      (isNashEquilibrium_threshold_iff hq hq₁ hN).2 ⟨by simp, by simp⟩, fun y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := (isNashEquilibrium_threshold_iff hq hq₁ hN).1 hy
  funext t
  cases t
  · exact Subtype.ext (by simpa using h₁)
  · exact Subtype.ext (by simpa using h₂)

section Limits

private theorem between {c v w : ℝ} (hw : 0 < w) (hwv : w < v) (hv : v < 1) (hc : 0 < c)
    (hc₁ : c < 1)
    (h : c * Real.log (v / w) = (1 - c) * Real.log ((1 - w) / (1 - v))) : w < c ∧ c < v := by
  have hv₀ := hw.trans hwv
  have hv₁ : 0 < 1 - v := sub_pos.2 hv
  have hw₁ : 0 < 1 - w := by linarith
  have hd : 0 < v - w := sub_pos.2 hwv
  have hc' : 0 < 1 - c := sub_pos.2 hc₁
  have h₁ : Real.log (v / w) < (v - w) / w := by
    have := Real.log_lt_sub_one_of_pos (div_pos hv₀ hw) ((one_lt_div hw).2 hwv).ne'
    rwa [div_sub_one hw.ne'] at this
  have h₂ : (v - w) / v < Real.log (v / w) := by
    have := Real.log_lt_sub_one_of_pos (div_pos hw hv₀) ((div_lt_one hv₀).2 hwv).ne
    rw [div_sub_one hv₀.ne', ← inv_div v w, Real.log_inv] at this
    rw [← neg_sub w v, neg_div]
    linarith
  have h₃ : Real.log ((1 - w) / (1 - v)) < (v - w) / (1 - v) := by
    have := Real.log_lt_sub_one_of_pos (div_pos hw₁ hv₁) ((one_lt_div hv₁).2 (by linarith)).ne'
    rwa [div_sub_one hv₁.ne', show 1 - w - (1 - v) = v - w by ring] at this
  have h₄ : (v - w) / (1 - w) < Real.log ((1 - w) / (1 - v)) := by
    have := Real.log_lt_sub_one_of_pos (div_pos hv₁ hw₁) ((div_lt_one hw₁).2 (by linarith)).ne
    rw [div_sub_one hw₁.ne', ← inv_div (1 - w) (1 - v), Real.log_inv,
      show 1 - v - (1 - w) = -(v - w) by ring, neg_div] at this
    linarith
  constructor
  · have := (mul_lt_mul_of_pos_left h₄ hc').trans_le (h.ge.trans (mul_lt_mul_of_pos_left h₁ hc).le)
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hw₁ hw] at this
    have : (v - w) * ((1 - c) * w) < (v - w) * (c * (1 - w)) := by linarith
    linarith [lt_of_mul_lt_mul_left this hd.le]
  · have := (mul_lt_mul_of_pos_left h₂ hc).trans_le (h.le.trans (mul_lt_mul_of_pos_left h₃ hc').le)
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hv₀ hv₁] at this
    have : (v - w) * (c * (1 - v)) < (v - w) * ((1 - c) * v) := by linarith
    linarith [lt_of_mul_lt_mul_left this hd.le]

/-- If the share `c` of the votes is enough, then the expected shares of the votes for a guilty and
for an innocent defendant are on different sides of `c`. -/
private theorem exists_gap (hq : 1 / 2 < q) (hq₁ : q < 1) {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    ∃ e > 0, ∀ᶠ t in 𝓝 ((1 - c) / c), q * voteAgainst q t + (1 - q) + e < c ∧
      c + e < q + (1 - q) * voteAgainst q t := by
  have hq' : 0 < 1 - q := sub_pos.2 hq₁
  have hq₀ : 0 < q := by linarith
  have hodds := one_lt_odds hq hq₁
  have ht : 0 < (1 - c) / c := div_pos (sub_pos.2 hc₁) hc
  have hr := one_lt_ratio hq hq₁ ht
  have hu := voteAgainst_lt_one hq hq₁ ht
  have heq := (eq_voteAgainst_iff hq hq₁ ht).1 rfl
  have hcont : ContinuousAt (voteAgainst q) ((1 - c) / c) := by
    have h := Real.continuousAt_const_rpow (b := (1 - c) / c) (one_pos.trans hodds).ne'
    exact (continuousAt_const.sub (h.mul continuousAt_const)).div
      ((h.mul continuousAt_const).sub continuousAt_const) (denominator_pos hq hr).ne'
  set u := voteAgainst q ((1 - c) / c)
  have hwv : q * u + (1 - q) < q + (1 - q) * u := by nlinarith
  have hw : 0 < q * u + (1 - q) := by
    by_contra! h
    nlinarith
  have hv : q + (1 - q) * u < 1 := by nlinarith
  obtain ⟨h₁, h₂⟩ := between hw hwv hv hc hc₁ (by
    rw [show 1 - (q * u + (1 - q)) = q * (1 - u) by ring,
      show 1 - (q + (1 - q) * u) = (1 - q) * (1 - u) by ring,
      mul_div_mul_right _ _ (sub_pos.2 hu).ne', heq, mul_div_cancel_right₀ _ hw.ne',
      Real.log_rpow (one_pos.trans hodds), ← mul_assoc, mul_div_cancel₀ _ hc.ne'])
  refine ⟨min (c - (q * u + (1 - q))) (q + (1 - q) * u - c) / 2,
    half_pos (lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)), ?_⟩
  have hm : 0 < min (c - (q * u + (1 - q))) (q + (1 - q) * u - c) :=
    lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)
  have hl := min_le_left (c - (q * u + (1 - q))) (q + (1 - q) * u - c)
  have hr := min_le_right (c - (q * u + (1 - q))) (q + (1 - q) * u - c)
  exact (((hcont.const_mul q).add_const (1 - q)).add_const _ |>.eventually_lt_const
    (by linarith)).and ((hcont.const_mul (1 - q)).const_add q |>.eventually_const_lt
      (by linarith))

end Limits

/-- **Unanimity is special.** In a jury with `n` members, `k n` votes are needed for a conviction,
and the share `k n / n` converges to some `c` between zero and one. For each `n`, take the
equilibrium in which all jurors have the same strategy and the votes depend on the signals. Then the
probabilities that an innocent defendant is convicted and that a guilty one is acquitted vanish.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 12(b), after
Feddersen and Pesendorfer (1998). -/
theorem tendsto_errors_threshold (hq : 1 / 2 < q) (hq₁ : q < 1) {c : ℝ} (hc : 0 < c) (hc₁ : c < 1)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 c))
    {x : ℕ → Bool → unitInterval}
    (h : ∀ᶠ n in atTop, (game (Fin n) q (k n)).IsNashEquilibrium (fun _ => x n) ∧
      x n true ≠ x n false) :
    Tendsto (fun n => convictionProb q (k n) (fun _ : Fin n => x n) false) atTop (𝓝 0) ∧
      Tendsto (fun n => 1 - convictionProb q (k n) (fun _ : Fin n => x n) true) atTop (𝓝 0) := by
  have hq₀ : 0 < q := by linarith
  have hc' : 0 < 1 - c := sub_pos.2 hc₁
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  -- The exponents for more and for fewer than half of the votes.
  have hA : Tendsto (fun n : ℕ => (1 - (k n : ℝ) / n + (n : ℝ)⁻¹) / ((k n : ℝ) / n - (n : ℝ)⁻¹))
      atTop (𝓝 ((1 - c) / c)) := by
    have := ((hk.const_sub 1).add hinv).div (hk.sub hinv) (by rw [sub_zero]; exact hc.ne')
    rwa [add_zero, sub_zero] at this
  have hB : Tendsto (fun n : ℕ => ((k n : ℝ) / n) / (1 - (k n : ℝ) / n)) atTop
      (𝓝 ((1 - (1 - c)) / (1 - c))) := by
    rw [sub_sub_cancel]
    exact hk.div (hk.const_sub 1) hc'.ne'
  obtain ⟨e₁, he₁, hg₁⟩ := exists_gap hq hq₁ hc hc₁
  obtain ⟨e₂, he₂, hg₂⟩ := exists_gap hq hq₁ hc' (by linarith)
  let e := min (min (e₁ / 2) (e₂ / 2)) ((q - 1 / 2) / 2)
  have he : 0 < e := lt_min (lt_min (half_pos he₁) (half_pos he₂)) (by linarith)
  have hee₁ : e ≤ e₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hee₂ : e ≤ e₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hee₃ : e ≤ (q - 1 / 2) / 2 := min_le_right _ _
  have hgap : ∀ᶠ n : ℕ in atTop, 0 < n ∧ n * (voteProb q (x n) false + e) ≤ k n ∧
      k n ≤ n * (voteProb q (x n) true - e) := by
    filter_upwards [h, hA.eventually hg₁, hB.eventually hg₂, eventually_gt_atTop 0,
      hk.eventually_const_lt (show c - e < c by linarith),
      hk.eventually_lt_const (show c < c + e by linarith), hk.eventually_const_lt hc,
      hk.eventually_lt_const hc₁,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (q - 1 / 2))]
      with n hn h₁ h₂ hn₀ hk₁ hk₂ hk₃ hk₄ hn₁
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn₀
    have hkpos : 0 < k n := by
      by_contra! h'
      rw [Nat.le_zero.1 h'] at hk₃
      simp at hk₃
    have hkn : k n < n := by exact_mod_cast (div_lt_one hn').1 hk₄
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt hkpos
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt hkn
    rw [zero_add] at ha
    have hcard : Fintype.card (Fin n) = a + (b + 1) + 1 := by rw [Fintype.card_fin]; omega
    have hnash := hn
    rw [ha] at hnash
    obtain ⟨hf, ht⟩ := (isNashEquilibrium_threshold_iff hq hq₁ hcard).1 hnash
    have hnr : (n : ℝ) = a + (b + 1) + 1 := by exact_mod_cast (Fintype.card_fin n).symm.trans hcard
    have hkr : (k n : ℝ) = a + 1 := by exact_mod_cast ha
    refine ⟨hn₀, ?_⟩
    have hV := voteProb_eq q (x n) true
    have hW := voteProb_eq q (x n) false
    simp only [Bool.not_true, Bool.not_false] at hV hW
    suffices hs : voteProb q (x n) false + e ≤ k n / n ∧ k n / n ≤ voteProb q (x n) true - e by
      exact ⟨by have := (le_div_iff₀ hn').1 hs.1; linarith,
        by have := (div_le_iff₀ hn').1 hs.2; linarith⟩
    rcases lt_trichotomy a (b + 1) with hab | hab | hab
    · rw [innocentVote, ite_eq_right (by omega)] at hf
      rw [guiltyVote, ite_eq_left hab] at ht
      have hexp : ((a : ℝ) + 1) / ((b + 1 : ℕ) : ℝ) = (k n : ℝ) / n / (1 - (k n : ℝ) / n) := by
        rw [one_sub_div hn'.ne', div_div_div_cancel_right₀ hn'.ne', hkr, hnr]
        push_cast
        congr 1
        ring
      rw [hexp] at ht
      rw [hf, ht] at hV hW
      rw [hV, hW]
      constructor <;> linarith [h₂.1, h₂.2]
    · rw [innocentVote, ite_eq_right (by omega)] at hf
      rw [guiltyVote, ite_eq_right (by omega)] at ht
      rw [hf, ht] at hV hW
      have hab' : (a : ℝ) = b + 1 := by exact_mod_cast hab
      have hq2 : 0 < q - 1 / 2 := sub_pos.2 hq
      have h₃ : 1 ≤ n * (q - 1 / 2) := (div_le_iff₀ hq2).1 hn₁
      rw [hV, hW, le_div_iff₀ hn', div_le_iff₀ hn', hkr]
      constructor <;> nlinarith
    · rw [innocentVote, ite_eq_left hab] at hf
      rw [guiltyVote, ite_eq_right (by omega)] at ht
      have hexp : (((b + 1 : ℕ) : ℝ) + 1) / a =
          (1 - (k n : ℝ) / n + (n : ℝ)⁻¹) / ((k n : ℝ) / n - (n : ℝ)⁻¹) := by
        rw [one_sub_div hn'.ne', ← one_div, ← add_div, ← sub_div,
          div_div_div_cancel_right₀ hn'.ne', hkr, hnr]
        push_cast
        congr 1 <;> ring
      rw [hexp] at hf
      rw [hf, ht] at hV hW
      rw [hV, hW]
      constructor <;> linarith [h₁.1, h₁.2]
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * e ^ 2)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos he 2)) 1
  constructor
  · exact squeeze_zero' (Eventually.of_forall fun n => (convictionProb_mem hq₀.le hq₁.le _ _ _).1)
      (hgap.mono fun n hn =>
        convictionProb_le hq₀.le hq₁.le (Fintype.card_fin n) hn.1 he _ _ hn.2.1) hlim
  · exact squeeze_zero'
      (Eventually.of_forall fun n => sub_nonneg.2 (convictionProb_mem hq₀.le hq₁.le _ _ _).2)
      (hgap.mono fun n hn =>
        one_sub_convictionProb_le hq₀.le hq₁.le (Fintype.card_fin n) hn.1 he _ _ hn.2.2) hlim

/-- **The theorem of Feddersen and Pesendorfer.** Let `0 < c < 1`. In a jury with `n ≥ 1` members,
`⌈c n⌉` votes are needed for a conviction. Then there is exactly one equilibrium `x n` in which all
jurors have the same strategy and the votes depend on the signals. Both errors vanish for large `n`.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 12(b). -/
theorem exists_tendsto_errors_ceil (hq : 1 / 2 < q) (hq₁ : q < 1) {c : ℝ} (hc : 0 < c)
    (hc₁ : c < 1) :
    ∃ x : ℕ → Bool → unitInterval,
      (∀ n ≠ 0, ∀ y : Bool → unitInterval,
        (game (Fin n) q ⌈c * n⌉₊).IsNashEquilibrium (fun _ => y) ∧ y true ≠ y false ↔ y = x n) ∧
      Tendsto (fun n : ℕ => convictionProb q ⌈c * n⌉₊ (fun _ : Fin n => x n) false) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => 1 - convictionProb q ⌈c * n⌉₊ (fun _ : Fin n => x n) true) atTop
        (𝓝 0) := by
  have hex (n : ℕ) : ∃ x : Bool → unitInterval, n ≠ 0 → ∀ y : Bool → unitInterval,
      (game (Fin n) q ⌈c * n⌉₊).IsNashEquilibrium (fun _ => y) ∧ y true ≠ y false ↔ y = x := by
    by_cases hn : n = 0
    · exact ⟨fun _ => 0, fun h => absurd hn h⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have h₁ : 0 < ⌈c * n⌉₊ := Nat.ceil_pos.2 (mul_pos hc hn')
    have h₂ : ⌈c * n⌉₊ ≤ n := Nat.ceil_le.2 (mul_le_of_le_one_left hn'.le hc₁.le)
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt h₁
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h₂
    obtain ⟨x, hx, hx'⟩ := existsUnique_isNashEquilibrium_threshold (N := Fin n) (a := a) (b := b)
      hq hq₁ (by rw [Fintype.card_fin]; omega)
    rw [zero_add] at ha
    rw [ha]
    exact ⟨x, fun _ y => ⟨hx' y, fun h => h ▸ hx⟩⟩
  choose x hx using hex
  exact ⟨x, hx, tendsto_errors_threshold hq hq₁ hc hc₁
    ((tendsto_nat_ceil_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop)
    ((eventually_ne_atTop 0).mono fun n hn => (hx n hn (x n)).2 rfl)⟩

end

end Jury

end GameTheoryLib
