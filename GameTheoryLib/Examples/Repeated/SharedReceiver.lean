module

public import GameTheoryLib.Repeated.Learning.SharingGame
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two senders and one receiver

Two senders with the powers `p` and `q` have the same receiver, and the noise is one. The rates `a`
and `b` are possible if `a ≤ log (1 + p)`, `b ≤ log (1 + q)` and `a + b ≤ log (1 + p + q)`. Each
sender chooses a rate and gets it as the payoff if both rates are possible, and nothing otherwise.
The senders learn with fictitious play.

If the first sum of the rates is not the largest one, then the sender with the higher first rate
keeps this rate in the end, and the other one takes the rest. So the result depends on the start. If
both senders start with the same rate, then they can miss each other forever. The start `(0, 0)` is
not covered by the theorem: then each sender asks for the highest own rate, and not for the whole
sum.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 156
and Example 157.
-/

namespace GameTheoryLib.Examples.SharedReceiver

@[expose] public section

open SharingGame Finset

/-- The game of the two senders. -/
noncomputable abbrev rateGame (p q : ℝ) : TwoPlayerGame ℝ ℝ ℝ :=
  game id id (Real.log (1 + p)) (Real.log (1 + q)) (Real.log (1 + p + q))

variable {p q a b : ℝ}

/-- The first rates are suitable if each sender has at least the rate that is left if the other one
sends at the highest rate. In the book, these numbers are `r₁` and `r₂`. -/
theorem isStart (hp : 0 < p) (hq : 0 < q) (ha : Real.log (1 + p / (1 + q)) ≤ a)
    (hb : Real.log (1 + q / (1 + p)) ≤ b) (hab : a + b ≤ Real.log (1 + p + q)) :
    IsStart id (Real.log (1 + p)) (Real.log (1 + q)) (Real.log (1 + p + q)) a b := by
  have h₁ : Real.log (1 + p / (1 + q)) = Real.log (1 + p + q) - Real.log (1 + q) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h₂ : Real.log (1 + q / (1 + p)) = Real.log (1 + p + q) - Real.log (1 + p) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have h₃ : 0 < Real.log (1 + p / (1 + q)) := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have h₄ : 0 < Real.log (1 + q / (1 + p)) := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  exact ⟨strictMono_id.strictMonoOn _, rfl, by linarith, by linarith, hab, by linarith, by linarith,
    by linarith⟩

/-- **The higher first rate wins, first case.** If the second sender starts with the higher rate `b`
and the first sum is not the largest one, then the second sender keeps `b` in the end, and the first
one takes the rest. -/
theorem exists_forall_eq_of_lt (h₁ : IsStart id (Real.log (1 + p)) (Real.log (1 + q))
      (Real.log (1 + p + q)) a b)
    (h₂ : IsStart id (Real.log (1 + q)) (Real.log (1 + p)) (Real.log (1 + p + q)) b a)
    (hab : a < b) (hsum : a + b < Real.log (1 + p + q))
    {s : ℕ → (rateGame p q).toStrategicGame.Profile}
    (hs : (rateGame p q).toStrategicGame.IsFictitiousPlay s) (ha : s 0 .row = a)
    (hb : s 0 .col = b) :
    ∃ T, ∀ t ≥ T, s t .row = Real.log (1 + p + q) - b ∧ s t .col = b := by
  refine exists_forall_eq_right h₁ h₂ hs ha hb ?_
  simp only [id]
  nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hsum)]

/-- **The higher first rate wins, second case.** If the first sender starts with the higher rate `a`
and the first sum is not the largest one, then the first sender keeps `a` in the end, and the second
one takes the rest. -/
theorem exists_forall_eq_of_gt (h₁ : IsStart id (Real.log (1 + p)) (Real.log (1 + q))
      (Real.log (1 + p + q)) a b)
    (h₂ : IsStart id (Real.log (1 + q)) (Real.log (1 + p)) (Real.log (1 + p + q)) b a)
    (hab : b < a) (hsum : a + b < Real.log (1 + p + q))
    {s : ℕ → (rateGame p q).toStrategicGame.Profile}
    (hs : (rateGame p q).toStrategicGame.IsFictitiousPlay s) (ha : s 0 .row = a)
    (hb : s 0 .col = b) :
    ∃ T, ∀ t ≥ T, s t .row = a ∧ s t .col = Real.log (1 + p + q) - a := by
  refine exists_forall_eq_left h₁ h₂ hs ha hb ?_
  simp only [id]
  nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hsum)]

/-- **Equal senders can miss each other forever.** Let both powers be `p`, and let both senders
start with the rate `a`. If `a` is less than the half of the largest sum, then in some fictitious
play, the sum of the rates is never the largest possible one. -/
theorem exists_isFictitiousPlay_forall_add_ne (hp : 0 < p) (ha : Real.log (1 + p / (1 + p)) ≤ a)
    (hsum : a + a < Real.log (1 + p + p)) :
    ∃ s : ℕ → (rateGame p p).toStrategicGame.Profile,
      (rateGame p p).toStrategicGame.IsFictitiousPlay s ∧ s 0 .row = a ∧
        ∀ t, ∃ d, s t = (rateGame p p).profile d d ∧ d + d ≠ Real.log (1 + p + p) := by
  obtain ⟨s, hs, h₀, h⟩ := exists_isFictitiousPlay_forall_ne (isStart hp hp ha ha hsum.le) hsum
  exact ⟨s, hs, h₀, fun t => (h t).imp fun d hd => ⟨hd.1, hd.2.2⟩⟩

/-- **The start with zero.** If both senders start with the rate zero, then each of them asks for
the highest own rate in the second round. This is less than the whole sum. -/
theorem demand_one_of_zero (hp : 0 < p) (hq : 0 < q)
    {s : ℕ → (rateGame p q).toStrategicGame.Profile}
    (hs : (rateGame p q).toStrategicGame.IsFictitiousPlay s) (ha : s 0 .row = (0 : ℝ))
    (hb : s 0 .col = (0 : ℝ)) :
    (s 1 .row = Real.log (1 + p) ∧ s 1 .col = Real.log (1 + q)) ∧
      Real.log (1 + p) < Real.log (1 + p + q) ∧ Real.log (1 + q) < Real.log (1 + p + q) := by
  have hv₁ : Real.log (1 + p) < Real.log (1 + p + q) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hv₂ : Real.log (1 + q) < Real.log (1 + p + q) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hm₁ : 0 < Real.log (1 + p) := Real.log_pos (by linarith)
  have hm₂ : 0 < Real.log (1 + q) := Real.log_pos (by linarith)
  have key {m m' v c : ℝ} {y : ℕ → ℝ} (hm : 0 < m) (hm' : 0 < m') (hv : m < v) (hy : y 0 = 0)
      (h : ∀ d, ∑ k ∈ range 1, share id m m' v d (y k) ≤ ∑ k ∈ range 1, share id m m' v c (y k)) :
      c = m := by
    have h₁ := h m
    rw [sum_range_one, sum_range_one, hy, share, share,
      ite_eq_left ⟨hm.le, le_rfl, le_rfl, hm'.le, by linarith⟩] at h₁
    split_ifs at h₁ with hc
    · exact le_antisymm hc.2.2.1 h₁
    · exact absurd h₁ hm.not_ge
  rw [TwoPlayerGame.isFictitiousPlay_iff_sum_le] at hs
  exact ⟨⟨key (y := fun k => s k .col) hm₁ hm₂ hv₁ hb (hs 0).1,
    key (y := fun k => s k .row) hm₂ hm₁ hv₂ ha (hs 0).2⟩, hv₁, hv₂⟩

end

end GameTheoryLib.Examples.SharedReceiver
