module

public import GameTheoryLib.NormalForm.DiscontinuousExistence

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.OrderClosed

/-!
# Two base stations on a street

Two operators each choose a place for a base station on a street from `0` to `1`. Every user
connects to the nearest station. The share of the users who live between `0` and `t` is `F t`, where
`F` is continuous. At the same place, both stations get half of the users.

The payoffs jump: if a station passes the other one, then it suddenly serves the other side of the
street. But the sum of the payoffs is always one, and a station can always move away a little from
the other one. So Reny's theorem gives an equilibrium (`exists_isNashEquilibrium`), without any
computation.
-/

namespace GameTheoryLib.Examples.StationsOnStreet

@[expose] public section

open Filter Function Set Topology

/-- Two stations between `0` and `1`. The share of the users up to the point `t` is `F t`. -/
noncomputable def game (F : ℝ → ℝ) : ConstrainedGame Bool (fun _ => ℝ) ℝ where
  actions _ := Icc 0 1
  payoff x i := if x i < x (!i) then F ((x i + x (!i)) / 2)
    else if x (!i) < x i then 1 - F ((x i + x (!i)) / 2) else 1 / 2

variable {F : ℝ → ℝ}

private theorem ownPayoff_eq (x : Bool → ℝ) (i : Bool) (a : ℝ) :
    (game F).ownPayoff x i a = if a < x (!i) then F ((a + x (!i)) / 2)
      else if x (!i) < a then 1 - F ((a + x (!i)) / 2) else 1 / 2 := by
  simp [ConstrainedGame.ownPayoff, game]

/-- The two stations share all users. -/
theorem sum_payoff (x : Bool → ℝ) : ∑ i, (game F).payoff x i = 1 := by
  simp only [Fintype.sum_bool, game, Bool.not_true, Bool.not_false]
  rcases lt_trichotomy (x true) (x false) with h | h | h
  · simp [h, h.not_gt, add_comm]
  · simp [h]
    norm_num
  · simp [h, h.not_gt, add_comm]

private theorem secures_left (hF : Continuous F) {x : Bool → ℝ} {i : Bool} {a α : ℝ}
    (ha : a < x (!i)) (hα : α < F ((a + x (!i)) / 2)) : (game F).Secures x i a α := by
  have hc : Continuous fun y : Bool → ℝ => F ((a + y (!i)) / 2) := by fun_prop
  have h₁ : ∀ᶠ y in 𝓝 x, a < y (!i) := (continuous_apply (!i)).continuousAt.eventually
    (eventually_gt_nhds ha)
  have h₂ : ∀ᶠ y in 𝓝 x, α < F ((a + y (!i)) / 2) := hc.continuousAt.eventually
    (eventually_gt_nhds hα)
  refine nhdsWithin_le_nhds ?_
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [ownPayoff_eq, ite_eq_left hy₁]
  exact hy₂.le

private theorem secures_right (hF : Continuous F) {x : Bool → ℝ} {i : Bool} {a α : ℝ}
    (ha : x (!i) < a) (hα : α < 1 - F ((a + x (!i)) / 2)) : (game F).Secures x i a α := by
  have hc : Continuous fun y : Bool → ℝ => 1 - F ((a + y (!i)) / 2) := by fun_prop
  have h₁ : ∀ᶠ y in 𝓝 x, y (!i) < a := (continuous_apply (!i)).continuousAt.eventually
    (eventually_lt_nhds ha)
  have h₂ : ∀ᶠ y in 𝓝 x, α < 1 - F ((a + y (!i)) / 2) := hc.continuousAt.eventually
    (eventually_gt_nhds hα)
  refine nhdsWithin_le_nhds ?_
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [ownPayoff_eq, ite_eq_right hy₁.not_gt, ite_eq_left hy₁]
  exact hy₂.le

/-- A station can keep almost its users if the other one moves a little. -/
theorem isPayoffSecure (hF : Continuous F) (h₀ : F 0 = 0) (h₁ : F 1 = 1) :
    (game F).IsPayoffSecure := by
  intro x hx i ε hε
  have hxi : x i ∈ Icc (0 : ℝ) 1 := hx i (mem_univ i)
  have hxj : x (!i) ∈ Icc (0 : ℝ) 1 := hx (!i) (mem_univ _)
  have hpay : (game F).payoff x i = if x i < x (!i) then F ((x i + x (!i)) / 2)
    else if x (!i) < x i then 1 - F ((x i + x (!i)) / 2) else 1 / 2 := rfl
  rcases lt_trichotomy (x i) (x (!i)) with h | h | h
  · refine ⟨x i, hxi, secures_left hF h ?_⟩
    rw [hpay, ite_eq_left h]
    linarith
  · rw [hpay, h, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    set c := x (!i) with hc
    -- Move to the side with more users.
    rcases le_total (1 / 2) (F c) with hle | hle
    · have hc₀ : 0 < c := lt_of_le_of_ne hxj.1 fun h => by
        rw [← h, h₀] at hle
        norm_num at hle
      have hev : ∀ᶠ a in 𝓝[<] c, 1 / 2 - ε < F ((a + c) / 2) := by
        have : ContinuousAt (fun a => F ((a + c) / 2)) c := by fun_prop
        refine nhdsWithin_le_nhds (this.eventually (eventually_gt_nhds ?_))
        beta_reduce
        rw [add_self_div_two]
        linarith
      obtain ⟨a, ha, h₂⟩ := (hev.and (Ioo_mem_nhdsLT hc₀)).exists
      exact ⟨a, ⟨h₂.1.le, h₂.2.le.trans hxj.2⟩, secures_left hF h₂.2 ha⟩
    · have hc₁ : c < 1 := lt_of_le_of_ne hxj.2 fun h => by
        rw [h, h₁] at hle
        norm_num at hle
      have hev : ∀ᶠ a in 𝓝[>] c, 1 / 2 - ε < 1 - F ((a + c) / 2) := by
        have : ContinuousAt (fun a => 1 - F ((a + c) / 2)) c := by fun_prop
        refine nhdsWithin_le_nhds (this.eventually (eventually_gt_nhds ?_))
        beta_reduce
        rw [add_self_div_two]
        linarith
      obtain ⟨a, ha, h₂⟩ := (hev.and (Ioo_mem_nhdsGT hc₁)).exists
      exact ⟨a, ⟨hxj.1.trans h₂.1.le, h₂.2.le⟩, secures_right hF h₂.1 ha⟩
  · refine ⟨x i, hxi, secures_right hF h ?_⟩
    rw [hpay, ite_eq_right h.not_gt, ite_eq_left h]
    linarith

/-- **An equilibrium for every distribution of the users.** Let `F` be continuous and monotone, with
`F 0 = 0` and `F 1 = 1`. Then there are places for the two stations such that no operator wants to
move the own station. -/
theorem exists_isNashEquilibrium (hF : Continuous F) (hm : Monotone F) (h₀ : F 0 = 0)
    (h₁ : F 1 = 1) : ∃ σ, (game F).toStrategicGame.IsNashEquilibrium σ := by
  refine ConstrainedGame.exists_isNashEquilibrium_of_isBetterReplySecure
    (fun _ => ⟨0, left_mem_Icc.2 zero_le_one⟩) (fun _ => isCompact_Icc) ⟨1, fun x hx i => ?_⟩
    (fun x hx i r => ?_) ((isPayoffSecure hF h₀ h₁).isBetterReplySecure ?_)
  · have hz : (x i + x (!i)) / 2 ∈ Icc (0 : ℝ) 1 := by
      have h₂ : x i ∈ Icc (0 : ℝ) 1 := hx i (mem_univ i)
      have h₃ : x (!i) ∈ Icc (0 : ℝ) 1 := hx (!i) (mem_univ _)
      constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]
    have h₂ := h₀.symm.trans_le (hm hz.1)
    have h₃ := (hm hz.2).trans_eq h₁
    rw [abs_le]
    dsimp only [game]
    split_ifs <;> constructor <;> linarith
  · refine OrdConnected.convex ⟨fun p hp q hq b hb => ⟨⟨hp.1.1.trans hb.1, hb.2.trans hq.1.2⟩, ?_⟩⟩
    have hp₂ := hp.2
    have hq₂ := hq.2
    rw [ownPayoff_eq] at hp₂ hq₂ ⊢
    rcases lt_trichotomy b (x (!i)) with h | h | h
    · rw [ite_eq_left (hb.1.trans_lt h)] at hp₂
      rw [ite_eq_left h]
      exact hp₂.trans (hm (by linarith [hb.1]))
    · subst h
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      rcases hb.1.eq_or_lt with h | h
      · simpa [h] using hp₂
      rcases hb.2.eq_or_lt with h' | h'
      · simpa [h'] using hq₂
      rw [ite_eq_left h] at hp₂
      rw [ite_eq_right h'.not_gt, ite_eq_left h'] at hq₂
      have h₂ := hm (show (p + x (!i)) / 2 ≤ x (!i) by linarith)
      have h₃ := hm (show x (!i) ≤ (q + x (!i)) / 2 by linarith)
      linarith
    · have h' := h.trans_le hb.2
      rw [ite_eq_right h'.not_gt, ite_eq_left h'] at hq₂
      rw [ite_eq_right h.not_gt, ite_eq_left h]
      have := hm (show (b + x (!i)) / 2 ≤ (q + x (!i)) / 2 by linarith [hb.2])
      linarith
  · simp only [sum_payoff]
    exact continuousOn_const

end

end GameTheoryLib.Examples.StationsOnStreet
