module

public import GameTheoryLib.Examples.NormalForm.SharedChannels

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaving an expensive channel

`K` users share two channels. With `k` users, one channel costs `w * k`, and the other one costs
`1 + w * k`. If `0 ≤ w` and `w * K < 1`, then the potential is maximal only if all users are on the
cheap channel (`potential_lt`).

At the start, all users are on the expensive channel. In each step, one user is drawn and chooses a
channel again. For each noise, after `n` steps the average share of the users on the expensive
channel is at least `(1 - 1 / K) ^ n` (`le_average_share`). So it takes at least
`(K - 1) * log (1 / ε)` steps until this share is at most `ε` (`le_of_average_share_le`).

This is a congestion game with increasing costs. Compare Lasaulce & Tembine, *Game Theory and
Learning for Wireless Networks* (2011), Example 153, which states a time of the order
`K * log (log K) + log (1 / ε)`. In the bound here, `log (1 / ε)` has the factor `K - 1`.
-/

namespace GameTheoryLib.Examples.ExpensiveChannel

@[expose] public section

open Convexity MathlibExtras StrategicGame SharedChannels

variable {N : Type*} [Fintype N] {w : ℝ}

/-- The cost of a channel without its users: `true` is the expensive channel. -/
def price (c : Bool) : ℝ := if c then 1 else 0

/-- All users choose the channel `c`. -/
def all (N : Type*) [Fintype N] (w : ℝ) (c : Bool) : (game N price w).Profile := fun _ => c

/-- The share of the users on the expensive channel. -/
noncomputable def share (σ : N → Bool) : ℝ := (∑ i, if σ i then 1 else 0) / Fintype.card N

variable [DecidableEq N]

omit [DecidableEq N] in
/-- **All users on the cheap channel** is the only profile with the highest potential. -/
theorem potential_lt (hw : 0 ≤ w) (hwK : w * Fintype.card N < 1) {σ : (game N price w).Profile}
    (hσ : σ ≠ all N w false) : (congestion N price w).rosenthalPotential σ <
      (congestion N price w).rosenthalPotential (all N w false) := by
  classical
  -- If a user leaves the expensive channel, then the potential grows.
  have hmove (τ : (game N price w).Profile) (hτ : τ ≠ all N w false) :
      ∃ ρ, (congestion N price w).rosenthalPotential τ <
        (congestion N price w).rosenthalPotential ρ := by
    obtain ⟨i, hi⟩ : ∃ i, τ i = true := by
      by_contra! h
      exact hτ (funext fun i => Bool.eq_false_iff.2 (h i))
    refine ⟨deviate τ i false, ?_⟩
    have h := isExactPotential (N := N) (q := price) (w := w) τ i false
    have h₁ : (game N price w).payoff τ i ≤ -1 := by
      change -(congestion N price w).playerCost τ i ≤ -1
      rw [playerCost_eq, hi]
      have : 0 ≤ w * ∑ l, if τ l = true then (1 : ℝ) else 0 :=
        mul_nonneg hw (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      simp only [price, ite_true]
      linarith
    have h₂ : -1 < (game N price w).payoff (deviate τ i false) i := by
      change -1 < -(congestion N price w).playerCost (deviate τ i false) i
      rw [playerCost_eq, deviate_self]
      have h₃ : ∑ l, (if deviate τ i false l = false then (1 : ℝ) else 0) ≤ Fintype.card N := by
        refine (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => ?_).trans (by simp)
        split_ifs <;> norm_num
      have h₄ := mul_le_mul_of_nonneg_left h₃ hw
      rw [show price false = 0 by simp [price]]
      linarith
    linarith
  obtain ⟨μ, hμ⟩ := Finite.exists_max (congestion N price w).rosenthalPotential
  have h₁ : μ = all N w false := by
    by_contra hne
    obtain ⟨ρ, hρ⟩ := hmove μ hne
    exact (hμ ρ).not_gt hρ
  obtain ⟨ρ, hρ⟩ := hmove σ hσ
  exact hρ.trans_le (h₁ ▸ hμ ρ)

/-- **The expensive channel empties slowly.** All `K` users start there. After `n` steps, the
average share of the users on this channel is at least `(1 - 1 / K) ^ n`, for each noise. -/
theorem le_average_share [Nonempty N] {m : StdSimplex ℝ N}
    (hm : ∀ i, m.weights i = 1 / Fintype.card N) (η : ℝ) (n : ℕ) :
    (1 - 1 / Fintype.card N : ℝ) ^ n ≤
      ((game N price w).logitLaw η m (.single (all N w true)) n).iConvexComb share := by
  set p := (game N price w).logitLaw η m (.single (all N w true)) n
  have h (i : N) : (1 - 1 / Fintype.card N : ℝ) ^ n ≤
      p.iConvexComb fun σ => if σ i then 1 else 0 := by
    have h₁ := le_sum_logitLaw_single η m (all N w true) i n
    rw [hm] at h₁
    refine h₁.trans (le_of_eq ?_)
    rw [iConvexComb_eq_univ_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun σ _ => by simp [all, p]; congr
  have hK : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have h₁ : p.iConvexComb share =
      (∑ i, p.iConvexComb fun σ => if σ i then (1 : ℝ) else 0) / Fintype.card N := by
    simp only [iConvexComb_eq_univ_sum, share]
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by rw [← Finset.mul_sum, mul_div_assoc]
  rw [h₁, le_div_iff₀ hK]
  have h₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₂
  linarith

/-- **A bound for the time.** All `K ≥ 2` users start on the expensive channel. If the average share
of the users on this channel is at most `ε` after `n` steps, then `n ≥ (K - 1) * log (1 / ε)`. -/
theorem le_of_average_share_le [Nontrivial N] {m : StdSimplex ℝ N}
    (hm : ∀ i, m.weights i = 1 / Fintype.card N) {η ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : ((game N price w).logitLaw η m (.single (all N w true)) n).iConvexComb share ≤ ε) :
    ((Fintype.card N : ℝ) - 1) * Real.log (1 / ε) ≤ n := by
  have hK : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast Fintype.one_lt_card (α := N)
  have h := (le_average_share hm η n).trans hn
  set K : ℝ := (Fintype.card N : ℝ)
  have h₁ : 0 < K - 1 := by linarith
  have hexp : Real.exp (-(1 / (K - 1))) ≤ 1 - 1 / K := by
    have h₂ : 1 - 1 / K = (1 / (K - 1) + 1)⁻¹ := by
      have h₃ : K ≠ 0 := by linarith
      rw [show 1 / (K - 1) + 1 = K / (K - 1) by field_simp; ring, inv_div, sub_div, div_self h₃]
    rw [h₂, Real.exp_neg]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
  have h₂ := (pow_le_pow_left₀ (Real.exp_pos _).le hexp n).trans h
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le hε] at h₂
  rw [one_div, Real.log_inv, mul_comm, ← le_div_iff₀ h₁]
  have h₃ : (n : ℝ) * -(1 / (K - 1)) = -(n / (K - 1)) := by ring
  linarith

end

end GameTheoryLib.Examples.ExpensiveChannel
