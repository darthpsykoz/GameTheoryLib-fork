module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Errors that shrink when their owners take turns

Finitely many players have errors. In each step, some players update. If all errors are at most
`M`, then the new error of a player who updates is at most `κ * M`, for a fixed `κ < 1`. The errors
of the others do not grow. If every player updates again and again, then all errors converge to
zero. The players can take turns, update at the same time, or follow any other schedule.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Topology

variable {N : Type*} {κ M : ℝ} {d : ℕ → N → ℝ} {S : ℕ → Set N}

/-- If all players update in each step, then the errors shrink geometrically. -/
theorem error_le_pow_mul (hupd : ∀ t M, (∀ j, d t j ≤ M) → ∀ i, d (t + 1) i ≤ κ * M)
    (h₀ : ∀ i, d 0 i ≤ M) (t : ℕ) (i : N) : d t i ≤ κ ^ t * M := by
  induction t generalizing i with
  | zero => simpa using h₀ i
  | succ t ih =>
    rw [pow_succ', mul_assoc]
    exact hupd t _ ih i

/-- **If every player updates again and again, then all errors converge to zero.** -/
theorem tendsto_error_zero [Finite N] (hκ : 0 ≤ κ) (hκ' : κ < 1) (hd : ∀ t i, 0 ≤ d t i)
    (hupd : ∀ t M, (∀ j, d t j ≤ M) → ∀ i ∈ S t, d (t + 1) i ≤ κ * M)
    (hstay : ∀ t, ∀ i ∉ S t, d (t + 1) i ≤ d t i) (hS : ∀ i, ∃ᶠ t in atTop, i ∈ S t) (i : N) :
    Tendsto (fun t => d t i) atTop (𝓝 0) := by
  -- A bound for all errors stays a bound.
  have hbound {T : ℕ} {M : ℝ} (h : ∀ j, d T j ≤ M) (t : ℕ) (ht : T ≤ t) (j : N) : d t j ≤ M := by
    have hM : 0 ≤ M := (hd T j).trans (h j)
    induction t, ht using Nat.le_induction generalizing j with
    | base => exact h j
    | succ t _ ih =>
      by_cases hj : j ∈ S t
      · exact (hupd t M ih j hj).trans (mul_le_of_le_one_left hM hκ'.le)
      · exact (hstay t j hj).trans (ih j)
  -- After every player has updated, the bound is smaller by the factor `κ`.
  have hstep {T : ℕ} {M : ℝ} (h : ∀ j, d T j ≤ M) : ∃ T', ∀ j, d T' j ≤ κ * M := by
    have hj (j : N) : ∀ᶠ t in atTop, d t j ≤ κ * M := by
      obtain ⟨t₀, ht₀, hS₀⟩ := (frequently_atTop.1 (hS j)) T
      refine eventually_atTop.2 ⟨t₀ + 1, fun t ht => ?_⟩
      induction t, ht using Nat.le_induction with
      | base => exact hupd t₀ M (hbound h t₀ ht₀) j hS₀
      | succ t ht ih =>
        by_cases hj : j ∈ S t
        · exact hupd t M (hbound h t (ht₀.trans (Nat.le_of_succ_le ht))) j hj
        · exact (hstay t j hj).trans ih
    exact (eventually_all.2 hj).exists
  obtain ⟨M, hM⟩ := Set.finite_range (d 0) |>.bddAbove
  have hpow (n : ℕ) : ∃ T, ∀ j, d T j ≤ κ ^ n * M := by
    induction n with
    | zero => exact ⟨0, fun j => by simpa using hM ⟨j, rfl⟩⟩
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      simpa only [pow_succ', mul_assoc] using hstep hT
  have hlim : Tendsto (fun n => κ ^ n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ').mul_const M
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨T, hT⟩ := hpow n
  refine ⟨T, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd t i)]
  exact (hbound hT t ht i).trans_lt hn

end

end GameTheoryLib.MathlibExtras
