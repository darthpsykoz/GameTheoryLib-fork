module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite Markov chains that need a long time

Start a finite Markov chain with a law that is at most `C` times a stationary law `q`. Then this
holds at each later time. So if the chain can only reach a set `B` from the states in `D`, then
the probability of `B` grows by at most `C * q D` in each step. If `D` has a small probability in
the stationary law, then the chain needs a long time to reach `B`.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

variable {S : Type*} [Finite S] {P : S → StdSimplex ℝ S} {p q : StdSimplex ℝ S} {C : ℝ}

/-- If the first law is at most `C` times a stationary law, then so are all later laws. -/
theorem weights_iterate_le_mul (hq : q.iConvexComb P = q)
    (h : ∀ s, p.weights s ≤ C * q.weights s) (n : ℕ) (s : S) :
    (((fun r : StdSimplex ℝ S => r.iConvexComb P)^[n]) p).weights s ≤ C * q.weights s := by
  let := Fintype.ofFinite S
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    rw [Function.iterate_succ_apply', weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
    conv_rhs => rw [← hq, weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih t) ((P t).weights_nonneg s)

/-- **A narrow passage makes the chain slow.** Only the states in `B` and `D` can lead to `B`. Then
after `n` steps, the probability of `B` is at most its first value plus `n * C * q D`. -/
theorem sum_weights_iterate_le {B D : Finset S} (hq : q.iConvexComb P = q)
    (h : ∀ s, p.weights s ≤ C * q.weights s)
    (hB : ∀ s, s ∉ B → s ∉ D → ∀ t ∈ B, (P s).weights t = 0) (n : ℕ) :
    ∑ s ∈ B, (((fun r : StdSimplex ℝ S => r.iConvexComb P)^[n]) p).weights s ≤
      ∑ s ∈ B, p.weights s + n * (C * ∑ s ∈ D, q.weights s) := by
  classical
  let := Fintype.ofFinite S
  induction n with
  | zero => simp
  | succ n ih =>
    set r := ((fun r : StdSimplex ℝ S => r.iConvexComb P)^[n]) p with hr
    have hone (s : S) : ∑ t ∈ B, (P s).weights t ≤ 1 := by
      rw [← (P s).total_of_fintype]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        fun t _ _ => (P s).weights_nonneg t
    have hstep : ∑ t ∈ B, (r.iConvexComb P).weights t ≤
        ∑ s ∈ B, r.weights s + ∑ s ∈ D, r.weights s := by
      simp only [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
      rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
      have h₁ : ∑ s with s ∈ B, ∑ t ∈ B, r.weights s * (P s).weights t ≤
          ∑ s ∈ B, r.weights s := by
        rw [Finset.filter_univ_mem]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (r.weights_nonneg s) (hone s)
      have h₂ : ∑ s with s ∉ B, ∑ t ∈ B, r.weights s * (P s).weights t ≤
          ∑ s ∈ D, r.weights s := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ D)]
        have h₃ : ∑ s ∈ {s | s ∉ B} with s ∉ D, ∑ t ∈ B, r.weights s * (P s).weights t = 0 := by
          refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rw [hB s hs.1 hs.2 t ht, mul_zero]
        rw [h₃, add_zero]
        refine (Finset.sum_le_sum fun s _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => r.weights s)
            (fun s hs => (Finset.mem_filter.1 hs).2) fun s _ _ => r.weights_nonneg s)
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (r.weights_nonneg s) (hone s)
      exact add_le_add h₁ h₂
    have hD : ∑ s ∈ D, r.weights s ≤ C * ∑ s ∈ D, q.weights s := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => weights_iterate_le_mul hq h n s
    rw [Function.iterate_succ_apply', ← hr]
    push_cast
    linarith

end

end GameTheoryLib.MathlibExtras
