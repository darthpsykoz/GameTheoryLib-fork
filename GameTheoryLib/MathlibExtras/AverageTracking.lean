module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequences with given frequencies

For finitely many objects with given weights, there is a sequence of objects in which each object
appears about as often as its weight says. The error in the first `n` steps is bounded by
a constant that does not depend on `n` or on the weights. In each step, take an object that has not
appeared often enough.
-/

namespace GameTheoryLib.MathlibExtras

public section

variable {ι : Type*} [Fintype ι]

/-- A sequence of objects whose sums follow a weighted sum, for every function `f` on the objects.
The error does not grow with the number of steps. -/
theorem exists_tracking_sequence (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1) :
    ∃ k : ℕ → ι, ∀ (f : ι → ℝ) (M : ℝ), (∀ j, |f j| ≤ M) → ∀ n : ℕ,
      |∑ t ∈ Finset.range n, f (k t) - n * ∑ j, w j * f j| ≤ (Fintype.card ι : ℝ) ^ 2 * M := by
  classical
  -- `d j` is how often `j` is missing.
  let D := {d : ι → ℝ // (∀ j, -1 ≤ d j) ∧ ∑ j, d j = 0}
  have hnext (d : D) : ∃ j, 0 < d.1 j + w j := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => h j
    rw [Finset.sum_add_distrib, d.2.2, hw₁] at this
    linarith
  choose next hpos using hnext
  let step (d : D) : D := ⟨fun j => d.1 j + w j - if j = next d then 1 else 0, fun j => by
    beta_reduce
    split_ifs with h
    · subst h
      linarith [hpos d]
    · linarith [d.2.1 j, hw j], by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, d.2.2, hw₁]
    simp⟩
  let d (n : ℕ) : D := step^[n] ⟨0, fun j => by simp, by simp⟩
  have hstep (n : ℕ) : d (n + 1) = step (d n) := Function.iterate_succ_apply' _ _ _
  have hsum (f : ι → ℝ) (n : ℕ) :
      ∑ j, (d n).1 j * f j = n * ∑ j, w j * f j - ∑ t ∈ Finset.range n, f (next (d t)) := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [hstep, Finset.sum_range_succ]
      simp only [step, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ih,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      push_cast
      ring
  have habs (n : ℕ) (j : ι) : |(d n).1 j| ≤ Fintype.card ι := by
    have h₁ : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
    refine abs_le.2 ⟨by linarith [(d n).2.1 j], ?_⟩
    have h₂ := Finset.single_le_sum (f := fun j => (d n).1 j + 1)
      (fun j _ => by linarith [(d n).2.1 j]) (Finset.mem_univ j)
    simp only [Finset.sum_add_distrib, (d n).2.2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, zero_add] at h₂
    linarith
  refine ⟨fun t => next (d t), fun f M hM n => ?_⟩
  rw [abs_sub_comm, ← hsum]
  calc |∑ j, (d n).1 j * f j| ≤ ∑ j, |(d n).1 j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, (Fintype.card ι : ℝ) * M := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (habs n j) (hM j) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) ^ 2 * M := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end

end GameTheoryLib.MathlibExtras
