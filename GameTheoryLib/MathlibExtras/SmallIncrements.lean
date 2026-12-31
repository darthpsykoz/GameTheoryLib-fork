module

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A function with small increments is constant

If the increments of a function are at most the length of the step times the increment of another
function, then the function is constant: cut the interval into many equal steps and add. No
continuity is needed. If only the increments in one direction are small, then the function is
monotone.
-/

namespace GameTheoryLib.MathlibExtras

public section

/-- If `D y - D x ≤ (F y - F x) * (y - x)` for all points `x ≤ y` of an interval, then `D` is not
larger at the right end. -/
theorem le_of_sub_le_sub_mul_sub {D F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → D y - D x ≤ (F y - F x) * (y - x)) :
    D b ≤ D a := by
  have key (n : ℕ) : (n + 1) * (D b - D a) ≤ (F b - F a) * (b - a) := by
    set x : ℕ → ℝ := fun k => a + k * ((b - a) / (n + 1)) with hx
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hstep : 0 ≤ (b - a) / (n + 1) := div_nonneg (sub_nonneg.2 hab) hpos.le
    have h0 : x 0 = a := by simp [hx]
    have h1 : x (n + 1) = b := by simp only [hx]; push_cast; field_simp; ring
    have hle (k : ℕ) : x k ≤ x (k + 1) := by simp only [hx]; push_cast; linarith
    have hmono : Monotone x := monotone_nat_of_le_succ hle
    have hmem (k : ℕ) (hk : k ≤ n + 1) : x k ∈ Set.Icc a b :=
      ⟨h0 ▸ hmono (Nat.zero_le k), h1 ▸ hmono hk⟩
    have hsum : D b - D a ≤ (F b - F a) * ((b - a) / (n + 1)) := by
      calc D b - D a = ∑ k ∈ Finset.range (n + 1), (D (x (k + 1)) - D (x k)) := by
            rw [Finset.sum_range_sub fun k => D (x k), h0, h1]
        _ ≤ ∑ k ∈ Finset.range (n + 1), (F (x (k + 1)) - F (x k)) * ((b - a) / (n + 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' := Finset.mem_range.1 hk
            refine (h _ (hmem k hk'.le) _ (hmem (k + 1) hk') (hle k)).trans_eq ?_
            congr 1
            simp only [hx]; push_cast; ring
        _ = _ := by
            rw [← Finset.sum_mul, Finset.sum_range_sub fun k => F (x k), h0, h1]
    calc (n + 1) * (D b - D a) ≤ (n + 1) * ((F b - F a) * ((b - a) / (n + 1))) := by gcongr
      _ = _ := by field_simp
  by_contra! hlt
  have hpos : 0 < D b - D a := sub_pos.2 hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((F b - F a) * (b - a) / (D b - D a))
  rw [div_lt_iff₀ hpos] at hn
  nlinarith [key n]

/-- If `|D y - D x| ≤ (F y - F x) * (y - x)` for all points `x ≤ y` of an interval, then `D` has the
same value at both ends. -/
theorem eq_of_abs_sub_le_sub_mul_sub {D F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → |D y - D x| ≤ (F y - F x) * (y - x)) :
    D b = D a := by
  have h₁ := le_of_sub_le_sub_mul_sub hab fun x hx y hy hxy =>
    (le_abs_self _).trans (h x hx y hy hxy)
  have h₂ := le_of_sub_le_sub_mul_sub (D := fun x => -D x) (F := F) hab fun x hx y hy hxy => by
    linarith [neg_abs_le (D y - D x), h x hx y hy hxy]
  linarith

end

end GameTheoryLib.MathlibExtras
