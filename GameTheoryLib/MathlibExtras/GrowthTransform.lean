module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic form grows if the weights grow with their factors

Let `M` be a symmetric matrix with nonnegative entries, and let `x` be a vector of weights that add
up to one. Let `F a` be the entry `a` of `M x`, and let `m` be the value of the quadratic form at
`x`. Replace each weight `x a` by `x a * F a / m`. The new weights also add up to one, and the value
of the quadratic form does not fall (`le_quadratic_growth`). It grows, except if `F a = m` for all
weights that are not zero (`lt_quadratic_growth`).

This is a classical inequality of Baum and Eagon for quadratic forms. The proof here only uses
`log r ≤ r - 1`.
-/

namespace GameTheoryLib.MathlibExtras

public section

variable {A : Type*} [Fintype A] {M : A → A → ℝ} {x F : A → ℝ} {m : ℝ}

private theorem sub_one_le_mul_log {r : ℝ} (hr : 0 < r) : r - 1 ≤ r * Real.log r := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
  rw [Real.log_inv] at h
  have h₁ := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_sub, mul_inv_cancel₀ hr.ne'] at h₁
  linarith

private theorem sub_one_lt_mul_log {r : ℝ} (hr : 0 < r) (hr₁ : r ≠ 1) :
    r - 1 < r * Real.log r := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.2 hr) (inv_ne_one.2 hr₁)
  rw [Real.log_inv] at h
  have h₁ := mul_lt_mul_of_pos_left h hr
  rw [mul_sub, mul_inv_cancel₀ hr.ne'] at h₁
  linarith

/-- The value of the form grows at least by this sum. -/
private theorem add_le_quadratic_growth (hM : ∀ a b, 0 ≤ M a b) (hsymm : ∀ a b, M a b = M b a)
    (hx : ∀ a, 0 ≤ x a) (hF : ∀ a, F a = ∑ b, M a b * x b) (hF₀ : ∀ a, 0 < F a) (hm₀ : 0 < m)
    (hm : ∑ a, x a * F a = m) :
    m + 2 * m * ∑ a, x a * (F a / m * Real.log (F a / m)) ≤
      ∑ a, ∑ b, M a b * (x a * F a / m) * (x b * F b / m) := by
  have hr (a : A) : 0 < F a / m := div_pos (hF₀ a) hm₀
  have h₁ (a b : A) : M a b * (x a * x b) * (1 + (Real.log (F a / m) + Real.log (F b / m))) ≤
      M a b * (x a * F a / m) * (x b * F b / m) := by
    have h := Real.log_le_sub_one_of_pos (mul_pos (hr a) (hr b))
    rw [Real.log_mul (hr a).ne' (hr b).ne'] at h
    calc _ ≤ M a b * (x a * x b) * (F a / m * (F b / m)) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (hM a b) (mul_nonneg (hx a) (hx b)))
      _ = _ := by ring
  have hrow (g : A → ℝ) : ∑ a, ∑ b, M a b * (x a * x b) * g a = ∑ a, x a * F a * g a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hF, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hcol (g : A → ℝ) : ∑ a, ∑ b, M a b * (x a * x b) * g b = ∑ a, x a * F a * g a := by
    rw [Finset.sum_comm, ← hrow]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hsymm b a, mul_comm (x b)]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h₁ a b)
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hrow, hcol, hrow]
  simp only [mul_one, hm]
  rw [add_right_inj, ← two_mul, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  field_simp

private theorem sum_weights_sub (hx₁ : ∑ a, x a = 1) (hm₀ : 0 < m) (hm : ∑ a, x a * F a = m) :
    ∑ a, x a * (F a / m - 1) = 0 := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hx₁, ← mul_div_assoc]
  rw [← Finset.sum_div, hm, div_self hm₀.ne', sub_self]

/-- **The quadratic form does not fall** if each weight is multiplied by `F a / m`. -/
theorem le_quadratic_growth (hM : ∀ a b, 0 ≤ M a b) (hsymm : ∀ a b, M a b = M b a)
    (hx : ∀ a, 0 ≤ x a) (hx₁ : ∑ a, x a = 1) (hF : ∀ a, F a = ∑ b, M a b * x b)
    (hF₀ : ∀ a, 0 < F a) (hm₀ : 0 < m) (hm : ∑ a, x a * F a = m) :
    m ≤ ∑ a, ∑ b, M a b * (x a * F a / m) * (x b * F b / m) := by
  refine le_trans ?_ (add_le_quadratic_growth hM hsymm hx hF hF₀ hm₀ hm)
  have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (sub_one_le_mul_log (div_pos (hF₀ a) hm₀)) (hx a)
  rw [sum_weights_sub hx₁ hm₀ hm] at h
  linarith [mul_nonneg (mul_pos two_pos hm₀).le h]

/-- **The quadratic form grows** if there is a weight `x a ≠ 0` with `F a ≠ m`. -/
theorem lt_quadratic_growth (hM : ∀ a b, 0 ≤ M a b) (hsymm : ∀ a b, M a b = M b a)
    (hx : ∀ a, 0 ≤ x a) (hx₁ : ∑ a, x a = 1) (hF : ∀ a, F a = ∑ b, M a b * x b)
    (hF₀ : ∀ a, 0 < F a) (hm₀ : 0 < m) (hm : ∑ a, x a * F a = m) {a : A} (ha : x a ≠ 0)
    (hne : F a ≠ m) :
    m < ∑ a, ∑ b, M a b * (x a * F a / m) * (x b * F b / m) := by
  refine lt_of_lt_of_le ?_ (add_le_quadratic_growth hM hsymm hx hF hF₀ hm₀ hm)
  have h := Finset.sum_lt_sum (fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (sub_one_le_mul_log (div_pos (hF₀ a) hm₀)) (hx a))
    ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left (sub_one_lt_mul_log (div_pos (hF₀ a) hm₀)
      fun h => hne ((div_eq_one_iff_eq hm₀.ne').1 h)) ((hx a).lt_of_ne' ha)⟩
  rw [sum_weights_sub hx₁ hm₀ hm] at h
  linarith [mul_pos (mul_pos two_pos hm₀) h]

end

end GameTheoryLib.MathlibExtras
