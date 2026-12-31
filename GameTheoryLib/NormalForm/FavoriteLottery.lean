module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lottery for each preference

A player compares lotteries over finitely many outcomes by the expected utility. We want to find out
the utility `u` of the player. So we offer one lottery `favoriteLottery v` for each possible utility
`v`, and the player chooses one of them. If two utilities do not give the same preferences, then a
player with the utility `u` strictly prefers the lottery for `u` to the lottery for `v`
(`expectedUtility_favoriteLottery_lt`). So the choice reveals the preferences.

To find these lotteries, start with equal probabilities, and move a fixed distance in the direction
in which the expected utility grows fastest. Different preferences have different directions.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.3.2, states
that such lotteries exist (Abreu and Matsushima). The explicit choice here is our own.
-/

namespace GameTheoryLib

public section

open Convexity Finset

variable {A : Type*}

/-- Two utilities give the same preferences over lotteries: one is a positive multiple of the other
one, plus a constant. -/
@[expose] def SamePreferences (u v : A → ℝ) : Prop :=
  ∃ c > 0, ∃ d, ∀ a, v a = c * u a + d

/-- The expected utility of a lottery. -/
@[expose] noncomputable def expectedUtility (u : A → ℝ) (x : StdSimplex ℝ A) : ℝ :=
  x.iConvexComb u

variable [Fintype A]

/-- The difference of a utility from its average. -/
private noncomputable def centered (u : A → ℝ) (a : A) : ℝ := u a - (∑ b, u b) / Fintype.card A

/-- The length of the centered utility. -/
private noncomputable def size (u : A → ℝ) : ℝ := √(∑ a, centered u a ^ 2)

/-- The direction in which the expected utility grows fastest. It is zero for a constant utility. -/
private noncomputable def direction (u : A → ℝ) (a : A) : ℝ := centered u a / size u

private theorem sum_centered [Nonempty A] (u : A → ℝ) : ∑ a, centered u a = 0 := by
  have : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem sum_direction [Nonempty A] (u : A → ℝ) : ∑ a, direction u a = 0 := by
  simp only [direction, ← sum_div, sum_centered, zero_div]

private theorem size_nonneg (u : A → ℝ) : 0 ≤ size u := Real.sqrt_nonneg _

private theorem size_sq (u : A → ℝ) : size u ^ 2 = ∑ a, centered u a ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private theorem abs_direction_le (u : A → ℝ) (a : A) : |direction u a| ≤ 1 := by
  rw [direction, abs_div, abs_of_nonneg (size_nonneg u)]
  refine div_le_one_of_le₀ (abs_le_of_sq_le_sq ?_ (size_nonneg u)) (size_nonneg u)
  rw [size_sq]
  exact single_le_sum (f := fun a => centered u a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)

/-- The favorite lottery for the utility `u`, among lotteries that are close to equal
probabilities. For a constant utility, it has equal probabilities. -/
noncomputable def favoriteLottery [Nonempty A] (u : A → ℝ) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a =>
    (Fintype.card A : ℝ)⁻¹ + (Fintype.card A : ℝ)⁻¹ * direction u a
  nonneg a := by
    have h₁ : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have h₂ := (abs_le.1 (abs_direction_le u a)).1
    have h₃ : 0 ≤ (Fintype.card A : ℝ)⁻¹ * (1 + direction u a) :=
      mul_nonneg (inv_nonneg.2 h₁.le) (by linarith)
    simpa [mul_add] using h₃
  total := by
    have h₁ : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, sum_add_distrib, ← mul_sum,
      sum_direction, sum_const, card_univ, nsmul_eq_mul, mul_zero, add_zero]
    exact mul_inv_cancel₀ h₁

variable [Nonempty A]

private theorem expectedUtility_favoriteLottery (u v : A → ℝ) :
    expectedUtility u (favoriteLottery v) = (∑ a, u a) / Fintype.card A +
      (Fintype.card A : ℝ)⁻¹ * ∑ a, centered u a * direction v a := by
  have h₁ : ∑ a, centered u a * direction v a = ∑ a, u a * direction v a := by
    simp only [centered, sub_mul, sum_sub_distrib, ← mul_sum, sum_direction, mul_zero, sub_zero]
  rw [h₁, expectedUtility, MathlibExtras.iConvexComb_eq_univ_sum]
  simp only [favoriteLottery, Finsupp.equivFunOnFinite_symm_apply_apply, add_mul, sum_add_distrib,
    ← mul_sum, mul_assoc]
  rw [div_eq_inv_mul]
  congr 2
  exact sum_congr rfl fun a _ => mul_comm _ _

/-- **The favorite lottery reveals the preferences.** A player with the utility `u`, which is not
constant, strictly prefers the lottery for `u` to the lottery for any utility with other
preferences.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.3.2. -/
theorem expectedUtility_favoriteLottery_lt {u v : A → ℝ} (hu : ∃ a b, u a ≠ u b)
    (huv : ¬SamePreferences u v) :
    expectedUtility u (favoriteLottery v) < expectedUtility u (favoriteLottery u) := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  -- A centered utility that is not constant has a positive length.
  have hsize {w : A → ℝ} (hw : ∃ a b, w a ≠ w b) : 0 < size w := by
    refine (size_nonneg w).lt_of_ne fun h => ?_
    have h₁ : ∑ a, centered w a ^ 2 = 0 := by rw [← size_sq, ← h, sq, zero_mul]
    have h₂ (a : A) : centered w a = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (centered w a)).1 h₁ a (mem_univ a)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    obtain ⟨a, b, hab⟩ := hw
    exact hab (by have h₃ := h₂ a; have h₄ := h₂ b; simp only [centered] at h₃ h₄; linarith)
  have hsq {w : A → ℝ} (hw : ∃ a b, w a ≠ w b) : ∑ a, direction w a ^ 2 = 1 := by
    simp only [direction, div_pow, ← sum_div, ← size_sq]
    exact div_self (pow_pos (hsize hw) 2).ne'
  have hu₀ := hsize hu
  have hdir (w : A → ℝ) : ∑ a, centered u a * direction w a =
      size u * ∑ a, direction u a * direction w a := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have h₁ : size u * direction u a = centered u a := mul_div_cancel₀ _ hu₀.ne'
    rw [← mul_assoc, h₁]
  -- Different directions have an inner product less than one.
  have hlt : ∑ a, direction u a * direction v a < 1 := by
    by_cases hv : ∃ a b, v a ≠ v b
    · have hv₀ := hsize hv
      have hne : ∃ a, direction u a ≠ direction v a := by
        by_contra! h
        refine huv ⟨size v / size u, by positivity, (∑ b, v b) / Fintype.card A -
          size v / size u * ((∑ b, u b) / Fintype.card A), fun a => ?_⟩
        have h₁ := h a
        rw [direction, direction, div_eq_div_iff hu₀.ne' hv₀.ne'] at h₁
        simp only [centered] at h₁
        field_simp
        field_simp at h₁
        linarith
      obtain ⟨a, ha⟩ := hne
      have h₁ : 0 < ∑ a, (direction u a - direction v a) ^ 2 :=
        sum_pos' (fun _ _ => sq_nonneg _) ⟨a, mem_univ a, by
          have := sub_ne_zero.2 ha
          positivity⟩
      have h₂ : ∑ a, (direction u a - direction v a) ^ 2 =
          ∑ a, direction u a ^ 2 + ∑ a, direction v a ^ 2 -
            2 * ∑ a, direction u a * direction v a := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => by ring
      rw [h₂, hsq hu, hsq hv] at h₁
      linarith
    · push Not at hv
      have h₁ (a : A) : centered v a = 0 := by
        have h₂ : ∑ b, v b = Fintype.card A * v a := by
          rw [sum_congr rfl fun b _ => hv b a, sum_const, card_univ, nsmul_eq_mul]
        rw [centered, h₂, mul_div_cancel_left₀ _ hA.ne', sub_self]
      simp [direction, h₁]
  rw [expectedUtility_favoriteLottery, expectedUtility_favoriteLottery, hdir, hdir]
  have h₁ : ∑ a, direction u a * direction u a = 1 := by simpa only [sq] using hsq hu
  rw [h₁]
  gcongr

/-- A player whose utility is not constant likes the favorite lottery better than equal
probabilities. -/
theorem expectedUtility_favoriteLottery_zero_lt {u : A → ℝ} (hu : ∃ a b, u a ≠ u b) :
    expectedUtility u (favoriteLottery 0) < expectedUtility u (favoriteLottery u) := by
  refine expectedUtility_favoriteLottery_lt hu fun ⟨c, hc, d, h⟩ => ?_
  obtain ⟨a, b, hab⟩ := hu
  refine hab (mul_left_cancel₀ hc.ne' ?_)
  have h₁ := h a
  have h₂ := h b
  simp only [Pi.zero_apply] at h₁ h₂
  linarith

end

end GameTheoryLib
