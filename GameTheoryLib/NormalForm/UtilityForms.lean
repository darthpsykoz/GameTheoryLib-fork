module

public import GameTheoryLib.NormalForm.ExpectedUtility
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Utility for two things at once

An option has two parts, for example speed and price, or money today and money tomorrow. When is
the payoff the sum of a payoff for each part? A player who only maximizes the expected payoff shows
this by the lotteries. The payoff is a sum if and only if the player only cares about the two
marginal laws, and not about how the parts are combined.

There is a weaker condition. The player compares lotteries about the first part while the second
part is fixed. If this comparison is always the same, then the second part only changes the zero and
the unit of the payoff for the first part.

Reference: Fishburn, *Utility and Subjective Probability*, Handbook of Game Theory 2 (1994), ch. 39,
Theorem 4.3. The chapter gives no proof, and the proofs here are our own.
-/

namespace GameTheoryLib

public section

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **The payoff is a sum if only the marginal laws matter.** The player compares lotteries about
pairs by the expected value of `U`. Then `U` is the sum of a payoff for each part if and only if the
player is indifferent between any two lotteries with the same marginal laws.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 4.3, the first part. -/
theorem exists_eq_add_iff_marginals {U : A × B → ℝ} :
    (∃ (v : A → ℝ) (w : B → ℝ), ∀ a b, U (a, b) = v a + w b) ↔
      ∀ p ∈ lotteries (A × B), ∀ q ∈ lotteries (A × B), (∀ a, ∑ b, p (a, b) = ∑ b, q (a, b)) →
        (∀ b, ∑ a, p (a, b) = ∑ a, q (a, b)) → ∑ x, p x * U x = ∑ x, q x * U x := by
  classical
  constructor
  · rintro ⟨v, w, h⟩ p - q - hA hB
    have key (p : A × B → ℝ) : ∑ x, p x * U x =
        ∑ a, (∑ b, p (a, b)) * v a + ∑ b, (∑ a, p (a, b)) * w b := by
      simp only [Fintype.sum_prod_type, h, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun a b => p (a, b) * w b)]
    rw [key p, key q]
    simp only [hA, hB]
  · intro h
    rcases isEmpty_or_nonempty (A × B) with hE | ⟨a₀, b₀⟩
    · exact ⟨0, 0, fun a b => hE.elim (a, b)⟩
    refine ⟨fun a => U (a, b₀), fun b => U (a₀, b) - U (a₀, b₀), fun a b => ?_⟩
    -- Toss a coin: either both parts change, or exactly one of them changes.
    let m (x y : A × B) : A × B → ℝ := (1 / 2 : ℝ) • Pi.single x 1 + (1 / 2 : ℝ) • Pi.single y 1
    have hm (x y : A × B) : m x y ∈ lotteries (A × B) := convex_lotteries _
      (single_mem_lotteries x) (single_mem_lotteries y) (by norm_num) (by norm_num) (by norm_num)
    have hval (x y : A × B) (f : A × B → ℝ) : ∑ z, m x y z * f z = (f x + f y) / 2 := by
      simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    have hmA (x y : A × B) (a : A) : ∑ b, m x y (a, b) =
        ((if x.1 = a then 1 else 0) + if y.1 = a then 1 else 0) / 2 := by
      rw [← hval x y fun z => if z.1 = a then 1 else 0, Fintype.sum_prod_type]
      simp
    have hmB (x y : A × B) (b : B) : ∑ a, m x y (a, b) =
        ((if x.2 = b then 1 else 0) + if y.2 = b then 1 else 0) / 2 := by
      rw [← hval x y fun z => if z.2 = b then 1 else 0, Fintype.sum_prod_type]
      simp
    have := h _ (hm (a, b) (a₀, b₀)) _ (hm (a, b₀) (a₀, b)) (fun c => by rw [hmA, hmA])
      fun c => by rw [hmB, hmB, add_comm]
    rw [hval, hval] at this
    linarith

omit [Fintype B] in
/-- **The second part changes the zero and the unit.** The player compares lotteries about pairs by
the expected value of `U`. For a fixed second part `b`, this gives a preference for lotteries about
the first part. It is the same for all `b` if and only if `U (a, b) = f b * v a + g b` with positive
numbers `f b`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 4.3, the second part. -/
theorem exists_eq_mul_add_iff_conditional {U : A × B → ℝ} :
    (∃ (v : A → ℝ) (f g : B → ℝ), (∀ b, 0 < f b) ∧ ∀ a b, U (a, b) = f b * v a + g b) ↔
      ∀ b b', ∀ p ∈ lotteries A, ∀ q ∈ lotteries A,
        ∑ a, q a * U (a, b) ≤ ∑ a, p a * U (a, b) →
          ∑ a, q a * U (a, b') ≤ ∑ a, p a * U (a, b') := by
  classical
  constructor
  · rintro ⟨v, f, g, hf, h⟩ b b' p hp q hq hpq
    have key (b : B) {p : A → ℝ} (hp : p ∈ lotteries A) :
        ∑ a, p a * U (a, b) = f b * ∑ a, p a * v a + g b := by
      simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [key b hp, key b hq] at hpq
    rw [key b' hp, key b' hq]
    have := le_of_mul_le_mul_left (add_le_add_iff_right (g b) |>.1 hpq) (hf b)
    linarith [mul_le_mul_of_nonneg_left this (hf b').le]
  · intro h
    rcases isEmpty_or_nonempty B with hE | ⟨⟨b₀⟩⟩
    · exact ⟨0, fun _ => 1, 0, fun _ => one_pos, fun _ b => hE.elim b⟩
    have hlin (b : B) : IsLinearUtility (lotteries A) fun p => ∑ a, p a * U (a, b) :=
      fun p _ q _ t _ _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
    have hex (b : B) : ∃ c d : ℝ, 0 < c ∧ ∀ p ∈ lotteries A,
        ∑ a, p a * U (a, b) = c * ∑ a, p a * U (a, b₀) + d :=
      (hlin b₀).exists_eq_mul_add (convex_lotteries A) (hlin b)
        (R := fun p q => ∑ a, q a * U (a, b₀) ≤ ∑ a, p a * U (a, b₀)) (fun _ _ _ _ => .rfl)
        fun p hp q hq => ⟨h b₀ b p hp q hq, h b b₀ p hp q hq⟩
    choose f g hf hfg using hex
    refine ⟨fun a => U (a, b₀), f, g, hf, fun a b => ?_⟩
    simpa [Pi.single_apply] using hfg b _ (single_mem_lotteries a)

end

end GameTheoryLib
