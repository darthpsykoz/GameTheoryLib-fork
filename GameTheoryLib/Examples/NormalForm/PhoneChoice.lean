module

public import GameTheoryLib.NormalForm.OrdinalUtility
public import GameTheoryLib.NormalForm.UtilityForms

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Which phone is better?

Three buyers compare phones by two numbers.

* The first buyer only looks at the price if two phones are equally safe. If all numbers are
  fractions, then one score can describe this buyer. If all real numbers are possible, then no score
  can do it.
* For the second buyer, the payoff is the speed times the battery life. This is not a sum, so the
  buyer cares how the two are combined. But the buyer always compares speeds in the same way.
* The third buyer needs two gloves to use the phone in winter, a left one and a right one. A left
  glove only helps if there is a right one. So not even the second statement is true.
-/

namespace GameTheoryLib.Examples.PhoneChoice

public section

/-- **Safety first, with fractions.** One score is enough. -/
theorem exists_score : ∃ u : ℚ × ℚ → ℝ, ∀ x y,
    (y.1 < x.1 ∨ x.1 = y.1 ∧ y.2 < x.2) ↔ u y < u x := by
  refine exists_utility_iff.2 ⟨fun x y h h' => ?_, fun x y z h => ?_, Set.univ,
    Set.countable_univ, isOrderDense_univ⟩
  · rcases h with h | h <;> rcases h' with h' | h'
    · exact h.asymm h'
    · exact h.ne h'.1
    · exact h'.ne h.1
    · exact h.2.asymm h'.2
  · by_contra! hnot
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hnot
    rcases h with h | h
    · exact (h₁.trans h₃).not_gt h
    · have hxz : x.1 = z.1 := h₁.antisymm (h₃.trans_eq h.1.symm)
      exact ((h₂ hxz).trans (h₄ (hxz.symm.trans h.1))).not_gt h.2

/-- **Safety first, with real numbers.** No score is enough. -/
theorem not_exists_score : ¬ ∃ u : ℝ × ℝ → ℝ, ∀ x y,
    (y.1 < x.1 ∨ x.1 = y.1 ∧ y.2 < x.2) ↔ u y < u x := not_exists_utility_lex

/-- The speed and the battery life are `1` or `2`, and the payoff is the product. -/
@[expose] def product (x : Fin 2 × Fin 2) : ℝ := (x.1.val + 1) * (x.2.val + 1)

/-- A pair of gloves is worth `1`, and a single glove is worth nothing. -/
@[expose] def gloves (x : Fin 2 × Fin 2) : ℝ := x.1.val * x.2.val

/-- **Speed times battery life.** The buyer is not indifferent between all lotteries with the same
marginal laws. But the comparison of speeds does not depend on the battery. -/
theorem product_forms :
    (¬ ∀ p ∈ lotteries (Fin 2 × Fin 2), ∀ q ∈ lotteries (Fin 2 × Fin 2),
      (∀ a, ∑ b, p (a, b) = ∑ b, q (a, b)) → (∀ b, ∑ a, p (a, b) = ∑ a, q (a, b)) →
        ∑ x, p x * product x = ∑ x, q x * product x) ∧
      ∀ b b', ∀ p ∈ lotteries (Fin 2), ∀ q ∈ lotteries (Fin 2),
        ∑ a, q a * product (a, b) ≤ ∑ a, p a * product (a, b) →
          ∑ a, q a * product (a, b') ≤ ∑ a, p a * product (a, b') := by
  constructor
  · rw [← exists_eq_add_iff_marginals]
    rintro ⟨v, w, h⟩
    have h₀₀ := h 0 0
    have h₀₁ := h 0 1
    have h₁₀ := h 1 0
    have h₁₁ := h 1 1
    norm_num [product] at h₀₀ h₀₁ h₁₀ h₁₁
    linarith
  · exact exists_eq_mul_add_iff_conditional.1 ⟨fun a => a.val + 1, fun b => b.val + 1, 0,
      fun b => by positivity, fun a b => by simp [product, mul_comm]⟩

/-- **A left and a right glove.** The value of a left glove depends on the right glove, also if we
can choose the zero and the unit. -/
theorem gloves_form :
    ¬ ∃ (v : Fin 2 → ℝ) (f g : Fin 2 → ℝ), (∀ b, 0 < f b) ∧
      ∀ a b, gloves (a, b) = f b * v a + g b := by
  rintro ⟨v, f, g, hf, h⟩
  have h₀₀ := h 0 0
  have h₁₀ := h 1 0
  have h₀₁ := h 0 1
  have h₁₁ := h 1 1
  norm_num [gloves] at h₀₀ h₀₁ h₁₀ h₁₁
  have hv : v 1 = v 0 := mul_left_cancel₀ (hf 0).ne' (by linarith)
  rw [hv] at h₁₁
  linarith

end

end GameTheoryLib.Examples.PhoneChoice
