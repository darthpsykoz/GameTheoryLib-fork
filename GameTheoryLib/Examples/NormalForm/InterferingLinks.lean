module

public import GameTheoryLib.NormalForm.ZeroSum.CompletelyMixed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Links that disturb each other

There are `n + 1` radio links. The receiver of link `i` hears its own transmitter with the power
`p i`, and each other transmitter `j` with the power `g * p j`. The signal of each link has to
exceed the disturbance by the noise `s i`. So the powers have to satisfy
`p i - g * ∑ j ≠ i, p j = s i`.

All noise levels can be compensated by suitable powers if and only if `n * g < 1`. More power does
not help otherwise. To see this, consider the matrix of the equations as a zero-sum game. Its value
is `(1 - n * g) / (n + 1)`.
-/

namespace GameTheoryLib.Examples.InterferingLinks

public section

open Matrix MatrixGame

/-- The equations for the powers. -/
@[expose]
def links (n : ℕ) (g : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => if i = j then 1 else -g

private theorem sum_links_row (n : ℕ) (g : ℝ) (i : Fin (n + 1)) :
    ∑ j, links n g i j = 1 - n * g := by
  have h (j : Fin (n + 1)) : links n g i j = (if i = j then 1 + g else 0) - g := by
    simp only [links, of_apply]
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem sum_links_column (n : ℕ) (g : ℝ) (j : Fin (n + 1)) :
    ∑ i, links n g i j = 1 - n * g := by
  rw [← sum_links_row n g j]
  exact Finset.sum_congr rfl fun i _ => by simp only [links, of_apply, eq_comm]

/-- Both players can mix all actions equally. -/
theorem isValue_links (n : ℕ) (g : ℝ) : IsValue (links n g) ((1 - n * g) / (n + 1)) := by
  have h₀ : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have h₁ : ∑ _i : Fin (n + 1), (1 : ℝ) / (n + 1) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨⟨fun _ => 1 / (n + 1), fun _ => h₀, h₁, fun j => ?_⟩,
    fun _ => 1 / (n + 1), fun _ => h₀, h₁, fun i => ?_⟩
  · rw [← Finset.mul_sum, sum_links_column]
    exact (by ring : 1 / ((n : ℝ) + 1) * (1 - n * g) = (1 - n * g) / (n + 1)).le
  · rw [← Finset.sum_mul, sum_links_row]
    exact (by ring : (1 - n * g) / ((n : ℝ) + 1) = (1 - n * g) * (1 / (n + 1))).le

/-- There are suitable powers for all noise levels if and only if `n * g < 1`. -/
theorem forall_exists_powers_iff (n : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    (∀ s : Fin (n + 1) → ℝ, (∀ i, 0 ≤ s i) →
      ∃ p : Fin (n + 1) → ℝ, (∀ i, 0 ≤ p i) ∧ links n g *ᵥ p = s) ↔ n * g < 1 := by
  rw [← (isValue_links n g).pos_iff_forall_exists_mulVec_eq fun i j hij => by
    simpa [links, hij] using hg]
  rw [div_pos_iff_of_pos_right (by positivity), sub_pos]

end

end GameTheoryLib.Examples.InterferingLinks
