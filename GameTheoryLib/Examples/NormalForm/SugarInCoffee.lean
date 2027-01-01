module

public import GameTheoryLib.NormalForm.ChoiceFunctions
public import GameTheoryLib.NormalForm.ThresholdPreference

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Grains of sugar in the coffee

A player likes the coffee black, but does not notice up to `100` more grains of sugar. So one grain
more never matters, but the player prefers `0` grains to `1000` grains (`noGrain`, `many`). The
indifference is not transitive, and no utility function describes the preference (`no_utility`). But
a utility function with a threshold does (`threshold`), so this is a semiorder (`isSemiorder`).

From each menu, the player takes a cup which is not worse than another cup on the menu. This does
not satisfy Arrow's condition (`not_isArrowChoice`). A guest who politely takes the second largest
piece of cake does not satisfy it either (`polite_guest`).

Reference: Fishburn, *Utility and Subjective Probability*, Handbook of Game Theory 2 (1994), ch. 39,
§3, p. 1403. The threshold of `100` grains and the two menus are ours.
-/

namespace GameTheoryLib.Examples.SugarInCoffee

public section

/-- The player prefers `x` grains to `y` grains if `y` is larger by more than `100`. -/
@[expose] def Prefers (x y : ℕ) : Prop := x + 100 < y

/-- One grain more never matters. -/
theorem noGrain (x : ℕ) : ¬ Prefers x (x + 1) ∧ ¬ Prefers (x + 1) x := by
  unfold Prefers
  omega

/-- But a thousand grains matter. -/
theorem many : Prefers 0 1000 := by
  unfold Prefers
  omega

/-- No utility function describes the preference. -/
theorem no_utility : ¬ ∃ u : ℕ → ℝ, ∀ x y, Prefers x y ↔ u y < u x := by
  rintro ⟨u, hu⟩
  have h (x : ℕ) : u x ≤ u (x + 1) := not_lt.1 fun h => (noGrain x).1 ((hu _ _).2 h)
  exact ((hu 0 1000).1 many).not_ge (monotone_nat_of_le_succ h (Nat.zero_le 1000))

/-- A utility function with the threshold `1` describes it. -/
theorem threshold (x y : ℕ) :
    Prefers x y ↔ -(y / 100 : ℝ) + 1 < -(x / 100 : ℝ) := by
  have h : Prefers x y ↔ ((x + 100 : ℕ) : ℝ) < y := Nat.cast_lt.symm
  rw [h]
  push_cast
  constructor <;> intro h' <;> linarith

/-- The preference is a semiorder. -/
theorem isSemiorder : IsSemiorder Prefers :=
  isSemiorder_iff.2 ⟨fun x => -(x / 100 : ℝ), fun _ => 1, fun _ => zero_le_one, threshold,
    fun _ _ => (add_lt_add_iff_right 1).symm⟩

/-- The player takes a cup if no cup on the menu is better. With `0`, `100` and `101` grains on the
menu, the cup with `101` grains is not chosen, but without the black coffee it is. So Arrow's
condition does not hold. -/
theorem not_isArrowChoice {C : Finset ℕ → Finset ℕ}
    (hC : ∀ A x, x ∈ C A ↔ x ∈ A ∧ ∀ y ∈ A, ¬ Prefers y x) : ¬ IsArrowChoice C := by
  intro h
  have h₁ : 100 ∈ C {0, 100, 101} := (hC _ _).2 (by simp [Prefers])
  have h₂ : 101 ∈ C {100, 101} := (hC _ _).2 (by simp [Prefers])
  rw [h.inter {100, 101} {0, 100, 101} (by simp) ⟨100, by simp [h₁]⟩] at h₂
  exact ((hC _ _).1 (Finset.mem_inter.1 h₂).2).2 0 (by simp) (by simp [Prefers])

/-- The pieces of cake have the sizes `1`, `2` and `3`. A guest who takes the second largest piece
does not satisfy Arrow's condition. -/
theorem polite_guest {C : Finset ℕ → Finset ℕ} (h₃ : C {1, 2, 3} = {2}) (h₂ : C {1, 2} = {1}) :
    ¬ IsArrowChoice C := by
  intro h
  have := h.inter {1, 2} {1, 2, 3} (by decide) ⟨2, by simp [h₃]⟩
  rw [h₂, h₃] at this
  exact absurd this (by decide)

end

end GameTheoryLib.Examples.SugarInCoffee
