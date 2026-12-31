module

public import GameTheoryLib.NormalForm.VirtualImplementation
public import Mathlib.Data.Fin.VecNotation

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Which restaurant?

Three friends want to go to one of three restaurants. Friend `i` always likes restaurant `i` best,
but the planner does not know the second choice. The planner wants to go to restaurant `0` if it is
the case that friend `0` likes restaurant `1` better than restaurant `2`, and to restaurant `1`
otherwise.

This goal is not monotonic: if only the second choice of friend `0` changes, then nobody likes
restaurant `0` less than before, but it is not the goal any more. So no rules reach this goal in
every equilibrium, even if the outcome can be a lottery (`not_implements`). But it is possible to
reach the goal almost always, and the friends only need to remove strictly dominated messages
(`exists_mechanism`).

The example is our own.
-/

namespace GameTheoryLib.Examples.SecondChoice

public section

open Convexity

/-- How much friend `i` likes each restaurant. The type says which restaurant is the second choice.
All six orders of the restaurants occur exactly once. -/
@[expose] def points : Fin 3 → Fin 2 → Fin 3 → ℕ :=
  ![![![2, 1, 0], ![2, 0, 1]], ![![1, 2, 0], ![0, 2, 1]], ![![1, 0, 2], ![0, 1, 2]]]

/-- The utility of friend `i`. -/
@[expose] def utility (i : Fin 3) (t : Fin 2) (a : Fin 3) : ℝ := points i t a

/-- The restaurant that the planner wants. -/
@[expose] def goal (θ : Fin 3 → Fin 2) : Fin 3 := if θ 0 = 0 then 0 else 1

/-- If two utilities give the same preferences, then they order the restaurants in the same way. -/
private theorem not_samePreferences {i j : Fin 3} {t s : Fin 2} (h : (i, t) ≠ (j, s)) :
    ¬SamePreferences (utility i t) (utility j s) := by
  have h₁ : ∀ i j t s, (i, t) ≠ (j, s) → ∃ a b, points i t a < points i t b ∧
      points j s b < points j s a := by decide
  rintro ⟨c, hc, d, h₂⟩
  obtain ⟨a, b, hab, hba⟩ := h₁ i j t s h
  have h₃ : utility i t a < utility i t b := Nat.cast_lt.2 hab
  have h₄ : utility j s b < utility j s a := Nat.cast_lt.2 hba
  rw [h₂, h₂] at h₄
  exact lt_asymm (mul_lt_mul_of_pos_left h₃ hc) (lt_of_add_lt_add_right h₄)

/-- **No exact rules.** No rules lead to the goal in every equilibrium, in all states. -/
theorem not_implements (M : Mechanism (Fin 3) (StdSimplex ℝ (Fin 3))) :
    ¬M.Implements (lotteryValue utility) fun θ => {StdSimplex.single (goal θ)} := by
  intro h
  -- Only the second choice of friend `0` changes.
  have h₁ := h.isMaskinMonotonic 0 ![1, 0, 0] (.single 0) (by simp [goal]) fun i b hb => by
    have hcases : ∀ i : Fin 3, i = 0 ∨ (![1, 0, 0] : Fin 3 → Fin 2) i = 0 := by decide
    rcases hcases i with rfl | hi
    · have h₂ : ∀ a, points 0 1 a ≤ points 0 1 0 := by decide
      simp only [lotteryValue, expectedUtility]
      rw [iConvexComb_single, ← iConvexComb_const b (utility 0 (![1, 0, 0] 0) 0)]
      exact MathlibExtras.iConvexComb_mono fun a _ => Nat.cast_le.2 (h₂ a)
    · simp only [lotteryValue, hi]
      exact hb
  have h₂ := StdSimplex.single_injective (Set.mem_singleton_iff.1 h₁)
  simp [goal] at h₂

/-- **Almost exact rules.** For each `ε > 0`, some rules lead to the goal with a probability of at
least `1 - ε`, if nobody sends strictly dominated messages. -/
theorem exists_mechanism {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Mechanism.{0, 0, 0} (Fin 3) (StdSimplex ℝ (Fin 3)), ∀ θ, ∃ m,
      (∀ m', (∀ i n, (M.game (lotteryValue utility θ)).Survives n i (m' i)) ↔ m' = m) ∧
        1 - ε ≤ (M.outcome m).weights (goal θ) := by
  have hne : ∀ i t, ∃ a b, points i t a ≠ points i t b := by decide
  obtain ⟨M, -, hM⟩ := exists_mechanism_isDominanceSolvable (T := fun _ => Fin 2) (by simp) utility
    (fun i t => (hne i t).imp fun a => Exists.imp fun b hab => Nat.cast_injective.ne hab)
    (fun i t s h => not_samePreferences fun h' => h (Prod.ext_iff.1 h').2) Set.univ
    (fun θ _ i j h => not_samePreferences fun h' => h (Prod.ext_iff.1 h').1)
    (fun θ => .single (goal θ)) hε
  refine ⟨M, fun θ => ?_⟩
  obtain ⟨m, h₁, -, -, h₂⟩ := hM θ (Set.mem_univ θ)
  refine ⟨m, h₁, ?_⟩
  have h₃ := (abs_le.1 (h₂ (goal θ))).1
  rw [StdSimplex.weights_single, Finsupp.single_eq_same] at h₃
  linarith

end

end GameTheoryLib.Examples.SecondChoice
