module

public import GameTheoryLib.Coalitional.AssignmentPrices
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three houses for three families

Three families each want one of three houses, and the owners do not need them. The families value
the houses at `5, 8, 2`, at `7, 9, 6` and at `2, 3, 0`.

In the best matching, the first family gets the second house, the second family gets the third
house, and the third family gets the first house. Together, they earn `16`. The second house is the
favorite of all families, but it does not go to the family with the highest value. The lowest
competitive prices are `1, 3, 0`, and the highest ones are `2, 5, 1`.
-/

namespace GameTheoryLib.Examples.ThreeHouses

open Assignment

public section

/-- The value of each house for each family. -/
@[expose]
def value : Fin 3 → Fin 3 → ℝ := ![![5, 8, 2], ![7, 9, 6], ![2, 3, 0]]

/-- The best matching. -/
@[expose]
def best : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}

/-- The payoffs with the lowest prices. -/
@[expose]
def low : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ![5, 6, 1] ![1, 3, 0]

/-- The payoffs with the highest prices. -/
@[expose]
def high : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ![3, 5, 0] ![2, 5, 1]

private theorem isMatching_best : IsMatching best := by
  constructor <;> · rw [best]; simp [Set.InjOn]

private theorem earnings_best : earnings value best = 16 := by
  simp [earnings, best, value]
  norm_num

theorem isStable_low : IsStable value best low := by
  refine ⟨isMatching_best, ?_, ?_, ?_⟩
  · rintro (i | i) <;> fin_cases i <;> norm_num [low]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [low, value]
  · rw [earnings_best]
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, low]
    norm_num

theorem isStable_high : IsStable value best high := by
  refine ⟨isMatching_best, ?_, ?_, ?_⟩
  · rintro (i | i) <;> fin_cases i <;> norm_num [high]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [high, value]
  · rw [earnings_best]
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, high]
    norm_num

/-- All families and owners together can earn `16`. -/
theorem worth_univ : (game value).worth Finset.univ = 16 :=
  (isStable_iff.1 isStable_low).2.2.symm.trans earnings_best

/-- What each family and each owner gets in the core. -/
private theorem bounds {x : Fin 3 ⊕ Fin 3 → ℝ} (hx : x ∈ (game value).core) :
    (∀ i, x (.inl i) ∈ Set.Icc (high (.inl i)) (low (.inl i))) ∧
      ∀ j, x (.inr j) ∈ Set.Icc (low (.inr j)) (high (.inr j)) := by
  have hs : IsStable value best x := isStable_iff.2 ⟨hx, isMatching_best,
    (isStable_iff.1 isStable_low).2.2⟩
  have h := ((isStable_iff_forall hs.isMatching hs.nonneg hs.le).1 hs).1
  have h₁ := h (0, 1) (by simp [best])
  have h₂ := h (1, 2) (by simp [best])
  have h₃ := h (2, 0) (by simp [best])
  have h₄ := hs.le 1 1
  have h₅ := hs.le 1 0
  have h₆ := hs.le 0 0
  have h₇ := hs.nonneg (.inl 2)
  have h₈ := hs.nonneg (.inr 2)
  simp [value] at h₁ h₂ h₃ h₄ h₅ h₆
  constructor <;> intro i <;> fin_cases i <;> simp [low, high] <;> constructor <;> linarith

/-- The lowest prices are the best ones for all families. -/
theorem isBuyerOptimal_low : IsBuyerOptimal value low :=
  ⟨(isStable_iff.1 isStable_low).1, fun _ hy => ⟨fun i => ((bounds hy).1 i).2,
    fun j => ((bounds hy).2 j).1⟩⟩

/-- Competitive prices lie between `1, 3, 0` and `2, 5, 1`. -/
theorem price_mem_Icc {M : Finset (Fin 3 × Fin 3)} {p : Fin 3 → ℝ} (h : IsCompetitive value M p) :
    p ∈ Set.Icc ![1, 3, 0] ![2, 5, 1] := by
  obtain ⟨x, hx, hp⟩ := isCompetitive_iff.1 h
  have := (bounds (isStable_iff.1 hx).1).2
  exact ⟨fun j => hp j ▸ (this j).1, fun j => hp j ▸ (this j).2⟩

/-- Both bounds are competitive prices. -/
theorem isCompetitive_bounds : IsCompetitive value best ![1, 3, 0] ∧
    IsCompetitive value best ![2, 5, 1] :=
  ⟨isCompetitive_iff.2 ⟨low, isStable_low, fun _ => rfl⟩,
    isCompetitive_iff.2 ⟨high, isStable_high, fun _ => rfl⟩⟩

/-- Without the first family, the others can earn `11`. So its payoff is at most `5`. -/
theorem worth_without_first : (game value).worth (Finset.univ.erase (.inl 0)) = 11 := by
  have h := isBuyerOptimal_low.eq_sub 0
  rw [worth_univ] at h
  simp only [low, Sum.elim_inl, Matrix.cons_val_zero] at h
  linarith

end

end GameTheoryLib.Examples.ThreeHouses
