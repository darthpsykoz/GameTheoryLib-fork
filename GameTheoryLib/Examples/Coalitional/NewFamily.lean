module

public import GameTheoryLib.Coalitional.AssignmentEntrants
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A new family looks for a house

Two families want one of three houses. They value the houses at `7, 9, 6` and at `2, 3, 0`. The
first family gets the second house, the second family gets the first house, and nobody gets the
third house. Then a new family comes, with the values `5, 8, 2`. It gets the second house, and the
first family moves to the third house.

Before, competitive prices lie between `0, 1, 0` and `2, 3, 0`. Afterwards, they lie between
`1, 3, 0` and `2, 5, 1`. So the second house cannot become cheaper, whichever competitive prices are
used. The highest old price and the lowest new price of this house are the same. For the first
house, this is different: its price can fall from `2` to `1`.
-/

namespace GameTheoryLib.Examples.NewFamily

open Assignment

public section

/-- The value of each house for each family. The new family is `none`. -/
@[expose]
def value (i : Option (Fin 2)) : Fin 3 → ℝ :=
  i.elim ![5, 8, 2] ![![7, 9, 6], ![2, 3, 0]]

/-- The best matching without the new family. -/
@[expose]
def before : Finset (Fin 2 × Fin 3) := {(0, 1), (1, 0)}

/-- The best matching with the new family. -/
@[expose]
def after : Finset (Option (Fin 2) × Fin 3) := {(none, 1), (some 0, 2), (some 1, 0)}

private theorem isMatching_before : IsMatching before := by
  constructor <;> · rw [before]; simp [Set.InjOn]

private theorem isMatching_after : IsMatching after := by
  constructor <;> · rw [after]; simp [Set.InjOn]

private theorem isStable_before {u₀ u₁ p₀ p₁ : ℝ}
    (h : (u₀ = 8 ∧ u₁ = 2 ∧ p₀ = 0 ∧ p₁ = 1) ∨ (u₀ = 6 ∧ u₁ = 0 ∧ p₀ = 2 ∧ p₁ = 3)) :
    IsStable (withoutNew value) before (Sum.elim ![u₀, u₁] ![p₀, p₁, 0]) := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · refine ⟨isMatching_before, ?_, ?_, ?_⟩
    · rintro (i | i) <;> fin_cases i <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [withoutNew, value]
    · simp [Fintype.sum_sum_type, Fin.sum_univ_succ, earnings, before, withoutNew, value]
      norm_num

private theorem isStable_after {u u₀ u₁ p₀ p₁ p₂ : ℝ}
    (h : (u = 5 ∧ u₀ = 6 ∧ u₁ = 1 ∧ p₀ = 1 ∧ p₁ = 3 ∧ p₂ = 0) ∨
      (u = 3 ∧ u₀ = 5 ∧ u₁ = 0 ∧ p₀ = 2 ∧ p₁ = 5 ∧ p₂ = 1)) :
    IsStable value after (Sum.elim (fun i => i.elim u ![u₀, u₁]) ![p₀, p₁, p₂]) := by
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
  · refine ⟨isMatching_after, ?_, ?_, ?_⟩
    · rintro ((_ | i) | i)
      · norm_num
      · fin_cases i <;> norm_num
      · fin_cases i <;> norm_num
    · rintro (_ | i) j
      · fin_cases j <;> norm_num [value]
      · fin_cases i <;> fin_cases j <;> norm_num [value]
    · simp [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_succ, earnings, after, value]
      norm_num

/-- Without the new family, these are the lowest and the highest competitive prices. -/
theorem isCompetitive_before : IsCompetitive (withoutNew value) before ![0, 1, 0] ∧
    IsCompetitive (withoutNew value) before ![2, 3, 0] :=
  ⟨isCompetitive_iff.2 ⟨_, isStable_before (.inl ⟨rfl, rfl, rfl, rfl⟩), fun _ => rfl⟩,
    isCompetitive_iff.2 ⟨_, isStable_before (.inr ⟨rfl, rfl, rfl, rfl⟩), fun _ => rfl⟩⟩

/-- With the new family, these are the lowest and the highest competitive prices. -/
theorem isCompetitive_after : IsCompetitive value after ![1, 3, 0] ∧
    IsCompetitive value after ![2, 5, 1] :=
  ⟨isCompetitive_iff.2 ⟨_, isStable_after (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), fun _ => rfl⟩,
    isCompetitive_iff.2 ⟨_, isStable_after (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), fun _ => rfl⟩⟩

/-- No other prices are possible for these matchings. -/
theorem price_mem_Icc {p p' : Fin 3 → ℝ} (h : IsCompetitive (withoutNew value) before p)
    (h' : IsCompetitive value after p') :
    p ∈ Set.Icc ![0, 1, 0] ![2, 3, 0] ∧ p' ∈ Set.Icc ![1, 3, 0] ![2, 5, 1] := by
  obtain ⟨x, hx, hp⟩ := isCompetitive_iff.1 h
  obtain ⟨y, hy, hp'⟩ := isCompetitive_iff.1 h'
  have e := (isStable_iff_forall hx.isMatching hx.nonneg hx.le).1 hx
  have e' := (isStable_iff_forall hy.isMatching hy.nonneg hy.le).1 hy
  have h₁ := e.1 (0, 1) (by simp [before])
  have h₂ := e.1 (1, 0) (by simp [before])
  have h₃ := e.2.2 2 (by simp [before])
  have h₄ := hx.le 0 2
  have h₅ := hx.le 1 1
  have h₆ := hx.nonneg (.inl 1)
  have h₇ := hx.nonneg (.inr 0)
  have h₈ := hx.le 0 0
  have k₁ := e'.1 (none, 1) (by simp [after])
  have k₂ := e'.1 (some 0, 2) (by simp [after])
  have k₃ := e'.1 (some 1, 0) (by simp [after])
  have k₄ := hy.le (some 0) 1
  have k₅ := hy.le (some 0) 0
  have k₆ := hy.le none 0
  have k₇ := hy.nonneg (.inl (some 1))
  have k₈ := hy.nonneg (.inr 2)
  simp only [hp, hp'] at *
  simp [withoutNew, value] at h₁ h₂ h₄ h₅ h₈ k₁ k₂ k₃ k₄ k₅ k₆
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun j => ?_, fun j => ?_⟩ <;> fin_cases j <;> simp <;>
    linarith

/-- The second house, the first family and the third house are affected. -/
theorem isAffected : IsAffected before after (.inr 1) ∧ IsAffected before after (.inl 0) ∧
    IsAffected before after (.inr 2) := by
  have h₁ : IsAffected before after (.inr 1) := .first (by simp [after])
  have h₂ : IsAffected before after (.inl 0) := .buyer h₁ (by simp [before])
  exact ⟨h₁, h₂, .seller h₂ (by simp [after])⟩

end

end GameTheoryLib.Examples.NewFamily
