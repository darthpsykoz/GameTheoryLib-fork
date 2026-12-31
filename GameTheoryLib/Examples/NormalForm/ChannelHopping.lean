module

public import GameTheoryLib.NormalForm.ZeroSum.OptimalDimension
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hopping between two channels, or using both

A jammer blocks one of two channels. A transmitter sends on one channel, or splits the power and
sends on both channels. A message on a free channel arrives and is worth one. With half of the
power on each channel, half of it arrives, whatever the jammer does.

The value is one half. The jammer has only one optimal mixture. The transmitter has many: it is
as good to split the power as to choose a channel at random. All actions are useful. By the
dimension theorem, the optimal mixtures of the transmitter span a space of dimension two, because
the transmitter has one action more than the jammer.
-/

namespace GameTheoryLib.Examples.ChannelHopping

public section

open MatrixGame Module

/-- The part of the message that arrives. The jammer chooses the row, and the transmitter chooses
the column. The last column stands for splitting the power. -/
@[expose]
noncomputable def arrives : Matrix (Fin 2) (Fin 3) ℝ :=
  !![0, 1, 1 / 2;
     1, 0, 1 / 2]

/-- The jammer has to choose both channels with the same probability. -/
theorem isOptimalRow_iff {x : Fin 2 → ℝ} :
    IsOptimalRow arrives (1 / 2) x ↔ x = ![1 / 2, 1 / 2] := by
  constructor
  · rintro ⟨-, h₁, h₂⟩
    have h₃ := h₂ 0
    have h₄ := h₂ 1
    simp only [arrives, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₁ h₃ h₄
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨fun u => ?_, ?_, fun w => ?_⟩
    · fin_cases u <;> norm_num
    · norm_num [Fin.sum_univ_two]
    · fin_cases w <;> norm_num [arrives, Fin.sum_univ_two]

/-- The transmitter can use all three actions, as long as both channels are equally likely. -/
theorem isOptimalColumn_iff {y : Fin 3 → ℝ} :
    IsOptimalColumn arrives (1 / 2) y ↔ (∀ w, 0 ≤ y w) ∧ ∑ w, y w = 1 ∧ y 0 = y 1 := by
  refine and_congr_right fun _ => and_congr_right fun h₁ => ?_
  rw [Fin.sum_univ_three] at h₁
  have h₂ : ∑ w, arrives 0 w * y w = y 1 + 1 / 2 * y 2 := by simp [arrives, Fin.sum_univ_three]
  have h₃ : ∑ w, arrives 1 w * y w = y 0 + 1 / 2 * y 2 := by simp [arrives, Fin.sum_univ_three]
  rw [Fin.forall_fin_two, h₂, h₃]
  exact ⟨fun h => by linarith [h.1, h.2], fun h => ⟨by linarith, by linarith⟩⟩

/-- On average, half of the message arrives. -/
theorem isValue : IsValue arrives (1 / 2) :=
  ⟨⟨_, isOptimalRow_iff.2 rfl⟩, ![0, 0, 1], isOptimalColumn_iff.2
    ⟨fun w => by fin_cases w <;> norm_num, by norm_num [Fin.sum_univ_three], rfl⟩⟩

/-- Both channels are useful for the jammer. -/
theorem usefulRows_eq : usefulRows arrives (1 / 2) = Set.univ :=
  Set.eq_univ_of_forall fun u =>
    ⟨_, isOptimalRow_iff.2 rfl, by fin_cases u <;> norm_num⟩

/-- All three actions are useful for the transmitter. -/
theorem usefulColumns_eq : usefulColumns arrives (1 / 2) = Set.univ :=
  Set.eq_univ_of_forall fun w => ⟨fun _ => 1 / 3, isOptimalColumn_iff.2
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three], rfl⟩, by norm_num⟩

/-- The optimal mixtures of the transmitter span a space of dimension two. This follows from the
dimension theorem, because the optimal mixture of the jammer is unique. -/
theorem finrank_span :
    finrank ℝ (Submodule.span ℝ {y | IsOptimalColumn arrives (1 / 2) y}) = 2 := by
  have h := isValue.ncard_add_finrank_eq
  have hrow : {x | IsOptimalRow arrives (1 / 2) x} = {![1 / 2, 1 / 2]} :=
    Set.ext fun _ => isOptimalRow_iff
  have hne : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ≠ 0 := fun h₀ => by simpa using congrFun h₀ 0
  rw [usefulRows_eq, usefulColumns_eq, hrow, finrank_span_singleton hne, Set.ncard_univ,
    Set.ncard_univ, Nat.card_fin, Nat.card_fin] at h
  omega

end

end GameTheoryLib.Examples.ChannelHopping
