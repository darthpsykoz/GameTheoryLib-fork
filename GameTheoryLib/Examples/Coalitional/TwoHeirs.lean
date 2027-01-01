module

public import GameTheoryLib.Coalitional.Bargaining.OrdinalInvariance
public import GameTheoryLib.Coalitional.Bargaining.Proportional
public import GameTheoryLib.Coalitional.Bargaining.RandomDictator
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two heirs and a painting

Two heirs get a painting and can share the time with it. The whole time is worth `10` for the first
heir and `1` for the second one.

They can toss a coin for the painting. This is worth `5` for the first heir and `1 / 2` for the
second one. With the Nash solution, the heirs share the time equally and get the same
(`nashSolution_painting`). If they want equal gains, then each of them gets `10 / 11`
(`proportional_painting`). The first heir would prefer the coin
(`not_beatsRandomDictator_proportional`).

The number `10` only has a meaning if we can measure utility. By the theorem of Shapley, no solution
can avoid this (`no_ordinal_solution`).
-/

namespace GameTheoryLib.Examples.TwoHeirs

open BargainingGame

public section

/-- The heirs share the time. The whole time is worth `10` and `1`. -/
@[expose] noncomputable def painting : BargainingGame (Fin 2) :=
  (shareOne (Fin 2)).rescale ![10, 1] 0 fun i => by fin_cases i <;> norm_num

theorem isComprehensive_painting : painting.IsComprehensive := isNormalized_shareOne.2.rescale _ _ _

private theorem mem_painting {x : Fin 2 → ℝ} :
    x ∈ painting.alternatives ↔ 0 ≤ x ∧ x 0 / 10 + x 1 ≤ 1 := by
  constructor
  · rintro ⟨y, ⟨h₀, h₁⟩, rfl⟩
    rw [Fin.sum_univ_two] at h₁
    have a₀ : 0 ≤ y 0 := h₀ 0
    have a₁ : 0 ≤ y 1 := h₀ 1
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [a₀, a₁]
    · simpa using h₁
  · rintro ⟨h₀, h₁⟩
    have a₀ : 0 ≤ x 0 := h₀ 0
    have a₁ : 0 ≤ x 1 := h₀ 1
    refine ⟨![x 0 / 10, x 1], ⟨fun i => ?_, ?_⟩, funext fun i => ?_⟩
    · fin_cases i
      · exact div_nonneg a₀ (by norm_num)
      · exact a₁
    · rw [Fin.sum_univ_two]
      exact h₁
    · fin_cases i <;> simp
      ring

private theorem disagreement_painting : painting.disagreement = 0 := by
  change (![10, 1] * 0 + 0 : Fin 2 → ℝ) = 0
  rw [mul_zero, zero_add]

/-- **The Nash solution.** The heirs share the time equally. -/
theorem nashSolution_painting : painting.nashSolution = ![5, 1 / 2] := by
  have hmem : ![5, 1 / 2] ∈ painting.alternatives :=
    mem_painting.2 ⟨fun i => by fin_cases i <;> norm_num, by norm_num⟩
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem fun i => ?_).2
    fun y hy => ?_)).symm
  · rw [disagreement_painting]
    fin_cases i <;> simp
  · have h := (mem_painting.1 hy).2
    rw [disagreement_painting]
    simp only [Fin.sum_univ_two, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.card_fin]
    norm_num
    linarith

/-- **Equal gains.** Each heir gets `10 / 11`. -/
theorem proportional_painting (i : Fin 2) : painting.proportional 1 i = 10 / 11 := by
  have hval (t : ℝ) (i : Fin 2) : (painting.disagreement + t • 1) i = t := by
    rw [disagreement_painting]
    simp
  have hmax : painting.maxGain 1 = 10 / 11 := by
    refine maxGain_eq (p := 1) (fun _ => one_pos) (mem_painting.2 ⟨fun i => ?_, ?_⟩) fun s hs => ?_
    · rw [hval]
      norm_num
    · rw [hval, hval]
      norm_num
    · have h := (mem_painting.1 hs).2
      rw [hval, hval] at h
      linarith
  rw [proportional_apply, disagreement_painting, hmax]
  simp

/-- **Tossing a coin can be better than equal gains.** -/
theorem not_beatsRandomDictator_proportional :
    ¬ BeatsRandomDictator (fun _ => 1 / 2) fun G : BargainingGame (Fin 2) => G.proportional 1 := by
  intro h
  have h₀ := h painting isComprehensive_painting 0
  have hu : painting.utopia 0 = 10 := by
    refine utopia_eq (fun x hx => ?_) ⟨![10, 0],
      mem_painting.2 ⟨fun i => by fin_cases i <;> norm_num, by norm_num⟩, rfl⟩
    obtain ⟨h₀, h₁⟩ := mem_painting.1 hx
    have a₁ : 0 ≤ x 1 := h₀ 1
    linarith
  change _ ≤ painting.proportional 1 0 at h₀
  rw [hu, disagreement_painting, proportional_painting] at h₀
  norm_num at h₀

/-- **Utility must be measured.** No solution for two players always gives both of them a gain and
only depends on the order of the outcomes. -/
theorem no_ordinal_solution : ¬ ∃ φ : BargainingGame (Fin 2) → Fin 2 → ℝ,
    IsOrdinallyInvariant φ ∧ ∀ G : BargainingGame (Fin 2), G.IsComprehensive →
      φ G ∈ G.alternatives ∧ ∀ i, G.disagreement i < φ G i := by
  rintro ⟨φ, hφ, h⟩
  obtain ⟨G, hG, hnot⟩ := hφ.exists_le_disagreement
  exact hnot (h G hG)

end

end GameTheoryLib.Examples.TwoHeirs
