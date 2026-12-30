module

public import GameTheoryLib.Coalitional.BargainingSet

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two celebrities for an advertisement

An agency pays 4 to two of three celebrities if player 0 is one of them, and 2 otherwise. All three
together get nothing. Suppose that players 0 and 1 work together. The core is empty, but the
bargaining set contains exactly one vector: player 0 gets 3 and player 1 gets 1.
-/

namespace GameTheoryLib.Examples.TwoCelebrities

open CoalitionalGame

public section

/-- The payments to the possible pairs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 20.1, in units of
250 000 dollars. -/
@[expose]
def game : CoalitionalGame (Fin 3) ℝ where
  worth S := if S = {0, 1} ∨ S = {0, 2} then 4 else if S = {1, 2} then 2 else 0
  worth_empty := by simp [show (∅ : Finset (Fin 3)) ≠ {0, 1} ∧ (∅ : Finset (Fin 3)) ≠ {0, 2} ∧
    (∅ : Finset (Fin 3)) ≠ {1, 2} by decide]

/-- Players 0 and 1 form a coalition without player 2. -/
@[expose]
def structure01 : Finpartition (Finset.univ : Finset (Fin 3)) where
  parts := {{0, 1}, {2}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

private theorem worth_pairs : game.worth {0, 1} = 4 ∧ game.worth {0, 2} = 4 ∧
    game.worth {1, 2} = 2 := by
  simp only [game]
  exact ⟨ite_eq_left (by decide), ite_eq_left (by decide),
    (ite_eq_right (by decide)).trans (ite_eq_left trivial)⟩

private theorem worth_singleton (i : Fin 3) : game.worth {i} = 0 := by
  have h : ∀ i : Fin 3, ¬(({i} : Finset (Fin 3)) = {0, 1} ∨ ({i} : Finset (Fin 3)) = {0, 2}) ∧
      ({i} : Finset (Fin 3)) ≠ {1, 2} := by decide
  simp only [game]
  exact (ite_eq_right (h i).1).trans (ite_eq_right (h i).2)

private theorem mem_parts {B : Finset (Fin 3)} :
    B ∈ structure01.parts ↔ B = {0, 1} ∨ B = {2} := by
  simp [structure01]

private theorem sum_pair (x : Fin 3 → ℝ) : ∑ i ∈ {0, 1}, x i = x 0 + x 1 ∧
    ∑ i ∈ {0, 2}, x i = x 0 + x 2 ∧ ∑ i ∈ {1, 2}, x i = x 1 + x 2 :=
  ⟨Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)⟩

private theorem mem_imputationsFor {x : Fin 3 → ℝ} (hx : x ∈ game.imputationsFor structure01) :
    x 0 + x 1 = 4 ∧ x 2 = 0 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  have h₁ := hx.1 _ (mem_parts.2 (.inl rfl))
  have h₂ := hx.1 _ (mem_parts.2 (.inr rfl))
  rw [(sum_pair x).1, worth_pairs.1] at h₁
  rw [Finset.sum_singleton, worth_singleton] at h₂
  exact ⟨h₁, h₂, worth_singleton 0 ▸ hx.2 0, worth_singleton 1 ▸ hx.2 1⟩

/-- The core is empty. -/
theorem coreFor_eq_empty : game.coreFor structure01 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h₁, h₂, -, -⟩ := mem_imputationsFor (coreFor_subset_imputationsFor hx)
  have h₃ := hx.2 {0, 2}
  have h₄ := hx.2 {1, 2}
  rw [(sum_pair x).2.1, worth_pairs.2.1] at h₃
  rw [(sum_pair x).2.2, worth_pairs.2.2] at h₄
  linarith

private theorem coalition_eq : ∀ D : Finset (Fin 3), ∀ k l : Fin 3, k ≠ 2 → l ≠ 2 → k ∉ D → l ∈ D →
    D = {l} ∨ D = {l, 2} := by
  decide

private theorem eq_three {x : Fin 3 → ℝ} (hx : x ∈ game.bargainingSet structure01) : x 0 = 3 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_imputationsFor hx.1
  have hmem := mem_parts.2 (.inl (rfl : ({0, 1} : Finset (Fin 3)) = {0, 1}))
  have hs := sum_pair
  obtain ⟨-, hw₂, hw₃⟩ := worth_pairs
  rcases lt_trichotomy (x 0) 3 with h | h | h
  · -- Player 0 offers one unit to player 2 and keeps three.
    refine absurd ?_ (hx.2 _ hmem 0 (by decide) 1 (by decide) {0, 2} ![3, 0, 1])
    refine ⟨⟨by decide, by decide, ?_, ?_⟩, ?_⟩
    · rw [(hs _).2.1, hw₂]
      norm_num
    · intro i hi
      fin_cases i
      · simpa using h
      · exact absurd hi (by decide)
      · simp [h₂]
    · rintro ⟨D, z, hl, hk, hz, h₅, h₆⟩
      have h₇ : x 1 ≤ z 1 := h₅ 1 (Finset.mem_sdiff.2 ⟨hl, by decide⟩)
      rcases coalition_eq D 0 1 (by decide) (by decide) hk hl with rfl | rfl
      · rw [Finset.sum_singleton, worth_singleton] at hz
        linarith
      · rw [(hs _).2.2, hw₃] at hz
        have h₈ : (1 : ℝ) ≤ z 2 := by simpa using h₆ 2 (by decide)
        linarith
  · exact h
  · -- Players 1 and 2 share two units equally.
    refine absurd ?_ (hx.2 _ hmem 1 (by decide) 0 (by decide) {1, 2} ![0, 1, 1])
    refine ⟨⟨by decide, by decide, ?_, ?_⟩, ?_⟩
    · rw [(hs _).2.2, hw₃]
      norm_num
    · intro i hi
      fin_cases i
      · exact absurd hi (by decide)
      · have : x 1 < 1 := by linarith
        simpa using this
      · simp [h₂]
    · rintro ⟨D, z, hl, hk, hz, h₅, h₆⟩
      have h₇ : x 0 ≤ z 0 := h₅ 0 (Finset.mem_sdiff.2 ⟨hl, by decide⟩)
      rcases coalition_eq D 1 0 (by decide) (by decide) hk hl with rfl | rfl
      · rw [Finset.sum_singleton, worth_singleton] at hz
        linarith
      · rw [(hs _).2.1, hw₂] at hz
        have h₈ : (1 : ℝ) ≤ z 2 := by simpa using h₆ 2 (by decide)
        linarith

/-- The bargaining set contains exactly one vector.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 20.7, for one of the
coalition structures. -/
theorem bargainingSet_eq : game.bargainingSet structure01 = {![3, 1, 0]} := by
  have huniq (x) (hx : x ∈ game.bargainingSet structure01) : x = ![3, 1, 0] := by
    have h := eq_three hx
    obtain ⟨h₁, h₂, -, -⟩ := mem_imputationsFor hx.1
    funext i
    fin_cases i
    · exact h
    · change x 1 = 1
      linarith
    · exact h₂
  obtain ⟨x, hx⟩ := bargainingSet_nonempty (G := game) (P := structure01) <|
    imputationsFor_nonempty_iff.2 fun B hB => by
      simp only [worth_singleton, Finset.sum_const_zero]
      rcases mem_parts.1 hB with rfl | rfl
      · rw [worth_pairs.1]
        norm_num
      · rw [worth_singleton]
  exact Set.Subset.antisymm huniq (Set.singleton_subset_iff.2 (huniq x hx ▸ hx))

end

end GameTheoryLib.Examples.TwoCelebrities
