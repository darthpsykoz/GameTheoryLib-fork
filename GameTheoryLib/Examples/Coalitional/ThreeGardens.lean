module

public import GameTheoryLib.Coalitional.Bargaining.NewPlayers
public import GameTheoryLib.Coalitional.Bargaining.Nash

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three gardens in a row

There is a water pipe between any two neighboring gardens. Each pipe has one unit of water for the
two neighbors. A garden needs the same amount from each pipe next to it, and this is the payoff. So
neighbors together get at most 1.

With two gardens, each of them gets `1 / 2` at the Nash solution. Then a third garden is added at
the end of the row. Now the garden in the middle gets less, `1 / 3`, and the first garden gets more,
`2 / 3`. So at the Nash solution, a player can gain when a new player arrives. At the
Kalai–Smorodinsky solution, everybody gets `1 / 2`, before and after.
-/

open Set

namespace GameTheoryLib.Examples

public section

open BargainingGame

namespace ThreeGardens

/-- Two neighbors together get at most 1. -/
def row : BargainingGame (Fin 3) where
  alternatives := {x | 0 ≤ x ∧ x 0 + x 1 ≤ 1 ∧ x 1 + x 2 ≤ 1}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_Ici.inter ((isClosed_le (f := fun x : Fin 3 → ℝ => x 0 + x 1) (g := fun _ => 1)
        (by fun_prop) (by fun_prop)).inter (isClosed_le (f := fun x : Fin 3 → ℝ => x 1 + x 2)
          (g := fun _ => 1) (by fun_prop) (by fun_prop)))) ?_
    rintro x ⟨h, h₁, h₂⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Pi.zero_apply] at h0 h1 h2
    refine ⟨h, fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  convex := by
    rintro x ⟨h, h₁, h₂⟩ y ⟨h', h₁', h₂'⟩ s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (h i)) (mul_nonneg ht (h' i)), ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · linarith [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₁' ht]
    · linarith [mul_le_mul_of_nonneg_left h₂ hs, mul_le_mul_of_nonneg_left h₂' ht]
  disagreement_mem := by simp
  exists_lt := ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num, by norm_num⟩,
    fun _ => by norm_num⟩

/-- The gardens can use less water. -/
theorem isComprehensive_row : row.IsComprehensive := fun _ hx => ⟨hx.1, fun _ hy hyx =>
  ⟨hy, (add_le_add (hyx 0) (hyx 1)).trans hx.2.1, (add_le_add (hyx 1) (hyx 2)).trans hx.2.2⟩⟩

/-- The first two gardens alone. -/
abbrev pair : BargainingGame (Fin 2) := row.among Fin.castSuccEmb

/-- Two gardens get the same at the Nash solution. -/
theorem nashSolution_pair : pair.nashSolution = fun _ => 1 / 2 := by
  have hmem : (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ pair.alternatives :=
    ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num, by norm_num⟩, rfl⟩
  have hd (i : Fin 2) : pair.disagreement i = 0 := rfl
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem fun i => ?_).2 ?_)).symm
  · rw [hd]
    norm_num
  · rintro _ ⟨x, ⟨_, h, _⟩, rfl⟩
    simp only [hd, Fin.sum_univ_two, Fintype.card_fin, sub_zero]
    change x 0 / (1 / 2) + x 1 / (1 / 2) ≤ ((2 : ℕ) : ℝ)
    push_cast
    linarith

/-- With three gardens, the one in the middle gets less than the others at the Nash solution. -/
theorem nashSolution_row : row.nashSolution = ![2 / 3, 1 / 3, 2 / 3] := by
  have hmem : (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) ∈ row.alternatives := by
    refine ⟨fun i => ?_, by norm_num, by norm_num [Matrix.cons_val_two]⟩
    fin_cases i <;> norm_num
  have hd (i : Fin 3) : row.disagreement i = 0 := rfl
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem fun i => ?_).2 ?_)).symm
  · rw [hd]
    fin_cases i <;> norm_num
  · rintro x ⟨_, h₁, h₂⟩
    simp only [hd, Fin.sum_univ_three, Fintype.card_fin, sub_zero]
    change x 0 / (2 / 3) + x 1 / (1 / 3) + x 2 / (2 / 3) ≤ ((3 : ℕ) : ℝ)
    push_cast
    linarith

/-- **The first garden gains when the third one is added.** So the Nash solution is not population
monotone.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Section 6.2, where this is stated without an example. -/
theorem nashSolution_pair_lt_row : pair.nashSolution 0 < row.nashSolution (Fin.castSucc 0) := by
  rw [nashSolution_pair, nashSolution_row]
  norm_num

/-- At the Kalai–Smorodinsky solution, all gardens get `1 / 2`. -/
theorem kalaiSmorodinsky_row : row.kalaiSmorodinsky = fun _ => 1 / 2 := by
  have hu : row.utopia = 1 := funext fun i => by
    refine utopia_eq (fun x hx => ?_) ⟨Pi.single i 1, ⟨fun j => ?_, ?_, ?_⟩, by simp⟩
    · obtain ⟨h, h₁, h₂⟩ := hx
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp only [Pi.zero_apply] at h0 h1 h2
      fin_cases i <;> simp <;> linarith
    · by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    all_goals fin_cases i <;> simp
  have hshare (t : ℝ) : row.shareOfUtopia t = fun _ => t := funext fun i => by
    rw [shareOfUtopia_apply, hu]
    simp [row]
  rw [kalaiSmorodinsky, maxShare_eq (t := 1 / 2), hshare]
  · rw [hshare]
    exact ⟨fun _ => by norm_num, by norm_num, by norm_num⟩
  · intro s hs
    rw [hshare] at hs
    linarith [hs.2.1]

end ThreeGardens

end

end GameTheoryLib.Examples
