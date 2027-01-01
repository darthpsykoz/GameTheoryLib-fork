module

public import GameTheoryLib.Coalitional.Bargaining.OrdinalSolution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One cake for three players

Three players share a cake. Each of them likes more cake better, but we do not know how much better.

* With the ordinal solution, everybody gets a third of the cake, whatever the utility functions are
  (`equal_shares`).
* If we maximize the product of the utilities, as Nash does, then the result depends on the utility
  functions. If the utility of the first player is the square of the share, then this player gets
  half of the cake (`nash_product_eq_iff`).
-/

open Function Set

namespace GameTheoryLib.Examples.OneCake

open OrdinalBargaining

public section

/-- The ways to share the cake. The players can also leave a part of it. -/
@[expose] def cake : Set (Fin 3 → ℝ) := {x | 0 ≤ x ∧ x 0 + x 1 + x 2 ≤ 1}

theorem isProblem_cake : IsProblem cake 0 where
  isCompact := by
    refine isCompact_Icc.of_isClosed_subset (s := Icc 0 1) ?_ fun x hx => ⟨hx.1, fun i => ?_⟩
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_le (f := fun x : Fin 3 → ℝ => x 0 + x 1 + x 2) (by fun_prop) continuous_const)
    · have h₀ := hx.1 0
      have h₁ := hx.1 1
      have h₂ := hx.1 2
      have h₃ := hx.2
      simp only [Pi.zero_apply] at h₀ h₁ h₂
      fin_cases i <;> simp <;> linarith
  le x hx := hx.1
  exists_lt := by
    refine ⟨fun _ => 1 / 3, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩ <;> norm_num
  mem_of_le x hx y hy hyx := ⟨hy, by linarith [hx.2, hyx 0, hyx 1, hyx 2]⟩
  exists_lt_of_ne x hx y hy hyx hne := by
    have hlt : y 0 + y 1 + y 2 < 1 := by
      refine lt_of_le_of_ne (by linarith [hx.2, hyx 0, hyx 1, hyx 2]) fun h => hne ?_
      funext i
      have h₀ := hyx 0
      have h₁ := hyx 1
      have h₂ := hyx 2
      have h₃ := hx.2
      fin_cases i <;> simp <;> linarith
    refine ⟨fun i => y i + (1 - (y 0 + y 1 + y 2)) / 3, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · have := hy i
      simp only [Pi.zero_apply] at this ⊢
      linarith
    · linarith
    · linarith

private theorem ordinalSolution_cake : ordinalSolution cake 0 = fun _ => 1 / 3 := by
  have hswap (π : Equiv.Perm (Fin 3)) : ordinalSolution cake 0 = ordinalSolution cake 0 ∘ π := by
    have h := isProblem_cake.ordinalSolution_comp π
    have hsum (x : Fin 3 → ℝ) : x (π 0) + x (π 1) + x (π 2) = x 0 + x 1 + x 2 := by
      have := Equiv.sum_comp π x
      simpa [Fin.sum_univ_three] using this
    have hS : (fun x : Fin 3 → ℝ => x ∘ π) '' cake = cake := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨fun i => hx.1 (π i), (hsum x).trans_le hx.2⟩
      · intro hy
        have he : (y ∘ π.symm) ∘ π = y := by
          funext i
          simp
        refine ⟨y ∘ π.symm, ⟨fun i => hy.1 (π.symm i), ?_⟩, he⟩
        rw [← hsum (y ∘ π.symm)]
        simpa using hy.2
    rw [hS] at h
    exact h
  have h₁ : ordinalSolution cake 0 0 = ordinalSolution cake 0 1 := by
    simpa using congrFun (hswap (Equiv.swap 0 1)) 0
  have h₂ : ordinalSolution cake 0 0 = ordinalSolution cake 0 2 := by
    simpa using congrFun (hswap (Equiv.swap 0 2)) 0
  have hmem := isProblem_cake.ordinalSolution_mem_boundary
  have hsum :
      ordinalSolution cake 0 0 + ordinalSolution cake 0 1 + ordinalSolution cake 0 2 = 1 := by
    refine le_antisymm hmem.1.2 (not_lt.1 fun hlt => hmem.2 ?_)
    refine ⟨fun i => ordinalSolution cake 0 i + (1 - (ordinalSolution cake 0 0 +
      ordinalSolution cake 0 1 + ordinalSolution cake 0 2)) / 3, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · have := hmem.1.1 i
      simp only [Pi.zero_apply] at this ⊢
      linarith
    · linarith
    · linarith
  funext i
  fin_cases i <;> simp <;> linarith

/-- **Equal shares.** Let the player `i` have the utility `k i t` for the share `t`. Then everybody
gets a third of the cake, for all continuous and strictly increasing functions `k i`. -/
theorem equal_shares {k : Fin 3 → ℝ → ℝ} (hc : ∀ i, Continuous (k i))
    (hk : ∀ i, StrictMono (k i)) :
    ordinalSolution ((fun x i => k i (x i)) '' cake) (fun i => k i 0) = fun i => k i (1 / 3) := by
  have h := isProblem_cake.ordinalSolution_image hc hk
  rw [ordinalSolution_cake] at h
  exact h

/-- If the first player has the utility `t ^ 2` for the share `t`, then the product of the utilities
is largest if this player gets half of the cake. -/
theorem nash_product_eq_iff {x : Fin 3 → ℝ} (hx : x ∈ cake) :
    x 0 ^ 2 * x 1 * x 2 ≤ 1 / 64 ∧
      (x 0 ^ 2 * x 1 * x 2 = 1 / 64 ↔ x = ![1 / 2, 1 / 4, 1 / 4]) := by
  have h₀ : 0 ≤ x 0 := hx.1 0
  have h₁ : 0 ≤ x 1 := hx.1 1
  have h₂ : 0 ≤ x 2 := hx.1 2
  have hs := hx.2
  -- The product is at most the square of half of `x 0 * (1 - x 0)`.
  have e₁ : x 1 * x 2 = ((x 1 + x 2) / 2) ^ 2 - ((x 1 - x 2) / 2) ^ 2 := by ring
  have e₂ : ((x 1 + x 2) / 2) ^ 2 ≤ ((1 - x 0) / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e₃ : x 0 * (1 - x 0) = 1 / 4 - (x 0 - 1 / 2) ^ 2 := by ring
  have e₄ : 0 ≤ x 0 * (1 - x 0) := mul_nonneg h₀ (by linarith)
  have e₅ : (x 0 * (1 - x 0)) ^ 2 ≤ (1 / 4) ^ 2 :=
    pow_le_pow_left₀ e₄ (by linarith [sq_nonneg (x 0 - 1 / 2)]) 2
  have e₆ : x 0 ^ 2 * (x 1 * x 2) ≤ x 0 ^ 2 * ((1 - x 0) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ((x 1 - x 2) / 2)]) (sq_nonneg _)
  refine ⟨by nlinarith, fun h => ?_, fun h => ?_⟩
  · have h₃ : (x 0 * (1 - x 0)) ^ 2 = (1 / 4) ^ 2 := le_antisymm e₅ (by nlinarith)
    have h₄ : x 0 * (1 - x 0) = 1 / 4 := (pow_left_inj₀ e₄ (by norm_num) two_ne_zero).1 h₃
    have h₅ : x 0 = 1 / 2 := by
      have : (x 0 - 1 / 2) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
    rw [h₅] at h hs
    have h₆ : x 1 = 1 / 4 := by nlinarith [sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - 1 / 4)]
    have h₇ : x 2 = 1 / 4 := by rw [h₆] at h; linarith
    funext i
    fin_cases i
    exacts [h₅, h₆, h₇]
  · rw [h]
    norm_num

end

end GameTheoryLib.Examples.OneCake
