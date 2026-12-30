module

public import GameTheoryLib.Coalitional.BalancedCover
public import GameTheoryLib.Coalitional.LeastCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A pair that is worth more than all players

The players `0` and `1` are worth one unit together. All other coalitions are worth nothing, and
also all three players together. A stable split would need one more unit. The only imputation gives
nothing to everybody, so it is the nucleolus. But it does not lie in the least core, in which player
`2` pays one half to the others.
-/

namespace GameTheoryLib.Examples.ExpensivePair

open CoalitionalGame

public section

/-- Only the pair `{0, 1}` is worth something. -/
@[expose]
noncomputable def game : CoalitionalGame (Fin 3) ℝ where
  worth S := if S = {0, 1} then 1 else 0
  worth_empty := by simp +decide

private theorem worth_nonneg (S : Finset (Fin 3)) : 0 ≤ game.worth S := by
  simp only [game]
  split <;> norm_num

/-- All players together would need one unit for a stable split. -/
theorem stableWorth_eq : game.stableWorth = 1 := by
  refine game.isLeast_stableWorth.unique ⟨⟨![1, 0, 0], fun S => ?_, ?_⟩, ?_⟩
  · fin_cases S <;> simp +decide [game]
  · simp [Fin.sum_univ_three]
  · rintro _ ⟨x, hx, rfl⟩
    have h₁ := hx {0, 1}
    have h₂ := hx {2}
    simp +decide [game] at h₁ h₂
    simp only [Fin.sum_univ_three]
    linarith

/-- In the `ε`-core, player `2` pays at least `1 - ε` and at most `ε`. -/
private theorem le_of_mem {ε : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ game.epsilonCore ε) :
    x 2 ≤ ε - 1 ∧ -ε ≤ x 2 := by
  have h := hx.1
  have h₁ := hx.2 {0, 1} (by decide) (by decide)
  have h₂ := hx.2 {2} (by decide) (by decide)
  simp +decide [game, Fin.sum_univ_three] at h h₁ h₂
  constructor <;> linarith

/-- The smallest `ε` is one half. -/
theorem leastCoreValue_eq : game.leastCoreValue = 1 / 2 := by
  refine game.isLeast_leastCoreValue.unique
    ⟨⟨![1 / 4, 1 / 4, -1 / 2], ?_, fun S hS hS' => ?_⟩, ?_⟩
  · simp +decide [game, Fin.sum_univ_three]
    norm_num
  · fin_cases S <;> simp +decide [game] at hS hS' ⊢ <;> norm_num
  · rintro ε ⟨x, hx⟩
    have := le_of_mem hx
    linarith

/-- In the least core, player `2` pays one half. -/
theorem apply_two_of_mem_leastCore {x : Fin 3 → ℝ} (hx : x ∈ game.leastCore) : x 2 = -1 / 2 := by
  rw [leastCore, leastCoreValue_eq] at hx
  have := le_of_mem hx
  linarith

/-- The nucleolus gives nothing to everybody. -/
theorem nucleolus_eq : game.nucleolus = {0} := by
  have h0 : (0 : Fin 3 → ℝ) ∈ game.imputations :=
    ⟨by simp +decide [game], fun i => by fin_cases i <;> simp +decide [game]⟩
  have hall {x : Fin 3 → ℝ} (hx : x ∈ game.imputations) : x = 0 := by
    have h := hx.1
    have h' (i : Fin 3) : 0 ≤ x i := (worth_nonneg _).trans (hx.2 i)
    have h₀ := h' 0
    have h₁ := h' 1
    have h₂ := h' 2
    simp +decide [game, Fin.sum_univ_three] at h
    funext i
    fin_cases i <;> simp <;> linarith
  obtain ⟨x, hx, -⟩ := existsUnique_mem_nucleolus ⟨0, h0⟩
  have hx0 := hall hx.1
  subst hx0
  exact Set.Subset.antisymm (fun y hy => hall hy.1) (Set.singleton_subset_iff.2 hx)

/-- The nucleolus does not lie in the least core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 21.27, claims that it always
does, see `plans/MSZ20-errata.md`. -/
theorem disjoint_nucleolus_leastCore : Disjoint game.nucleolus game.leastCore := by
  rw [nucleolus_eq, Set.disjoint_singleton_left]
  intro h
  have := apply_two_of_mem_leastCore h
  norm_num at this

end

end GameTheoryLib.Examples.ExpensivePair
