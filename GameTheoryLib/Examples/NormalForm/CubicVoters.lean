module

public import GameTheoryLib.NormalForm.ProbabilisticVoting

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voters who do not notice small differences

Two candidates choose positions in the interval from `-1` to `1`. Five voters have the utilities
`1 + (g * x - x ^ 2) / 20` with `g = 3, 4, 5, -6, 0`. If the utilities of a voter for the two
positions differ by `t`, then the voter votes for the first candidate with the probability
`(1 + t ^ 3) / 2`. This function is strictly increasing and has a derivative, but the derivative is
zero for `t = 0`. So the voters nearly ignore small differences.

Both candidates choose `0` in an equilibrium, because `3 ^ 3 + 4 ^ 3 + 5 ^ 3 = 6 ^ 3`. But the sum
of the utilities is larger at `3 / 5`. So the theorem on the largest sum needs a positive
derivative. The source only assumes that the function is increasing and differentiable.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 11 (b).
-/

namespace GameTheoryLib.Examples.CubicVoters

public section

open Set

/-- How much each voter likes larger positions. -/
@[expose]
def slope : Fin 5 → ℝ := ![3, 4, 5, -6, 0]

/-- The utility of a voter for a position. -/
@[expose]
noncomputable def utility (i : Fin 5) (x : ℝ) : ℝ := 1 + (slope i * x - x ^ 2) / 20

/-- The probability of a vote for the first candidate, if the utilities differ by `t`. -/
@[expose]
noncomputable def chance (t : ℝ) : ℝ := (1 + t ^ 3) / 2

/-- The probability is strictly increasing and has a derivative. -/
theorem strictMono_chance : StrictMono chance ∧ ∀ t, HasDerivAt chance (3 * t ^ 2 / 2) t := by
  constructor
  · intro s t hst
    have h : s ^ 3 < t ^ 3 := (Odd.strictMono_pow (by decide)) hst
    unfold chance
    linarith
  · intro t
    have h := ((hasDerivAt_pow 3 t).const_add 1).div_const 2
    norm_num at h
    exact h

/-- The utilities are positive and strictly concave. -/
theorem strictConcaveOn_utility (i : Fin 5) : StrictConcaveOn ℝ (Icc (-1) 1) (utility i) ∧
    ∀ x ∈ Icc (-1 : ℝ) 1, 0 < utility i x := by
  refine ⟨⟨convex_Icc _ _, fun x _ y _ hxy a b ha hb hab => ?_⟩, fun x hx => ?_⟩
  · have hb' : b = 1 - a := by linarith
    have h₁ : 0 < a * b * (x - y) ^ 2 := by
      have := sub_ne_zero.2 hxy
      positivity
    have h₂ : utility i (a * x + b * y) - (a * utility i x + b * utility i y) =
        a * b * (x - y) ^ 2 / 20 := by
      rw [hb']
      unfold utility
      ring
    simp only [smul_eq_mul]
    linarith
  · have h₁ := hx.1
    have h₂ := hx.2
    unfold utility
    fin_cases i <;> norm_num [slope] <;> nlinarith

/-- The values of `chance` that matter are between zero and one. -/
theorem chance_mem_Icc (i : Fin 5) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    chance (utility i x - utility i y) ∈ Icc (0 : ℝ) 1 := by
  have h₁ := hx.1
  have h₂ := hx.2
  have h₃ := hy.1
  have h₄ := hy.2
  have h : |utility i x - utility i y| ≤ 1 := by
    unfold utility
    rw [abs_le]
    fin_cases i <;> norm_num [slope] <;> constructor <;> nlinarith
  have h₅ : |(utility i x - utility i y) ^ 3| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  rw [abs_le] at h₅
  unfold chance
  constructor <;> linarith [h₅.1, h₅.2]

private theorem sum_cube (x : ℝ) : ∑ i, (utility i x - utility i 0) ^ 3 =
    -(x ^ 4 * (258 - 18 * x + 5 * x ^ 2)) / 8000 := by
  simp only [utility, slope, Fin.sum_univ_five, Matrix.cons_val]
  ring

/-- Both candidates choose zero in an equilibrium. -/
theorem isSaddlePointOn_zero : IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1)
    (election (fun _ s t => chance (s - t)) utility).cost 0 0 := by
  intro y hy x hx
  have h (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : ∑ i, (utility i z - utility i 0) ^ 3 ≤ 0 := by
    rw [sum_cube]
    have h₁ : 0 ≤ z ^ 4 * (258 - 18 * z + 5 * z ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith [hz.2, sq_nonneg z])
    linarith
  have h₁ := h x hx
  have h₂ := h y hy
  have h₃ : ∑ i, (utility i 0 - utility i y) ^ 3 = -∑ i, (utility i y - utility i 0) ^ 3 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [election, chance, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [h₃]
  linarith

/-- The sum of the utilities is larger at `3 / 5` than at zero. -/
theorem sum_utility_lt : ∑ i, utility i 0 < ∑ i, utility i (3 / 5) := by
  simp only [utility, slope, Fin.sum_univ_five, Matrix.cons_val]
  norm_num

end

end GameTheoryLib.Examples.CubicVoters
