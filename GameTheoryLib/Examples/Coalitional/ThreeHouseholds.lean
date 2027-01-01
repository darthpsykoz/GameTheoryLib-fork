module

public import GameTheoryLib.Coalitional.IncomeTax

import GameTheoryLib.MathlibExtras.FiniteMixture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three groups of households and an income tax

A society has three groups of equal size with the incomes `0`, `30` and `60`. All households have
the same utility `x ^ α`. The income tax from the fear of ruin depends on `α`.

* If the households do not fear risks (`α = 1`), then the net incomes are `15`, `30` and `45`.
* If the utility is the square root (`α = 1 / 2`), then they are `20`, `30` and `40`.

The marginal tax rates are `1 / 2` and `2 / 3`. There is no other income tax
(`eq_of_isIncomeTax`).

Reference: Mertens, *Some Other Economic Applications of the Value*, in *Handbook of Game Theory* 3
(2002), ch. 58, §3, Example. The numbers are our own.
-/

namespace GameTheoryLib.Examples.ThreeHouseholds

public section

open MeasureTheory IncomeTax

/-- Three groups of the same size. -/
@[expose]
noncomputable def society : Measure (Fin 3) := ∑ i, ENNReal.ofReal (1 / 3) • Measure.dirac i

/-- The incomes of the three groups. -/
@[expose]
def income : Fin 3 → ℝ := ![0, 30, 60]

instance : IsProbabilityMeasure society :=
  MathlibExtras.isProbabilityMeasure_sum_smul (c := fun _ => 1 / 3) (fun _ => by norm_num)
    (by norm_num)

/-- The mean income is `30`. -/
theorem integral_income : ∫ i, income i ∂society = 30 := by
  rw [society, MathlibExtras.integral_sum_smul (c := fun _ => 1 / 3) (fun _ => by norm_num)
    fun _ => .of_finite]
  norm_num [income, Fin.sum_univ_succ]

private theorem income_nonneg (i : Fin 3) : 0 ≤ income i := by
  fin_cases i <;> norm_num [income]

/-- Without fear of risks, one half of each income is shared. -/
theorem isIncomeTax_one :
    IsIncomeTax society (fun _ x => x ^ (1 : ℝ)) income ![15, 30, 45] 30 := by
  have h := isIncomeTax_rpow (μ := society) zero_lt_one .of_finite income_nonneg
  rw [integral_income] at h
  convert h using 1
  · ext i
    fin_cases i <;> norm_num [income]
  · norm_num

/-- With the square root, two thirds of each income are shared. -/
theorem isIncomeTax_half :
    IsIncomeTax society (fun _ x => x ^ (1 / 2 : ℝ)) income ![20, 30, 40] 60 := by
  have h := isIncomeTax_rpow (μ := society) one_half_pos .of_finite income_nonneg
  rw [integral_income] at h
  convert h using 1
  · ext i
    fin_cases i <;> norm_num [income]
  · norm_num

/-- There is no other income tax for the square root. -/
theorem eq_of_isIncomeTax {a : Fin 3 → ℝ} {c : ℝ}
    (h : IsIncomeTax society (fun _ x => x ^ (1 / 2 : ℝ)) income a c) :
    c = 60 ∧ a = ![20, 30, 40] := by
  obtain ⟨hc, ha⟩ := h.unique
    (fun _ => isIncomeUtility_rpow one_half_pos (by norm_num)) isIncomeTax_half
  refine ⟨hc, funext fun i => ?_⟩
  have := MathlibExtras.ae_sum_smul_iff.1 ha i (by norm_num)
  rwa [ae_dirac_eq, Filter.eventually_pure] at this

end

end GameTheoryLib.Examples.ThreeHouseholds
