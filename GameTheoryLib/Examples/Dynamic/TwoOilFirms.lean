module

public import GameTheoryLib.Dynamic.Differential.CommonResource

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two firms and one oil field

Two firms pump from the same oil field. The first firm is patient, with the discount rate one and
the utility `2 * √c`. The second firm has the discount rate two and the utility `log c`.

In the equilibrium, the first firm extracts four times the stock per unit of time, and the second
firm two times the stock. Alone, the first firm would only extract two times the stock. So the
competition makes it two times as fast. The second firm would do the same alone.
-/

namespace GameTheoryLib.Examples.TwoOilFirms

open CommonResource

public section

/-- The exponents of the utilities. Zero means the logarithm. -/
@[expose]
noncomputable def exponent : Fin 2 → ℝ := ![1 / 2, 0]

/-- The discount rates. -/
@[expose]
def rate : Fin 2 → ℝ := ![1, 2]

/-- The patient firm extracts more. -/
theorem share_eq : share exponent rate = ![4, 2] := by
  funext i
  fin_cases i <;> norm_num [share, exponent, rate, Fin.sum_univ_two]

/-- The shares four and two are an equilibrium. -/
theorem isEquilibrium : IsEquilibrium exponent rate (fun i z => ![4, 2] i * z)
    fun i => value (exponent i) (rate i) (![4, 2] i) 6 := by
  have h := isEquilibrium_share (α := exponent) (r := rate)
    (fun i => by fin_cases i <;> norm_num [exponent])
    (by norm_num [exponent, Fin.sum_univ_two])
    (fun i => by fin_cases i <;> norm_num [rate])
    (fun i => by rw [share_eq]; fin_cases i <;> norm_num)
  have hS : (∑ j, rate j) / (1 - ∑ j, exponent j) = 6 := by
    norm_num [exponent, rate, Fin.sum_univ_two]
  rwa [share_eq, hS] at h

/-- Alone, the patient firm would extract more slowly, and the other firm would not change. -/
theorem share_alone (i : Fin 2) :
    share (fun _ : Unit => exponent i) (fun _ => rate i) () = 2 := by
  fin_cases i <;> norm_num [share, exponent, rate]

end

end GameTheoryLib.Examples.TwoOilFirms
