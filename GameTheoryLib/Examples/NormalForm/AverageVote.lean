module

public import GameTheoryLib.NormalForm.SinglePeaked
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The average invites lies

Three people choose the temperature of a room. Two of them like it best at `0`, and the third one at
`1`. Everybody dislikes the distance from the own best value.

If the average of the reports is chosen, then the truth leads to `1 / 3`. The third person can
report `3` instead, and gets the value `1`. If the median is chosen, then the truth leads to `0`,
and no report of the third person changes this.
-/

namespace GameTheoryLib.Examples.AverageVote

public section

/-- The best value of each person. -/
@[expose]
def peak : Fin 3 → ℝ := ![0, 0, 1]

/-- The payoff falls with the distance from the best value. -/
@[expose]
def value (i : Fin 3) (a : ℝ) : ℝ := -|a - peak i|

/-- The payoffs have their only peak at the best value. -/
theorem isSinglePeaked_value (i : Fin 3) : IsSinglePeaked (value i) (peak i) where
  lt_of_le_peak {a b} hab hb := by
    rw [value, value, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  lt_of_peak_le {a b} ha hab := by
    rw [value, value, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Everybody reports a value, and the average is chosen. -/
@[expose]
noncomputable def average : Mechanism (Fin 3) ℝ where
  message _ := ℝ
  outcome m := (m 0 + m 1 + m 2) / 3

/-- If the average is chosen, then the truth is not an equilibrium. -/
theorem not_isNashEquilibrium_average : ¬ (average.game value).IsNashEquilibrium peak := by
  intro h
  have h₁ : value 2 ((Function.update peak 2 3 0 + Function.update peak 2 3 1 +
      Function.update peak 2 3 2) / 3) ≤ value 2 ((peak 0 + peak 1 + peak 2) / 3) :=
    h 2 (3 : ℝ)
  norm_num [value, peak, Function.update, abs_of_neg] at h₁

/-- If the median is chosen, then the truth is an equilibrium. -/
theorem isNashEquilibrium_median :
    ((kthPeakMechanism (N := Fin 3) (k := 2) (by norm_num) (by simp)).game
      value).IsNashEquilibrium peak :=
  isNashEquilibrium_kthPeakMechanism _ _ isSinglePeaked_value

end

end GameTheoryLib.Examples.AverageVote
