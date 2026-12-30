module

public import GameTheoryLib.Information.Statistics.HorseRace

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Double or nothing

A coin shows heads with probability three quarters, and a correct bet is doubled. To bet everything
on heads gives the most wealth on average, but in the long run it loses everything. The best split
for the long run puts three quarters on heads, and then the wealth grows.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 6.1.
-/

namespace GameTheoryLib.Examples.DoubleOrNothing

public section

open Convexity MathlibExtras Real

/-- The law of the coin. -/
@[expose]
noncomputable def coin : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![3 / 4, 1 / 4]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
    norm_num

/-- A correct bet is doubled. -/
@[expose]
def payout : Fin 2 → Fin 2 → ℝ := raceReturn fun _ => 2

/-- Nothing does better on average than to bet everything on heads. -/
theorem average_le (b : StdSimplex ℝ (Fin 2)) :
    coin.iConvexComb (wealth payout b) ≤ coin.iConvexComb (wealth payout (.single 0)) := by
  have h := b.weights_apply_le_one 0
  have h' : b.weights 0 + b.weights 1 = 1 := by simp [← Fin.sum_univ_two]
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_two, payout, wealth_raceReturn]
  simp [coin]
  linarith

/-- But then the wealth is lost in the long run. -/
theorem growthFactor_all_in : growthFactor coin payout (.single 0) = 0 := by
  rw [growthFactor, Fin.prod_univ_two]
  simp [coin, payout]

/-- The best split for the long run bets the probabilities. -/
theorem isLogOptimal_iff_eq_coin (b : StdSimplex ℝ (Fin 2)) :
    IsLogOptimal coin payout b ↔ b = coin :=
  isLogOptimal_raceReturn_iff fun _ => two_pos

/-- With the best split, the wealth grows. -/
theorem one_lt_growthFactor : 1 < growthFactor coin payout coin := by
  have h : growthFactor coin payout coin ^ 4 = 27 / 16 := by
    rw [growthFactor, Fin.prod_univ_two, mul_pow]
    simp only [payout, wealth_raceReturn, ← rpow_natCast, ← rpow_mul (mul_nonneg
      (coin.weights_nonneg _) zero_le_two)]
    simp only [coin, Finsupp.equivFunOnFinite_symm_apply_apply]
    norm_num
  refine (one_lt_pow_iff_of_nonneg ?_ four_ne_zero).mp (by rw [h]; norm_num)
  exact Finset.prod_nonneg fun i _ => rpow_nonneg
    (wealth_nonneg (raceReturn_nonneg fun _ => two_pos) _ _) _

end

end GameTheoryLib.Examples.DoubleOrNothing
