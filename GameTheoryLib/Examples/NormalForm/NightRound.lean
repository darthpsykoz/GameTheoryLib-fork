module

public import GameTheoryLib.NormalForm.ZeroSum.Timeliness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One round in the night

A museum is closed for eight hours. The guard makes one round during this time, and the staff comes
back at the end. A thief wants that the theft stays unnoticed as long as possible.

If the thief sees the guard, then a round in the middle is best, and the theft is noticed after four
hours. A round at a uniformly random time is not better, because the thief comes at the start. With
the best random time, the theft is noticed after less than three hours on average.
-/

namespace GameTheoryLib.Examples.NightRound

open MeasureTheory Real Timeliness

public section

/-- With the best random time, the theft is noticed after less than three hours. -/
theorem best_round (s : unitInterval) :
    8 * ∫ t, hiddenGame.cost t s ∂(inspection : Measure unitInterval) < 3 := by
  have := integral_inspection_le s
  have := exp_neg_one_lt_d9
  linarith

/-- At a uniformly random time, the round comes four hours after a theft at the start. -/
theorem uniform_round : 8 * ∫ t : unitInterval, hiddenGame.cost t 0 = 4 := by
  have h (t : unitInterval) : hiddenGame.cost t 0 = if (t : ℝ) = 0 then 1 else (t : ℝ) := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [hiddenGame]
    · have ht' : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
      simp [hiddenGame, unitInterval.pos_iff_ne_zero.2 ht, ht']
  have hae : (fun t => hiddenGame.cost t 0) =ᵐ[volume] fun t : unitInterval => (t : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : unitInterval))]
      with t ht
    rw [h, ite_eq_right (show (t : ℝ) ≠ 0 from fun h => ht (Subtype.ext h))]
  rw [integral_congr_ae hae, unitInterval.measurePreserving_coe.integral_comp
    unitInterval.measurableEmbedding_coe fun x => x, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- If the thief sees the guard, then the theft is noticed after four hours. -/
theorem visible_round : 8 * (visibleGame 2).cost (equalDistances 2) .barycenter = 4 := by
  rw [isSaddlePoint_visibleGame.2]
  norm_num

end

end GameTheoryLib.Examples.NightRound
