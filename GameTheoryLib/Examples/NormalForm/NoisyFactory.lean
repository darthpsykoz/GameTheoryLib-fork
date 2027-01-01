module

public import GameTheoryLib.NormalForm.BuyingRights
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# A noisy factory

A factory disturbs its neighbour. The noise costs the neighbour `d`. The factory can avoid it at a
cost `c`, which the neighbour does not know. All costs between `0` and `1` are equally likely.

* If the factory has the right to make noise, then the neighbour offers `d / 2` for silence
  (`isMinOn_bribeCost_iff`). The mean loss compared with the best solution is `d ^ 2 / 8`
  (`lost_bribe`).
* If the neighbour has the right to silence, then the neighbour sells it for `(1 + d) / 2`
  (`isMaxOn_permitProfit_iff`). The mean loss is `(1 - d) ^ 2 / 8` (`lost_permit`).

So it matters who has the right, even if they can bargain. If the noise costs less than `1 / 2`,
then the loss is smaller if the factory has the right. Otherwise, it is at least as good if the
neighbour has the right (`lost_lt_lost_iff`).

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions*, in:
*Handbook of Game Theory* 3 (2002), ch. 60, §3.2, for the model. The numbers are our own.
-/

namespace GameTheoryLib.Examples.NoisyFactory

public section

open Set intervalIntegral

variable {d x : ℝ}

/-- The best offer for silence is half of the damage. -/
theorem isMinOn_bribeCost_iff (hd : d ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    IsMinOn (bribeCost id d) (Icc 0 1) x ↔ x = d / 2 := by
  have key (y : ℝ) : bribeCost id d y = d - d ^ 2 / 4 + (y - d / 2) ^ 2 := by
    simp only [bribeCost, id]
    ring
  constructor
  · intro h
    have h₁ : bribeCost id d x ≤ bribeCost id d (d / 2) :=
      h ⟨by linarith [hd.1], by linarith [hd.1, hd.2]⟩
    rw [key, key] at h₁
    have h₂ : (x - d / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h₂]
  · rintro rfl y -
    change bribeCost id d _ ≤ bribeCost id d y
    rw [key, key]
    linarith [sq_nonneg (y - d / 2)]

/-- The best price for the right to make noise is in the middle between the damage and `1`. -/
theorem isMaxOn_permitProfit_iff (hd : d ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    IsMaxOn (permitProfit id d) (Icc 0 1) x ↔ x = (1 + d) / 2 := by
  have key (y : ℝ) : permitProfit id d y = (1 - d) ^ 2 / 4 - (y - (1 + d) / 2) ^ 2 := by
    simp only [permitProfit, id]
    ring
  constructor
  · intro h
    have h₁ : permitProfit id d ((1 + d) / 2) ≤ permitProfit id d x :=
      h ⟨by linarith [hd.1], by linarith [hd.2]⟩
    rw [key, key] at h₁
    have h₂ : (x - (1 + d) / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h₂]
  · rintro rfl y -
    change permitProfit id d y ≤ permitProfit id d _
    rw [key, key]
    linarith [sq_nonneg (y - (1 + d) / 2)]

/-- The mean loss if the factory avoids the noise exactly for the costs up to `x`. For the costs `c`
between `x` and `d`, the difference `|d - c|` is lost. -/
@[expose] noncomputable def lost (d x : ℝ) : ℝ := ∫ c in x..d, (d - c)

/-- The mean loss in closed form. -/
theorem lost_eq (d x : ℝ) : lost d x = (d - x) ^ 2 / 2 := by
  rw [lost, integral_sub (by simp) (by simp)]
  simp
  ring

/-- The mean loss if the factory has the right to make noise. -/
theorem lost_bribe (d : ℝ) : lost d (d / 2) = d ^ 2 / 8 := by rw [lost_eq]; ring

/-- The mean loss if the neighbour has the right to silence. -/
theorem lost_permit (d : ℝ) : lost d ((1 + d) / 2) = (1 - d) ^ 2 / 8 := by rw [lost_eq]; ring

/-- The loss is smaller if the factory has the right exactly for a damage below `1 / 2`. -/
theorem lost_lt_lost_iff (d : ℝ) : lost d (d / 2) < lost d ((1 + d) / 2) ↔ d < 1 / 2 := by
  rw [lost_bribe, lost_permit]
  constructor <;> intro h <;> linarith

end

end GameTheoryLib.Examples.NoisyFactory
