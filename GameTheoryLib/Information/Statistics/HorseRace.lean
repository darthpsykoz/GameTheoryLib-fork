module

public import GameTheoryLib.Information.Statistics.Investment
public import GameTheoryLib.Information.Statistics.Redundancy

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proportional betting

A gambler splits the wealth between the horses of a race and is paid only for the winner. The split
that is optimal for the long run bets on each horse in proportion to its probability of winning,
whatever the odds are. Any other split loses growth, and the loss is a relative entropy.

If the odds are fair for the bookmaker's own estimate of the probabilities, the growth rate compares
two errors: that of the bookmaker and that of the gambler. The game between them has the value zero.
Side information raises the best growth rate by the mutual information between the signal and the
winner.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Real

variable {J : Type*} [DecidableEq J]

/-- A bet on horse `j` pays the odds `o j` per unit if `j` wins, and nothing otherwise.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 6.1. -/
@[expose]
def raceReturn (o : J → ℝ) (i j : J) : ℝ := if j = i then o i else 0

@[simp]
theorem wealth_raceReturn (o : J → ℝ) (b : StdSimplex ℝ J) (i : J) :
    wealth (raceReturn o) b i = b.weights i * o i :=
  iConvexComb_ite b i (o i)

theorem raceReturn_nonneg {o : J → ℝ} (ho : ∀ i, 0 < o i) (i j : J) : 0 ≤ raceReturn o i j := by
  rw [raceReturn]
  split_ifs
  · exact (ho i).le
  · exact le_rfl

variable [Fintype J] {o : J → ℝ} {p b : StdSimplex ℝ J}

/-- The growth rate that a gambler loses with other bets than the proportional ones.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 6.1.2. -/
theorem log_growthFactor_sub (ho : ∀ i, 0 < o i) (hb : ∀ i, 0 < p.weights i → 0 < b.weights i) :
    log (growthFactor p (raceReturn o) p) - log (growthFactor p (raceReturn o) b) =
      relEntropy p b := by
  rw [log_growthFactor fun i hi => ?_, log_growthFactor fun i hi => ?_, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases (p.weights_nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    · rw [wealth_raceReturn, wealth_raceReturn, log_mul hi.ne' (ho i).ne',
        log_mul (hb i hi).ne' (ho i).ne', log_div hi.ne' (hb i hi).ne']
      ring
  · rw [wealth_raceReturn]
    exact mul_pos (hb i hi) (ho i)
  · rw [wealth_raceReturn]
    exact mul_pos hi (ho i)

/-- **Proportional betting is optimal**, for all odds, and no other bets are optimal.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 6.1.2. -/
theorem isLogOptimal_raceReturn_iff (ho : ∀ i, 0 < o i) :
    IsLogOptimal p (raceReturn o) b ↔ b = p := by
  have hX := raceReturn_nonneg ho
  have hpos (i : J) (hi : 0 < p.weights i) : 0 < wealth (raceReturn o) p i := by
    rw [wealth_raceReturn]
    exact mul_pos hi (ho i)
  have hopt : IsLogOptimal p (raceReturn o) p := by
    refine (isLogOptimal_iff hX hpos).mpr fun b' => ?_
    rw [← StdSimplex.total_of_fintype b']
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (p.weights_nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
      exact b'.weights_nonneg i
    · rw [wealth_raceReturn, wealth_raceReturn, mul_div_mul_right _ _ (ho i).ne',
        mul_div_cancel₀ _ hi.ne']
  refine ⟨fun h => ?_, fun h => h ▸ hopt⟩
  have hG := le_antisymm (hopt b) (h p)
  have hb := (growthFactor_pos_iff hX).mp (((growthFactor_pos_iff hX).mpr hpos).trans_eq hG.symm)
  have hb' (i : J) (hi : 0 < p.weights i) : 0 < b.weights i := by
    have := hb i hi
    rw [wealth_raceReturn] at this
    exact pos_of_mul_pos_left this (ho i).le
  have h₀ := log_growthFactor_sub ho hb'
  rw [hG, sub_self] at h₀
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  have h₁ := sq_weights_sub_le_relEntropy hb' i
  rw [← h₀] at h₁
  nlinarith

/-- If the odds are fair for the estimate `r` of the bookmaker, the growth rate is the error of the
bookmaker minus the error of the gambler.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (6.18). -/
theorem log_growthFactor_fair {r : StdSimplex ℝ J} (hr : ∀ i, 0 < r.weights i)
    (hb : ∀ i, 0 < p.weights i → 0 < b.weights i) :
    log (growthFactor p (raceReturn fun i => (r.weights i)⁻¹) b) =
      relEntropy p r - relEntropy p b := by
  have h : log (growthFactor p (raceReturn fun i => (r.weights i)⁻¹) p) = relEntropy p r := by
    rw [log_growthFactor fun i hi => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [wealth_raceReturn, div_eq_mul_inv]
    · rw [wealth_raceReturn]
      exact mul_pos hi (inv_pos.mpr (hr i))
  linarith [log_growthFactor_sub (fun i => inv_pos.mpr (hr i)) hb]

/-- The bookmaker picks an estimate of the probabilities and offers fair odds for it. The gambler
picks the bets. The bookmaker minimizes the growth rate of the gambler.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 6.1. -/
@[expose]
noncomputable def bookmakerGame (p : StdSimplex ℝ J) :
    ZeroSumGame {r : StdSimplex ℝ J // ∀ i, 0 < r.weights i}
      {b : StdSimplex ℝ J // ∀ i, 0 < b.weights i} ℝ where
  cost r b := log (growthFactor p (raceReturn fun i => (r.1.weights i)⁻¹) b.1)

@[simp]
theorem bookmakerGame_cost (r : {r : StdSimplex ℝ J // ∀ i, 0 < r.weights i})
    (b : {b : StdSimplex ℝ J // ∀ i, 0 < b.weights i}) :
    (bookmakerGame p).cost r b = relEntropy p r.1 - relEntropy p b.1 :=
  log_growthFactor_fair r.2 fun i _ => b.2 i

/-- If both sides know the probabilities, the true odds and proportional bets are a saddle point,
and the wealth does not grow.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 6.1. -/
theorem isSaddlePoint_bookmakerGame (hp : ∀ i, 0 < p.weights i) :
    (bookmakerGame p).IsSaddlePoint ⟨p, hp⟩ ⟨p, hp⟩ ∧
      (bookmakerGame p).cost ⟨p, hp⟩ ⟨p, hp⟩ = 0 := by
  refine ⟨fun r b => ?_, by simp⟩
  simp only [bookmakerGame_cost, relEntropy_self, zero_sub, sub_zero]
  exact (neg_nonpos.mpr (relEntropy_nonneg fun i _ => b.2 i)).trans
    (relEntropy_nonneg fun i _ => r.2 i)

/-- **The value of side information.** Before the race, the gambler sees a signal `x` with law `r`.
The winner has the law `W x` given the signal. With the best bets in both cases, the signal raises
the growth rate by the mutual information between the signal and the winner.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 6.2.1. -/
theorem log_growthFactor_signal_sub {S : Type*} (ho : ∀ i, 0 < o i) (W : Experiment S J)
    (r : StdSimplex ℝ S) :
    (r.iConvexComb fun x => log (growthFactor (W x) (raceReturn o) (W x))) -
        log (growthFactor (r.iConvexComb W) (raceReturn o) (r.iConvexComb W)) =
      informationGain W r := by
  have h (q : StdSimplex ℝ J) :
      log (growthFactor q (raceReturn o) q) = redundancy q fun i => log (o i) := by
    rw [log_growthFactor fun i hi => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rcases (q.weights_nonneg i).eq_or_lt with hi | hi
      · simp [← hi]
      · rw [wealth_raceReturn, log_mul hi.ne' (ho i).ne', add_comm]
    · rw [wealth_raceReturn]
      exact mul_pos hi (ho i)
  simp only [h]
  rw [iConvexComb_redundancy, add_sub_cancel_right]

end

end GameTheoryLib
