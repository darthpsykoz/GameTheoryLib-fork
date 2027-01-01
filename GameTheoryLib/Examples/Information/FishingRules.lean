module

public import GameTheoryLib.Information.Communication.ClosedRule

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rules for fishing

A parliament asks its fisheries committee about a limit for the catch. Only the committee knows the
state of the fish stocks. The committee wants a slightly higher outcome than the parliament: its
ideal outcome is `1 / 10`, and the one of the parliament is `0`. The old policy is `-1 / 2`.

* **Open rule.** The committee can only say if the state is below or above `7 / 10`, and the
  parliament chooses `-7 / 20` or `-17 / 20` (`two_messages`). The loss of the parliament is
  `37 / 1200`. No other equilibrium has a loss below `3 / 100` (`open_rule`).
* **Closed rule.** The parliament can only accept or reject the proposal. The loss is `23 / 1500`,
  which is about half as large (`closed_rule`).

So the parliament gains if it gives up the right to change the proposal.
-/

open Set

namespace GameTheoryLib.Examples.FishingRules

open Parliament

public section

private theorem border_one : border (1 / 10) 2 1 = 7 / 10 := by
  rw [border]
  norm_num

/-- With two messages, the committee says if the state is at most `7 / 10`. This is an equilibrium,
and we know the loss. -/
theorem two_messages : ∃ m : ℝ → Fin 2,
    IsOpenRuleEquilibrium (1 / 10) m ![-7 / 20, -17 / 20] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t < 7 / 10 → m t = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 7 / 10 < t → m t = 1) ∧
        floorLoss (fun t => ![-7 / 20, -17 / 20] (m t)) = 37 / 1200 := by
  have hr : intervalPolicy (1 / 10) 2 = ![-7 / 20, -17 / 20] := by
    funext j
    fin_cases j <;> simp [intervalPolicy, border] <;> norm_num
  obtain ⟨m, hm⟩ := exists_namesInterval (c := 1 / 10) two_ne_zero
  have h₁ := isOpenRuleEquilibrium_partition (by norm_num) two_ne_zero (by norm_num) hm
  have h₂ := floorLoss_partition (by norm_num) two_ne_zero (by norm_num) hm
  rw [hr] at h₁ h₂
  refine ⟨m, h₁, fun t ht h => ?_, fun t ht h => ?_, h₂.trans (by norm_num)⟩
  · have h₃ := (hm t ht).1
    generalize m t = j at *
    fin_cases j
    · rfl
    · exact absurd (border_one.symm.trans_le h₃) h.not_ge
  · have h₃ := (hm t ht).2
    generalize m t = j at *
    fin_cases j
    · exact absurd (h₃.trans_eq border_one) h.not_ge
    · rfl

/-- No equilibrium under the open rule has a loss below `3 / 100`. -/
theorem open_rule {M : Type*} {m : ℝ → M} {r : M → ℝ}
    (h : IsOpenRuleEquilibrium (1 / 10) m r) : 3 / 100 ≤ floorLoss fun t => r (m t) :=
  (by norm_num : (3 / 100 : ℝ) ≤ (1 / 10 - (1 / 10) ^ 2) / 3).trans h.le_floorLoss

/-- **The closed rule is better.** The loss is `23 / 1500`, and this is less than in every
equilibrium under the open rule. -/
theorem closed_rule :
    IsClosedRuleEquilibrium (1 / 10) (-1 / 2) (proposal (1 / 10) (-1 / 2))
        (accepted (1 / 10) (-1 / 2)) ∧
      floorLoss (fun t => closedPolicy (-1 / 2) (accepted (1 / 10) (-1 / 2))
        (proposal (1 / 10) (-1 / 2) t)) = 23 / 1500 :=
  ⟨isClosedRuleEquilibrium (by norm_num) (by norm_num) (by norm_num),
    (floorLoss_closedRule (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)⟩

end

end GameTheoryLib.Examples.FishingRules
