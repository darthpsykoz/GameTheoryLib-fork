module

public import GameTheoryLib.Coalitional.IssueCommittees
public import GameTheoryLib.Coalitional.Ministries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A government of two parties, and two committees

**Ministries.** Three parties have 40, 35 and 25 seats. There are two issues, and the ideal outcomes
are `(0, 0)`, `(1, 2)` and `(2, 1)`. The only stable outcome is `(1, 1)`
(`isStableAllocation_iff`). It is not the ideal of any party (`middle_ne_ideal`), so two parties
share the ministries. A majority of the seats prefers the outcome `(4/5, 11/10)`
(`defeats_middle`), but no allocation of the ministries gives it.

**Committees.** Five voters have the ideal outcomes `(0, 0)`, `(1, 1)`, `(1, -1)`, `(-1, 1)` and
`(-1, -1)`. The first three voters decide the first issue, and the last two voters decide the second
issue. Then `(1, 0)` is an equilibrium (`isCommitteeEquilibrium`). But a majority of all voters
prefers `(0, 0)` (`majority_prefers_zero`), and no majority prefers another outcome to `(0, 0)`
(`not_majority_prefers`).

Reference: Banks, *Strategic Aspects of Political Systems*, in *Handbook of Game Theory* 3 (2002),
ch. 59, §4, where nine voters are used in the example for committees.
-/

namespace GameTheoryLib.Examples.ThreeMinistries

public section

open Ministries

/-- The ideal outcomes of the three parties. -/
@[expose]
def ideal : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 2], ![2, 1]]

/-- The seats of the three parties. -/
@[expose]
def seats : Fin 3 → ℝ := ![40, 35, 25]

theorem median_ideal : median ideal = ![1, 1] := by
  ext j
  fin_cases j <;> norm_num [median, ideal]

/-- The only stable outcome gives one ministry to each of the last two parties. -/
theorem isStableAllocation_iff (x : Fin 2 → ℝ) :
    IsStableAllocation ideal seats x ↔ x = ![1, 1] := by
  rw [← median_ideal]
  refine isStableAllocation_iff_median ideal (fun i => ?_) (fun i => ?_) x <;> fin_cases i <;>
    norm_num [seats, Fin.sum_univ_succ]

/-- The stable outcome is not the ideal of any party. -/
theorem middle_ne_ideal (i : Fin 3) : ![1, 1] ≠ ideal i := by
  intro h
  have h₀ := (show ideal i 0 = ideal i 1 from (congrFun h 0).symm.trans (congrFun h 1))
  have h₁ := congrFun h 0
  have : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases this with rfl | rfl | rfl
  · norm_num [ideal] at h₁
  · norm_num [ideal] at h₀
  · norm_num [ideal] at h₀

/-- The first two parties prefer an outcome that no allocation gives. -/
theorem defeats_middle : Defeats ideal seats ![4 / 5, 11 / 10] ![1, 1] := by
  classical
  unfold Defeats
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := {0, 1}) ?_ ?_)
  · norm_num [seats, Fin.sum_univ_succ]
  · intro i hi
    have : i = 0 ∨ i = 1 := by simpa using hi
    rcases this with rfl | rfl <;> norm_num [loss, ideal, Fin.sum_univ_succ]
  · intro i _ _
    fin_cases i <;> norm_num [seats]

/-- The ideal outcomes of the five voters. -/
@[expose]
def voter : Fin 5 → Fin 2 → ℝ := ![![0, 0], ![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]

/-- The utility of a voter is minus the square of the distance to the ideal outcome. -/
@[expose]
def utility (i : Fin 5) (x : Fin 2 → ℝ) : ℝ := -loss (voter i) x

/-- The two committees. -/
@[expose]
def committee : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {3, 4}]

/-- The committees choose the outcome `(1, 0)`. -/
theorem isCommitteeEquilibrium :
    IsCommitteeEquilibrium (fun _ => -1) (fun _ => 1) utility committee ![1, 0] := by
  classical
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun j t ht h => ?_⟩
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num
  · have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · -- At most the first voter prefers a change.
      have hsub : ((committee 0).filter fun i =>
          utility i ![1, 0] < utility i (Function.update ![1, 0] 0 t)) ⊆ {0} := by
        intro i hi
        obtain ⟨hi, hlt⟩ := Finset.mem_filter.1 hi
        have : i = 0 ∨ i = 1 ∨ i = 2 := by simpa [committee] using hi
        rcases this with rfl | rfl | rfl
        · simp
        all_goals
          simp [utility, loss, voter, Fin.sum_univ_succ] at hlt
          nlinarith [sq_nonneg (t - 1)]
      have h₁ := Finset.card_le_card hsub
      have h₂ : (committee 0).card = 3 := by simp [committee]
      change (committee 0).card < _ at h
      rw [h₂] at h
      have h₃ := h.trans_le (Nat.mul_le_mul_left 2 (by convert h₁))
      simp at h₃
    · -- The two members never prefer the same change.
      have hsub : ((committee 1).filter fun i =>
          utility i ![1, 0] < utility i (Function.update ![1, 0] 1 t)) ⊆
            if 0 < t then {3} else {4} := by
        intro i hi
        obtain ⟨hi, hlt⟩ := Finset.mem_filter.1 hi
        have : i = 3 ∨ i = 4 := by simpa [committee] using hi
        split_ifs with h₀ <;> rcases this with rfl | rfl <;> simp <;>
          · simp [utility, loss, voter, Fin.sum_univ_succ, abs_lt] at hlt
            linarith [hlt.1, hlt.2]
      have h₁ := Finset.card_le_card hsub
      have h₂ : (committee 1).card = 2 := by simp [committee]
      change (committee 1).card < _ at h
      rw [h₂] at h
      have h₃ := h.trans_le (Nat.mul_le_mul_left 2 (by convert h₁))
      split_ifs at h₃ <;> simp at h₃

/-- Three of the five voters prefer `(0, 0)` to the choice of the committees. -/
theorem majority_prefers_zero (i : Fin 5) (hi : i ∈ ({0, 3, 4} : Finset (Fin 5))) :
    utility i ![1, 0] < utility i ![0, 0] := by
  have : i = 0 ∨ i = 3 ∨ i = 4 := by simpa using hi
  rcases this with rfl | rfl | rfl <;> norm_num [utility, loss, voter, Fin.sum_univ_succ]

/-- At most two of the five voters prefer another outcome to `(0, 0)`. -/
theorem not_majority_prefers (y : Fin 2 → ℝ) (s : Finset (Fin 5))
    (hs : ∀ i ∈ s, utility i ![0, 0] < utility i y) : s.card ≤ 2 := by
  have h0 : 0 ∉ s := fun h => by
    have := hs 0 h
    simp [utility, loss, voter, Fin.sum_univ_succ] at this
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have h14 : ¬ (1 ∈ s ∧ 4 ∈ s) := fun h => by
    have h₁ := hs 1 h.1
    have h₂ := hs 4 h.2
    simp [utility, loss, voter, Fin.sum_univ_succ] at h₁ h₂
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have h23 : ¬ (2 ∈ s ∧ 3 ∈ s) := fun h => by
    have h₁ := hs 2 h.1
    have h₂ := hs 3 h.2
    simp [utility, loss, voter, Fin.sum_univ_succ] at h₁ h₂
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  clear hs
  revert s
  decide

end

end GameTheoryLib.Examples.ThreeMinistries
