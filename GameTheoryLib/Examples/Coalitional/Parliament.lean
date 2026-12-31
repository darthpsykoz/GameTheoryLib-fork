module

public import GameTheoryLib.Coalitional.WeightedMajority
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seats and power in a parliament

Three parties have 4, 4 and 1 seats, and a majority needs 5 seats. The numbers of seats look
different, but any two parties win. So all three parties have the same weight in the nucleolus.

Now let three parties have two seats each, and three others one seat each. Then no weights give all
minimal winning coalitions the same weight. The nucleolus still describes the game. Here it is
proportional to the numbers of seats.
-/

namespace GameTheoryLib.Examples.Parliament

public section

open CoalitionalGame

/-- Three parties with 4, 4 and 1 seats.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 21.44. -/
@[expose]
noncomputable def three : CoalitionalGame (Fin 3) ℝ := majorityGame 5 (by norm_num) ![4, 4, 1]

/-- Three parties with two seats and three parties with one seat.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 21.41. -/
@[expose]
noncomputable def six : CoalitionalGame (Fin 6) ℝ :=
  majorityGame 5 (by norm_num) ![2, 2, 2, 1, 1, 1]

theorem isStrongVotingGame_three : three.IsStrongVotingGame :=
  isStrongVotingGame_majorityGame _ (by decide)

theorem isStrongVotingGame_six : six.IsStrongVotingGame :=
  isStrongVotingGame_majorityGame _ (by decide)

private theorem worth_three (S : Finset (Fin 3)) : three.worth S = 1 ↔ 2 ≤ S.card := by
  have h : ∀ S : Finset (Fin 3), 5 ≤ ∑ i ∈ S, ![4, 4, 1] i ↔ 2 ≤ S.card := by decide
  rw [← h]
  simp [three, majorityGame]

private theorem worth_six (S : Finset (Fin 6)) :
    six.worth S = 1 ↔ 5 ≤ ∑ i ∈ S, ![2, 2, 2, 1, 1, 1] i := by
  simp [six, majorityGame]

/-- The three parties have the same weight, although one of them has fewer seats. -/
theorem nucleolus_three : three.nucleolus = {fun _ => 1 / 3} := by
  have hmin {S : Finset (Fin 3)} (hS : three.IsMinimalWinning S) : S.card = 2 := by
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq ((worth_three S).mp hS.prop)
    rw [← hT, (hTS.antisymm (hS.le_of_le ((worth_three T).mpr hT.ge) hTS))]
  refine nucleolus_subsingleton.eq_singleton_of_mem
    (isStrongVotingGame_three.mem_nucleolus_of_isHomogeneous (q := 2 / 3)
      ⟨fun _ => by norm_num, fun S => ?_⟩ (fun S T hS hT => ?_) (fun i hi => ?_) ?_)
  · rw [worth_three, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  · simp only [Finset.sum_const, hmin hS, hmin hT]
  · have h : ∀ i : Fin 3, ∃ S : Finset (Fin 3), 2 ≤ (insert i S).card ∧ ¬ 2 ≤ S.card := by decide
    obtain ⟨S, h₁, h₂⟩ := h i
    rw [← worth_three] at h₁ h₂
    exact absurd ((hi S).symm.trans h₁) h₂
  · simp

/-- Whatever the weights are, some minimal winning coalitions of the six parties have different
weights.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 21.41. -/
theorem not_isHomogeneous_six {q : ℝ} {w : Fin 6 → ℝ} (h : six.IsRepresentation q w) :
    ¬ six.IsHomogeneous w := by
  intro hw
  have hmin (S : Finset (Fin 6)) (h₁ : 5 ≤ ∑ i ∈ S, ![2, 2, 2, 1, 1, 1] i)
      (h₂ : ∀ i ∈ S, ∑ j ∈ S.erase i, ![2, 2, 2, 1, 1, 1] j < 5) : six.IsMinimalWinning S := by
    refine ⟨(worth_six S).mpr h₁, fun T hT hTS i hi => by_contra fun hiT => ?_⟩
    exact ((worth_six T).mp hT).not_gt ((Finset.sum_le_sum_of_subset
      (Finset.subset_erase.mpr ⟨hTS, hiT⟩)).trans_lt (h₂ i hi))
  have h₀ := hmin {0, 1, 2} (by decide) (by decide)
  have h₁ := hw _ _ h₀ (hmin {0, 1, 3} (by decide) (by decide))
  have h₂ := hw _ _ h₀ (hmin {0, 1, 4} (by decide) (by decide))
  have h₃ := hw _ _ h₀ (hmin {0, 1, 5} (by decide) (by decide))
  have h₄ := hw _ _ h₀ (hmin {0, 2, 3} (by decide) (by decide))
  have h₅ := hw _ _ h₀ (hmin {1, 2, 3} (by decide) (by decide))
  have h₆ := hw _ _ h₀ (hmin {0, 3, 4, 5} (by decide) (by decide))
  have h₇ := h.quota_pos
  have h₈ := (h.worth_eq_one_iff _).mp h₀.prop
  simp [Finset.sum_insert] at h₁ h₂ h₃ h₄ h₅ h₆ h₈
  linarith

/-- For the six parties, the nucleolus is proportional to the numbers of seats. -/
theorem nucleolus_six :
    six.nucleolus = {![2 / 9, 2 / 9, 2 / 9, 1 / 9, 1 / 9, 1 / 9]} := by
  obtain ⟨x, hx, -⟩ := isStrongVotingGame_six.existsUnique_mem_nucleolus
  refine nucleolus_subsingleton.eq_singleton_of_mem ?_
  suffices x = ![2 / 9, 2 / 9, 2 / 9, 1 / 9, 1 / 9, 1 / 9] from this ▸ hx
  have hu := isStrongVotingGame_six.worth_univ
  have hsum : ∑ i, x i = 1 := hx.1.1.trans hu
  have hswap : ∀ i j : Fin 6, ![2, 2, 2, 1, 1, 1] i = ![2, 2, 2, 1, 1, 1] j → x i = x j := by
    intro i j hij
    refine AreInterchangeable.eq_of_mem_nucleolus (G := six) (fun S hi hj => ?_) hx
    simp only [six, majorityGame, Finset.sum_insert hi, Finset.sum_insert hj, hij]
  have hrep : six.IsRepresentation (5 / 9) ![2 / 9, 2 / 9, 2 / 9, 1 / 9, 1 / 9, 1 / 9] := by
    have := (isRepresentation_majorityGame (q := 5) (by norm_num) ![2, 2, 2, 1, 1, 1]).const_mul
      (c := 1 / 9) (by norm_num)
    convert this using 1
    · rfl
    · norm_num
    · funext i
      fin_cases i <;> norm_num
  have hq : 5 / 9 ≤ six.quota x := by
    refine (le_quota hu fun S hS => (hrep.worth_eq_one_iff S).mp hS.prop).trans
      (isStrongVotingGame_six.quota_le_quota_of_mem_nucleolus hx hrep.nonneg ?_)
    norm_num [Fin.sum_univ_succ]
  have hx₀ (i : Fin 6) : 0 ≤ x i := by
    refine le_trans ?_ (hx.1.2 i)
    rcases isStrongVotingGame_six.eq_zero_or_eq_one {i} with h | h <;> simp [h]
  have h₁ := hq.trans (quota_le hx₀ ((worth_six {0, 1, 3}).mpr (by decide)))
  have h₂ := hq.trans (quota_le hx₀ ((worth_six {0, 3, 4, 5}).mpr (by decide)))
  have e₁ := hswap 0 1 rfl
  have e₂ := hswap 0 2 rfl
  have e₃ := hswap 3 4 rfl
  have e₄ := hswap 3 5 rfl
  simp [Finset.sum_insert] at h₁ h₂
  simp [Fin.sum_univ_succ] at hsum
  funext i
  fin_cases i <;> simp <;> linarith

end

end GameTheoryLib.Examples.Parliament
