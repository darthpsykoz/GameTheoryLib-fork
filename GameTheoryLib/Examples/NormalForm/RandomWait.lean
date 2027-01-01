module

public import GameTheoryLib.Examples.NormalForm.RandomNumber
public import GameTheoryLib.NormalForm.SavageCharacterization

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A random waiting time

A player waits for a letter. A wait of `n` days has the utility `1 / (n + 1)`, so a shorter wait is
better. A plan gives a number of days for each state, and the state is a random whole number as in
`GameTheoryLib.Examples.RandomNumber`. The player compares plans by their expected utility.

This player satisfies all seven conditions of Savage (`isSavagePreference` and
`isDominancePreference`). In the plan "wait `n` days if the number is `n`", the wait is always
finite. But each fixed wait is better than this plan, even a wait of a million years
(`fixed_better_than_random`). The reason is that each fixed wait is shorter than the random wait
with the probability one. This is only possible because the probability is not additive for
infinitely many events.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §7, for the theorem. The example is our own.
-/

namespace GameTheoryLib.Examples.RandomWait

public section

open Set RandomNumber

/-- The utility of a wait of `n` days. -/
@[expose] noncomputable def value (n : ℕ) : ℝ := 1 / (n + 1)

/-- The plan `f` has a larger expected utility than `g`. A plan gives a number of days for each
state. -/
@[expose] def Better (f g : ℕ → ℕ) : Prop :=
  meanValue share (fun s => value (g s)) < meanValue share fun s => value (f s)

private theorem value_pos (n : ℕ) : 0 < value n := by
  unfold value
  positivity

private theorem value_le_one (n : ℕ) : value n ≤ 1 := by
  unfold value
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

private theorem exists_abs_value_le : ∃ M, ∀ n, |value n| ≤ M :=
  ⟨1, fun n => by rw [abs_of_pos (value_pos n)]; exact value_le_one n⟩

/-- The player satisfies the conditions `P1` to `P6` of Savage. -/
theorem isSavagePreference : IsSavagePreference Better :=
  isAdditiveProbability_share.isSavagePreference_meanValue exists_abs_value_le
    (fun A => exists_subset_share A (by norm_num) (by norm_num))
    ⟨0, 1, by norm_num [value]⟩

/-- The player satisfies the condition `P7` of Savage. -/
theorem isDominancePreference : IsDominancePreference Better :=
  isAdditiveProbability_share.isDominancePreference_meanValue exists_abs_value_le

/-- The random number is almost surely not smaller than `n`. -/
theorem share_lt (n : ℕ) : share {s | s < n} = 0 := by
  induction n with
  | zero =>
    rw [show {s | s < 0} = (∅ : Set ℕ) from eq_empty_of_forall_notMem fun s => Nat.not_lt_zero s]
    exact isAdditiveProbability_share.empty
  | succ n ih =>
    have : {s | s < n + 1} = {s | s < n} ∪ {n} := by
      ext s
      exact Nat.lt_succ_iff_lt_or_eq
    rw [this, isAdditiveProbability_share.union _ _
      (disjoint_singleton_right.2 (lt_irrefl n)), ih, share_singleton, add_zero]

/-- The random wait has the expected utility zero, as if the wait never ended. -/
theorem meanValue_random : meanValue share (fun s => value s) = 0 := by
  have hb : IsBoundedFunction fun s => value (id s) := by
    obtain ⟨M, hM⟩ := exists_abs_value_le
    exact ⟨M, hM⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h₁ := isAdditiveProbability_share.meanValue_eq_eventUtility_add hb {s | s < n}
    have h₂ := isAdditiveProbability_share.eventUtility_le hb (A := {s | s < n}) (c := 1)
      fun s _ => value_le_one s
    have h₃ := isAdditiveProbability_share.eventUtility_le hb (A := {s | s < n}ᶜ)
      (c := 1 / (n + 1)) fun s hs => by
        have hs : (n : ℝ) ≤ s := by exact_mod_cast not_lt.1 hs
        unfold value
        exact one_div_le_one_div_of_le (by positivity) (by simpa using hs)
    have h₄ := isAdditiveProbability_share.union {s | s < n} _ disjoint_compl_right
    rw [union_compl_self, isAdditiveProbability_share.univ, share_lt, zero_add] at h₄
    rw [share_lt, zero_mul] at h₂
    rw [← h₄, one_mul] at h₃
    simp only [id] at h₁
    linarith
  · rw [← isAdditiveProbability_share.meanValue_const 0]
    exact isAdditiveProbability_share.meanValue_mono ⟨|0|, fun _ => le_rfl⟩ hb
      fun s => (value_pos s).le

/-- Each fixed wait is better than the random wait. -/
theorem fixed_better_than_random (n : ℕ) : Better (fun _ => n) fun s => s := by
  rw [Better, meanValue_random, isAdditiveProbability_share.meanValue_const]
  exact value_pos n

end

end GameTheoryLib.Examples.RandomWait
