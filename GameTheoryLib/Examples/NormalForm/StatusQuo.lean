module

public import GameTheoryLib.NormalForm.PhantomVoters

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Leaving the present state only together

A group decides on a number, for example a speed limit or a budget. There is a present state `s`.
The rule is the median of all votes and of `n - 1` fixed votes for `s`, for `n` voters.

If nobody votes below `s`, then the smallest vote wins. So the group only leaves the present state
if all members want to go in the same direction, and then it goes as far as all of them agree.
Otherwise nothing changes. No member can gain by a false vote.
-/

namespace GameTheoryLib.Examples.StatusQuo

public section

variable {N A : Type*} [LinearOrder A] [Fintype N]

/-- The outcome `m` is the median of all votes `p` and `n - 1` votes for the present state `s`. -/
@[expose]
def IsOutcome (s : A) (p : N → A) (m : A) : Prop :=
  IsMedian (Sum.elim p fun _ : Fin (Fintype.card N - 1) => s) m

omit [LinearOrder A] in
private theorem card_filter (s : A) (p : N → A) (P : A → Prop) [DecidablePred P] :
    ({i | P (Sum.elim p (fun _ : Fin (Fintype.card N - 1) => s) i)} : Finset (N ⊕ Fin _)).card =
      ({i | P (p i)} : Finset N).card + if P s then Fintype.card N - 1 else 0 := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter]
  congr 1
  by_cases hs : P s <;> simp [hs]

/-- If some vote is not larger than `s` and some vote is not smaller, then nothing changes. -/
theorem isOutcome_self {s : A} {p : N → A} {i j : N} (hi : p i ≤ s) (hj : s ≤ p j) :
    IsOutcome s p s := by
  have h₁ : 0 < ({i | p i ≤ s} : Finset N).card := Finset.card_pos.2 ⟨i, by simpa using hi⟩
  have h₂ : 0 < ({i | s ≤ p i} : Finset N).card := Finset.card_pos.2 ⟨j, by simpa using hj⟩
  rw [IsOutcome, IsMedian, card_filter s p (· ≤ s), card_filter s p (s ≤ ·), Fintype.card_sum,
    Fintype.card_fin, ite_eq_left le_rfl]
  omega

/-- If all votes are at least `s`, then the smallest vote wins. -/
theorem isOutcome_of_forall_ge {s : A} {p : N → A} {i : N} (hs : s ≤ p i) (hi : ∀ j, p i ≤ p j) :
    IsOutcome s p (p i) := by
  have h₁ : 0 < ({j | p j ≤ p i} : Finset N).card := Finset.card_pos.2 ⟨i, by simp⟩
  have h₂ : ({j | p i ≤ p j} : Finset N) = Finset.univ := Finset.filter_true_of_mem fun j _ => hi j
  rw [IsOutcome, IsMedian, card_filter s p (· ≤ p i), card_filter s p (p i ≤ ·), h₂,
    Fintype.card_sum, Fintype.card_fin, ite_eq_left hs, Finset.card_univ]
  omega

/-- If all votes are at most `s`, then the largest vote wins. -/
theorem isOutcome_of_forall_le {s : A} {p : N → A} {i : N} (hs : p i ≤ s) (hi : ∀ j, p j ≤ p i) :
    IsOutcome s p (p i) := by
  have h₁ : 0 < ({j | p i ≤ p j} : Finset N).card := Finset.card_pos.2 ⟨i, by simp⟩
  have h₂ : ({j | p j ≤ p i} : Finset N) = Finset.univ := Finset.filter_true_of_mem fun j _ => hi j
  rw [IsOutcome, IsMedian, card_filter s p (· ≤ p i), card_filter s p (p i ≤ ·), h₂,
    Fintype.card_sum, Fintype.card_fin, ite_eq_left hs, Finset.card_univ]
  omega

/-- No voter can gain by a false vote. -/
theorem isStrategyproof [DecidableEq N] [Nonempty N] {s : A} {f : (N → A) → A}
    (h : ∀ p, IsOutcome s p (f p)) : IsStrategyproof f := by
  have := Fintype.card_pos (α := N)
  exact isStrategyproof_of_isMedian (by
    rw [Fintype.card_fin]
    exact ⟨Fintype.card N - 1, by omega⟩) h

end

end GameTheoryLib.Examples.StatusQuo
