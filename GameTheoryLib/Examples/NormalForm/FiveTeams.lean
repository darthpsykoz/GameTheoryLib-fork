module

public import GameTheoryLib.NormalForm.ComparativeProbability
public import Mathlib.Data.Fin.Basic

import Mathlib.Tactic.Linarith

/-!
# Which of five teams will win?

One of five teams will win a competition. A fan compares all sets of teams: is the winner more
likely to be in `A` or in `B`? The fan has no cycles, and a third set of teams that does not overlap
with `A` and `B` never changes the answer. These are the conditions of de Finetti. But no
probabilities describe the answers (`not_exists_lotteries`).

The reason is a list of four comparisons. The fan finds `{3}` more likely than `{0, 2}`, `{1, 2}`
more likely than `{0, 3}`, `{0, 4}` more likely than `{2, 3}`, and `{0, 2, 3}` more likely than
`{1, 4}`. Each team appears equally often on both sides. So for two events at a time, the conditions
are too weak.

Kraft, Pratt and Seidenberg (1959) found that five states are enough for this. The numbers here are
our own.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §6.
-/

namespace GameTheoryLib.Examples.FiveTeams

@[expose] public section

open Finset

/-- A first impression of each team. -/
def weight : Fin 5 → ℕ := ![5, 10, 6, 11, 12]

/-- If two sets of teams have the same weight, then the fan prefers the set in this list. -/
def favourites : Finset (Finset (Fin 5)) :=
  {{3}, {1, 3}, {3, 4}, {1, 3, 4}, {1, 2}, {1, 2, 4}, {0, 4}, {0, 1, 4}, {0, 2, 3}}

/-- The rank of a set of teams. -/
def rank (A : Finset (Fin 5)) : ℕ := 2 * ∑ i ∈ A, weight i + if A ∈ favourites then 1 else 0

/-- The fan thinks that the winner is in `A` rather than in `B`. -/
def MoreLikely (A B : Finset (Fin 5)) : Prop := rank B < rank A

/-- Only the teams that are in one of the two sets matter. -/
private theorem rank_sdiff : ∀ A B : Finset (Fin 5),
    rank B < rank A ↔ rank (B \ A) < rank (A \ B) := by
  decide +kernel

/-- The comparisons satisfy the conditions of de Finetti: something is more likely than nothing,
nothing is not more likely than an event, and a third event that does not overlap does not matter.
There are no cycles because the fan compares numbers.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §6, S2, S3 and S4. -/
theorem deFinetti : MoreLikely univ ∅ ∧ (∀ A, ¬ MoreLikely ∅ A) ∧
    ∀ A B C, Disjoint (A ∪ B) C → (MoreLikely A B ↔ MoreLikely (A ∪ C) (B ∪ C)) := by
  refine ⟨by unfold MoreLikely; decide +kernel, by unfold MoreLikely; decide +kernel,
    fun A B C h => ?_⟩
  have key (A B : Finset (Fin 5)) (h : Disjoint (A ∪ B) C) : (A ∪ C) \ (B ∪ C) = A \ B := by
    ext i
    have : i ∈ A ∪ B → i ∉ C := fun hi => disjoint_left.mp h hi
    simp only [mem_union, mem_sdiff] at this ⊢
    tauto
  rw [MoreLikely, MoreLikely, rank_sdiff, rank_sdiff (A ∪ C), key A B h,
    key B A (union_comm A B ▸ h)]

/-- Four comparisons of the fan. -/
theorem moreLikely_four : MoreLikely {3} {0, 2} ∧ MoreLikely {1, 2} {0, 3} ∧
    MoreLikely {0, 4} {2, 3} ∧ MoreLikely {0, 2, 3} {1, 4} := by
  unfold MoreLikely
  decide +kernel

/-- **The conditions of de Finetti are not enough.** No probabilities describe the comparisons of
the fan. -/
theorem not_exists_lotteries : ¬ ∃ π ∈ lotteries (Fin 5), ∀ A B,
    MoreLikely A B ↔ ∑ s ∈ B, π s < ∑ s ∈ A, π s := by
  rintro ⟨π, -, h⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := moreLikely_four
  rw [h] at h₁ h₂ h₃ h₄
  simp only [sum_singleton, sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self,
    not_false_iff] at h₁ h₂ h₃ h₄
  linarith

/-- So they violate the condition for lists of events. -/
theorem not_isComparativeProbability : ¬ IsComparativeProbability MoreLikely := fun h =>
  not_exists_lotteries (isComparativeProbability_iff.mp h)

end

end GameTheoryLib.Examples.FiveTeams
