module

public import GameTheoryLib.Information.Knowledge.CommonKnowledge
public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation

/-!
# Belief spaces

In each state of the world, every player has a probability distribution over the states. The
players know their own beliefs, but the beliefs can be wrong, and they need not come from a common
prior.

A player believes in an event if they give it probability one. An event is common belief if all
players believe in it, all believe that all believe in it, and so on. This holds if and only if the
event contains all states that can be reached from the true state, if in each step some player
considers the next state possible.

Beliefs have finite support here, but the set of states can be infinite.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity Relation

/-- A belief space: in each state, every player has a belief about the state, and knows this belief.
A map from the states of the world to the states of nature is not part of the structure.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.1. -/
structure BeliefSpace (N Y : Type*) where
  /-- The belief of a player in a state. -/
  belief : N → Y → StdSimplex ℝ Y
  /-- In each state that a player considers possible, they would have the same belief. -/
  coherent : ∀ i ω ω', (belief i ω).weights ω' ≠ 0 → belief i ω' = belief i ω

namespace BeliefSpace

variable {N Y : Type*} (M : BeliefSpace N Y) {i : N} {A B Z : Set Y} {ω ω' : Y}

/-- The states that player `i` considers possible in the state `ω`. -/
def possible (i : N) (ω : Y) : Set Y := {ω' | (M.belief i ω).weights ω' ≠ 0}

/-- The states in which player `i` believes in the event `A`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.6. -/
def believes (i : N) (A : Set Y) : Set Y := {ω | M.possible i ω ⊆ A}

/-- Players consider at least one state possible. -/
theorem possible_nonempty (i : N) (ω : Y) : (M.possible i ω).Nonempty := by
  obtain ⟨ω', h⟩ := (M.belief i ω).support_weights_nonempty
  exact ⟨ω', Finsupp.mem_support_iff.mp h⟩

variable {M} in
/-- If a player considers `ω'` possible in `ω`, then they consider the same states possible in
both. -/
theorem possible_eq (h : ω' ∈ M.possible i ω) : M.possible i ω' = M.possible i ω := by
  rw [possible, possible, M.coherent i ω ω' h]

/-- Belief in an event means that its probability is one.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.6. -/
theorem mem_believes_iff :
    ω ∈ M.believes i A ↔ MathlibExtras.eventWeight (M.belief i ω) A = 1 := by
  classical
  have h₁ : ∑ x ∈ (M.belief i ω).weights.support, (M.belief i ω).weights x = 1 :=
    (M.belief i ω).total
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ A)] at h₁
  rw [MathlibExtras.eventWeight, MathlibExtras.iConvexComb_indicator]
  simp only [mul_one]
  rw [← h₁, left_eq_add,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ => (M.belief i ω).weights_nonneg x]
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, and_imp]
  exact ⟨fun h x hx hxA => absurd (h hx) hxA, fun h x hx => by_contra fun hxA => hx (h x hx hxA)⟩

/-- Players believe in the consequences of their beliefs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.8. -/
theorem believes_mono (h : A ⊆ B) : M.believes i A ⊆ M.believes i B :=
  fun _ hω => hω.trans h

/-- Belief in two events is belief that both occur.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.7. -/
theorem believes_inter : M.believes i (A ∩ B) = M.believes i A ∩ M.believes i B :=
  Set.ext fun _ => Set.subset_inter_iff

/-- Players believe that they have their beliefs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.7. -/
theorem believes_believes : M.believes i (M.believes i A) = M.believes i A := by
  ext ω
  refine ⟨fun h => ?_, fun h ω' hω' => (possible_eq hω').trans_subset h⟩
  obtain ⟨ω', hω'⟩ := M.possible_nonempty i ω
  exact (possible_eq hω').symm.trans_subset (h hω')

/-- If players do not believe in an event, then they believe that they do not believe in it.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.7. -/
theorem believes_compl_believes : M.believes i (M.believes i A)ᶜ = (M.believes i A)ᶜ := by
  ext ω
  refine ⟨fun h h' => ?_, fun h ω' hω' h' => h ((possible_eq hω').symm.trans_subset h')⟩
  obtain ⟨ω', hω'⟩ := M.possible_nonempty i ω
  exact h hω' ((possible_eq hω').trans_subset h')

/-- For all nonempty lists of players `i, j, …`, player `i` believes that player `j` believes that …
the event `A` occurs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.9. -/
def IsCommonBelief (A : Set Y) (ω : Y) : Prop :=
  ∀ l : List N, l ≠ [] → ω ∈ l.foldr M.believes A

/-- Some player considers `ω'` possible in `ω`. -/
def Links (ω ω' : Y) : Prop := ∃ i, ω' ∈ M.possible i ω

/-- **Common belief** means that the event contains all states that can be reached in at least one
step.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.10, where the
condition is only sufficient. -/
theorem isCommonBelief_iff : M.IsCommonBelief A ω ↔ ∀ ω', TransGen M.Links ω ω' → ω' ∈ A := by
  constructor
  · intro h ω' hω'
    induction hω' using TransGen.head_induction_on with
    | single h' =>
      obtain ⟨i, hi⟩ := h'
      exact h [i] (by simp) hi
    | head h' _ ih =>
      obtain ⟨i, hi⟩ := h'
      exact ih fun l hl => h (i :: l) (by simp) hi
  · intro h l
    induction l generalizing ω with
    | nil => exact fun hl => absurd rfl hl
    | cons i l ih =>
      intro _ ω' hω'
      rcases eq_or_ne l [] with rfl | hl
      · exact h ω' (.single ⟨i, hω'⟩)
      · exact ih (fun ω'' h' => h ω'' (.head ⟨i, hω'⟩ h')) hl

/-- A belief subspace: in the states of `Z`, no player considers other states possible. The empty
set is allowed here.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.21. -/
def IsSubspace (Z : Set Y) : Prop := ∀ ω ∈ Z, ∀ i, M.possible i ω ⊆ Z

/-- The intersection of two belief subspaces is a belief subspace.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.23. -/
theorem IsSubspace.inter {Z' : Set Y} (h : M.IsSubspace Z) (h' : M.IsSubspace Z') :
    M.IsSubspace (Z ∩ Z') :=
  fun ω hω i => Set.subset_inter (h ω hω.1 i) (h' ω hω.2 i)

variable {M} in
/-- In its states, a belief subspace is common belief.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 10.16. -/
theorem IsSubspace.isCommonBelief (h : M.IsSubspace Z) (hω : ω ∈ Z) : M.IsCommonBelief Z ω := by
  refine M.isCommonBelief_iff.mpr fun ω' hω' => ?_
  induction hω' with
  | single h' => exact h'.elim fun i hi => h _ hω i hi
  | tail _ h' ih => exact h'.elim fun i hi => h _ ih i hi

/-- The smallest belief subspace that contains the state `ω`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.24. -/
def minimal (ω : Y) : Set Y := {ω' | ReflTransGen M.Links ω ω'}

/-- The states of `M.minimal ω` form the smallest belief subspace that contains `ω`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.25 and 10.35, for
finitely many states. -/
theorem isLeast_minimal (ω : Y) :
    IsLeast {Z | M.IsSubspace Z ∧ ω ∈ Z} (M.minimal ω) := by
  refine ⟨⟨fun ω₁ h i ω₂ h' => h.tail ⟨i, h'⟩, .refl⟩, fun Z hZ ω' hω' => ?_⟩
  induction hω' with
  | refl => exact hZ.2
  | tail _ h ih => exact h.elim fun i hi => hZ.1 _ ih i hi

/-- The states that matter for player `i` in the state `ω`: the smallest belief subspace in which
they believe.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.30. -/
def minimalFor (i : N) (ω : Y) : Set Y := ⋃ ω' ∈ M.possible i ω, M.minimal ω'

/-- The states of `M.minimalFor i ω` form the smallest belief subspace in which player `i` believes.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.36, for finitely many
states. -/
theorem isLeast_minimalFor (i : N) (ω : Y) :
    IsLeast {Z | M.IsSubspace Z ∧ ω ∈ M.believes i Z} (M.minimalFor i ω) := by
  refine ⟨⟨fun ω₁ h j ω₂ h₂ => ?_, fun ω' h => ?_⟩, fun Z hZ => ?_⟩
  · obtain ⟨ω', hω', h₁⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨ω', hω', h₁.tail ⟨j, h₂⟩⟩
  · exact Set.mem_iUnion₂.mpr ⟨ω', h, .refl⟩
  · exact Set.iUnion₂_subset fun ω' h => (M.isLeast_minimal ω').2 ⟨hZ.1, hZ.2 h⟩

variable {M} in
/-- If a player considers the true state possible, then the smallest subspace of this player is the
smallest one that contains the true state. So all such players agree on it.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorems 10.32 and 10.33. -/
theorem minimalFor_eq (h : ω ∈ M.possible i ω) : M.minimalFor i ω = M.minimal ω := by
  refine Set.Subset.antisymm ((M.isLeast_minimalFor i ω).2 ⟨(M.isLeast_minimal ω).1.1, ?_⟩)
    (Set.subset_biUnion_of_mem h)
  exact fun ω' h' => .single ⟨i, h'⟩

end BeliefSpace

end

end GameTheoryLib
