module

public import GameTheoryLib.Examples.NormalForm.RandomNumber
public import GameTheoryLib.NormalForm.SavageUtility
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Prizes for a random number

A random whole number decides about a prize, as in `GameTheoryLib.Examples.RandomNumber`. The prize
is a trip, a book or nothing. The player has the utilities `5`, `2` and `0` for them, and compares
two plans by their expected utility.

This player satisfies all conditions of Savage (`isSavagePreference`). The player likes a trip for
the even numbers better than a book for sure (`trip_better_than_book`). Another person who only sees
the choices can find out the probabilities, and how good a book is between nothing and a trip
(`value_of_book`).

**An urn with unknown colors.** Many people like a bet on red better than a bet on black, but a bet
on black and yellow better than a bet on red and yellow. Such a player violates Savage's conditions,
for all sets of states (`not_urn`). `GameTheoryLib.Examples.UnknownUrn` shows this for three states
and for the conditions of Anscombe and Aumann.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §7 for the theorem and §8 for the urn, after Ellsberg (1961). The prizes are our own.
-/

namespace GameTheoryLib.Examples.NumberPrizes

public section

open Set RandomNumber

/-- The three prizes. -/
inductive Prize
  /-- No prize. -/
  | nothing
  /-- A book. -/
  | book
  /-- A trip. -/
  | trip

instance : Finite Prize :=
  Set.finite_univ_iff.1 ((Set.toFinite {.nothing, .book, .trip}).subset fun p _ => by
    cases p <;> simp)

/-- The utility of the prizes. -/
@[expose] def value : Prize → ℝ
  | .nothing => 0
  | .book => 2
  | .trip => 5

/-- The plan `f` has a larger expected utility than `g`. A plan gives a prize for each number. -/
@[expose] def Better (f g : ℕ → Prize) : Prop :=
  actUtility share value g < actUtility share value f

/-- The player satisfies the conditions of Savage. -/
theorem isSavagePreference : IsSavagePreference Better :=
  isAdditiveProbability_share.isSavagePreference
    (fun A => exists_subset_share A (by norm_num) (by norm_num))
    ⟨.trip, .nothing, by norm_num [value]⟩

/-- A trip for the even numbers is better than a book for sure. -/
theorem trip_better_than_book : Better (bet .trip {n | Even n} .nothing) fun _ => .book := by
  rw [Better, actUtility_const isAdditiveProbability_share,
    actUtility_bet isAdditiveProbability_share, share_even]
  norm_num [value]

/-- The choices show the probabilities and the utilities. Each probability and each utility function
that explain the choices have the same probabilities, and a book has `2 / 5` of the way from nothing
to a trip. -/
theorem value_of_book {π : Set ℕ → ℝ} {u : Prize → ℝ} (hπ : IsAdditiveProbability π)
    (hu : ∀ f g, Better f g ↔ actUtility π u g < actUtility π u f) :
    π = share ∧ u .book - u .nothing = 2 / 5 * (u .trip - u .nothing) := by
  obtain ⟨h, a, b, -, hab⟩ := isSavagePreference.actUtility_unique isAdditiveProbability_share
    (fun _ _ _ _ => Iff.rfl) hπ fun f g _ _ => hu f g
  refine ⟨h, ?_⟩
  rw [hab, hab, hab]
  norm_num [value]
  ring

/-- No player who satisfies Savage's conditions prefers a bet on red to a bet on black, and a bet on
black and yellow to a bet on red and yellow.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §8. -/
theorem not_urn {S X : Type*} {P : (S → X) → (S → X) → Prop} (h : IsSavagePreference P) {x y : X}
    (hxy : P (fun _ => x) fun _ => y) {red black yellow : Set S}
    (hd : Disjoint (red ∪ black) yellow) (h₁ : P (bet x red y) (bet x black y)) :
    ¬ P (bet x (black ∪ yellow) y) (bet x (red ∪ yellow) y) := by
  obtain ⟨π, hπ, hP, -⟩ := h.exists_probability
  rw [hP x y hxy] at h₁ ⊢
  rw [disjoint_union_left] at hd
  rw [hπ.union _ _ hd.1, hπ.union _ _ hd.2]
  linarith

end

end GameTheoryLib.Examples.NumberPrizes
