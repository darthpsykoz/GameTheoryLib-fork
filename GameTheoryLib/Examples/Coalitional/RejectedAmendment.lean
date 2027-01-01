module

public import GameTheoryLib.Coalitional.Amendments
public import GameTheoryLib.Examples.Coalitional.LastWord

import Mathlib.Tactic.FinCases

/-!
# An amendment without a chance

Take the three voters and the four options of `GameTheoryLib.Examples.Coalitional.LastWord`. All
voters like option `0` better than option `1`, but for some agenda, the winner is option `1`.

This is not possible with votes on amendments. For each order of the options, the winner is one of
the options `0`, `2` and `3`, and each of them wins for some order.
-/

namespace GameTheoryLib.Examples.RejectedAmendment

public section

open CoalitionalGame LastWord

/-- Two voters who like an option better are enough, and they are needed. -/
private theorem defeats_iff {a b : Fin 4} : game.Defeats value a b ↔
    ∃ i j : Fin 3, i ≠ j ∧ value i b < value i a ∧ value j b < value j a := by
  constructor
  · rintro ⟨S, hS, h⟩
    have hcard : 1 < S.card := by
      by_contra! hlt
      have : ¬ 2 ≤ S.card := by omega
      simp [game, majorityGame, this] at hS
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hcard
    exact ⟨i, j, hij, h i hi, h j hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨{i, j}, by simp [game, majorityGame, hij], by simp [hi, hj]⟩

/-- One of each two options defeats the other one. -/
theorem defeats_or_defeats (a b : Fin 4) (h : a ≠ b) :
    game.Defeats value a b ∨ game.Defeats value b a := by
  simp only [defeats_iff]
  revert a b
  decide

/-- Two options do not defeat each other. -/
theorem not_defeats (a b : Fin 4) (h : game.Defeats value a b) : ¬ game.Defeats value b a := by
  simp only [defeats_iff] at h ⊢
  revert a b
  decide

/-- **The Banks set.** All options except option `1` can win. -/
theorem banksSet_eq : banksSet (game.Defeats value) = {0, 2, 3} := by
  have key (a b c : Fin 4) (hab : game.Defeats value a b) (hac : game.Defeats value a c)
      (hbc : game.Defeats value b c) (hout : ∀ z, z ≠ a → z ≠ b → z ≠ c →
        game.Defeats value a z ∨ game.Defeats value b z ∨ game.Defeats value c z) :
      a ∈ banksSet (game.Defeats value) := by
    refine ⟨{a, b, c}, by simp, ?_, ?_, fun z hz => ?_⟩
    · rintro x (rfl | rfl | rfl) hx
      exacts [absurd rfl hx, hab, hac]
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) z (rfl | rfl | rfl) hxy hyz <;>
        first
        | assumption
        | exact absurd hxy (not_defeats _ _ ‹_›)
        | exact absurd hyz (not_defeats _ _ ‹_›)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
      rcases hout z hz.1 hz.2.1 hz.2.2 with h | h | h
      exacts [⟨a, by simp, h⟩, ⟨b, by simp, h⟩, ⟨c, by simp, h⟩]
  ext a
  constructor
  · intro ha
    have h1 : a ≠ 1 := by
      rintro rfl
      exact not_forall_lt_of_mem_banksSet (fun S T hS hT => by
        by_contra! hno
        have hdisj : Disjoint S T := Finset.disjoint_left.2 hno
        have hcard := Finset.card_le_univ (S ∪ T)
        have h2 (S : Finset (Fin 3)) (hS : game.worth S = 1) : 2 ≤ S.card := by
          by_contra hlt
          simp [game, majorityGame, hlt] at hS
        rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
        have := h2 S hS
        have := h2 T hT
        omega) defeats_or_defeats ha 0 value_one_lt_value_zero
    clear ha key
    revert a
    decide
  · rintro (rfl | rfl | rfl)
    · exact key 0 1 2 (by rw [defeats_iff]; decide) (by rw [defeats_iff]; decide)
        (by rw [defeats_iff]; decide) (by simp only [defeats_iff]; decide)
    · have h₂₃ := defeats_two_three
      refine ⟨{2, 3}, by simp, ?_, ?_, fun z hz => ⟨3, by simp, ?_⟩⟩
      · rintro x (rfl | rfl) hx
        exacts [absurd rfl hx, h₂₃]
      · rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl) hxy hyz <;>
          first
          | assumption
          | exact absurd hxy (not_defeats _ _ ‹_›)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rw [defeats_iff]
        revert z
        decide
    · exact key 3 0 1 (by rw [defeats_iff]; decide) (by rw [defeats_iff]; decide)
        (by rw [defeats_iff]; decide) (by simp only [defeats_iff]; decide)

/-- With votes on amendments, option `1` never wins. But each of the other options wins for some
order. -/
theorem exists_winner_eq_iff (a : Fin 4) :
    (∃ x l, (x :: l).Nodup ∧ (∀ b, b ∈ x :: l) ∧
      (Agenda.amendments x l).winner (game.Defeats value) = a) ↔ a ≠ 1 := by
  rw [Agenda.exists_winner_amendments_iff defeats_or_defeats not_defeats, banksSet_eq]
  revert a
  decide

end

end GameTheoryLib.Examples.RejectedAmendment
