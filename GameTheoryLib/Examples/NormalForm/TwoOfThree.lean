module

public import GameTheoryLib.NormalForm.StrongEquilibrium
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Pi

/-!
# A group of two among three players

Each of three players can keep an agreement (`0`) or leave it (`1`). If all keep it, then each
player gets one unit. If only the first two players leave, then they get two units each, and the
third one gets nothing. In all other cases, nobody gets anything.

To keep the agreement is a Nash equilibrium, and it is Pareto optimal. But it is not a strong
equilibrium, because the first two players can leave together (`agreement_not_strong`). So
Pareto-optimal Nash equilibria are not always strong for three players.

In a second game with two players, only the choice of the first player matters, and only for the
second player. Every profile is a strong equilibrium, but not every profile is Pareto optimal
(`strong_not_paretoOptimal`). So also for two players, a strong equilibrium can leave room for a
gain of one player alone.

The examples are our own.
-/

namespace GameTheoryLib.Examples.TwoOfThree

public section

open StrategicGame

/-- The game with three players. -/
@[expose] def game : StrategicGame (Fin 3) ℤ where
  strategy _ := Fin 2
  payoff p := if p = ![0, 0, 0] then ![1, 1, 1] else if p = ![1, 1, 0] then ![2, 2, 0] else 0

/-- All players keep the agreement. -/
@[expose] def agreement : game.Profile := (![0, 0, 0] : Fin 3 → Fin 2)

theorem isNashEquilibrium_agreement : game.IsNashEquilibrium agreement := by
  change ∀ (i : Fin 3) (a : Fin 2), (if Function.update ![0, 0, 0] i a = ![0, 0, 0] then ![1, 1, 1]
    else if Function.update ![0, 0, 0] i a = ![1, 1, 0] then ![2, 2, 0] else 0 : Fin 3 → ℤ) i ≤
      (![1, 1, 1] : Fin 3 → ℤ) i
  decide +kernel

theorem isParetoOptimal_agreement : game.IsParetoOptimal agreement := by
  rintro q ⟨h, i, hi⟩
  change Fin 3 → Fin 2 at q
  change ∀ i, (![1, 1, 1] : Fin 3 → ℤ) i ≤ (if q = ![0, 0, 0] then ![1, 1, 1]
    else if q = ![1, 1, 0] then ![2, 2, 0] else 0 : Fin 3 → ℤ) i at h
  change (![1, 1, 1] : Fin 3 → ℤ) i < (if q = ![0, 0, 0] then ![1, 1, 1]
    else if q = ![1, 1, 0] then ![2, 2, 0] else 0 : Fin 3 → ℤ) i at hi
  have h₂ := h 2
  split_ifs at h₂ hi with h₀ h₁
  · exact lt_irrefl _ hi
  · exact absurd h₂ (by decide)
  · exact absurd h₂ (by decide)

/-- **A Pareto-optimal Nash equilibrium that is not strong.** The first two players can leave the
agreement together. -/
theorem agreement_not_strong : ¬ game.IsStrongUpTo 2 agreement := by
  intro h
  obtain ⟨i, hi, hle⟩ := h {0, 1} ⟨0, by decide⟩ (by decide) (![1, 1, 0] : Fin 3 → Fin 2)
    (by
      change ∀ i ∉ ({0, 1} : Finset (Fin 3)), (![1, 1, 0] : Fin 3 → Fin 2) i =
        (![0, 0, 0] : Fin 3 → Fin 2) i
      decide +kernel)
  revert hle
  change ¬ ((if ![1, 1, 0] = ![0, 0, 0] then ![1, 1, 1]
    else if ![1, 1, 0] = ![1, 1, 0] then ![2, 2, 0] else 0 : Fin 3 → ℤ) i ≤
      (![1, 1, 1] : Fin 3 → ℤ) i)
  revert i
  decide +kernel

/-- The first player chooses the payoff of the second player and always gets nothing. -/
@[expose] def gift : StrategicGame (Fin 2) ℤ where
  strategy _ := Fin 2
  payoff p := ![0, (p 0 : ℕ)]

/-- **A strong equilibrium that is not Pareto optimal.** The first player could give something to
the second player, but does not gain from it. -/
theorem strong_not_paretoOptimal :
    gift.IsStrongEquilibrium (fun _ => (0 : Fin 2)) ∧
      ¬ gift.IsParetoOptimal (fun _ => (0 : Fin 2)) := by
  constructor
  · refine (isStrongEquilibrium_iff_of_card_eq_two (by simp)).2
      ⟨fun i a => ?_, fun q => ⟨0, le_rfl⟩⟩
    revert i a
    change ∀ (i a : Fin 2), (![0, ((Function.update (fun _ => 0) i a : Fin 2 → Fin 2) 0 : ℕ)] :
      Fin 2 → ℤ) i ≤ (![0, 0] : Fin 2 → ℤ) i
    decide +kernel
  · intro h
    refine h (fun _ => (1 : Fin 2)) ⟨fun i => ?_, 1, ?_⟩
    · revert i
      change ∀ i : Fin 2, (![0, 0] : Fin 2 → ℤ) i ≤ (![0, 1] : Fin 2 → ℤ) i
      decide
    · change (0 : ℤ) < 1
      decide

end

end GameTheoryLib.Examples.TwoOfThree
