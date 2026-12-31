module

public import Mathlib.Order.WellFounded
public import Mathlib.Order.Defs.LinearOrder

/-!
# Players who move one after the other

Each player moves once, and the players move in a fixed order. A player sees all moves of the
players before. The sets of moves can be infinite, for example all powers of a transmitter.

A strategy profile `σ` says what player `i` does after each history. We write a history as a list of
moves of all players, and `σ i` may only use the moves of the players before `i`. The profile is a
subgame-perfect equilibrium if no player gains by another move after any history.
-/

namespace GameTheoryLib

public section

variable {N A U : Type*} [LinearOrder N]

/-- The move of player `i` only depends on the moves of the players before `i`. -/
@[expose]
def UsesPast (σ : N → (N → A) → A) : Prop :=
  ∀ i p q, (∀ j < i, p j = q j) → σ i p = σ i q

/-- **Subgame-perfect equilibrium for players who move in order.** Let the moves before player `i`
be given. Let `p` be the play in which player `i` and all later players follow `σ`, and let `q` be a
play in which only the later players follow `σ`. Then player `i` does not get more in `q` than in
`p`. -/
@[expose]
def IsOrderedEquilibrium [LE U] (u : (N → A) → N → U) (σ : N → (N → A) → A) : Prop :=
  ∀ i p q, (∀ j < i, q j = p j) → (∀ j, i ≤ j → p j = σ j p) → (∀ j, i < j → q j = σ j q) →
    u q i ≤ u p i

/-- The strategies lead to exactly one play. -/
theorem UsesPast.existsUnique_play [WellFoundedLT N] [Nonempty A] {σ : N → (N → A) → A}
    (hσ : UsesPast σ) : ∃! p : N → A, ∀ i, p i = σ i p := by
  classical
  let a : N → A := fun _ => Classical.arbitrary A
  let p : N → A := WellFoundedLT.fix fun i rec => σ i fun j => if h : j < i then rec j h else a j
  have hp (i : N) : p i = σ i p := by
    have h1 : p i = σ i fun j => if j < i then p j else a j := by
      refine (WellFoundedLT.fix_eq _ i).trans ?_
      simp only [dite_eq_ite]
      rfl
    exact h1.trans (hσ i _ _ fun j hj => ite_eq_left hj)
  refine ⟨p, hp, fun q hq => funext fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih => rw [hq, hp, hσ i q p ih]

/-- The players in a set can make given moves, and the others then follow the strategies. -/
theorem UsesPast.exists_play_of_mem [WellFoundedLT N] [Nonempty A] {σ : N → (N → A) → A}
    (hσ : UsesPast σ) (S : Set N) (y : N → A) :
    ∃ p : N → A, (∀ i ∈ S, p i = y i) ∧ ∀ i ∉ S, p i = σ i p := by
  classical
  obtain ⟨p, hp, -⟩ := UsesPast.existsUnique_play (σ := fun i p => if i ∈ S then y i else σ i p)
    fun i p q h => by simp only [hσ i p q h]
  exact ⟨p, fun i hi => (hp i).trans (ite_eq_left hi),
    fun i hi => (hp i).trans (ite_eq_right hi)⟩

end

end GameTheoryLib
