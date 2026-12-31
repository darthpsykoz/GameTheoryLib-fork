module

public import GameTheoryLib.NormalForm.TwoPlayer
public import GameTheoryLib.NormalForm.WeaklyAcyclic

import Mathlib.Data.Fintype.Prod

/-!
# Only the second-best reply leads to the equilibrium

Two players have three actions. With the first two actions, they play matching pennies. The third
action is a compromise. If both choose it, then both get the most, and this is the only pure Nash
equilibrium. In the first two rows and columns, the third action is only the second-best reply.

So the game is weakly acyclic, because players can improve step by step until they reach the
equilibrium. But if they always switch to best replies, then they play matching pennies forever.
-/

open Filter MeasureTheory

namespace GameTheoryLib.Examples.SecondBest

open MathlibExtras StrategicGame

@[expose] public section

/-- The payoffs of the row player and the column player. -/
def payoffs : Fin 3 → Fin 3 → ℕ × ℕ
  | 0, 0 => (2, 0)
  | 0, 1 => (0, 2)
  | 0, 2 => (0, 1)
  | 1, 0 => (0, 2)
  | 1, 1 => (2, 0)
  | 1, 2 => (0, 1)
  | 2, 0 => (1, 0)
  | 2, 1 => (1, 0)
  | 2, 2 => (3, 3)

/-- The game as a two-player game. -/
def twoPlayerGame : TwoPlayerGame (Fin 3) (Fin 3) ℕ where
  payoff₁ a b := (payoffs a b).1
  payoff₂ a b := (payoffs a b).2

/-- The game as a strategic game. -/
def game : StrategicGame TwoPlayer ℕ := twoPlayerGame.toStrategicGame

/-- The profile with the given row and column. -/
abbrev profile (a b : Fin 3) : game.Profile := twoPlayerGame.profile a b

private theorem exists_eq_profile (σ : game.Profile) : ∃ a b, σ = profile a b :=
  ⟨σ .row, σ .col, by funext i; cases i <;> rfl⟩

private theorem deviate_row (a b a' : Fin 3) :
    deviate (G := game) (profile a b) .row a' = profile a' b := by
  funext i
  cases i <;> rfl

private theorem deviate_col (a b b' : Fin 3) :
    deviate (G := game) (profile a b) .col b' = profile a b' := by
  funext i
  cases i <;> rfl

/-- The third row and column are the only pure Nash equilibrium. -/
theorem isNashEquilibrium_iff (a b : Fin 3) :
    game.IsNashEquilibrium (profile a b) ↔ a = 2 ∧ b = 2 := by
  refine (twoPlayerGame.isNashEquilibrium_iff a b).trans ?_
  revert a b
  decide

private theorem improves_row {a b a' : Fin 3} (h : (payoffs a b).1 < (payoffs a' b).1) :
    game.Improves (profile a b) (profile a' b) :=
  ⟨.row, a', (deviate_row a b a').symm, h⟩

private theorem improves_col {a b b' : Fin 3} (h : (payoffs a b).2 < (payoffs a b').2) :
    game.Improves (profile a b) (profile a b') :=
  ⟨.col, b', (deviate_col a b b').symm, h⟩

/-- Step by step, the players can reach the equilibrium. -/
theorem isWeaklyAcyclic : game.IsWeaklyAcyclic := by
  intro σ
  refine ⟨profile 2 2, (isNashEquilibrium_iff 2 2).2 ⟨rfl, rfl⟩, ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_eq_profile σ
  -- From the third row or column, one step is enough.
  have hrow (b : Fin 3) : Relation.ReflTransGen game.Improves (profile 2 b) (profile 2 2) := by
    rcases eq_or_ne b 2 with rfl | hb
    · exact .refl
    · exact .single (improves_col (by revert b; decide))
  have hcol (a : Fin 3) : Relation.ReflTransGen game.Improves (profile a 2) (profile 2 2) := by
    rcases eq_or_ne a 2 with rfl | ha
    · exact .refl
    · exact .single (improves_row (by revert a; decide))
  have h : a = 2 ∨ b = 2 ∨ (payoffs a b).1 < (payoffs 2 b).1 ∨
      (payoffs a b).2 < (payoffs a 2).2 := by
    clear hrow hcol
    revert a b
    decide
  rcases h with rfl | rfl | h | h
  · exact hrow b
  · exact hcol a
  · exact .head (improves_row h) (hrow b)
  · exact .head (improves_col h) (hcol a)

/-- Best replies never leave the first two rows and columns. -/
theorem exists_eq_profile_of_bestResponds {a b : Fin 3} {τ : game.Profile} (ha : a ≠ 2)
    (hb : b ≠ 2) (h : game.BestResponds (profile a b) τ) :
    ∃ a' b', a' ≠ 2 ∧ b' ≠ 2 ∧ τ = profile a' b' := by
  obtain ⟨i, c, rfl, hc, -⟩ := h
  cases i with
  | row =>
    refine ⟨c, b, ?_, hb, deviate_row a b c⟩
    rintro rfl
    have h (a' : Fin 3) : (payoffs a' b).1 ≤ (payoffs 2 b).1 := hc a'
    clear hc
    revert b
    decide
  | col =>
    refine ⟨a, c, ha, ?_, deviate_col a b c⟩
    rintro rfl
    have h (b' : Fin 3) : (payoffs a b').2 ≤ (payoffs a 2).2 := hc b'
    clear hc
    revert a
    decide

/-- No path of best replies leads from the first two rows and columns to the equilibrium. -/
theorem not_isWeaklyAcyclicUnderBestReplies : ¬ game.IsWeaklyAcyclicUnderBestReplies := by
  intro h
  obtain ⟨τ, hτ, hpath⟩ := h (profile 0 0)
  have : ∃ a b, a ≠ 2 ∧ b ≠ 2 ∧ τ = profile a b := by
    clear hτ
    induction hpath with
    | refl => exact ⟨0, 0, by decide, by decide, rfl⟩
    | tail _ h ih =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ih
      exact exists_eq_profile_of_bestResponds ha hb h
  obtain ⟨a, b, ha, -, rfl⟩ := this
  exact ha ((isNashEquilibrium_iff a b).1 hτ).1

instance : Finite game.Profile :=
  .of_surjective (fun p : Fin 3 × Fin 3 => profile p.1 p.2) fun σ =>
    let ⟨a, b, h⟩ := exists_eq_profile σ
    ⟨(a, b), h.symm⟩

/-- Every set of profiles is measurable. -/
instance : MeasurableSpace game.Profile := ⊤

instance : MeasurableSingletonClass game.Profile := ⟨fun _ => trivial⟩

/-- **Random best replies never reach the equilibrium.** In each step, somebody switches to a best
reply or nothing happens.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 142,
claims convergence for every weakly acyclic game, see `plans/LT11-errata.md`. -/
theorem ae_forall_not_isNashEquilibrium
    {P : game.Profile → Convexity.StdSimplex ℝ game.Profile}
    (hP : IsRandomWalkAlong game.BestResponds P) :
    ∀ᵐ x ∂chainLaw P (profile 0 0), ∀ n,
      ¬ game.IsNashEquilibrium (chainState (profile 0 0) n x) := by
  filter_upwards [ae_forall_weights_pos P (profile 0 0)] with x hx n
  have : ∃ a b, a ≠ 2 ∧ b ≠ 2 ∧ chainState (profile 0 0) n x = profile a b := by
    induction n with
    | zero => exact ⟨0, 0, by decide, by decide, rfl⟩
    | succ n ih =>
      rcases hP.eq_or_rel (hx n) with h | h
      · rwa [h]
      · obtain ⟨a, b, ha, hb, hab⟩ := ih
        exact exists_eq_profile_of_bestResponds ha hb (hab ▸ h)
  obtain ⟨a, b, ha, -, h⟩ := this
  rw [h, isNashEquilibrium_iff]
  exact fun h => ha h.1

end

end GameTheoryLib.Examples.SecondBest
