module

public import GameTheoryLib.NormalForm.Improvement

/-!
# Satisfaction equilibria

Sometimes a player does not look for the best payoff, but only needs a payoff of at least `γ i`. A
profile is a **satisfaction equilibrium** if all players get what they need.

The satisfaction game gives the payoff `1` to a satisfied player and `0` to all others. A
satisfaction equilibrium is a Nash equilibrium of this game. The converse is false, because a player
may have no action that helps (`isNashEquilibrium_satisfactionGame_iff`).

## References

* `[LT11]`, §1.5.4.11, Definition 40
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*}

/-- All players get at least the payoff that they need.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definition 40, for minimum payoffs. -/
def IsSatisfactionEquilibrium [LE U] (G : StrategicGame N U) (γ : N → U) (σ : G.Profile) : Prop :=
  ∀ i, γ i ≤ G.payoff σ i

open Classical in
/-- The game in which a player gets `1` if the player is satisfied, and `0` otherwise.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§1.5.4.11. -/
noncomputable def satisfactionGame [LE U] (G : StrategicGame N U) (γ : N → U) :
    StrategicGame N ℕ where
  strategy := G.strategy
  payoff σ i := if γ i ≤ G.payoff σ i then 1 else 0

variable [DecidableEq N] {G : StrategicGame N U} {γ : N → U} {σ : G.Profile}

/-- **The Nash equilibria of the satisfaction game.** Each player is satisfied, or no own action
satisfies this player. -/
theorem isNashEquilibrium_satisfactionGame_iff [LE U] :
    (G.satisfactionGame γ).IsNashEquilibrium σ ↔
      ∀ i, γ i ≤ G.payoff σ i ∨ ∀ a, ¬ γ i ≤ G.payoff (deviate σ i a) i := by
  classical
  refine forall_congr' fun i => ⟨fun h => or_iff_not_imp_left.2 fun hi a ha => ?_, fun h a => ?_⟩
  · have h₁ := h a
    change (if γ i ≤ G.payoff (deviate σ i a) i then 1 else 0) ≤
      (if γ i ≤ G.payoff σ i then 1 else 0) at h₁
    rw [ite_eq_left ha, ite_eq_right hi] at h₁
    exact absurd h₁ (by decide)
  · change (if γ i ≤ G.payoff (deviate σ i a) i then 1 else 0) ≤
      (if γ i ≤ G.payoff σ i then 1 else 0)
    rcases h with h | h
    · rw [ite_eq_left h]
      split_ifs <;> decide
    · rw [ite_eq_right (h a)]
      exact Nat.zero_le _

/-- A satisfaction equilibrium is a Nash equilibrium of the satisfaction game.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§1.5.4.11. -/
theorem IsSatisfactionEquilibrium.isNashEquilibrium [LE U]
    (h : G.IsSatisfactionEquilibrium γ σ) : (G.satisfactionGame γ).IsNashEquilibrium σ :=
  isNashEquilibrium_satisfactionGame_iff.2 fun i => .inl (h i)

/-- An improvement in the satisfaction game is a move after which an unsatisfied player is
satisfied. -/
theorem improves_satisfactionGame_iff [LE U] {τ : G.Profile} :
    (G.satisfactionGame γ).Improves σ τ ↔
      ∃ i a, τ = deviate σ i a ∧ ¬ γ i ≤ G.payoff σ i ∧ γ i ≤ G.payoff τ i := by
  classical
  refine exists_congr fun i => exists_congr fun a => and_congr_right fun _ => ?_
  change (if γ i ≤ G.payoff σ i then 1 else 0) < (if γ i ≤ G.payoff τ i then 1 else 0) ↔ _
  split_ifs with h₁ h₂ h₂ <;> simp [h₁, h₂]

end

end GameTheoryLib.StrategicGame
