module

public import GameTheoryLib.Examples.Repeated.PrisonersDilemma
public import GameTheoryLib.Repeated.Finite.LongHorizon

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The temptation of the last round

In the prisoners' dilemma, both players get `2` if they work and `0` if they shirk. Who shirks alone
gets `3`, and the other player gets `-1`. In an equilibrium with a fixed number of rounds, nobody
ever works. But the gain from shirking in the last round is only `1`, and this is a small part of
the payoff of a long game.

* With equal weights, both players can work in all `T` rounds if a gain of `1 / T` does not matter.
  If only the remaining rounds count, then they can work in all but the last few rounds.
* With discounting, the last round is never a small part of the remaining rounds. So nobody works if
  only the remaining rounds count. But the plan from the infinite game is almost perfect from the
  start.
-/

namespace GameTheoryLib.Examples.LastRoundTemptation

@[expose] public section

open PotentialPrisonersDilemma RepeatedPrisonersDilemma

variable {δ ε : ℝ} {T : ℕ}

/-- The prisoners' dilemma of the book, where `false` means to work and `true` means to shirk.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 1.2.1. -/
abbrev dilemma (h₀ : 0 ≤ δ) (h₁ : δ < 1) : RepeatedGame Bool := repeated 3 2 0 (-1) h₀ h₁

private theorem isNash : (game (3 : ℝ) 2 0 (-1)).IsNashEquilibrium fun _ => true :=
  (isNashEquilibrium_iff (by norm_num) (by norm_num) _).2 rfl

private theorem worse (i : Bool) : (game (3 : ℝ) 2 0 (-1)).payoff (fun _ => true) i ≤
    (game (3 : ℝ) 2 0 (-1)).payoff (fun _ => false) i := by
  cases i <;> simp [game, pairPayoff]

private theorem gain_le (i b : Bool) :
    (game (3 : ℝ) 2 0 (-1)).payoff
      (StrategicGame.deviate (G := game (3 : ℝ) 2 0 (-1)) (fun _ => false) i b) i ≤
        (game (3 : ℝ) 2 0 (-1)).payoff (fun _ => false) i + 1 := by
  cases i <;> cases b <;> simp [game, pairPayoff] <;> norm_num

private theorem le_gain (x : Bool → Bool) (i : Bool) (hx : x i ≠ true) :
    (game (3 : ℝ) 2 0 (-1)).payoff x i + 1 ≤ (game (3 : ℝ) 2 0 (-1)).payoff
      (StrategicGame.deviate (G := game (3 : ℝ) 2 0 (-1)) x i true) i := by
  cases i <;> cases h₀ : x false <;> cases h₁ : x true <;>
    simp [game, pairPayoff, h₀, h₁] at hx ⊢ <;> norm_num

/-- If `1 ≤ ε * T`, then both players work in all `T` rounds of some profile that is almost perfect
from the start.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.5.1. -/
theorem work_in_all_rounds (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hT : 1 ≤ ε * T) :
    ∃ σ, (dilemma h₀ h₁).IsExAntePerfect 1 T ε σ ∧
      ∀ t < T, (dilemma h₀ h₁).outcome σ t = fun _ => false :=
  RepeatedGame.exists_isExAntePerfect (G := dilemma h₀ h₁) isNash worse zero_le_one gain_le hT

/-- If `1 ≤ ε * (K + 1)`, then for each `T` both players work in all rounds except the last `K` in
some profile that is almost perfect from now on after each history.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 4.5.1. -/
theorem work_until_last_rounds (h₀ : 0 ≤ δ) (h₁ : δ < 1) {K : ℕ} (hK : 1 ≤ ε * (K + 1)) (T : ℕ) :
    ∃ σ, (dilemma h₀ h₁).IsContemporaneousPerfect 1 T ε σ ∧
      ∀ t, t + K < T → (dilemma h₀ h₁).outcome σ t = fun _ => false :=
  RepeatedGame.exists_isContemporaneousPerfect (G := dilemma h₀ h₁) isNash worse zero_le_one
    gain_le hK T

/-- For a fixed number of rounds and a small `ε`, both players shirk after each history.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 119. -/
theorem shirk_of_small_error (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hT : ε * T < 1)
    {σ : (dilemma h₀ h₁).Profile} (hσ : (dilemma h₀ h₁).IsExAntePerfect 1 T ε σ) {t : ℕ}
    (ht : t < T) (h : (dilemma h₀ h₁).History t) :
    (dilemma h₀ h₁).action σ h = fun _ => true :=
  hσ.action_eq le_gain hT ht h

/-- With discounting and `ε < 1 - δ`, both players shirk after each history if only the remaining
rounds count, for each number of rounds.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 4.5.1. -/
theorem shirk_with_discounting (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hε : 0 ≤ ε) (hδ : ε < 1 - δ)
    {σ : (dilemma h₀ h₁).Profile} (hσ : (dilemma h₀ h₁).IsContemporaneousPerfect δ T ε σ) {t : ℕ}
    (ht : t < T) (h : (dilemma h₀ h₁).History t) :
    (dilemma h₀ h₁).action σ h = fun _ => true :=
  hσ.action_eq h₀ h₁.le hε le_gain (by rwa [mul_one]) ht h

/-- For `1 / 3 ≤ δ`, to work until somebody shirks is a subgame-perfect equilibrium of the infinite
game. The same plan is almost perfect from the start if there are `T` rounds. The error tends to
zero for large `T`. -/
theorem work_with_discounting (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hδ : 1 / 3 ≤ δ) :
    (dilemma h₀ h₁).IsSubgamePerfect (grimTrigger 3 2 0 (-1) h₀ h₁) ∧
      ∀ T, (dilemma h₀ h₁).IsExAntePerfect δ T (δ ^ T * 6 / (1 - δ))
        (grimTrigger 3 2 0 (-1) h₀ h₁) := by
  have h := (grimTrigger_iff (t := 3) (r := 2) (p := 0) (s := -1) h₀ h₁ (by norm_num)
    (by norm_num) (by norm_num)).2 (by norm_num; linarith)
  refine ⟨h, fun T => ?_⟩
  have := h.isExAntePerfect (M := 3) (fun i x => ?_) T
  · norm_num at this
    exact this
  · change Bool → Bool at x
    cases i <;> cases h₀ : x false <;> cases h₁ : x true <;>
      simp [repeated, game, pairPayoff, h₀, h₁] <;> norm_num

end

end GameTheoryLib.Examples.LastRoundTemptation
