module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.Repeated.Finite.CredibleFolk
public import GameTheoryLib.Repeated.Finite.FolkTheorem

import Mathlib.Tactic.NormNum

/-!
# Two games with a fixed number of rounds

In the prisoners' dilemma, nobody cooperates in any round of an equilibrium, however many rounds
there are. In the game of chicken, almost full cooperation is possible in many rounds, because each
player has a favorite equilibrium of the stage game. These equilibria are the rewards at the end.
This also works with credible threats.
-/

namespace GameTheoryLib.Examples.FixedHorizon

@[expose] public section

open PotentialPrisonersDilemma StrategicGame

private theorem bounded (t r p s : ℝ) (i : Bool) : (game t r p s).BoundedPayoff i := by
  let : Finite (game t r p s).Profile := inferInstanceAs (Finite (Bool → Bool))
  exact (game t r p s).boundedPayoff_of_finite i

/-- In every equilibrium of the prisoners' dilemma with `T` rounds, both players defect in every
round.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 13.1 and Exercise 13.6. -/
theorem prisonersDilemma_play {t r p s : ℝ} (hr : r < t) (hs : s < p) (hp : p < r)
    {T : ℕ}
    {σ : ((game t r p s).finitelyRepeated T).Profile}
    (hσ : ((game t r p s).finitelyRepeated T).IsNashEquilibrium σ) {k : ℕ} (hk : k < T) :
    (game t r p s).play σ k = fun _ => true := by
  have : Nonempty (game t r p s).Profile := ⟨fun _ => true⟩
  refine (isNashEquilibrium_iff hr hs _).1
    (FinitelyRepeated.isNashEquilibrium_play (bounded t r p s) (fun a ha i => ?_) hσ hk)
  obtain rfl := (isNashEquilibrium_iff hr hs a).1 ha
  refine le_pureMinmax (bounded t r p s i) fun b => ⟨true, ?_⟩
  change Bool → Bool at b
  cases i <;> cases h₀ : b false <;> cases h₁ : b true <;>
    simp [game, pairPayoff, h₀, h₁, (hp.trans hr).le]

/-- The game of chicken. Two brave players get nothing. -/
abbrev chicken : StrategicGame Bool ℝ := game 7 6 0 2

/-- In the game of chicken with enough rounds, there is an equilibrium in which both players get
almost the payoff `6` of full cooperation. Full cooperation is not an equilibrium of the stage game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §13.4.1. -/
theorem chicken_cooperation {ε : ℝ} (hε : 0 < ε) :
    ¬ chicken.IsNashEquilibrium (fun _ => false) ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∃ σ, (chicken.finitelyRepeated T).IsNashEquilibrium σ ∧
        ∀ i, |(chicken.finitelyRepeated T).payoff σ i - 6| < ε := by
  have hb (i : Bool) : chicken.BoundedPayoff i := bounded 7 6 0 2 i
  have hm (i : Bool) : chicken.pureMinmax i ≤ 2 := by
    refine pureMinmax_le (hb i) (fun _ => true) fun b => ?_
    change Bool at b
    cases i <;> cases b <;> simp [chicken, game, pairPayoff]
  constructor
  · intro h
    have := h true true
    simp [chicken, game, pairPayoff] at this
    norm_num at this
  · obtain ⟨T₀, hT₀⟩ := FinitelyRepeated.folk hb (fun i => by
      refine ⟨fun j => decide (j = i), fun j b => ?_, (hm i).trans_lt ?_⟩
      · change Bool at b
        cases i <;> cases j <;> cases b <;> simp [chicken, game, pairPayoff] <;> norm_num
      · cases i <;> simp [chicken, game, pairPayoff] <;> norm_num) hε
    refine ⟨T₀, fun T hT => hT₀ T hT (fun _ => 6) (subset_convexHull ℝ _ ⟨fun _ => false, ?_⟩)
      fun i => (hm i).trans (by norm_num)⟩
    funext i
    cases i <;> simp [chicken, game, pairPayoff]

/-- In the game of chicken, almost full cooperation is also possible with credible threats. If a
player leaves the plan, then this player has to give way in all later rounds. -/
theorem chicken_credible_cooperation {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℕ, ∀ T ≥ T₀,
    ∃ σ, chicken.IsSubgamePerfectFor T σ ∧
      ∀ i, |(chicken.finitelyRepeated T).payoff σ i - 6| < ε := by
  have hN (i : Bool) : chicken.IsNashEquilibrium fun j => decide (j = i) := by
    intro j b
    change Bool at b
    cases i <;> cases j <;> cases b <;> simp [chicken, game, pairPayoff] <;> norm_num
  obtain ⟨T₀, hT₀⟩ := FinitelyRepeated.folk_subgamePerfect (S := chicken) (bounded 7 6 0 2)
    (w := fun i j => decide (j = !i)) (fun i => hN (!i)) (fun i => ⟨_, hN i, by
      cases i <;> simp [chicken, game, pairPayoff] <;> norm_num⟩) hε
  refine ⟨T₀, fun T hT => hT₀ T hT (fun _ => 6) (subset_convexHull ℝ _ ⟨fun _ => false, ?_⟩)
    fun i => ?_⟩
  · funext i
    cases i <;> simp [chicken, game, pairPayoff]
  · cases i <;> simp [chicken, game, pairPayoff] <;> norm_num

end

end GameTheoryLib.Examples.FixedHorizon
