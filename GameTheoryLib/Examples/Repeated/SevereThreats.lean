module

public import GameTheoryLib.Repeated.Finite.MinmaxFolk

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Threats that are worse than each equilibrium

Two players have four actions each. The game has two equilibria, with the payoffs `4` and `6` for
both players. All equilibria give at least `4` (`four_le_payoff`), but the minmax value is only `1`
(`pureMinmax_eq`).

If the game is repeated often enough, then each feasible payoff vector above `1` is almost a payoff
of a subgame-perfect plan (`folk`). So there are credible plans in which both players get less than
in all equilibria of the stage game (`low_payoffs`), and also plans with almost full cooperation
(`high_payoffs`).

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 4.4.2 and
Example 4.4.3.
-/

namespace GameTheoryLib.Examples.SevereThreats

public section

open StrategicGame

/-- The payoff of a player with the action `a` against the action `b`. -/
@[expose] def reward (a b : Fin 4) : ℕ :=
  ![![4, 0, 18, 1], ![0, 6, 0, 1], ![0, 0, 13, 1], ![1, 1, 1, 0]] a b

/-- Both players have the same payoffs, with the roles exchanged. -/
@[expose] noncomputable def game : StrategicGame Bool ℝ where
  strategy _ := Fin 4
  payoff s i := reward (s i) (s !i)

private theorem payoff_deviate (s : game.Profile) (i : Bool) (b : Fin 4) :
    game.payoff (deviate s i b) i = reward b (s !i) := by
  have h₁ := deviate_self (G := game) s i b
  have h₂ := deviate_of_ne (G := game) s b (show (!i) ≠ i by cases i <;> decide)
  exact congrArg₂ (fun x y => ((reward x y : ℕ) : ℝ)) h₁ h₂

private theorem isNash_iff (s : game.Profile) :
    game.IsNashEquilibrium s ↔ ∀ i (b : Fin 4), reward b (s !i) ≤ reward (s i) (s !i) := by
  refine forall₂_congr fun i b => ?_
  have h₁ := payoff_deviate s i b
  have h₂ : game.payoff s i = reward (s i) (s !i) := rfl
  constructor
  · intro h
    exact_mod_cast h₁.symm.trans_le (h.trans_eq h₂)
  · intro h
    exact h₁.trans_le ((Nat.cast_le.2 h).trans_eq h₂.symm)

/-- It is an equilibrium that both players take the first action. The payoffs are `4`. -/
theorem isNashEquilibrium_first : game.IsNashEquilibrium fun _ => (0 : Fin 4) :=
  (isNash_iff _).2 fun _ => by decide

/-- It is an equilibrium that both players take the second action. The payoffs are `6`. -/
theorem isNashEquilibrium_second : game.IsNashEquilibrium fun _ => (1 : Fin 4) :=
  (isNash_iff _).2 fun _ => by decide

/-- Player `i` takes the action `a`, and the other player takes `b`. -/
private def pair (i : Bool) (a b : Fin 4) : game.Profile := fun j => if j = i then a else b

private theorem payoff_pair (i : Bool) (a b : Fin 4) :
    game.payoff (pair i a b) i = reward a b ∧ game.payoff (pair i a b) (!i) = reward b a := by
  cases i <;> simp [game, pair]

/-- Each equilibrium of the stage game gives both players at least `4`. -/
theorem four_le_payoff {s : game.Profile} (hs : game.IsNashEquilibrium s) (i : Bool) :
    4 ≤ game.payoff s i := by
  rw [isNash_iff] at hs
  have key : ∀ x y : Fin 4, (∀ b, reward b y ≤ reward x y) → (∀ b, reward b x ≤ reward y x) →
      4 ≤ reward x y := by decide
  have h := key (s i) (s !i) (hs i) (by
    have := hs !i
    rwa [Bool.not_not] at this)
  change (4 : ℝ) ≤ ((reward (s i) (s !i) : ℕ) : ℝ)
  exact_mod_cast h

/-- The profile of the last actions holds both players down to the payoff `1`. -/
theorem pureMinmax_eq (i : Bool) : game.pureMinmax i = 1 := by
  let : Finite game.Profile := inferInstanceAs (Finite (Bool → Fin 4))
  have : Nonempty game.Profile := ⟨fun _ => (0 : Fin 4)⟩
  have hb := game.boundedPayoff_of_finite i
  refine le_antisymm (pureMinmax_le hb (fun _ => (3 : Fin 4)) fun b => ?_)
    (le_pureMinmax hb fun s => ?_)
  · have key : ∀ b : Fin 4, reward b 3 ≤ 1 := by decide
    refine (payoff_deviate _ i b).trans_le ?_
    exact_mod_cast key b
  · have key : ∀ y : Fin 4, ∃ b, 1 ≤ reward b y := by decide
    obtain ⟨b, hb⟩ := key (s !i)
    refine ⟨b, ?_⟩
    refine le_of_le_of_eq ?_ (payoff_deviate s i b).symm
    exact_mod_cast hb

/-- The two players do not have equivalent utilities. -/
theorem nonEquivalentUtilities : game.NonEquivalentUtilities := by
  rintro i j hij ⟨c, d, hd, h⟩
  obtain rfl : j = !i := by cases i <;> cases j <;> first | rfl | exact (hij rfl).elim
  have h₁ := h (pair i 0 2)
  have h₂ := h (pair i 2 0)
  rw [(payoff_pair i _ _).1, (payoff_pair i _ _).2] at h₁ h₂
  norm_num [reward] at h₁ h₂
  linarith

/-- If the game is repeated often enough, then each feasible payoff vector above the minmax values
is almost a payoff of a subgame-perfect plan. -/
theorem folk {v : Bool → ℝ} (hv : v ∈ game.feasiblePayoffs) (h : ∀ i, 1 < v i) {ε : ℝ}
    (hε : 0 < ε) : ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ σ, game.IsSubgamePerfectFor T σ ∧
      ∀ i, |(game.finitelyRepeated T).payoff σ i - v i| < ε := by
  let : Finite game.Profile := inferInstanceAs (Finite (Bool → Fin 4))
  refine FinitelyRepeated.folk_subgamePerfect_minmax (fun i => game.boundedPayoff_of_finite i)
    (fun i => ⟨pair i 0 3, fun b => ?_, ?_⟩)
    (fun i => ⟨_, _, isNashEquilibrium_first, isNashEquilibrium_second, ?_⟩)
    nonEquivalentUtilities ⟨hv, fun i => (pureMinmax_eq i).trans_lt (h i)⟩ hε
  · have key : ∀ b : Fin 4, reward b 3 ≤ reward 0 3 := by decide
    rw [deviate_eq_self, (payoff_pair i 0 3).1]
    refine (payoff_deviate _ i b).trans_le ?_
    have h₃ : pair i 0 3 (!i) = (3 : Fin 4) := by cases i <;> rfl
    exact_mod_cast (congrArg (reward b) h₃).trans_le (key b)
  · rw [pureMinmax_eq, (payoff_pair i 0 3).1]
    norm_num [reward]
  · change ((reward 0 0 : ℕ) : ℝ) < ((reward 1 1 : ℕ) : ℝ)
    norm_num [reward]

/-- There are credible plans in which both players get less than in each equilibrium of the stage
game. Here both get almost `2`. -/
theorem low_payoffs {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ σ,
    game.IsSubgamePerfectFor T σ ∧ ∀ i, |(game.finitelyRepeated T).payoff σ i - 2| < ε := by
  refine folk (v := fun _ => 2) ?_ (fun _ => by norm_num) hε
  have h₁ : (fun _ => 4 : Bool → ℝ) ∈ game.feasiblePayoffs :=
    subset_convexHull ℝ _ ⟨fun _ => (0 : Fin 4), by funext i; simp [game, reward]⟩
  have h₂ : (fun _ => 0 : Bool → ℝ) ∈ game.feasiblePayoffs :=
    subset_convexHull ℝ _ ⟨fun _ => (3 : Fin 4), by funext i; simp [game, reward]⟩
  have := convex_convexHull ℝ _ h₁ h₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h₃ : (fun _ => 2 : Bool → ℝ) =
      (1 / 2 : ℝ) • (fun _ => 4 : Bool → ℝ) + (1 / 2 : ℝ) • fun _ => 0 := by
    funext i
    norm_num
  rw [h₃]
  exact this

/-- There are credible plans in which both players get almost `13`, which is much more than in each
equilibrium of the stage game. -/
theorem high_payoffs {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ σ,
    game.IsSubgamePerfectFor T σ ∧ ∀ i, |(game.finitelyRepeated T).payoff σ i - 13| < ε :=
  folk (v := fun _ => 13) (subset_convexHull ℝ _ ⟨fun _ => (2 : Fin 4), by
    funext i; simp [game, reward]⟩) (fun _ => by norm_num) hε

end

end GameTheoryLib.Examples.SevereThreats
