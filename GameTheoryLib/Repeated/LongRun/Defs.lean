module

public import GameTheoryLib.Repeated.Finite.Defs
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.MathlibExtras.AbelAverage
import GameTheoryLib.Repeated.Discounted.OneShot
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Equilibria for the long run

The same game is played again and again, and only the average payoff over many rounds matters. There
are two notions of equilibrium. In a *long-run equilibrium*, no deviation is better in the limit. In
a *uniform equilibrium*, one number of rounds is enough for all deviations. The second notion is
stronger. It gives equilibria, up to a small error, of all games that last long enough. The players
need not know when the game ends. The same is true for discounted games with patient players.

The actions are pure, as in the games with a fixed number of rounds.
-/

namespace GameTheoryLib

public section

open Filter StrategicGame Topology

variable {N : Type*} [DecidableEq N]

namespace StrategicGame

variable (S : StrategicGame N ℝ)

/-- One strategy for each player in the game that is repeated forever. No payoff is chosen here. -/
abbrev ForeverProfile := (S.repeated 0 le_rfl zero_lt_one).Profile

/-- The average payoffs of `σ` converge to `v`, and after a deviation of player `i` the upper limit
of the average payoff of this player is at most `v i`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 13.16, for pure actions. -/
@[expose]
def IsLongRunEquilibrium (σ : S.ForeverProfile) (v : N → ℝ) : Prop :=
  ∀ i, Tendsto (fun T => (S.finitelyRepeated T).payoff σ i) atTop (𝓝 (v i)) ∧
    ∀ τ : (S.repeated 0 le_rfl zero_lt_one).Strategy i, ∀ ε > 0, ∀ᶠ T in atTop,
      (S.finitelyRepeated T).payoff (deviate (G := S.finitelyRepeated T) σ i τ) i ≤ v i + ε

/-- The average payoffs of `σ` converge to `v`, and for each `ε > 0` there is a number of rounds
from which on no deviation gives a player `i` more than `v i + ε`. This number is the same for all
deviations.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 13.30, for pure actions and
all `ε > 0` together. -/
@[expose]
def IsUniformEquilibrium (σ : S.ForeverProfile) (v : N → ℝ) : Prop :=
  ∀ i, Tendsto (fun T => (S.finitelyRepeated T).payoff σ i) atTop (𝓝 (v i)) ∧
    ∀ ε > 0, ∀ᶠ T in atTop, ∀ τ : (S.repeated 0 le_rfl zero_lt_one).Strategy i,
      (S.finitelyRepeated T).payoff (deviate (G := S.finitelyRepeated T) σ i τ) i ≤ v i + ε

variable {S} {σ : S.ForeverProfile} {v : N → ℝ}

/-- Every uniform equilibrium is a long-run equilibrium. -/
theorem IsUniformEquilibrium.isLongRunEquilibrium (h : S.IsUniformEquilibrium σ v) :
    S.IsLongRunEquilibrium σ v :=
  fun i => ⟨(h i).1, fun τ ε hε => ((h i).2 ε hε).mono fun _ hT => hT τ⟩

/-- **A uniform equilibrium is almost an equilibrium of every long game.** For each `ε > 0`, no
player can gain more than `ε` if there are enough rounds. The strategies do not depend on the number
of rounds or on `ε`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definitions 13.18 and 13.30. -/
theorem IsUniformEquilibrium.eventually_le [Finite N] (h : S.IsUniformEquilibrium σ v) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ (i : N) (τ : (S.finitelyRepeated T).strategy i),
      (S.finitelyRepeated T).payoff (deviate (G := S.finitelyRepeated T) σ i τ) i ≤
        (S.finitelyRepeated T).payoff σ i + ε := by
  refine eventually_all.2 fun i => ?_
  filter_upwards [(h i).2 (ε / 2) (half_pos hε),
    (h i).1.eventually (lt_mem_nhds (sub_lt_self (v i) (half_pos hε)))] with T h₁ h₂ τ
  linarith [h₁ τ]

/-- The payoffs of a uniform equilibrium are also the limits of the discounted payoffs. -/
theorem IsUniformEquilibrium.tendsto_payoffAt (h : S.IsUniformEquilibrium σ v) {i : N}
    (hb : S.BoundedPayoff i) :
    Tendsto (fun δ => (S.repeated 0 le_rfl zero_lt_one).payoffAt δ σ i) (𝓝[<] 1) (𝓝 (v i)) := by
  obtain ⟨M, hM⟩ := hb
  exact MathlibExtras.tendsto_discountedAverage (fun t => hM _) (h i).1

/-- **A uniform equilibrium is almost an equilibrium for patient players.** For each `ε > 0`, no
player can gain more than `ε` in the discounted game if the discount factor is close to one.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.34. -/
theorem IsUniformEquilibrium.eventually_payoffAt_le [Finite N] (h : S.IsUniformEquilibrium σ v)
    (hb : ∀ i, S.BoundedPayoff i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (i : N) (τ : (S.repeated 0 le_rfl zero_lt_one).Strategy i),
      (S.repeated 0 le_rfl zero_lt_one).payoffAt δ (Function.update σ i τ) i ≤
        (S.repeated 0 le_rfl zero_lt_one).payoffAt δ σ i + ε := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨M, hM⟩ := hb i
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((h i).2 (ε / 3) (by positivity))
  filter_upwards [MathlibExtras.eventually_discountedAverage_le T₀ (v i + ε / 3) M
      (show 0 < ε / 3 by positivity),
    (h.tendsto_payoffAt ⟨M, hM⟩).eventually
      (lt_mem_nhds (sub_lt_self (v i) (show 0 < ε / 3 by positivity)))] with δ h₁ h₂ τ
  have h₃ : (S.repeated 0 le_rfl zero_lt_one).payoffAt δ (Function.update σ i τ) i ≤
      v i + ε / 3 + ε / 3 := h₁ _ (fun t => hM _) fun T hT => hT₀ T hT τ
  linarith

/-- In a long-run equilibrium, every player gets at least the minmax value.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.17, for pure actions. -/
theorem IsLongRunEquilibrium.pureMinmax_le (h : S.IsLongRunEquilibrium σ v) {i : N}
    (hb : S.BoundedPayoff i) : S.pureMinmax i ≤ v i := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨τ, hτ⟩ := FinitelyRepeated.exists_strategy (S := S) hb (half_pos hε) σ
  obtain ⟨T, hT, hT₀⟩ := (((h i).2 τ (ε / 2) (half_pos hε)).and (eventually_ne_atTop 0)).exists
  linarith [hτ T hT₀]

/-- The payoffs of a long-run equilibrium are limits of feasible payoffs. -/
theorem IsLongRunEquilibrium.mem_closure (h : S.IsLongRunEquilibrium σ v) :
    v ∈ closure S.feasiblePayoffs := by
  refine mem_closure_of_tendsto (tendsto_pi_nhds.2 fun i => (h i).1)
    ((eventually_ne_atTop 0).mono fun T hT => ?_)
  exact FinitelyRepeated.payoff_mem_feasiblePayoffs hT σ

end StrategicGame

end

end GameTheoryLib
