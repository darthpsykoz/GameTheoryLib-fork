module

public import GameTheoryLib.Dynamic.Differential.Basic
public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Order.OrderDual

/-!
# Feedback Nash equilibria of differential games

Each player pays their own cost, and all players move the same state. Give each player a function of
time and state. If the feedback actions are a Nash equilibrium of the static game with the cost
rates at each time and state, all cost rates are zero there, and the rules have plays, then the
feedback rules are a Nash equilibrium of the differential game. With a single player, this is the
verification theorem for the Hamilton–Jacobi–Bellman equation of optimal control.
-/

namespace GameTheoryLib.DifferentialGame

@[expose] public section

open Set OrderDual

variable {N X : Type*} {A : N → Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (G : DifferentialGame X (∀ i, A i) (N → ℝ))

/-- The same game with the cost of a single player. -/
def playerGame {A : Type*} (G : DifferentialGame X A (N → ℝ)) (i : N) : DifferentialGame X A ℝ where
  horizon := G.horizon
  dynamics := G.dynamics
  runningCost t x a := G.runningCost t x a i
  terminalCost x := G.terminalCost x i

/-- The static game at time `t` and state `x`, in which player `i` pays the cost rate of `V i`. It
uses the dual order, so that a larger payoff is a smaller cost.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Theorem 6.16. -/
noncomputable def stageGame (V : N → ℝ × X → ℝ) (t : ℝ) (x : X) : StrategicGame N ℝᵒᵈ where
  strategy := A
  payoff a i := toDual ((G.playerGame i).costRate (V i) t x a)

variable [DecidableEq N]

/-- A profile of feedback rules is a feedback Nash equilibrium if, from each time and state, no
player can reduce their cost with other actions while the others keep their rules.

The rules must have a play from each time and state. Otherwise, rules without any play would be an
equilibrium. A deviation counts only if it has a play.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Definition 6.6. -/
structure IsFeedbackNash (p : ℝ → X → ∀ i, A i) : Prop where
  /-- The rules have a play from each time and state. -/
  exists_isPlay : ∀ s ∈ Icc 0 G.horizon, ∀ x₀, ∃ x : ℝ → X, x s = x₀ ∧
    ∀ i, (G.playerGame i).IsPlay s x fun t => p t (x t)
  /-- No player gains with other actions. -/
  cost_le : ∀ s ∈ Icc 0 G.horizon, ∀ (i : N) (x y : ℝ → X) (d : ℝ → A i), x s = y s →
    (G.playerGame i).IsPlay s x (fun t => p t (x t)) →
    (G.playerGame i).IsPlay s y (fun t => Function.update (p t (y t)) i (d t)) →
      (G.playerGame i).cost s x (fun t => p t (x t)) ≤
        (G.playerGame i).cost s y fun t => Function.update (p t (y t)) i (d t)

variable {G} {V : N → ℝ × X → ℝ} {p : ℝ → X → ∀ i, A i}

omit [DecidableEq N] in
/-- If all cost rates are zero under the feedback rules, then `V` gives the costs of all players. -/
theorem cost_eq_of_costRate_eq_zero {i : N} (hV : (G.playerGame i).IsRegular (V i))
    (hT : ∀ y, V i (G.horizon, y) = G.terminalCost y i)
    (h₀ : ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.playerGame i).costRate (V i) t y (p t y) = 0)
    {s : ℝ} (hs : s ∈ Icc 0 G.horizon) {x : ℝ → X}
    (hx : (G.playerGame i).IsPlay s x fun t => p t (x t)) :
    (G.playerGame i).cost s x (fun t => p t (x t)) = V i (s, x s) :=
  le_antisymm
    (hx.cost_le hV hs (fun y => (hT y).ge) fun t ht => (h₀ t ⟨hs.1.trans_lt ht.1, ht.2⟩ _).le)
    (hx.le_cost hV hs (fun y => (hT y).le) fun t ht => (h₀ t ⟨hs.1.trans_lt ht.1, ht.2⟩ _).ge)

/-- **Verification of feedback Nash equilibria.** The hypotheses are the coupled
Hamilton–Jacobi–Bellman equations of the players, and that the rules have plays. For the last one,
`exists_isPlay` gives conditions on the velocity.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Theorem 6.16. -/
theorem isFeedbackNash_of_stageNash (hV : ∀ i, (G.playerGame i).IsRegular (V i))
    (hT : ∀ i y, V i (G.horizon, y) = G.terminalCost y i)
    (h₀ : ∀ i, ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.playerGame i).costRate (V i) t y (p t y) = 0)
    (hp : ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.stageGame V t y).IsNashEquilibrium (p t y))
    (hx : ∀ s ∈ Icc 0 G.horizon, ∀ x₀, ∃ x : ℝ → X, x s = x₀ ∧
      ∀ i, (G.playerGame i).IsPlay s x fun t => p t (x t)) :
    G.IsFeedbackNash p := by
  refine ⟨hx, ?_⟩
  intro s hs i x y d hxy hx hy
  rw [cost_eq_of_costRate_eq_zero (hV i) (hT i) (h₀ i) hs hx, hxy]
  refine hy.le_cost (hV i) hs (fun z => (hT i z).le) fun t ht => ?_
  have ht' : t ∈ Ioo 0 G.horizon := ⟨hs.1.trans_lt ht.1, ht.2⟩
  exact (h₀ i t ht' (y t)).symm.trans_le (hp t ht' (y t) i (d t))

end

end GameTheoryLib.DifferentialGame
