module

public import GraphonGames.KernelOperator
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Graphon games

A graphon game has a continuum of players. The payoff of a player depends on the own action and on
a local aggregate, which is the average of all actions weighted by a kernel. For a graphon, the
kernel is the graphon.

Players form a finite measure space `(α, μ)`. The unit interval gives the usual graphon games, and
a finite set gives network games. Actions are vectors in a real normed space `E`. Strategy
profiles are square integrable, and two profiles that agree almost everywhere are identified. So
the condition on an equilibrium is imposed on almost every player.
-/

namespace GraphonGames

@[expose] public section

open MeasureTheory Set

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- A graphon game with players `α` and actions in `E`. The parameter `μ` measures the players. -/
structure GraphonGame (α E : Type*) [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) where
  /-- The weight `kernel (x, y)` of the action of player `y` in the aggregate of player `x`. -/
  kernel : Lp ℝ 2 (μ.prod μ)
  /-- The feasible actions of each player. -/
  actions : α → Set E
  /-- The payoff of a player from the own action and the local aggregate. -/
  payoff : α → E → E → ℝ

namespace GraphonGame

variable (G : GraphonGame α E μ)

/-- The action `a` is a best response of player `x` to the aggregate `z`. -/
def IsBestResponse (x : α) (z a : E) : Prop :=
  a ∈ G.actions x ∧ IsMaxOn (fun b => G.payoff x b z) (G.actions x) a

variable [NormedSpace ℝ E] [IsFiniteMeasure μ]

/-- The local aggregate `z(x) = ∫ K(x, y) s(y) dμ(y)` of a strategy profile. -/
noncomputable def aggregate (s : Lp E 2 μ) : Lp E 2 μ := kernelOp G.kernel s

/-- A strategy profile is a Nash equilibrium if almost every player gives a best response to the
local aggregate. A single player does not change any aggregate.

Reference: Parise & Ozdaglar, *Graphon Games: A Statistical Framework for Network Games and
Interventions* (arXiv:1802.00080v5), Definition 2. The source asks for the condition at every
player. -/
def IsNashEquilibrium (s : Lp E 2 μ) : Prop :=
  ∀ᵐ x ∂μ, G.IsBestResponse x (G.aggregate s x) (s x)

end GraphonGame

/-- Regularity of a graphon game with concavity constant `m` and interaction constant `ℓ`.

It follows Assumption 1 of Parise & Ozdaglar (2023). In place of a Lipschitz bound on the gradient
of the payoff, `cross_le` bounds the change of payoff differences, so no derivative is needed. The
last two conditions make best responses measurable in the player, which the source leaves
implicit. -/
structure GraphonGame.IsRegular [NormedSpace ℝ E] [MeasurableSpace E] (G : GraphonGame α E μ)
    (m ℓ : ℝ) : Prop where
  pos : 0 < m
  nonneg : 0 ≤ ℓ
  isClosed : ∀ x, IsClosed (G.actions x)
  nonempty : ∀ x, (G.actions x).Nonempty
  strongConcaveOn : ∀ x z, StrongConcaveOn (G.actions x) m fun a => G.payoff x a z
  continuousOn : ∀ x z, ContinuousOn (fun a => G.payoff x a z) (G.actions x)
  cross_le : ∀ x, ∀ a ∈ G.actions x, ∀ b ∈ G.actions x, ∀ z w,
    (G.payoff x a z - G.payoff x b z) - (G.payoff x a w - G.payoff x b w) ≤
      ℓ * ‖z - w‖ * ‖a - b‖
  measurable_payoff : ∀ z, Measurable fun p : α × E => G.payoff p.1 p.2 z
  exists_selections : ∃ c : ℕ → α → E, (∀ n, Measurable (c n)) ∧ (∀ n x, c n x ∈ G.actions x) ∧
    ∀ x, G.actions x ⊆ closure (range fun n => c n x)

end

end GraphonGames
