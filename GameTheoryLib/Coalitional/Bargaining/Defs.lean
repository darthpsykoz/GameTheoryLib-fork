module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bargaining games

The players can agree on any payoff vector of a compact convex set. If they do not agree, the
disagreement point is the outcome. Some agreement is better for everybody.

A solution concept proposes an agreement for each such game. It can be judged by its properties, as
an arbitrator would do: symmetry, efficiency, independence of the units in which the players measure
their utility, and independence of alternatives that were not chosen.
-/

namespace GameTheoryLib

@[expose] public section

/-- The set of possible agreements and the outcome without an agreement.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definitions 16.3 and 16.33. -/
structure BargainingGame (N : Type*) where
  /-- The payoff vectors on which the players can agree. -/
  alternatives : Set (N → ℝ)
  /-- The payoffs if the players do not agree. -/
  disagreement : N → ℝ
  isCompact : IsCompact alternatives
  convex : Convex ℝ alternatives
  disagreement_mem : disagreement ∈ alternatives
  /-- Some agreement is better for everybody. -/
  exists_lt : ∃ x ∈ alternatives, ∀ i, disagreement i < x i

namespace BargainingGame

variable {N : Type*}

/-- Change the units and the origins of the utilities of all players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.13. -/
def rescale (G : BargainingGame N) (a b : N → ℝ) (ha : ∀ i, 0 < a i) : BargainingGame N where
  alternatives := (fun x => a * x + b) '' G.alternatives
  disagreement := a * G.disagreement + b
  isCompact := G.isCompact.image (by fun_prop)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    refine ⟨s • x + t • y, G.convex hx hy hs ht hst, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(b i) * hst
  disagreement_mem := ⟨_, G.disagreement_mem, rfl⟩
  exists_lt := by
    obtain ⟨x, hx, h⟩ := G.exists_lt
    exact ⟨_, ⟨x, hx, rfl⟩, fun i => add_lt_add_left (mul_lt_mul_of_pos_left (h i) (ha i)) _⟩

/-- Exchanging the roles of the players does not change the game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.34. -/
def IsSymmetric (G : BargainingGame N) : Prop :=
  (∀ i j, G.disagreement i = G.disagreement j) ∧
    ∀ x ∈ G.alternatives, ∀ π : Equiv.Perm N, x ∘ π ∈ G.alternatives

/-- No other agreement is at least as good for everybody.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.7. -/
def IsEfficient (G : BargainingGame N) (x : N → ℝ) : Prop :=
  ∀ y ∈ G.alternatives, x ≤ y → y = x

end BargainingGame

end

end GameTheoryLib
