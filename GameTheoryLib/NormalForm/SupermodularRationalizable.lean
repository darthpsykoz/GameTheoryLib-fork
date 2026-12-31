module

public import GameTheoryLib.NormalForm.Rationalizable
public import GameTheoryLib.NormalForm.Supermodular

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Rationalizable actions in supermodular games

In a supermodular game, a higher action is more attractive if the other players use higher actions.
There are a least and a greatest pure Nash equilibrium. All rationalizable actions lie between them
(`IsSupermodular.exists_isNashEquilibrium_bounds_rationalizable`), also if the beliefs are
correlated. So if there is only one pure equilibrium, then each player has only one rationalizable
action (`IsSupermodular.correlatedRationalizable_subset`).

This is a well-known theorem of Milgrom and Roberts: *Rationalizability, learning, and equilibrium
in games with strategic complementarities*, Econometrica 58 (1990). That paper was not read, and
the proof is our own.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity MathlibExtras

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ}

/-- Let `a` be a best reply to a belief on profiles below `x`, and let `b` be a best response at
`x`. Then the join of `a` and `b` is also a best response at `x`. -/
theorem IsSupermodular.sup_isBestResponse_of_belief [∀ i, Lattice (G.strategy i)]
    (hG : G.IsSupermodular) {q : StdSimplex ℝ G.Profile} {x : G.Profile} {i : N}
    (hq : ∀ σ, 0 < q.weights σ → σ ≤ x) {a b : G.strategy i}
    (ha : ∀ c, (q.iConvexComb fun σ => G.payoff (deviate σ i c) i) ≤
      q.iConvexComb fun σ => G.payoff (deviate σ i a) i) (hb : G.IsBestResponse x i b) :
    G.IsBestResponse x i (a ⊔ b) := by
  refine fun c => (hb c).trans ?_
  have h := iConvexComb_mono (p := q)
    (f := fun σ => G.payoff (deviate σ i a) i - G.payoff (deviate σ i (a ⊓ b)) i)
    (g := fun _ => G.payoff (deviate x i (a ⊔ b)) i - G.payoff (deviate x i b) i) fun σ hσ => by
      have h₁ := hG.increasing_differences (hq σ (lt_of_le_of_ne (q.weights_nonneg σ)
        (Finsupp.mem_support_iff.1 hσ).symm)) i (le_sup_right : b ≤ a ⊔ b)
      have h₂ := hG.supermodular σ i a b
      linarith
  rw [iConvexComb_const, iConvexComb_sub] at h
  linarith [ha (a ⊓ b)]

/-- Let `a` be a best reply to a belief on profiles above `x`, and let `b` be a best response at
`x`. Then the meet of `a` and `b` is also a best response at `x`. -/
theorem IsSupermodular.inf_isBestResponse_of_belief [∀ i, Lattice (G.strategy i)]
    (hG : G.IsSupermodular) {q : StdSimplex ℝ G.Profile} {x : G.Profile} {i : N}
    (hq : ∀ σ, 0 < q.weights σ → x ≤ σ) {a b : G.strategy i}
    (ha : ∀ c, (q.iConvexComb fun σ => G.payoff (deviate σ i c) i) ≤
      q.iConvexComb fun σ => G.payoff (deviate σ i a) i) (hb : G.IsBestResponse x i b) :
    G.IsBestResponse x i (a ⊓ b) := by
  refine fun c => (hb c).trans ?_
  have h := iConvexComb_mono (p := q)
    (f := fun σ => G.payoff (deviate σ i a) i - G.payoff (deviate σ i (a ⊔ b)) i)
    (g := fun _ => G.payoff (deviate x i (a ⊓ b)) i - G.payoff (deviate x i b) i) fun σ hσ => by
      have h₁ := hG.increasing_differences (hq σ (lt_of_le_of_ne (q.weights_nonneg σ)
        (Finsupp.mem_support_iff.1 hσ).symm)) i (inf_le_right : a ⊓ b ≤ b)
      have h₂ := hG.supermodular σ i a b
      linarith
  rw [iConvexComb_const, iConvexComb_sub] at h
  linarith [ha (a ⊔ b)]

variable [∀ i, CompleteLattice (G.strategy i)] [∀ i, TopologicalSpace (G.strategy i)]
  [∀ i, CompactSpace (G.strategy i)] [∀ i, ClosedIciTopology (G.strategy i)]
  [∀ i, ClosedIicTopology (G.strategy i)]

/-- **All rationalizable actions lie between two equilibria.** In a supermodular game, there are
pure Nash equilibria `σ` and `τ` such that each rationalizable action of each player lies between
their actions in `σ` and `τ`. The beliefs can be correlated. -/
theorem IsSupermodular.exists_isNashEquilibrium_bounds_rationalizable (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i) :
    ∃ σ τ, G.IsNashEquilibrium σ ∧ G.IsNashEquilibrium τ ∧
      ∀ i, ∀ a ∈ G.correlatedRationalizable i, σ i ≤ a ∧ a ≤ τ i := by
  obtain ⟨σ, hσ, hl⟩ := hG.exists_isLeast_isNashEquilibrium hc
  obtain ⟨τ, hτ, hg⟩ := hG.exists_isGreatest_isNashEquilibrium hc
  refine ⟨σ, τ, hσ, hτ, fun i a ha => ⟨?_, ?_⟩⟩
  · let x : G.Profile := fun j => sInf (G.correlatedRationalizable j)
    refine (hl.2 (fun j => ?_) i : σ i ≤ x i).trans (sInf_le ha)
    obtain ⟨b, hb⟩ := hG.exists_isLeast_isBestResponse hc x j
    refine ⟨b, hb.1, le_sInf fun a ha => ?_⟩
    rw [← correlatedBestReplies_correlatedRationalizable] at ha
    obtain ⟨q, hq, h⟩ := ha
    exact (hb.2 (hG.inf_isBestResponse_of_belief (fun σ hσ k => sInf_le (hq σ hσ k)) h
      hb.1)).trans inf_le_left
  · let x : G.Profile := fun j => sSup (G.correlatedRationalizable j)
    refine (le_sSup ha).trans (hg.2 (fun j => ?_) i : x i ≤ τ i)
    obtain ⟨b, hb⟩ := hG.exists_isGreatest_isBestResponse hc x j
    refine ⟨b, hb.1, sSup_le fun a ha => ?_⟩
    rw [← correlatedBestReplies_correlatedRationalizable] at ha
    obtain ⟨q, hq, h⟩ := ha
    exact le_sup_left.trans (hb.2 (hG.sup_isBestResponse_of_belief
      (fun σ hσ k => le_sSup (hq σ hσ k)) h hb.1))

/-- If a supermodular game has only one pure equilibrium, then no other action is rationalizable. -/
theorem IsSupermodular.correlatedRationalizable_subset (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i)
    {z : G.Profile} (hz : ∀ σ, G.IsNashEquilibrium σ → σ = z) (i : N) :
    G.correlatedRationalizable i ⊆ {z i} := by
  obtain ⟨σ, τ, hσ, hτ, h⟩ := hG.exists_isNashEquilibrium_bounds_rationalizable hc
  obtain rfl := hz σ hσ
  obtain rfl := hz τ hτ
  exact fun a ha => (h i a ha).2.antisymm (h i a ha).1

omit [∀ i, TopologicalSpace (G.strategy i)] [∀ i, CompactSpace (G.strategy i)]
  [∀ i, ClosedIciTopology (G.strategy i)] [∀ i, ClosedIicTopology (G.strategy i)] in
/-- If a finite supermodular game has only one pure equilibrium, then no other action is
rationalizable. -/
theorem IsSupermodular.correlatedRationalizable_subset_of_finite [∀ i, Finite (G.strategy i)]
    (hG : G.IsSupermodular) {z : G.Profile} (hz : ∀ σ, G.IsNashEquilibrium σ → σ = z) (i : N) :
    G.correlatedRationalizable i ⊆ {z i} := by
  let _ (i : N) : TopologicalSpace (G.strategy i) := ⊥
  have (i : N) : DiscreteTopology (G.strategy i) := ⟨rfl⟩
  have (i : N) : ClosedIciTopology (G.strategy i) := ⟨fun _ => isClosed_discrete _⟩
  have (i : N) : ClosedIicTopology (G.strategy i) := ⟨fun _ => isClosed_discrete _⟩
  exact hG.correlatedRationalizable_subset
    (fun _ _ => continuous_of_discreteTopology.upperSemicontinuous) hz i

end

end GameTheoryLib.StrategicGame
