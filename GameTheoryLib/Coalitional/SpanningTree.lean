module

public import GameTheoryLib.Coalitional.Core
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Sym.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Spanning tree games

Each player needs a connection to a common source, directly or through other players. Every link has
a cost. A coalition pays for the cheapest set of links that connects all its members to the source.
It can also use the places of the other players.

The players can share the cost of the whole network such that no coalition pays more than it would
pay on its own. In a cheapest tree for all players, each player pays for the first link on the way
to the source. This rule is due to Bird.

Worths are negative costs, so a vector in the core consists of negative payments.
-/

namespace GameTheoryLib

public section

/-- Places that can be connected by links. There is one place for each player, and `none` is the
source.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.61. A cost can be zero
here. -/
structure SpanningTreeSystem (N : Type*) where
  /-- The links that can be built. -/
  graph : SimpleGraph (Option N)
  /-- With all links, everybody is connected to the source. -/
  connected : graph.Connected
  /-- The cost of a link. -/
  cost : Sym2 (Option N) → ℝ
  /-- No cost is negative. -/
  cost_nonneg : 0 ≤ cost

namespace SpanningTreeSystem

variable {N : Type*} (T : SpanningTreeSystem N)

/-- A set of links that connects all members of a coalition to the source. -/
@[expose]
def Connects (S : Finset N) (E : Finset (Sym2 (Option N))) : Prop :=
  (E : Set (Sym2 (Option N))) ⊆ T.graph.edgeSet ∧
    ∀ i ∈ S, (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Option N)))).Reachable (some i) none

/-- The cost of the cheapest set of links that connects all members of a coalition to the source.
See `isLeast_minCost` for the minimum. -/
@[expose]
noncomputable def minCost (S : Finset N) : ℝ :=
  sInf ((fun E => ∑ e ∈ E, T.cost e) '' {E | T.Connects S E})

variable {T} {S : Finset N} {E : Finset (Sym2 (Option N))}

/-- The minimum in the definition of the cost is attained. -/
theorem isLeast_minCost [Finite N] (S : Finset N) :
    IsLeast ((fun E => ∑ e ∈ E, T.cost e) '' {E | T.Connects S E}) (T.minCost S) := by
  classical
  let := Fintype.ofFinite N
  have hne : {E | T.Connects S E}.Nonempty := by
    refine ⟨T.graph.edgeFinset, by simp, fun i _ => ?_⟩
    rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    exact T.connected.preconnected _ _
  exact ⟨(hne.image _).csInf_mem (Set.toFinite _),
    fun a ha => csInf_le (Set.toFinite _).bddBelow ha⟩

private theorem minCost_empty [Finite N] : T.minCost ∅ = 0 := by
  refine (isLeast_minCost ∅).unique ⟨⟨∅, ⟨by simp, by simp⟩, by simp⟩, ?_⟩
  rintro _ ⟨E, -, rfl⟩
  exact Finset.sum_nonneg fun e _ => T.cost_nonneg e

variable (T) in
/-- The game in which each coalition is worth the negative of its cost.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §18.8, where the worths are costs. -/
@[expose]
noncomputable def game [Finite N] : CoalitionalGame N ℝ where
  worth S := -T.minCost S
  worth_empty := by rw [minCost_empty, neg_zero]

/-- Let each player `i` have a link to the next place `p i` on the way to the source. If all these
links together cost no more than the cheapest network, then no coalition can save by leaving when
each player pays for the own link.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.63, for every cheapest
tree. -/
theorem mem_core_of_next [Fintype N] {p : N → Option N} {d : Option N → ℕ}
    (hd : ∀ i, d (p i) < d (some i)) (hp : ∀ i, T.graph.Adj (some i) (p i))
    (hcost : ∑ i, T.cost s(some i, p i) ≤ T.minCost Finset.univ) :
    (fun i => -T.cost s(some i, p i)) ∈ T.game.core := by
  classical
  -- Outside of `S`, follow the links until the network of `S` or the source is reached.
  have key (S : Finset N) :
      T.minCost Finset.univ ≤ T.minCost S + ∑ i ∈ Sᶜ, T.cost s(some i, p i) := by
    obtain ⟨E, hE, hES⟩ := (isLeast_minCost (T := T) S).1
    let F := E ∪ Sᶜ.image fun i => s(some i, p i)
    have hF : T.Connects Finset.univ F := by
      refine ⟨fun e he => ?_, fun i _ => ?_⟩
      · rcases Finset.mem_union.1 (Finset.mem_coe.1 he) with he | he
        · exact hE.1 he
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
          exact hp i
      · have hreach (n : ℕ) : ∀ v, d v = n → (SimpleGraph.fromEdgeSet
            (F : Set (Sym2 (Option N)))).Reachable v none := by
          induction n using Nat.strong_induction_on with
          | _ n ih =>
            rintro (_ | i) hn
            · exact .refl _
            · by_cases hi : i ∈ S
              · exact (hE.2 i hi).mono (SimpleGraph.fromEdgeSet_mono
                  (Finset.coe_subset.2 Finset.subset_union_left))
              · refine .trans (SimpleGraph.Adj.reachable ?_) (ih _ (hn ▸ hd i) _ rfl)
                refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨?_, (hp i).ne⟩
                exact Finset.mem_coe.2 (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_compl.2 hi)))
        exact hreach _ _ rfl
    calc T.minCost Finset.univ ≤ ∑ e ∈ F, T.cost e := (isLeast_minCost _).2 ⟨F, hF, rfl⟩
      _ ≤ ∑ e ∈ E, T.cost e + ∑ e ∈ Sᶜ.image fun i => s(some i, p i), T.cost e := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => T.cost_nonneg e)
      _ ≤ T.minCost S + ∑ i ∈ Sᶜ, T.cost s(some i, p i) :=
          add_le_add hES.le (Finset.sum_image_le_of_nonneg fun e _ => T.cost_nonneg e)
  have hempty := key ∅
  rw [minCost_empty, zero_add, Finset.compl_empty] at hempty
  refine ⟨?_, fun S => ?_⟩
  · simp only [Finset.sum_neg_distrib, game]
    rw [le_antisymm hcost hempty]
  · have h := key S
    have h' := Finset.sum_add_sum_compl S fun i => T.cost s(some i, p i)
    simp only [Finset.sum_neg_distrib, game]
    linarith

variable (T) in
/-- In a cheapest network for all players, there is a way to the source for each player such that
the first links of all players cost no more than the network. -/
theorem exists_next [Fintype N] : ∃ (p : N → Option N) (d : Option N → ℕ),
    (∀ i, d (p i) < d (some i)) ∧ (∀ i, T.graph.Adj (some i) (p i)) ∧
      ∑ i, T.cost s(some i, p i) ≤ T.minCost Finset.univ := by
  classical
  obtain ⟨E, hE, hEc⟩ := (isLeast_minCost (T := T) Finset.univ).1
  let H := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Option N)))
  -- Go to a place that is closer to the source.
  have hnext (i : N) : ∃ v, H.Adj (some i) v ∧ H.dist v none < H.dist (some i) none := by
    have hi : H.Reachable (some i) none := hE.2 i (Finset.mem_univ i)
    obtain ⟨w, hw⟩ := hi.exists_walk_length_eq_dist
    cases w with
    | cons h w =>
      rw [SimpleGraph.Walk.length_cons] at hw
      exact ⟨_, h, by have := SimpleGraph.dist_le w; omega⟩
  choose p hp hd using hnext
  have hpE (i : N) : s(some i, p i) ∈ E := ((SimpleGraph.fromEdgeSet_adj _).1 (hp i)).1
  refine ⟨p, fun v => H.dist v none, hd, fun i => hE.1 (hpE i), ?_⟩
  have hinj : Set.InjOn (fun i => s(some i, p i)) (Finset.univ : Finset N) := by
    intro i _ j _ hij
    rcases Sym2.eq_iff.1 hij with ⟨h, -⟩ | ⟨h, h'⟩
    · exact Option.some_injective _ h
    · have h₁ := hd i
      have h₂ := hd j
      rw [h'] at h₁
      rw [← h] at h₂
      omega
  rw [← hEc, ← Finset.sum_image (f := T.cost) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.2 fun i _ => hpE i) fun e _ _ => T.cost_nonneg e

variable (T) in
/-- **The core of a spanning tree game is not empty.** Moreover, nobody has to receive money.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.63. -/
theorem exists_mem_core [Fintype N] : ∃ x ∈ T.game.core, x ≤ 0 :=
  let ⟨_, _, hd, hp, hcost⟩ := T.exists_next
  ⟨_, mem_core_of_next hd hp hcost, fun _ => neg_nonpos.2 (T.cost_nonneg _)⟩

end SpanningTreeSystem

end

end GameTheoryLib
