module

public import GameTheoryLib.Coalitional.TotallyBalanced
public import GameTheoryLib.MathlibExtras.MaxFlow
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators

/-!
# Flow games

Each edge of a network belongs to a player. A coalition is worth the largest flow from the source to
the sink that uses only edges of its members.

By the theorem of Ford and Fulkerson, the game is the minimum over all cuts of the capacities that
the members own in the cut. So it is totally balanced. Conversely, every totally balanced game
without negative worths is a flow game. This is the theorem of Kalai and Zemel.
-/

namespace GameTheoryLib

open MathlibExtras

public section

/-- A network in which each edge has a capacity and belongs to a player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.64. A capacity can be
zero here. -/
structure FlowProblem (N V E : Type*) extends FlowNetwork V E where
  /-- The largest flow through an edge. -/
  capacity : E → ℝ
  /-- No capacity is negative. -/
  capacity_nonneg : 0 ≤ capacity
  /-- The player to whom an edge belongs. -/
  owner : E → N

namespace FlowProblem

variable {N V E : Type*} [DecidableEq N] (P : FlowProblem N V E)

/-- The capacities of the edges that belong to the members of a coalition. All other edges are
closed. -/
@[expose]
def capacityOf (S : Finset N) (e : E) : ℝ := if P.owner e ∈ S then P.capacity e else 0

private theorem capacityOf_nonneg (S : Finset N) : 0 ≤ P.capacityOf S := fun e => by
  rw [capacityOf]
  split_ifs
  exacts [P.capacity_nonneg e, le_rfl]

variable [DecidableEq V] [Fintype E]

private theorem eq_zero_of_isFlow {f : E → ℝ} (hf : P.IsFlow (P.capacityOf ∅) f) : f = 0 :=
  funext fun e => le_antisymm (by simpa [capacityOf] using (hf.1 e).2) (hf.1 e).1

/-- The game of a flow problem. A coalition is worth the largest value of a flow through the edges
of its members. See `isGreatest_worth_game` for the maximum.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.67. -/
@[expose]
noncomputable def game : CoalitionalGame N ℝ where
  worth S := sSup {a | ∃ f, P.IsFlow (P.capacityOf S) f ∧ P.net f P.sink = a}
  worth_empty := by
    have h : {a | ∃ f, P.IsFlow (P.capacityOf ∅) f ∧ P.net f P.sink = a} = {0} := by
      ext a
      constructor
      · rintro ⟨f, hf, rfl⟩
        rw [P.eq_zero_of_isFlow hf]
        simp [FlowNetwork.net]
      · rintro rfl
        exact ⟨0, ⟨fun e => ⟨le_rfl, P.capacityOf_nonneg ∅ e⟩, fun v _ _ => by
          simp [FlowNetwork.net]⟩, by simp [FlowNetwork.net]⟩
    rw [h, csSup_singleton]

variable [Finite V]

/-- The maximum in the definition of the game is attained, and it is the smallest capacity of a cut.
Only the edges of the members count.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.74, for the edges of a
coalition. -/
theorem isGreatest_worth_game_and_isLeast (S : Finset N) :
    IsGreatest {a | ∃ f, P.IsFlow (P.capacityOf S) f ∧ P.net f P.sink = a} (P.game.worth S) ∧
      IsLeast {a | ∃ X : Finset V, P.source ∈ X ∧ P.sink ∉ X ∧
        ∑ e ∈ P.cutEdges X, P.capacityOf S e = a} (P.game.worth S) := by
  obtain ⟨f, hf, X, hs, ht, h⟩ := P.exists_isFlow_net_eq (P.capacityOf_nonneg S)
  have hg : IsGreatest {a | ∃ f, P.IsFlow (P.capacityOf S) f ∧ P.net f P.sink = a}
      (P.net f P.sink) := ⟨⟨f, hf, rfl⟩, fun a ⟨g, hg, ha⟩ => by
    rw [← ha, h]
    exact hg.net_sink_le hs ht⟩
  have hw : P.game.worth S = P.net f P.sink := hg.csSup_eq
  rw [hw]
  exact ⟨hg, ⟨X, hs, ht, h.symm⟩, fun a ⟨Y, hs, ht, ha⟩ => ha ▸ hf.net_sink_le hs ht⟩

/-- No coalition has a negative worth in a flow game. -/
theorem worth_game_nonneg (S : Finset N) : 0 ≤ P.game.worth S := by
  obtain ⟨X, -, -, h⟩ := (P.isGreatest_worth_game_and_isLeast S).2.1
  exact h ▸ Finset.sum_nonneg fun e _ => P.capacityOf_nonneg S e

/-- **Flow games are totally balanced.** In the core, the players can be paid for the edges that
they own in a minimal cut.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.75. -/
theorem isTotallyBalanced_game : P.game.IsTotallyBalanced := by
  -- Each cut gives an additive game.
  let a (X : Finset V) (i : N) : ℝ := ∑ e ∈ P.cutEdges X with P.owner e = i, P.capacity e
  have ha (X : Finset V) (S : Finset N) :
      ∑ i ∈ S, a X i = ∑ e ∈ P.cutEdges X, P.capacityOf S e := by
    simp only [a, capacityOf, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_ite_eq _ _ _
  refine .of_isLeast (A := {b | ∃ X, P.source ∈ X ∧ P.sink ∉ X ∧ a X = b}) fun S => ?_
  convert (P.isGreatest_worth_game_and_isLeast S).2 using 1
  ext b
  constructor
  · rintro ⟨_, ⟨X, hs, ht, rfl⟩, h⟩
    exact ⟨X, hs, ht, (ha X S).symm.trans h⟩
  · rintro ⟨X, hs, ht, h⟩
    exact ⟨_, ⟨X, hs, ht, rfl⟩, (ha X S).trans h⟩

end FlowProblem

namespace CoalitionalGame

variable {N : Type*} [DecidableEq N] {G : CoalitionalGame N ℝ}

/-- A chain of `k + 1` vertices. The step `j` has one edge for each player `i`, with the capacity
`a j i`. -/
private def chain (k : ℕ) (a : Fin (k + 1) → N → ℝ) (ha : ∀ j, 0 ≤ a j) :
    FlowProblem N (Fin (k + 2)) (Fin (k + 1) × N) where
  src e := e.1.castSucc
  tgt e := e.1.succ
  source := 0
  sink := Fin.last (k + 1)
  source_ne_sink := Fin.last_pos.ne
  capacity e := a e.1 e.2
  capacity_nonneg e := ha e.1 e.2
  owner e := e.2

/-- **Theorem of Kalai and Zemel.** The flow games are exactly the totally balanced games in which
no player has a negative worth.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.69. The source does not
mention negative worths, which are not possible in a flow game. -/
theorem isTotallyBalanced_and_nonneg_iff_exists_flowProblem [Fintype N] :
    (G.IsTotallyBalanced ∧ ∀ i, 0 ≤ G.worth {i}) ↔
      ∃ (k : ℕ) (P : FlowProblem N (Fin (k + 2)) (Fin (k + 1) × N)), P.game = G := by
  constructor
  swap
  · rintro ⟨k, P, rfl⟩
    exact ⟨P.isTotallyBalanced_game, fun i => P.worth_game_nonneg _⟩
  rintro ⟨h, hG⟩
  obtain ⟨A, hA⟩ := isTotallyBalanced_iff_exists_isLeast.1 h
  have hcard : 0 < A.card := Finset.card_pos.2 (let ⟨⟨a, ha, _⟩, _⟩ := hA ∅; ⟨a, ha⟩)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hcard.ne'
  -- Negative numbers are not needed in the additive games.
  let a (j : Fin (k + 1)) (i : N) : ℝ := max (((A.equivFinOfCardEq hk).symm j : N → ℝ) i) 0
  have hle (j : Fin (k + 1)) (S : Finset N) : G.worth S ≤ ∑ i ∈ S, a j i :=
    ((hA S).2 ⟨_, ((A.equivFinOfCardEq hk).symm j).2, rfl⟩).trans
      (Finset.sum_le_sum fun i _ => le_max_left _ _)
  have heq (S : Finset N) : ∃ j, ∑ i ∈ S, a j i = G.worth S := by
    obtain ⟨⟨b, hb, hbS⟩, -⟩ := hA S
    refine ⟨A.equivFinOfCardEq hk ⟨b, hb⟩, hbS ▸ Finset.sum_congr rfl fun i _ => ?_⟩
    have hi : 0 ≤ b i := (hG i).trans (by simpa using (hA {i}).2 ⟨b, hb, rfl⟩)
    simp [a, hi]
  let P := chain k a fun j i => le_max_right _ _
  -- The edges of step `j` leave the cut that consists of the vertices up to `j`.
  have hcut (S : Finset N) (j : Fin (k + 1)) (X : Finset (Fin (k + 2))) (hj : j.castSucc ∈ X)
      (hj' : j.succ ∉ X) : ∑ i ∈ S, a j i ≤ ∑ e ∈ P.cutEdges X, P.capacityOf S e := by
    calc ∑ i ∈ S, a j i = ∑ e ∈ ({j} ×ˢ Finset.univ : Finset (Fin (k + 1) × N)),
          P.capacityOf S e := by
          simp [FlowProblem.capacityOf, P, chain]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ =>
          P.capacityOf_nonneg S e
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at he
    simp [FlowNetwork.cutEdges, P, chain, he, hj, hj']
  refine ⟨k, P, ext fun S => (P.isGreatest_worth_game_and_isLeast S).2.unique ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := heq S
    refine ⟨Finset.univ.filter fun v => v ≤ j.castSucc, by simp [P, chain], ?_, ?_⟩
    · simp [P, chain]
    · rw [← hj]
      have : P.cutEdges (Finset.univ.filter fun v => v ≤ j.castSucc) = {j} ×ˢ Finset.univ := by
        ext e
        simp only [FlowNetwork.cutEdges, P, chain, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, Finset.mem_singleton, and_true, Fin.le_def, Fin.ext_iff,
          Fin.val_castSucc, Fin.val_succ]
        omega
      rw [this]
      simp [FlowProblem.capacityOf, P, chain]
  · rintro _ ⟨X, hs, ht, rfl⟩
    -- Somewhere the chain leaves the cut.
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin (k + 1), j.castSucc ∈ X ∧ j.succ ∉ X := by
      by_contra! hX
      exact ht (Fin.induction (motive := (· ∈ X)) hs hX (Fin.last (k + 1)))
    exact (hle j S).trans (hcut S j X hj hj')

end CoalitionalGame

end

end GameTheoryLib
