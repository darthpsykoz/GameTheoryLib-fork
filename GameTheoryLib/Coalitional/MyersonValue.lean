module

public import GameTheoryLib.Coalitional.CoalitionStructure
public import GameTheoryLib.Coalitional.ShapleyConsistency
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The Myerson value

The players are connected by the links of a graph. Players can only work together if they can reach
each other. So each coalition splits into groups that are connected by links between its members,
and it is worth the sum of the worths of these groups. The Myerson value is the Shapley value of
this game.

It has two properties. Each connected group of all players shares its own worth. If two players add
a link between them, then both gain or lose the same amount. No other rule has both properties. If
disjoint coalitions gain by joining, then a new link never hurts its two players.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N K : Type*}

section Defs

/-- The links of the graph `g` between members of the coalition `S`. -/
@[expose]
def linksWithin (g : SimpleGraph N) (S : Finset N) : SimpleGraph N where
  Adj i j := g.Adj i j ∧ i ∈ S ∧ j ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun i h => g.loopless.irrefl i h.1⟩

variable [Fintype N]

open Classical in
/-- The players whom player `i` can reach with the links between members of `S`. -/
@[expose]
noncomputable def groupIn (g : SimpleGraph N) (S : Finset N) (i : N) : Finset N :=
  {j | (linksWithin g S).Reachable i j}

open Classical in
/-- The game for the graph `g`. A coalition splits into the groups that are connected by links
between its members. It is worth the sum of the worths of these groups.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 15. -/
@[expose]
noncomputable def graphGame [AddCommMonoid K] (G : CoalitionalGame N K) (g : SimpleGraph N) :
    CoalitionalGame N K where
  worth S := ∑ C ∈ S.image (groupIn g S), G.worth C
  worth_empty := by simp

/-- The **Myerson value** for the graph `g` is the Shapley value of the game for this graph.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 15. -/
@[expose]
noncomputable def myersonValue [DecidableEq N] [Field K] (G : CoalitionalGame N K)
    (g : SimpleGraph N) : N → K :=
  (G.graphGame g).shapleyValue

open Classical in
/-- A rule `φ` gives payoffs for every graph between the players. It is a fair allocation rule if
each connected group shares its own worth, and if a new link gives the same gain or loss to both of
its players.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), before Theorem 15. -/
structure IsFairAllocation [Field K] (G : CoalitionalGame N K) (φ : SimpleGraph N → N → K) :
    Prop where
  /-- Each connected group shares its own worth. -/
  sum_eq : ∀ (g : SimpleGraph N) (i : N),
    ∑ j with g.Reachable i j, φ g j = G.worth {j | g.Reachable i j}
  /-- A new link gives the same gain or loss to both players. -/
  sub_eq : ∀ (g : SimpleGraph N) (i j : N), i ≠ j →
    φ (g ⊔ SimpleGraph.edge i j) i - φ g i = φ (g ⊔ SimpleGraph.edge i j) j - φ g j

end Defs

variable [Fintype N] {g h : SimpleGraph N} {S T : Finset N} {i j : N}

omit [Fintype N] in
/-- A player who can be reached from a member is a member. -/
private theorem mem_of_reachable (hr : (linksWithin g S).Reachable i j) (hi : i ∈ S) : j ∈ S := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hi
  | tail _ h _ => exact h.2.2

private theorem mem_groupIn : j ∈ groupIn g S i ↔ (linksWithin g S).Reachable i j := by
  simp [groupIn]

private theorem self_mem_groupIn : i ∈ groupIn g S i := mem_groupIn.2 (SimpleGraph.Reachable.refl i)

private theorem groupIn_subset (hi : i ∈ S) : groupIn g S i ⊆ S := fun _ hj =>
  mem_of_reachable (mem_groupIn.1 hj) hi

/-- If no link leaves the part `S` of a coalition `T`, then the groups of its members are the same
in both coalitions. -/
private theorem groupIn_eq (hST : S ⊆ T) (hlink : ∀ j ∈ S, ∀ k ∈ T, g.Adj j k → k ∈ S)
    (hi : i ∈ S) :
    groupIn g T i = groupIn g S i := by
  ext k
  rw [mem_groupIn, mem_groupIn]
  constructor
  · intro hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have : (linksWithin g S).Reachable i k ∧ k ∈ S := by
      induction hr with
      | refl => exact ⟨SimpleGraph.Reachable.refl i, hi⟩
      | tail _ h ih =>
        have hk := hlink _ ih.2 _ h.2.2 h.1
        exact ⟨ih.1.trans (SimpleGraph.Adj.reachable ⟨h.1, ih.2, hk⟩), hk⟩
    exact this.1
  · exact SimpleGraph.Reachable.mono fun _ _ h => ⟨h.1, hST h.2.1, hST h.2.2⟩

/-- No link leads from a group to another member of the coalition. -/
private theorem mem_groupIn_of_adj {k : N} (hi : i ∈ S) (hj : j ∈ groupIn g S i) (hk : k ∈ S)
    (hjk : g.Adj j k) : k ∈ groupIn g S i :=
  mem_groupIn.2 ((mem_groupIn.1 hj).trans
    (SimpleGraph.Adj.reachable ⟨hjk, groupIn_subset hi hj, hk⟩))

section AddCommMonoid

variable [AddCommMonoid K] (G : CoalitionalGame N K)

private theorem graphGame_worth [DecidableEq N] (S : Finset N) :
    (G.graphGame g).worth S = ∑ C ∈ S.image (groupIn g S), G.worth C := by
  simp only [graphGame]
  congr!

/-- If there are no links between two disjoint coalitions, then they add nothing to each other. -/
theorem graphGame_worth_union [DecidableEq N] (hST : Disjoint S T)
    (hlink : ∀ i ∈ S, ∀ j ∈ T, ¬ g.Adj i j) :
    (G.graphGame g).worth (S ∪ T) = (G.graphGame g).worth S + (G.graphGame g).worth T := by
  have hS (i : N) (hi : i ∈ S) : groupIn g (S ∪ T) i = groupIn g S i :=
    groupIn_eq Finset.subset_union_left (fun j hj k hk hjk =>
      (Finset.mem_union.1 hk).resolve_right fun hk => hlink j hj k hk hjk) hi
  have hT (i : N) (hi : i ∈ T) : groupIn g (S ∪ T) i = groupIn g T i :=
    groupIn_eq Finset.subset_union_right (fun j hj k hk hjk =>
      (Finset.mem_union.1 hk).resolve_left fun hk => hlink k hk j hj hjk.symm) hi
  rw [graphGame_worth, graphGame_worth, graphGame_worth, Finset.image_union,
    Finset.image_congr (g := groupIn g S) fun i hi => hS i hi,
    Finset.image_congr (s := T) (g := groupIn g T) fun i hi => hT i hi, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro C hC hC'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hC
  obtain ⟨j, hj, h⟩ := Finset.mem_image.1 hC'
  exact Finset.disjoint_left.1 hST hi (groupIn_subset hj
    (h.symm ▸ (self_mem_groupIn : i ∈ groupIn g S i)))

/-- A coalition whose members can reach each other with links between members keeps its worth. -/
theorem graphGame_worth_of_reachable (h : ∀ i ∈ S, ∀ j ∈ S, (linksWithin g S).Reachable i j) :
    (G.graphGame g).worth S = G.worth S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hC (j : N) (hj : j ∈ S) : groupIn g S j = S :=
    (groupIn_subset hj).antisymm fun k hk => mem_groupIn.2 (h j hj k hk)
  have : S.image (groupIn g S) = {S} := by
    ext C
    simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨j, hj, h⟩ => h ▸ hC j hj, fun h => ⟨i, hi, (hC i hi).trans h.symm⟩⟩
  rw [graphGame_worth, this, Finset.sum_singleton]

/-- A coalition is worth what one of its groups and the other members are worth. -/
private theorem graphGame_worth_eq_add [DecidableEq N] (hi : i ∈ S) : (G.graphGame g).worth S =
    G.worth (groupIn g S i) + (G.graphGame g).worth (S \ groupIn g S i) := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset (groupIn_subset (g := g) hi)]
  rw [graphGame_worth_union G Finset.disjoint_sdiff fun j hj k hk hjk =>
    (Finset.mem_sdiff.1 hk).2 (mem_groupIn_of_adj hi hj (Finset.mem_sdiff.1 hk).1 hjk),
    graphGame_worth_of_reachable]
  intro j hj k hk
  have h := groupIn_eq (groupIn_subset hi) (fun _ hj _ hk => mem_groupIn_of_adj hi hj hk) hj
  exact mem_groupIn.1 (h ▸ mem_groupIn.2 ((mem_groupIn.1 hj).symm.trans (mem_groupIn.1 hk)))

/-- A new link does not matter for coalitions without one of its players. -/
theorem graphGame_worth_sup_edge (hij : i ∉ S ∨ j ∉ S) :
    (G.graphGame (g ⊔ SimpleGraph.edge i j)).worth S = (G.graphGame g).worth S := by
  have h : linksWithin (g ⊔ SimpleGraph.edge i j) S = linksWithin g S := by
    ext a b
    simp only [linksWithin, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro ⟨h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩, ha, hb⟩
      · exact ⟨h, ha, hb⟩
      · exact (hij.elim (· ha) (· hb)).elim
      · exact (hij.elim (· hb) (· ha)).elim
    · exact fun h => ⟨Or.inl h.1, h.2⟩
  classical
  have h' : groupIn (g ⊔ SimpleGraph.edge i j) S = groupIn g S := by
    ext a b
    rw [mem_groupIn, mem_groupIn, h]
  rw [graphGame_worth, graphGame_worth, h']

end AddCommMonoid

section Field

variable [DecidableEq N] [Field K] [CharZero K] (G : CoalitionalGame N K)

/-- If no link leaves a coalition, then the payoffs of its members only depend on the game inside of
the coalition. -/
theorem myersonValue_eq_shapleyValueOn (hC : ∀ j ∈ S, ∀ k, g.Adj j k → k ∈ S) (hi : i ∈ S) :
    G.myersonValue g i = (G.graphGame g).shapleyValueOn S i := by
  rw [← shapleyValue_restrict, myersonValue]
  have hsplit (T : Finset N) : (G.graphGame g).worth T =
      (G.graphGame g).worth (T ∩ S) + (G.graphGame g).worth (T \ S) := by
    conv_lhs => rw [← Finset.sdiff_union_inter T S, Finset.union_comm]
    exact graphGame_worth_union G (Finset.disjoint_sdiff_inter T S).symm fun j hj k hk hjk =>
      (Finset.mem_sdiff.1 hk).2 (hC j (Finset.mem_inter.1 hj).2 k hjk)
  refine shapleyValueOn_congr fun T _ _ _ => ?_
  rw [hsplit (insert i T), hsplit T, Finset.insert_sdiff_of_mem _ hi, add_sub_add_right_eq_sub]
  rfl

/-- If no link leaves a coalition, and all members are connected with each other, then each member
receives the Shapley value of the subgame. For example, the groups can be a partition of the
players.

Reference: Winter, *The Shapley Value* (2002), §7, where this is the value of Aumann and Drèze. -/
theorem myersonValue_eq_shapleyValueOn_of_complete (hC : ∀ j ∈ S, ∀ k, g.Adj j k → k ∈ S)
    (hS : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → g.Adj j k) (hi : i ∈ S) :
    G.myersonValue g i = G.shapleyValueOn S i := by
  have h (T : Finset N) (hT : T ⊆ S) : (G.graphGame g).worth T = G.worth T := by
    refine G.graphGame_worth_of_reachable fun j hj k hk => ?_
    rcases eq_or_ne j k with rfl | hjk
    · exact SimpleGraph.Reachable.refl j
    · exact SimpleGraph.Adj.reachable ⟨hS j (hT hj) k (hT hk) hjk, hj, hk⟩
  rw [G.myersonValue_eq_shapleyValueOn hC hi]
  exact shapleyValueOn_congr fun T hT _ hT' => by rw [h _ hT, h _ hT']

/-- If all players are connected with each other, then the Myerson value is the Shapley value. -/
theorem myersonValue_top : G.myersonValue ⊤ = G.shapleyValue := funext fun i =>
  G.myersonValue_eq_shapleyValueOn_of_complete (S := Finset.univ) (fun _ _ k _ => Finset.mem_univ k)
    (fun _ _ _ _ h => h) (Finset.mem_univ i)

open Classical in
/-- The members of each connected group share the worth of their group. -/
theorem sum_myersonValue (g : SimpleGraph N) (i : N) :
    ∑ j with g.Reachable i j, G.myersonValue g j = G.worth {j | g.Reachable i j} := by
  let S : Finset N := {j | g.Reachable i j}
  have hmem (j : N) : j ∈ S ↔ g.Reachable i j := by simp [S]
  have hC (j : N) (hj : j ∈ S) (k : N) (hjk : g.Adj j k) : k ∈ S :=
    (hmem k).2 (((hmem j).1 hj).trans hjk.reachable)
  have hsum : ∑ j ∈ S, G.myersonValue g j = ∑ j ∈ S, (G.graphGame g).shapleyValueOn S j :=
    Finset.sum_congr rfl fun j hj => G.myersonValue_eq_shapleyValueOn hC hj
  change ∑ j ∈ S, G.myersonValue g j = G.worth S
  rw [hsum, sum_shapleyValueOn]
  refine G.graphGame_worth_of_reachable fun j hj k hk => ?_
  have huniv : linksWithin g Finset.univ = g := by
    ext a b
    simp [linksWithin]
  have h := groupIn_eq (Finset.subset_univ S) (fun j hj k _ => hC j hj k) hj
  refine mem_groupIn.1 (h ▸ mem_groupIn.2 ?_)
  rw [huniv]
  exact ((hmem j).1 hj).symm.trans ((hmem k).1 hk)

/-- A new link gives the same gain or loss to both of its players. -/
theorem myersonValue_sub_eq (g : SimpleGraph N) (hij : i ≠ j) :
    G.myersonValue (g ⊔ SimpleGraph.edge i j) i - G.myersonValue g i =
      G.myersonValue (g ⊔ SimpleGraph.edge i j) j - G.myersonValue g j := by
  -- The players of the link are interchangeable in the difference of the two games.
  have hsym : (G.graphGame (g ⊔ SimpleGraph.edge i j) - G.graphGame g).AreInterchangeable i j :=
    fun S hi hj => by
      have hj' : j ∉ insert i S := by simp [hij.symm, hj]
      have hi' : i ∉ insert j S := by simp [hij, hi]
      rw [worth_sub, worth_sub, graphGame_worth_sup_edge G (Or.inr hj'),
        graphGame_worth_sup_edge G (Or.inl hi'), sub_self, sub_self]
  have h := satisfiesShapleyAxioms_shapleyValue (N := N) (K := K)
  have hadd := h.map_add (G.graphGame (g ⊔ SimpleGraph.edge i j) - G.graphGame g) (G.graphGame g)
  rw [sub_add_cancel] at hadd
  have hval := h.eq_of_areInterchangeable _ i j hsym
  simp only [myersonValue, hadd, Pi.add_apply, add_sub_cancel_right]
  exact hval

omit [DecidableEq N] in
/-- Two fair allocation rules are equal. -/
theorem IsFairAllocation.unique {G : CoalitionalGame N K} {φ ψ : SimpleGraph N → N → K}
    (hφ : G.IsFairAllocation φ) (hψ : G.IsFairAllocation ψ) : φ = ψ := by
  classical
  ext g : 1
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    -- The difference of the two rules is constant on every connected group.
    have hadj (a b : N) (hab : g.Adj a b) : φ g a - ψ g a = φ g b - ψ g b := by
      have hg : g.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge a b = g := by
        ext c d
        simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
          · exact h.1
          · exact hab
          · exact hab.symm
        · intro h
          by_cases hcd : c = a ∧ d = b ∨ c = b ∧ d = a
          · exact Or.inr ⟨by tauto, h.ne⟩
          · exact Or.inl ⟨h, hcd⟩
      have hlt : g.deleteEdges {s(a, b)} < g := by
        refine lt_of_le_of_ne (SimpleGraph.deleteEdges_le _) fun h => ?_
        have h' := hab
        rw [← h, SimpleGraph.deleteEdges_adj] at h'
        exact h'.2 rfl
      have h₁ := hφ.sub_eq (g.deleteEdges {s(a, b)}) a b hab.ne
      have h₂ := hψ.sub_eq (g.deleteEdges {s(a, b)}) a b hab.ne
      rw [hg, ih _ hlt] at h₁
      rw [hg] at h₂
      linear_combination h₁ - h₂
    have hreach (a b : N) (hab : g.Reachable a b) : φ g a - ψ g a = φ g b - ψ g b := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hab
      induction hab with
      | refl => rfl
      | tail _ h ih => exact ih.trans (hadj _ _ h)
    ext a
    have hsum : ∑ b with g.Reachable a b, (φ g b - ψ g b) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      convert (hφ.sum_eq g a).trans (hψ.sum_eq g a).symm
    rw [Finset.sum_congr rfl fun b hb => (hreach a b (Finset.mem_filter.1 hb).2).symm,
      Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ({b | g.Reachable a b} : Finset N).card ≠ 0 :=
      (Finset.card_pos.2 ⟨a, by simp⟩).ne'
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left (Nat.cast_ne_zero.2 hcard))

/-- **Myerson's theorem.** The Myerson value is the only fair allocation rule.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 15. -/
theorem isFairAllocation_iff {φ : SimpleGraph N → N → K} :
    G.IsFairAllocation φ ↔ φ = G.myersonValue := by
  have h : G.IsFairAllocation G.myersonValue :=
    ⟨G.sum_myersonValue, fun g _ _ hij => G.myersonValue_sub_eq g hij⟩
  exact ⟨fun hφ => hφ.unique h, fun hφ => hφ ▸ h⟩

end Field

section Superadditive

variable [DecidableEq N] {G : CoalitionalGame N ℝ}

/-- In a superadditive game, a coalition is worth at least as much as with a restriction to the
links. -/
theorem IsSuperadditive.graphGame_worth_le (hG : G.IsSuperadditive) (g : SimpleGraph N)
    (S : Finset N) : (G.graphGame g).worth S ≤ G.worth S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    rw [graphGame_worth_eq_add G hi]
    have h := ih (S \ groupIn g S i)
      (Finset.sdiff_ssubset (groupIn_subset hi) ⟨i, self_mem_groupIn⟩)
    have h' := hG _ _ (Finset.disjoint_sdiff (s := groupIn g S i) (t := S))
    rw [Finset.union_sdiff_of_subset (groupIn_subset hi)] at h'
    linarith

/-- In a superadditive game, more links never reduce the worth of a coalition. -/
theorem IsSuperadditive.graphGame_worth_mono (hG : G.IsSuperadditive) (hgh : g ≤ h)
    (S : Finset N) : (G.graphGame g).worth S ≤ (G.graphGame h).worth S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    rw [graphGame_worth_eq_add G hi (g := h)]
    have h₁ := ih (S \ groupIn h S i)
      (Finset.sdiff_ssubset (groupIn_subset hi) ⟨i, self_mem_groupIn⟩)
    have h₂ := hG.graphGame_worth_le g (groupIn h S i)
    have h₃ := graphGame_worth_union (g := g) G
      (Finset.disjoint_sdiff (s := groupIn h S i) (t := S)) fun j hj k hk hjk =>
        (Finset.mem_sdiff.1 hk).2 (mem_groupIn_of_adj hi hj (Finset.mem_sdiff.1 hk).1 (hgh hjk))
    rw [Finset.union_sdiff_of_subset (groupIn_subset hi)] at h₃
    linarith

/-- In a superadditive game, two players never lose by adding a link between them. -/
theorem IsSuperadditive.myersonValue_le_sup_edge (hG : G.IsSuperadditive) (g : SimpleGraph N)
    (i j : N) : G.myersonValue g i ≤ G.myersonValue (g ⊔ SimpleGraph.edge i j) i := by
  refine isMonotoneInMarginals_shapleyValue _ _ i fun S hS => ?_
  rw [graphGame_worth_sup_edge G (Or.inl hS)]
  exact sub_le_sub_right (hG.graphGame_worth_mono le_sup_left _) _

end Superadditive

end

end GameTheoryLib.CoalitionalGame
