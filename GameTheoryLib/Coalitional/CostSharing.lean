module

public import GameTheoryLib.Coalitional.Dual
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Sym.Card

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sharing the cost of common facilities

A network has several parts, such as the segments of a runway or the roads of a region. Each part
has a cost and a set of users. A coalition has to pay for all parts that some member uses.

With the Shapley value, the users of each part share its cost equally. No coalition then pays more
than its own cost.

Two cases are treated. A plane uses the first segments of a runway, up to the length that it needs.
A person in a region without cycles uses the roads on the way to the town.

## References

* `[MSZ20]`, Exercises 19.18, 19.19 and 19.30
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N E K : Type*} [Fintype E] [DecidableEq N]

/-- A coalition pays for all parts that some member uses. The part `e` has the cost `cost e` and the
users `users e`. -/
@[expose]
def costGame [AddCommMonoid K] (cost : E → K) (users : E → Finset N) : CoalitionalGame N K where
  worth S := ∑ e with (users e ∩ S).Nonempty, cost e
  worth_empty := by simp

/-- The cost of a coalition. -/
theorem costGame_worth [AddCommMonoid K] (cost : E → K) (users : E → Finset N) (S : Finset N) :
    (costGame cost users).worth S = ∑ e with (users e ∩ S).Nonempty, cost e := rfl

variable [Fintype N]

/-- In the dual game, a coalition is worth the cost of the parts that nobody else uses. -/
theorem dual_costGame_worth [AddCommGroup K] (cost : E → K) (users : E → Finset N)
    (S : Finset N) :
    (costGame cost users).dual.worth S =
      ∑ e with (users e).Nonempty ∧ users e ⊆ S, cost e := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun e => (users e).Nonempty ∧ users e ⊆ S)
      (Finset.univ.filter fun e => (users e ∩ Sᶜ).Nonempty) := by
    refine Finset.disjoint_filter.2 fun e _ h h' => ?_
    obtain ⟨i, hi⟩ := h'
    exact Finset.mem_compl.1 (Finset.mem_inter.1 hi).2 (h.2 (Finset.mem_inter.1 hi).1)
  rw [dual_worth, costGame_worth, costGame_worth, sub_eq_iff_eq_add, ← Finset.sum_union hdisj]
  refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.inter_univ]
  refine ⟨fun h => ?_, fun h => h.elim And.left fun h => h.mono Finset.inter_subset_left⟩
  by_cases hS : users e ⊆ S
  · exact .inl ⟨h, hS⟩
  · obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 hS
    exact .inr ⟨i, Finset.mem_inter.2 ⟨hi, Finset.mem_compl.2 hiS⟩⟩

/-- **Equal shares for each part.** With the Shapley value, the users of each part share its cost
equally.

Reference: `[MSZ20]`, Exercises 19.18 and 19.19. -/
theorem shapleyValue_costGame [Field K] [CharZero K] (cost : E → K) (users : E → Finset N) (i : N) :
    (costGame cost users).shapleyValue i = ∑ e with i ∈ users e, cost e / (users e).card := by
  rw [← shapleyValue_dual, shapleyValue, shapleyValueOn_eq_sum_dividend,
    ← eq_dividend (G := (costGame cost users).dual)
      (d := fun T => ∑ e with (users e).Nonempty ∧ users e = T, cost e) fun S => ?_]
  · have key (T : Finset N) : (∑ e with (users e).Nonempty ∧ users e = T, cost e) / T.card =
        ∑ e, if (users e).Nonempty ∧ users e = T then cost e / (users e).card else 0 := by
      rw [Finset.sum_div, Finset.sum_filter]
      exact Finset.sum_congr rfl fun e _ => ite_congr rfl (fun h => by rw [h.2]) fun _ => rfl
    simp only [key]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hi : i ∈ users e
    · rw [Finset.sum_eq_single (users e) (fun T _ hT => ite_eq_right fun h => hT h.2.symm)
        fun h => absurd (by simp [hi]) h, ite_eq_left ⟨⟨i, hi⟩, rfl⟩, ite_eq_left hi]
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun T hT => ite_eq_right fun h => hi ?_
      exact h.2 ▸ (Finset.mem_filter.1 hT).2
  · rw [dual_costGame_worth]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_powerset]

section Order

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {cost : E → K} {users : E → Finset N}

/-- If no cost is negative, then the dual game is convex. So a player adds less to the cost of a
larger coalition.

Reference: `[MSZ20]`, Exercise 19.30, for a runway. -/
theorem isConvex_dual_costGame (hcost : 0 ≤ cost) : (costGame cost users).dual.IsConvex := by
  refine isConvex_dual_iff.2 fun S T => ?_
  simp only [costGame_worth, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have he := hcost e
  have h₁ : (users e ∩ (S ∪ T)).Nonempty ↔ (users e ∩ S).Nonempty ∨ (users e ∩ T).Nonempty := by
    rw [Finset.inter_union_distrib_left, Finset.union_nonempty]
  have h₂ : (users e ∩ (S ∩ T)).Nonempty → (users e ∩ S).Nonempty ∧ (users e ∩ T).Nonempty :=
    fun h => ⟨h.mono (Finset.inter_subset_inter_left Finset.inter_subset_left),
      h.mono (Finset.inter_subset_inter_left Finset.inter_subset_right)⟩
  simp only [Pi.zero_apply] at he
  split_ifs <;> simp_all

/-- **No coalition pays more than its own cost** if the costs are shared by the Shapley value. -/
theorem sum_shapleyValue_costGame_le (hcost : 0 ≤ cost) (S : Finset N) :
    ∑ i ∈ S, (costGame cost users).shapleyValue i ≤ (costGame cost users).worth S := by
  have := (isConvex_dual_costGame (users := users) hcost).shapleyValue_mem_core
  rw [shapleyValue_dual] at this
  exact (mem_core_dual_iff.1 this).2 S

end Order

/-! ### Runways -/

omit [Fintype N] in
/-- A plane `i` uses all segments of a runway up to the segment `last i`. A coalition then pays for
the shortest runway that is long enough for all its planes.

Reference: `[MSZ20]`, Exercise 19.18. -/
theorem costGame_runway_worth [LinearOrder E] [Fintype N] [AddCommMonoid K] (cost : E → K)
    (last : N → E) {S : Finset N} (hS : S.Nonempty) :
    (costGame cost fun e => {i | e ≤ last i}).worth S = ∑ e with e ≤ S.sup' hS last, cost e := by
  rw [costGame_worth]
  refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.le_sup'_iff]
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi, h⟩ => ⟨i, by simp [hi, h]⟩⟩
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨i, hi.2, hi.1⟩

/-! ### Roads -/

variable {V : Type*} {T : SimpleGraph V}

open Classical in
/-- The people who cannot reach the town without the road `e`. Person `i` lives at `home i`. -/
@[expose]
noncomputable def roadUsers (T : SimpleGraph V) (town : V) (home : N → V) (e : Sym2 V) :
    Finset N :=
  {i | ¬ (T.deleteEdges {e}).Reachable (home i) town}

omit [DecidableEq N] in
/-- In a region without cycles, all roads on the way to the town are necessary. -/
theorem mem_roadUsers_iff (hT : T.IsAcyclic) {town : V} {home : N → V} {i : N}
    {p : T.Walk (home i) town} (hp : p.IsPath) (e : Sym2 V) :
    i ∈ roadUsers T town home e ↔ e ∈ p.edges := by
  classical
  simp only [roadUsers, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => by_contra fun he => h ⟨p.toDeleteEdge e he⟩, fun he ⟨q⟩ => ?_⟩
  have hle := T.deleteEdges_le {e}
  have hq := congrArg (fun r : T.Path _ _ => r.1.edges)
    ((hT.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨_, q.toPath.2.mapLe hle⟩)
  have he' : e ∈ (q.toPath.1.mapLe hle).edges := hq ▸ he
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he'
  exact (SimpleGraph.edgeSet_deleteEdges _ ▸ q.toPath.1.edges_subset_edgeSet he').2 rfl

/-- In a region without cycles, every person pays an equal share of each road on the way to the
town.

Reference: `[MSZ20]`, Exercise 19.19. -/
theorem shapleyValue_costGame_road [Fintype V] [Field K] [CharZero K] [DecidableEq V]
    (hT : T.IsAcyclic) {town : V} {home : N → V} {i : N} {p : T.Walk (home i) town}
    (hp : p.IsPath) (cost : Sym2 V → K) :
    (costGame cost (roadUsers T town home)).shapleyValue i =
      ∑ e ∈ p.edges.toFinset, cost e / (roadUsers T town home e).card := by
  rw [shapleyValue_costGame]
  refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    mem_roadUsers_iff hT hp]

/-- **Roads without cycles.** The cost of a coalition is the least cost of roads that connect the
homes of all members to the town.

Reference: `[MSZ20]`, Exercise 19.19. -/
theorem isLeast_costGame_road [Fintype V] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (hT : T.IsTree) (town : V) (home : N → V) {cost : Sym2 V → K}
    (hcost : 0 ≤ cost) (S : Finset N) :
    IsLeast ((fun F : Finset (Sym2 V) => ∑ e ∈ F, cost e) ''
        {F | (F : Set (Sym2 V)) ⊆ T.edgeSet ∧ ∀ i ∈ S,
          (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable (home i) town})
      ((costGame cost (roadUsers T town home)).worth S) := by
  classical
  refine ⟨⟨_, ⟨fun e he => ?_, fun i hi => ?_⟩, rfl⟩, ?_⟩
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    obtain ⟨i, hi⟩ := he
    obtain ⟨p, hp⟩ := (hT.connected.preconnected (home i) town).exists_isPath
    exact p.edges_subset_edgeSet
      ((mem_roadUsers_iff hT.isAcyclic hp e).1 (Finset.mem_inter.1 hi).1)
  · obtain ⟨p, hp⟩ := (hT.connected.preconnected (home i) town).exists_isPath
    refine ⟨p.transfer _ fun e he => ?_⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨?_, T.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨i, Finset.mem_inter.2 ⟨(mem_roadUsers_iff hT.isAcyclic hp e).2 he, hi⟩⟩
  · rintro _ ⟨F, ⟨hF, hFS⟩, rfl⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => hcost e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, hi⟩ := he
    obtain ⟨hi, hiS⟩ := Finset.mem_inter.1 hi
    by_contra heF
    simp only [roadUsers, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine hi ((hFS i hiS).mono fun u v huv => ?_)
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hF huv.1, fun h => heF (Set.mem_singleton_iff.1 h ▸ huv.1)⟩

end

end GameTheoryLib.CoalitionalGame
