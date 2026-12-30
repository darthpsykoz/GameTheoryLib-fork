module

public import GameTheoryLib.Coalitional.Convex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Coalition structures

If not all players work together, they form a coalition structure, which is a partition of the
players. Every coalition of it shares its own worth. The core for a coalition structure contains the
payoff vectors to which no coalition can object, even if it is not part of the structure.

The superadditive cover of a game assigns to each coalition what its members can get if they
split into groups in the best way. A coalition structure has a nonempty core if and only if it is
one of the best ways to split all players and the core of the superadditive cover is not empty.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [DecidableEq N]

/-- A game is superadditive if disjoint coalitions gain by joining.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 17.8. -/
@[expose]
def IsSuperadditive (G : CoalitionalGame N ℝ) : Prop :=
  ∀ S T, Disjoint S T → G.worth S + G.worth T ≤ G.worth (S ∪ T)

/-- The **superadditive cover**: the members of a coalition split into groups such that the sum of
the worths of the groups is as large as possible.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.78. -/
@[expose]
def superadditiveCover (G : CoalitionalGame N ℝ) : CoalitionalGame N ℝ where
  worth S := Finset.univ.sup' Finset.univ_nonempty
    fun P : Finpartition S => ∑ T ∈ P.parts, G.worth T
  worth_empty := le_antisymm
    (Finset.sup'_le _ _ fun P _ => by
      rw [Subsingleton.elim (α := Finpartition (⊥ : Finset N)) P (Finpartition.empty _)]
      simp)
    ((show 0 ≤ ∑ T ∈ (Finpartition.empty (Finset N)).parts, G.worth T by simp).trans
      (Finset.le_sup' (fun P : Finpartition (∅ : Finset N) => ∑ T ∈ P.parts, G.worth T)
        (Finset.mem_univ (Finpartition.empty (Finset N)))))

variable {G H : CoalitionalGame N ℝ}

/-- Every convex game is superadditive. -/
theorem IsConvex.isSuperadditive (h : G.IsConvex) : G.IsSuperadditive :=
  fun _ _ => h.worth_add_worth_le_of_disjoint

/-- Every way to split a coalition gives a lower bound. -/
theorem sum_parts_le_worth_superadditiveCover {S : Finset N} (P : Finpartition S) :
    ∑ T ∈ P.parts, G.worth T ≤ G.superadditiveCover.worth S :=
  Finset.le_sup' (fun P : Finpartition S => ∑ T ∈ P.parts, G.worth T) (Finset.mem_univ P)

/-- Some way to split a coalition is the best one. -/
theorem exists_sum_parts_eq_worth_superadditiveCover (G : CoalitionalGame N ℝ) (S : Finset N) :
    ∃ P : Finpartition S, ∑ T ∈ P.parts, G.worth T = G.superadditiveCover.worth S := by
  obtain ⟨P, -, hP⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun P : Finpartition S => ∑ T ∈ P.parts, G.worth T
  exact ⟨P, hP.symm⟩

/-- The worth of a coalition is at most its worth in the superadditive cover. -/
theorem worth_le_worth_superadditiveCover (S : Finset N) :
    G.worth S ≤ G.superadditiveCover.worth S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · simpa using sum_parts_le_worth_superadditiveCover (G := G)
      (Finpartition.indiscrete hS.ne_empty)

/-- The superadditive cover is superadditive.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.79, part 1. -/
theorem isSuperadditive_superadditiveCover : G.superadditiveCover.IsSuperadditive := by
  intro S T hST
  obtain ⟨P, hP⟩ := G.exists_sum_parts_eq_worth_superadditiveCover S
  obtain ⟨Q, hQ⟩ := G.exists_sum_parts_eq_worth_superadditiveCover T
  let a (b : Bool) : Finset N := if b then S else T
  let R (b : Bool) : Finpartition (a b) := match b with
    | true => P
    | false => Q
  have ha : (Finset.univ : Finset Bool).SupIndep a := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro b _ c _ hbc
    cases b <;> cases c <;> first | exact absurd rfl hbc | exact hST | exact hST.symm
  have hsup : (Finset.univ : Finset Bool).sup a = S ∪ T := by
    simp [a, Fintype.univ_bool]
  have h := sum_parts_le_worth_superadditiveCover (G := G) ((Finpartition.combine R ha).copy hsup)
  rw [Finpartition.copy_parts, Finpartition.sum_combine, Fintype.sum_bool] at h
  rw [← hP, ← hQ]
  exact h

/-- A superadditive game gives every coalition at least the sum of the worths of the groups into
which it splits. -/
theorem IsSuperadditive.sum_parts_le (hH : H.IsSuperadditive) {S : Finset N}
    (P : Finpartition S) : ∑ T ∈ P.parts, H.worth T ≤ H.worth S := by
  have key (A : Finset (Finset N)) (hA : A.SupIndep id) :
      ∑ T ∈ A, H.worth T ≤ H.worth (A.sup id) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert T A hT ih =>
      rw [Finset.sum_insert hT, Finset.sup_insert]
      exact (add_le_add_right (ih (hA.subset (Finset.subset_insert _ _))) _).trans
        (hH _ _ (hA (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) hT))
  exact (key P.parts P.supIndep).trans_eq (congrArg H.worth P.sup_parts)

/-- The superadditive cover is the smallest superadditive game in which no coalition is worth less.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.79, part 2. -/
theorem worth_superadditiveCover_le (hH : H.IsSuperadditive) (h : ∀ S, G.worth S ≤ H.worth S)
    (S : Finset N) : G.superadditiveCover.worth S ≤ H.worth S :=
  Finset.sup'_le Finset.univ_nonempty _ fun P _ =>
    (Finset.sum_le_sum fun T _ => h T).trans (hH.sum_parts_le P)

/-- A game is superadditive if and only if it is its own superadditive cover.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.79, part 3. -/
theorem superadditiveCover_eq_iff : G.superadditiveCover = G ↔ G.IsSuperadditive :=
  ⟨fun h => h ▸ isSuperadditive_superadditiveCover, fun h => CoalitionalGame.ext fun S =>
    (worth_superadditiveCover_le h (fun _ => le_rfl) S).antisymm
      (worth_le_worth_superadditiveCover S)⟩

variable [Fintype N]

/-- The payoff vectors that share the worth of every coalition in the structure `P` among its
members and give each player at least what they are worth alone.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 17.16. -/
@[expose]
def imputationsFor (G : CoalitionalGame N ℝ) (P : Finpartition (Finset.univ : Finset N)) :
    Set (N → ℝ) :=
  {x | (∀ B ∈ P.parts, ∑ i ∈ B, x i = G.worth B) ∧ ∀ i, G.worth {i} ≤ x i}

/-- The payoff vectors that share the worth of every coalition in the structure `P` among its
members and give every coalition at least its worth.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.77. -/
@[expose]
def coreFor (G : CoalitionalGame N ℝ) (P : Finpartition (Finset.univ : Finset N)) :
    Set (N → ℝ) :=
  {x | (∀ B ∈ P.parts, ∑ i ∈ B, x i = G.worth B) ∧ ∀ S, G.worth S ≤ ∑ i ∈ S, x i}

variable {P : Finpartition (Finset.univ : Finset N)} {x : N → ℝ}

theorem coreFor_subset_imputationsFor : G.coreFor P ⊆ G.imputationsFor P :=
  fun x hx => ⟨hx.1, fun i => by simpa using hx.2 {i}⟩

private theorem sum_top_iff : (∀ B ∈ (⊤ : Finpartition (Finset.univ : Finset N)).parts,
    ∑ i ∈ B, x i = G.worth B) ↔ ∑ i, x i = G.worth Finset.univ := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty N with hN | ⟨⟨i⟩⟩
    · simp [Finset.univ_eq_empty]
    · obtain ⟨B, hB, -⟩ :=
        (⊤ : Finpartition (Finset.univ : Finset N)).exists_mem (Finset.mem_univ i)
      have := Finset.mem_singleton.1 (Finpartition.parts_top_subset _ hB)
      exact this ▸ h B hB
  · intro h B hB
    rwa [Finset.mem_singleton.1 (Finpartition.parts_top_subset _ hB)]

/-- For the coalition of all players, these are the usual imputations. -/
theorem imputationsFor_top (G : CoalitionalGame N ℝ) : G.imputationsFor ⊤ = G.imputations :=
  Set.ext fun _ => and_congr_left fun _ => sum_top_iff

/-- For the coalition of all players, this is the usual core. -/
theorem coreFor_top (G : CoalitionalGame N ℝ) : G.coreFor ⊤ = G.core :=
  Set.ext fun _ => and_congr_left fun _ => sum_top_iff

/-- The payoffs of all players are the sum over the coalitions of a structure. -/
theorem sum_eq_sum_parts (P : Finpartition (Finset.univ : Finset N)) (x : N → ℝ) :
    ∑ i, x i = ∑ B ∈ P.parts, ∑ i ∈ B, x i := by
  conv_lhs => rw [← P.biUnion_parts]
  exact Finset.sum_biUnion P.disjoint

/-- There are imputations for a coalition structure if and only if each of its coalitions is worth
at least the sum of what its members are worth alone. -/
theorem imputationsFor_nonempty_iff :
    (G.imputationsFor P).Nonempty ↔ ∀ B ∈ P.parts, ∑ i ∈ B, G.worth {i} ≤ G.worth B := by
  constructor
  · rintro ⟨x, hx, h⟩ B hB
    exact (Finset.sum_le_sum fun i _ => h i).trans_eq (hx B hB)
  · intro h
    -- The members of each coalition share the surplus equally.
    let s (B : Finset N) : ℝ := (G.worth B - ∑ i ∈ B, G.worth {i}) / B.card
    refine ⟨fun i => G.worth {i} + s (P.part i), fun B hB => ?_, fun i => ?_⟩
    · have hB' : (B.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Finset.card_pos.2 (P.nonempty_of_mem_parts hB)).ne'
      rw [Finset.sum_add_distrib,
        Finset.sum_congr rfl fun i hi => congrArg s (P.part_eq_of_mem hB hi), Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel₀ _ hB']
      ring
    · exact le_add_of_nonneg_right (div_nonneg
        (sub_nonneg.2 (h _ (P.part_mem.2 (Finset.mem_univ i)))) (Nat.cast_nonneg _))

omit [Fintype N] in
private theorem worth_superadditiveCover_le_sum (hx : ∀ S, G.worth S ≤ ∑ i ∈ S, x i)
    (S : Finset N) : G.superadditiveCover.worth S ≤ ∑ i ∈ S, x i :=
  worth_superadditiveCover_le (H := ⟨fun S => ∑ i ∈ S, x i, Finset.sum_empty⟩)
    (fun _ _ h => (Finset.sum_union h).ge) hx S

/-- The core for a coalition structure is the part of the core of the superadditive cover that
consists of imputations for this structure.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.80. -/
theorem coreFor_eq : G.coreFor P = G.superadditiveCover.core ∩ G.imputationsFor P := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨le_antisymm ?_ (worth_superadditiveCover_le_sum hx.2 _),
      worth_superadditiveCover_le_sum hx.2⟩, coreFor_subset_imputationsFor hx⟩
    rw [sum_eq_sum_parts P, Finset.sum_congr rfl hx.1]
    exact sum_parts_le_worth_superadditiveCover P
  · rintro ⟨hx, hx'⟩
    exact ⟨hx'.1, fun S => (worth_le_worth_superadditiveCover S).trans (hx.2 S)⟩

/-- If a coalition structure is a best way to split all players, then its core is the core of the
superadditive cover.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 18.81. -/
theorem coreFor_eq_core_superadditiveCover
    (h : ∑ B ∈ P.parts, G.worth B = G.superadditiveCover.worth Finset.univ) :
    G.coreFor P = G.superadditiveCover.core := by
  rw [coreFor_eq, Set.inter_eq_left]
  intro x hx
  have hle (S : Finset N) : G.worth S ≤ ∑ i ∈ S, x i :=
    (worth_le_worth_superadditiveCover S).trans (hx.2 S)
  refine ⟨fun B hB => ?_, fun i => by simpa using hle {i}⟩
  refine ((Finset.sum_eq_sum_iff_of_le fun B _ => hle B).1 ?_ B hB).symm
  rw [h, ← hx.1, sum_eq_sum_parts P]

/-- If the core for a coalition structure is not empty, then the structure is a best way to split
all players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 18.81. -/
theorem sum_parts_eq_of_coreFor_nonempty (h : (G.coreFor P).Nonempty) :
    ∑ B ∈ P.parts, G.worth B = G.superadditiveCover.worth Finset.univ := by
  obtain ⟨x, hx⟩ := h
  rw [← (coreFor_eq.subset hx).1.1, sum_eq_sum_parts P]
  exact (Finset.sum_congr rfl hx.1).symm

end

end GameTheoryLib.CoalitionalGame
