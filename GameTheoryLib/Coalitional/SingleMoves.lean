module

public import GameTheoryLib.Coalitional.CoalitionStructure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Moves of single players between coalitions

Often only one player at a time can change the coalition. In an *individually stable* structure, no
player can join another coalition such that the player and all members of this coalition gain. Each
point in the core of a coalition structure has this property, but some games have no individually
stable structure at all.

If a player also needs the consent of the old partners, who may get a compensation, then the
structure is *stable under contracts*. Such a structure always exists
(`exists_isContractuallyStable`): take a structure for which the sum of the worths is as large as
possible. For example, a soccer team can ask for a payment when a player leaves.

Reference: Greenberg, *Coalition Structures*, in: *Handbook of Game Theory* 2 (1994), ch. 37, §5,
after Drèze and Greenberg (1980).
-/

namespace GameTheoryLib.CoalitionalGame

public section

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ}
  {P : Finpartition (univ : Finset N)} {x : N → ℝ}

/-- The coalitions of `P` share their worths, each player gets at least the own worth, and no
player can join another coalition such that all of its members and the player gain.

Reference: Greenberg, *Coalition Structures* (1994), Definition 5.1, with transferable utility. -/
@[expose] def IsIndividuallyStable (G : CoalitionalGame N ℝ) (P : Finpartition (univ : Finset N))
    (x : N → ℝ) : Prop :=
  x ∈ G.imputationsFor P ∧
    ∀ B ∈ P.parts, ∀ i ∉ B, G.worth (insert i B) ≤ ∑ j ∈ insert i B, x j

/-- Points in the core of a coalition structure are individually stable. -/
theorem isIndividuallyStable_of_mem_coreFor (hx : x ∈ G.coreFor P) :
    G.IsIndividuallyStable P x :=
  ⟨coreFor_subset_imputationsFor hx, fun _ _ _ _ => hx.2 _⟩

/-- The coalitions of `P` share their worths, and no player can move to another coalition, or stay
alone, such that the player, the new partners and the old partners all gain.

Reference: Greenberg, *Coalition Structures* (1994), §5, with transferable utility. -/
@[expose] def IsContractuallyStable (G : CoalitionalGame N ℝ)
    (P : Finpartition (univ : Finset N)) (x : N → ℝ) : Prop :=
  (∀ B ∈ P.parts, ∑ i ∈ B, x i = G.worth B) ∧
    ∀ B, B ∈ P.parts ∨ B = ∅ → ∀ i ∉ B, ¬ ∃ y : N → ℝ, (∀ j ∈ B ∪ P.part i, x j < y j) ∧
      ∑ j ∈ insert i B, y j + ∑ j ∈ (P.part i).erase i, y j ≤
        G.worth (insert i B) + G.worth ((P.part i).erase i)

/-- A structure with the largest sum of the worths is stable under contracts, for all ways to share
the worths.

Reference: Greenberg, *Coalition Structures* (1994), §5, after Drèze and Greenberg (1980). -/
theorem isContractuallyStable_of_sum_eq
    (hP : ∑ B ∈ P.parts, G.worth B = G.superadditiveCover.worth univ)
    (hx : ∀ B ∈ P.parts, ∑ i ∈ B, x i = G.worth B) : G.IsContractuallyStable P x := by
  refine ⟨hx, fun B hB i hi => ?_⟩
  rintro ⟨y, hy, hle⟩
  set S := P.part i with hS
  have hiS : i ∈ S := P.mem_part (mem_univ i)
  have hSP : S ∈ P.parts := P.part_mem.2 (mem_univ i)
  have hdisj : Disjoint B S := by
    rcases hB with hB | rfl
    · exact P.disjoint hB hSP fun h => hi (h ▸ hiS)
    · exact disjoint_empty_left S
  have hdisj' : Disjoint (insert i B) (S.erase i) :=
    disjoint_insert_left.2 ⟨notMem_erase i S, hdisj.mono_right (erase_subset i S)⟩
  have hunion : insert i B ∪ S.erase i = B ∪ S := by
    rw [insert_union, ← union_insert, insert_erase hiS]
  have hsup := G.isSuperadditive_superadditiveCover
  -- The other players keep their coalitions.
  have hrest : ∑ j ∈ (B ∪ S)ᶜ, x j ≤ G.superadditiveCover.worth (B ∪ S)ᶜ := by
    let F := P.parts.filter fun C => C ⊆ (B ∪ S)ᶜ
    have hF : F.sup id = (B ∪ S)ᶜ := by
      refine le_antisymm (Finset.sup_le fun C hC => (mem_filter.1 hC).2) fun j hj => ?_
      have hjP := P.part_mem.2 (mem_univ j)
      have hjj := P.mem_part (mem_univ j)
      simp only [mem_compl, mem_union, not_or] at hj
      have hjB : Disjoint (P.part j) B := by
        rcases hB with hB | rfl
        · exact P.disjoint hjP hB fun h => hj.1 (h ▸ hjj)
        · exact disjoint_empty_right _
      have hjS : Disjoint (P.part j) S :=
        P.disjoint hjP hSP fun (h : P.part j = S) => hj.2 (h ▸ hjj)
      have hjF : P.part j ∈ F :=
        mem_filter.2 ⟨hjP, subset_compl_iff_disjoint_right.2 (disjoint_union_right.2 ⟨hjB, hjS⟩)⟩
      exact le_sup (f := id) hjF hjj
    let Q := P.ofSubset (filter_subset _ _) hF
    calc ∑ j ∈ (B ∪ S)ᶜ, x j = ∑ C ∈ Q.parts, ∑ j ∈ C, x j := by
          conv_lhs => rw [← Q.biUnion_parts]
          exact sum_biUnion Q.disjoint
      _ = ∑ C ∈ Q.parts, G.worth C := sum_congr rfl fun C hC => hx C (mem_filter.1 hC).1
      _ ≤ _ := sum_parts_le_worth_superadditiveCover Q
  have h₁ : ∑ j ∈ B ∪ S, x j < ∑ j ∈ B ∪ S, y j :=
    sum_lt_sum_of_nonempty ⟨i, mem_union_right B hiS⟩ hy
  have h₂ := hsup _ _ hdisj'
  have h₃ := hsup _ _ (disjoint_compl_right (a := B ∪ S))
  have h₄ := worth_le_worth_superadditiveCover (G := G) (insert i B)
  have h₅ := worth_le_worth_superadditiveCover (G := G) (S.erase i)
  rw [← sum_union hdisj', hunion] at hle
  rw [hunion] at h₂
  rw [union_compl, ← hP, ← sum_congr rfl hx, ← sum_eq_sum_parts,
    ← sum_add_sum_compl (B ∪ S)] at h₃
  linarith

/-- **Stability under contracts.** Each game has a structure that is stable under contracts.

Reference: Greenberg, *Coalition Structures* (1994), §5, after Drèze and Greenberg (1980). -/
theorem exists_isContractuallyStable (G : CoalitionalGame N ℝ) :
    ∃ P x, G.IsContractuallyStable P x := by
  obtain ⟨P, hP⟩ := G.exists_sum_parts_eq_worth_superadditiveCover univ
  refine ⟨P, fun i => G.worth (P.part i) / #(P.part i),
    isContractuallyStable_of_sum_eq hP fun B hB => ?_⟩
  have hB' : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 (P.nonempty_of_mem_parts hB)).ne'
  rw [sum_congr rfl fun i hi => by rw [P.part_eq_of_mem hB hi], sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hB']

end

end GameTheoryLib.CoalitionalGame
