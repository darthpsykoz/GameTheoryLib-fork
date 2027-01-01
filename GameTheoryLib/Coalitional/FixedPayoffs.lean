module

public import GameTheoryLib.Coalitional.CoalitionStructure
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Groups with fixed payoffs

Here the members of a coalition cannot bargain about their payoffs: each coalition `S` gives the
payoff `u S i` to its member `i`. For example, partners may share their output equally. A partition
of the players is *stable* if no coalition is better for all of its members.

Let all players use the same ranking of the coalitions. Then there is a stable partition
(`IsCommonRanking.exists_isStablePartition`). If there are no ties, it is unique
(`IsStablePartition.eq`). If a coalition gets better when an able player replaces a less able one,
then each coalition of a stable partition contains all players between two members
(`IsStablePartition.ordConnected`).

For this, one ranking for all coalitions is necessary. It is not enough that two players always
agree about two coalitions to which both of them belong.

Reference: Greenberg, *Coalition Structures*, in: *Handbook of Game Theory* 2 (1994), ch. 37, §6,
after Farrell and Scotchmer (1988).
-/

namespace GameTheoryLib

public section

open Finset

variable {N U K : Type*} [Fintype N] [DecidableEq N]

/-- No coalition is better for all of its members than the partition `P`.

Reference: Greenberg, *Coalition Structures* (1994), Definition 6.1, if each coalition has only one
possible outcome. -/
@[expose] def IsStablePartition [LE U] (u : Finset N → N → U)
    (P : Finpartition (univ : Finset N)) : Prop :=
  ∀ S : Finset N, S.Nonempty → ∃ i ∈ S, u S i ≤ u (P.part i) i

omit [Fintype N] [DecidableEq N] in
/-- All players rank their coalitions in the order of `w`. -/
@[expose] def IsCommonRanking [LE U] [LE K] (w : Finset N → K) (u : Finset N → N → U) : Prop :=
  ∀ S T : Finset N, ∀ i ∈ S, i ∈ T → (u S i ≤ u T i ↔ w S ≤ w T)

variable [LE U] [LinearOrder K] {w : Finset N → K} {u : Finset N → N → U}
  {P Q : Finpartition (univ : Finset N)}

private theorem isStablePartition_iff (h : IsCommonRanking w u) :
    IsStablePartition u P ↔ ∀ S : Finset N, S.Nonempty → ∃ i ∈ S, w S ≤ w (P.part i) :=
  forall₂_congr fun S _ => exists_congr fun i => and_congr_right fun hi =>
    h S _ i hi (P.mem_part (mem_univ i))

/-- **Stable partnerships.** If all players use the same ranking of the coalitions, then there is a
stable partition. We take the best coalition, then the best one of the other players, and so on.

Reference: Greenberg, *Coalition Structures* (1994), §6, after Farrell and Scotchmer (1988). -/
theorem IsCommonRanking.exists_isStablePartition (h : IsCommonRanking w u) :
    ∃ P, IsStablePartition u P := by
  simp only [isStablePartition_iff h]
  have key (n : ℕ) : ∀ R : Finset N, #R = n → ∃ P : Finpartition R, ∀ S ⊆ R, S.Nonempty →
      ∃ i ∈ S, w S ≤ w (P.part i) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro R hn
      rcases R.eq_empty_or_nonempty with rfl | hR
      · exact ⟨Finpartition.empty _, fun S hS hne => absurd (subset_empty.1 hS) hne.ne_empty⟩
      obtain ⟨B, hB, hmax⟩ := (R.powerset.filter Finset.Nonempty).exists_max_image w
        ⟨R, by simpa using hR⟩
      simp only [mem_filter, mem_powerset, and_imp] at hB hmax
      obtain ⟨b, hb⟩ := hB.2
      have hlt : #(R \ B) < n := by
        rw [← hn]
        exact card_lt_card (sdiff_ssubset hB.1 hB.2)
      obtain ⟨P, hP⟩ := ih _ hlt (R \ B) rfl
      let P' : Finpartition R := P.extend (b := B) hB.2.ne_empty sdiff_disjoint
        (sdiff_union_of_subset hB.1)
      have hparts : P'.parts = insert B P.parts := rfl
      refine ⟨P', fun S hS hne => ?_⟩
      by_cases hd : ∃ i ∈ S, i ∈ B
      · obtain ⟨i, hi, hiB⟩ := hd
        refine ⟨i, hi, ?_⟩
        rw [P'.part_eq_of_mem (hparts ▸ mem_insert_self B P.parts) hiB]
        exact hmax S hS hne
      · push Not at hd
        have hS' : S ⊆ R \ B := fun i hi => mem_sdiff.2 ⟨hS hi, hd i hi⟩
        obtain ⟨i, hi, hle⟩ := hP S hS' hne
        refine ⟨i, hi, ?_⟩
        rwa [P'.part_eq_of_mem (hparts ▸ mem_insert_of_mem (P.part_mem.2 (hS' hi)))
          (P.mem_part (hS' hi))]
  obtain ⟨P, hP⟩ := key _ univ rfl
  exact ⟨P, fun S hS => hP S (subset_univ S) hS⟩

/-- Without ties in the common ranking, there is only one stable partition.

Reference: Greenberg, *Coalition Structures* (1994), §6, after Farrell and Scotchmer (1988). -/
theorem IsStablePartition.eq (hP : IsStablePartition u P) (hQ : IsStablePartition u Q)
    (h : IsCommonRanking w u)
    (hw : ∀ S T : Finset N, S.Nonempty → T.Nonempty → w S = w T → S = T) : P = Q := by
  rw [isStablePartition_iff h] at hP hQ
  -- Otherwise, the best coalition that is only in one of them would leave the other one.
  have key {P Q : Finpartition (univ : Finset N)}
      (hQ : ∀ S : Finset N, S.Nonempty → ∃ i ∈ S, w S ≤ w (Q.part i)) {B : Finset N}
      (hB : B ∈ P.parts) (hBQ : B ∉ Q.parts)
      (hmax : ∀ C ∈ Q.parts, C ∉ P.parts → w C ≤ w B) : False := by
    obtain ⟨i, hi, hle⟩ := hQ B (P.nonempty_of_mem_parts hB)
    have hiQ := Q.mem_part (mem_univ i)
    have hmem := Q.part_mem.2 (mem_univ i)
    by_cases hC : Q.part i ∈ P.parts
    · exact hBQ (P.eq_of_mem_parts hB hC hi hiQ ▸ hmem)
    · exact hBQ (hw _ _ ⟨i, hi⟩ ⟨i, hiQ⟩ (hle.antisymm (hmax _ hmem hC)) ▸ hmem)
  refine Finpartition.ext (by_contra fun hne => ?_)
  have hD : (symmDiff P.parts Q.parts).Nonempty :=
    nonempty_iff_ne_empty.2 fun h₀ => hne (symmDiff_eq_bot.1 h₀)
  obtain ⟨B, hB, hmax⟩ := (symmDiff P.parts Q.parts).exists_max_image w hD
  rcases mem_symmDiff.1 hB with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact key hQ h₁ h₂ fun C hC hC' => hmax C (mem_symmDiff.2 (Or.inr ⟨hC, hC'⟩))
  · exact key hP h₁ h₂ fun C hC hC' => hmax C (mem_symmDiff.2 (Or.inl ⟨hC, hC'⟩))

/-- Let the players be ordered by their ability, and let a coalition get better if an able player
replaces a less able one. Then the coalitions of a stable partition are consecutive.

Reference: Greenberg, *Coalition Structures* (1994), §6, after Farrell and Scotchmer (1988). -/
theorem IsStablePartition.ordConnected {N : Type*} [Fintype N] [LinearOrder N] {w : Finset N → K}
    {u : Finset N → N → U} {P : Finpartition (univ : Finset N)} (hP : IsStablePartition u P)
    (h : IsCommonRanking w u)
    (hw : ∀ S : Finset N, ∀ i ∈ S, ∀ j ∉ S, i < j → w S < w (insert j (S.erase i)))
    {B : Finset N} (hB : B ∈ P.parts) : (B : Set N).OrdConnected := by
  rw [isStablePartition_iff h] at hP
  refine ⟨fun i hi k hk j hj => by_contra fun hjB => ?_⟩
  rw [mem_coe] at hi hk hjB
  have hij : i < j := hj.1.lt_of_ne fun h => hjB (h ▸ hi)
  have hjk : j < k := hj.2.lt_of_ne fun h => hjB (h ▸ hk)
  have hC := P.part_mem.2 (mem_univ j)
  have hjC := P.mem_part (mem_univ j)
  have hkC : k ∉ P.part j := fun h => hjB (P.eq_of_mem_parts hC hB h hk ▸ hjC)
  -- A player of the better coalition can be replaced, or can replace somebody.
  rcases le_total (w (P.part j)) (w B) with hle | hle
  · obtain ⟨l, hl, hl'⟩ := hP (insert j (B.erase i)) (insert_nonempty _ _)
    refine ((hw B i hi j hjB hij).trans_le hl').not_ge ?_
    rcases mem_insert.1 hl with rfl | hl
    exacts [hle, (P.part_eq_of_mem hB (mem_of_mem_erase hl)).symm ▸ le_rfl]
  · obtain ⟨l, hl, hl'⟩ := hP (insert k ((P.part j).erase j)) (insert_nonempty _ _)
    refine ((hw _ j hjC k hkC hjk).trans_le hl').not_ge ?_
    rcases mem_insert.1 hl with rfl | hl
    exacts [(P.part_eq_of_mem hB hk).symm ▸ hle,
      (P.part_eq_of_mem hC (mem_of_mem_erase hl)).symm ▸ le_rfl]

/-- **Partners who share equally.** Let each coalition share its worth equally, and let a coalition
be worth more if an able player replaces a less able one. Then there is a stable partition, and its
coalitions are consecutive.

Reference: Greenberg, *Coalition Structures* (1994), §6, after Farrell and Scotchmer (1988). -/
theorem CoalitionalGame.exists_isStablePartition_equalShares {N : Type*} [Fintype N] [LinearOrder N]
    (G : CoalitionalGame N ℝ)
    (hG : ∀ S : Finset N, ∀ i ∈ S, ∀ j ∉ S, i < j →
      G.worth S < G.worth (insert j (S.erase i))) :
    ∃ P, IsStablePartition (fun S _ => G.worth S / #S) P ∧
      ∀ B ∈ P.parts, (B : Set N).OrdConnected := by
  have h : IsCommonRanking (fun S => G.worth S / #S) fun S (_ : N) => G.worth S / #S :=
    fun _ _ _ _ _ => Iff.rfl
  obtain ⟨P, hP⟩ := h.exists_isStablePartition
  refine ⟨P, hP, fun B hB => hP.ordConnected h (fun S i hi j hj hij => ?_) hB⟩
  have hcard : #(insert j (S.erase i)) = #S := by
    rw [card_insert_of_notMem fun h => hj (mem_of_mem_erase h), card_erase_add_one hi]
  simp only [hcard]
  exact div_lt_div_of_pos_right (hG S i hi j hj hij) (Nat.cast_pos.2 (card_pos.2 ⟨i, hi⟩))

end

end GameTheoryLib
