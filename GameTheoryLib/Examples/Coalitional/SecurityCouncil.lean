module

public import GameTheoryLib.Coalitional.VotingGame
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD

/-!
# The Security Council of the United Nations

A resolution needs the votes of all five permanent members, and of enough other members. Until 1965
there were six other members, and two of them had to agree. Since then there are ten, and four of
them must agree. Members do not abstain here.

The reform was meant to give more power to the other members. By the index of Shapley and Shubik,
each of them had the power `1 / 462` before and has `4 / 2145` after it, which is less. All of them
together gained a little, but the permanent members still have more than `98` percent of the power.
-/

namespace GameTheoryLib.Examples.SecurityCouncil

@[expose] public section

open CoalitionalGame
open scoped Nat

/-- A council with `p` permanent members and `r` other members. A coalition wins with all permanent
members and at least `k` other members. -/
def council (p r k : ℕ) [NeZero p] : CoalitionalGame (Fin p ⊕ Fin r) ℚ where
  worth S := if (∀ i, Sum.inl i ∈ S) ∧ k ≤ ({j | Sum.inr j ∈ S} : Finset (Fin r)).card then 1 else 0
  worth_empty := ite_eq_right fun h => Finset.notMem_empty _ (h.1 0)

variable {p r k : ℕ} [NeZero p]

/-- The council is a voting game. -/
theorem isVotingGame_council : (council p r k).IsVotingGame where
  eq_zero_or_eq_one S := by
    simp only [council]
    split_ifs <;> simp
  worth_eq_one_of_subset {S T} h hS := by
    simp only [council] at hS ⊢
    split_ifs at hS with hS'
    · exact ite_eq_left ⟨fun i => h (hS'.1 i), hS'.2.trans (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact h hj)⟩
    · exact absurd hS zero_ne_one

/-- Every permanent member has a veto. -/
theorem hasVeto_inl (i : Fin p) : (council p r k).HasVeto (.inl i) :=
  fun _ hS => ite_eq_right fun h => hS (h.1 i)

/-- A member `j` without a veto decides if all permanent members and exactly `k` of the other
members agree, one of whom is `j`. -/
theorem shapleyValue_inr (j : Fin r) :
    (council p r (k + 1)).shapleyValue (.inr j) =
      (r - 1).choose k * ((p + k)! * (r - k - 1)! / (p + r)! : ℚ) := by
  classical
  rw [isVotingGame_council.shapleyValue_eq]
  let f (T : Finset (Fin r)) : Finset (Fin p ⊕ Fin r) := Finset.univ.disjSum T
  have hf : Function.Injective f := fun T T' h => by
    ext x
    have := Finset.ext_iff.1 h (.inr x)
    simpa [f] using this
  have hworth (T : Finset (Fin r)) :
      (council p r (k + 1)).worth (f T) = if k + 1 ≤ T.card then 1 else 0 := by
    simp [council, f]
  have hinsert (T : Finset (Fin r)) :
      insert (Sum.inr j : Fin p ⊕ Fin r) (f T) = f (insert j T) := by
    ext (x | x) <;> simp [f]
  have hset : {S ∈ (Finset.univ.erase (Sum.inr j : Fin p ⊕ Fin r)).powerset |
      (council p r (k + 1)).worth S = 0 ∧ (council p r (k + 1)).worth (insert (Sum.inr j) S) = 1} =
        ((Finset.univ.erase j).powersetCard k).map ⟨f, hf⟩ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_map, Finset.mem_powersetCard,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hS, h₀, h₁⟩
      have hj : Sum.inr j ∉ S := fun h => Finset.notMem_erase _ _ (hS h)
      let T : Finset (Fin r) := {x | Sum.inr x ∈ S}
      have hjT : j ∉ T := by simpa [T] using hj
      have hall : ∀ i, Sum.inl i ∈ S := by
        by_contra! h
        obtain ⟨i, hi⟩ := h
        have := hasVeto_inl (r := r) (k := k + 1) i (insert (.inr j) S) (by simp [hi])
        exact zero_ne_one (this.symm.trans h₁)
      have hST : f T = S := by
        ext (x | x) <;> simp [f, T, hall]
      refine ⟨T, ⟨fun x hx => Finset.mem_erase.2 ⟨fun h => hjT (h ▸ hx), Finset.mem_univ x⟩, ?_⟩,
        hST⟩
      rw [← hST, hworth] at h₀
      rw [← hST, hinsert, hworth, Finset.card_insert_of_notMem hjT] at h₁
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, ite_eq_left_iff, zero_ne_one,
        not_not] at h₀ h₁
      omega
    · rintro ⟨T, ⟨hT, hcard⟩, rfl⟩
      have hjT : j ∉ T := fun h => Finset.notMem_erase _ _ (hT h)
      refine ⟨fun x hx => Finset.mem_erase.2 ⟨?_, Finset.mem_univ x⟩, ?_, ?_⟩
      · rintro rfl
        exact hjT (by simpa [f] using hx)
      · rw [hworth, hcard]
        simp
      · rw [hinsert, hworth, Finset.card_insert_of_notMem hjT, hcard]
        simp
  rw [hset, Finset.sum_map, Finset.sum_congr rfl fun T hT => ?_, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hcard : (f T).card = p + k := by
    simp [f, Finset.card_disjSum, (Finset.mem_powersetCard.1 hT).2]
  simp only [Function.Embedding.coeFn_mk, hcard, Fintype.card_sum, Fintype.card_fin]
  rw [show p + r - (p + k) - 1 = r - k - 1 by omega]

/-- The total power is one, and all permanent members have the same power. -/
theorem shapleyValue_inl (hk : k ≤ r) (i : Fin p) :
    p * (council p r k).shapleyValue (.inl i) + ∑ j, (council p r k).shapleyValue (.inr j) = 1 := by
  have hsum := satisfiesShapleyAxioms_shapleyValue.sum_eq (council p r k)
  have hsym (i' : Fin p) : (council p r k).shapleyValue (.inl i') =
      (council p r k).shapleyValue (.inl i) := by
    refine satisfiesShapleyAxioms_shapleyValue.eq_of_areInterchangeable _ _ _ fun S h h' => ?_
    rcases eq_or_ne i' i with rfl | hne
    · rfl
    · rw [hasVeto_inl i, hasVeto_inl i'] <;> simp [h, h', hne, hne.symm]
  rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i' _ => hsym i', Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hsum]
  simp [council, hk]

/-- Before 1965, each permanent member had the power `76 / 385`, and each other member `1 / 462`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §19.6.1. -/
theorem shapleyValue_before (i : Fin 5) (j : Fin 6) :
    (council 5 6 2).shapleyValue (.inl i) = 76 / 385 ∧
      (council 5 6 2).shapleyValue (.inr j) = 1 / 462 := by
  have h (j : Fin 6) : (council 5 6 2).shapleyValue (.inr j) = 1 / 462 := by
    rw [shapleyValue_inr (k := 1)]
    norm_num [Nat.factorial, Nat.choose]
  have hsum := shapleyValue_inl (r := 6) (k := 2) (by norm_num) i
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  exact ⟨by linarith, h j⟩

/-- Since 1965, each permanent member has the power `421 / 2145`, and each other member `4 / 2145`.
Both numbers are smaller than before, because there are more members.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §19.6.1. -/
theorem shapleyValue_after (i : Fin 5) (j : Fin 10) :
    (council 5 10 4).shapleyValue (.inl i) = 421 / 2145 ∧
      (council 5 10 4).shapleyValue (.inr j) = 4 / 2145 := by
  have h (j : Fin 10) : (council 5 10 4).shapleyValue (.inr j) = 4 / 2145 := by
    rw [shapleyValue_inr (k := 3)]
    norm_num [Nat.factorial, Nat.choose]
  have hsum := shapleyValue_inl (r := 10) (k := 4) (by norm_num) i
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  exact ⟨by linarith, h j⟩

end

end GameTheoryLib.Examples.SecurityCouncil
