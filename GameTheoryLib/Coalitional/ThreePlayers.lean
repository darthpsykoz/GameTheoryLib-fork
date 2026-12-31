module

public import GameTheoryLib.Coalitional.BargainingSet

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bargaining set with three players

A game is 0-monotonic if a coalition never loses when a player joins it and gets the own worth. For
such a game with three players, look at the bargaining set of the coalition of all players. If the
core is not empty, then the bargaining set is the core. If the core is empty, then the bargaining
set has only one element (`bargainingSet_top_eq_singleton`). At this point, all coalitions with two
players could gain the same amount. It is also the nucleolus.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open Finset

variable {N : Type*} [DecidableEq N]

/-- A game is **0-monotonic** if no coalition loses when a player joins it and gets the own
worth. -/
@[expose]
def IsZeroMonotonic (G : CoalitionalGame N ℝ) : Prop :=
  ∀ S, ∀ i ∉ S, G.worth S + G.worth {i} ≤ G.worth (insert i S)

variable [Fintype N] {G : CoalitionalGame N ℝ} {x : N → ℝ}

/-- In a 0-monotonic game, all players together can give each player the own worth. -/
theorem IsZeroMonotonic.sum_worth_le (h : G.IsZeroMonotonic) :
    ∑ i, G.worth {i} ≤ G.worth univ := by
  suffices h' : ∀ S : Finset N, ∑ i ∈ S, G.worth {i} ≤ G.worth S from h' univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi, add_comm]
    exact (add_le_add_left ih _).trans (h S i hi)

omit [DecidableEq N] in
private theorem exists_third (hN : Fintype.card N = 3) {k l : N} (hkl : k ≠ l) :
    ∃ m, m ≠ k ∧ m ≠ l ∧ ∀ i, i = k ∨ i = l ∨ i = m := by
  classical
  have h₁ : ((univ.erase k).erase l).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hkl.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, hN]
  obtain ⟨m, hm⟩ := card_eq_one.1 h₁
  have h₂ (i : N) : i ∈ (univ.erase k).erase l ↔ i = m := by rw [hm, mem_singleton]
  simp only [mem_erase, mem_univ, and_true] at h₂
  have h₃ := (h₂ m).2 rfl
  refine ⟨m, h₃.2, h₃.1, fun i => ?_⟩
  by_cases h : i = k
  · exact Or.inl h
  · by_cases h' : i = l
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ((h₂ i).1 ⟨h', h⟩))

private theorem not_isJustifiedObjection (hx : x ∈ G.bargainingSet ⊤) (k l : N) (C : Finset N)
    (y : N → ℝ) : ¬ G.IsJustifiedObjection x k l C y := by
  obtain ⟨B, hB, hk⟩ := (⊤ : Finpartition (univ : Finset N)).exists_mem (mem_univ k)
  have hB' := mem_singleton.1 (Finpartition.parts_top_subset _ hB)
  exact hx.2 B hB k hk l (hB' ▸ mem_univ l) C y

/-- Let the two players other than `l` have a positive excess, and let player `l` get more than the
own worth. In the bargaining set, `l` can answer each objection of `k`. So the two players other
than `k` have at least the same excess. -/
private theorem excess_le (hN : Fintype.card N = 3) (hx : x ∈ G.bargainingSet ⊤) {k l : N}
    (hkl : k ≠ l) (hl : G.worth {l} < x l) (hpos : 0 < G.excess x (univ.erase l)) :
    G.excess x (univ.erase l) ≤ G.excess x (univ.erase k) := by
  by_contra! hlt
  obtain ⟨m, hmk, hml, hall⟩ := exists_third hN hkl
  have hel : univ.erase l = {k, m} := by
    ext i
    rcases hall i with rfl | rfl | rfl <;> simp [hkl, hml, hmk, hml.symm, hkl.symm]
  have hek : univ.erase k = {l, m} := by
    ext i
    rcases hall i with rfl | rfl | rfl <;> simp [hkl, hkl.symm, hml, hmk, hmk.symm]
  rw [hel] at hlt hpos
  rw [hek] at hlt
  -- Player `k` keeps only a small part of the gain.
  obtain ⟨d, hd, hd₁, hd₂⟩ : ∃ d, 0 < d ∧ d < G.excess x {k, m} ∧
      G.excess x {l, m} < G.excess x {k, m} - d := by
    obtain ⟨c, hc, hc'⟩ := exists_between (max_lt hpos hlt)
    exact ⟨G.excess x {k, m} - c, by linarith, by linarith [le_max_left 0 (G.excess x {l, m})],
      by linarith [le_max_right 0 (G.excess x {l, m})]⟩
  let y (i : N) : ℝ := if i = k then x k + d else x m + (G.excess x {k, m} - d)
  have hyk : y k = x k + d := ite_eq_left rfl
  have hym : y m = x m + (G.excess x {k, m} - d) := ite_eq_right hmk
  have hexc₁ : G.excess x {k, m} = G.worth {k, m} - (x k + x m) := by
    rw [excess, sum_pair hmk.symm]
  have hexc₂ : G.excess x {l, m} = G.worth {l, m} - (x l + x m) := by
    rw [excess, sum_pair hml.symm]
  refine not_isJustifiedObjection hx k l {k, m} y
    ⟨⟨by simp, by simp [hkl.symm, hml.symm], ?_, ?_⟩, ?_⟩
  · rw [sum_pair hmk.symm, hyk, hym]
    linarith
  · intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · linarith
    · obtain rfl := mem_singleton.1 hi
      linarith
  · rintro ⟨D, z, hlD, hkD, hz, hz₁, hz₂⟩
    have hzl : x l ≤ z l := hz₁ l (by simp [hlD, hkl.symm, hml.symm])
    by_cases hmD : m ∈ D
    · obtain rfl : D = {l, m} := by
        ext i
        rcases hall i with rfl | rfl | rfl <;> simp [*, hmk.symm]
      have hzm := hz₂ m (by simp)
      rw [sum_pair hml.symm] at hz
      linarith
    · obtain rfl : D = {l} := by
        ext i
        rcases hall i with rfl | rfl | rfl <;> simp [*]
      rw [sum_singleton] at hz
      linarith

/-- The three coalitions with two players contain each player twice. -/
private theorem sum_excess (hN : Fintype.card N = 3) (hx : ∑ i, x i = G.worth univ) :
    ∑ i, G.excess x (univ.erase i) = ∑ i, G.worth (univ.erase i) - 2 * G.worth univ := by
  have h (i : N) : G.excess x (univ.erase i) = G.worth (univ.erase i) + x i - G.worth univ := by
    rw [excess, ← hx, ← add_sum_erase _ x (mem_univ i)]
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib, hx, sum_const, card_univ, hN]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- In the bargaining set but outside of the core, all coalitions with two players have the same
positive excess. -/
private theorem exists_excess_eq (hN : Fintype.card N = 3) (hG : G.IsZeroMonotonic)
    (hx : x ∈ G.bargainingSet ⊤) (hcore : x ∉ G.core) :
    ∃ c, 0 < c ∧ ∀ i, G.excess x (univ.erase i) = c := by
  have hx₁ := hx.1
  rw [imputationsFor_top] at hx₁
  -- Nobody gets only the own worth if the other two have a positive excess.
  have hown (l : N) (hl : 0 < G.excess x (univ.erase l)) : G.worth {l} < x l := by
    have h₁ := hG (univ.erase l) l (by simp)
    rw [insert_erase (mem_univ l), ← hx₁.1, ← add_sum_erase _ x (mem_univ l)] at h₁
    rw [excess] at hl
    linarith
  obtain ⟨l, hl⟩ : ∃ l, 0 < G.excess x (univ.erase l) := by
    by_contra! h
    refine hcore ⟨hx₁.1, fun S => ?_⟩
    by_cases hu : S = univ
    · rw [hu, hx₁.1]
    obtain ⟨l, hl⟩ : ∃ l, l ∉ S := by
      by_contra! h'
      exact hu (eq_univ_iff_forall.2 h')
    by_cases hS : S = univ.erase l
    · rw [hS]
      exact sub_nonpos.1 (h l)
    have hcard : S.card < 2 := by
      have h₁ : S ⊂ univ.erase l := (subset_erase.2 ⟨subset_univ S, hl⟩).ssubset_of_ne hS
      have h₂ := card_lt_card h₁
      rwa [card_erase_of_mem (mem_univ l), card_univ, hN] at h₂
    interval_cases h₁ : S.card
    · simp [card_eq_zero.1 h₁]
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h₁
      simpa using hx₁.2 i
  refine ⟨_, hl, fun i => ?_⟩
  by_cases hi : i = l
  · rw [hi]
  have h₁ := excess_le hN hx hi (hown l hl) hl
  exact (excess_le hN hx (Ne.symm hi) (hown i (hl.trans_le h₁)) (hl.trans_le h₁)).antisymm h₁

/-- **The bargaining set with three players and a core.** If the core of a 0-monotonic game is not
empty, then the bargaining set for the coalition of all players is the core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 20.16. -/
theorem bargainingSet_top_eq_core (hN : Fintype.card N = 3) (hG : G.IsZeroMonotonic)
    (hne : G.core.Nonempty) : G.bargainingSet ⊤ = G.core := by
  obtain ⟨y, hy⟩ := hne
  refine Set.Subset.antisymm (fun x hx => ?_) (coreFor_top G ▸ coreFor_subset_bargainingSet)
  by_contra hcore
  obtain ⟨c, hc, h⟩ := exists_excess_eq hN hG hx hcore
  have hx₁ := hx.1
  rw [imputationsFor_top] at hx₁
  have h₁ := (sum_excess hN hx₁.1).trans (sum_excess hN hy.1).symm
  have h₂ : ∑ i, G.excess y (univ.erase i) ≤ 0 :=
    sum_nonpos fun i _ => sub_nonpos.2 (hy.2 _)
  simp only [h, sum_const, card_univ, hN, nsmul_eq_mul] at h₁
  push_cast at h₁
  linarith

/-- The payoffs for which all coalitions with two players have the same excess, in a game with three
players. -/
@[expose]
noncomputable def equalExcess (G : CoalitionalGame N ℝ) (i : N) : ℝ :=
  G.worth univ - G.worth (univ.erase i) +
    (∑ j, G.worth (univ.erase j) - 2 * G.worth univ) / 3

/-- **The bargaining set with three players and no core.** If the core of a 0-monotonic game is
empty, then the bargaining set for the coalition of all players has only one element. There, all
coalitions with two players have the same excess.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 20.16. The formula is not in
the book. -/
theorem bargainingSet_top_eq_singleton (hN : Fintype.card N = 3) (hG : G.IsZeroMonotonic)
    (hempty : G.core = ∅) : G.bargainingSet ⊤ = {G.equalExcess} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨bargainingSet_nonempty ?_, fun x hx => ?_⟩
  · rw [imputationsFor_top]
    exact imputations_nonempty_iff.2 hG.sum_worth_le
  · obtain ⟨c, hc, h⟩ := exists_excess_eq hN hG hx (hempty ▸ Set.notMem_empty x)
    have hx₁ := hx.1
    rw [imputationsFor_top] at hx₁
    have h₁ := sum_excess hN hx₁.1
    simp only [h, sum_const, card_univ, hN, nsmul_eq_mul] at h₁
    push_cast at h₁
    funext i
    have h₂ := h i
    rw [excess] at h₂
    have h₃ := hx₁.1
    rw [← add_sum_erase _ x (mem_univ i)] at h₃
    rw [equalExcess]
    linarith

/-- If the core of a 0-monotonic game with three players is empty, then this is also the
nucleolus. -/
theorem nucleolus_eq_singleton (hN : Fintype.card N = 3) (hG : G.IsZeroMonotonic)
    (hempty : G.core = ∅) : G.nucleolus = {G.equalExcess} := by
  have hne := (existsUnique_mem_nucleolus (imputations_nonempty_iff.2 hG.sum_worth_le)).exists
  exact (Set.Nonempty.subset_singleton_iff hne).1
    (bargainingSet_top_eq_singleton hN hG hempty ▸ nucleolus_subset_bargainingSet)

end

end GameTheoryLib.CoalitionalGame
