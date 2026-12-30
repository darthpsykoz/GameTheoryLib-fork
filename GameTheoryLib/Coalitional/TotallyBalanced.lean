module

public import GameTheoryLib.Coalitional.Convex
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Totally balanced games

A coalition can also play the game on its own. A game is totally balanced if the core of each such
subgame is not empty. This is stronger than a nonempty core of the game itself. Convex games are
totally balanced.

A game is totally balanced if and only if it is the minimum of finitely many additive games. In an
additive game, a coalition is worth the sum of fixed numbers for its members.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*}

/-- The game of the players in `S` alone.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.28. -/
@[expose]
def subgame {U : Type*} [Zero U] (G : CoalitionalGame N U) (S : Finset N) :
    CoalitionalGame S U where
  worth R := G.worth (R.map (Function.Embedding.subtype _))
  worth_empty := by simp

/-- A game is **totally balanced** if the core of every subgame is not empty.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.30. The subgame without
players is included, because its core is never empty. -/
@[expose]
def IsTotallyBalanced (G : CoalitionalGame N ℝ) : Prop := ∀ S, (G.subgame S).core.Nonempty

variable {G H : CoalitionalGame N ℝ}

/-- A game is totally balanced if and only if each coalition can share its worth such that every
smaller coalition gets at least its own worth. -/
theorem isTotallyBalanced_iff : G.IsTotallyBalanced ↔ ∀ S : Finset N, ∃ x : N → ℝ,
    ∑ i ∈ S, x i = G.worth S ∧ ∀ R ⊆ S, G.worth R ≤ ∑ i ∈ R, x i := by
  classical
  have huniv (S : Finset N) : (Finset.univ : Finset S).map (Function.Embedding.subtype _) = S := by
    ext i
    simp
  refine forall_congr' fun S => ⟨fun ⟨x, hx, hxS⟩ => ?_, fun ⟨x, hx, hxS⟩ => ?_⟩
  · refine ⟨fun i => if h : i ∈ S then x ⟨i, h⟩ else 0, ?_, fun R hR => ?_⟩
    · rw [← Finset.sum_coe_sort S]
      simp only [Finset.coe_mem, ↓reduceDIte, Subtype.coe_eta, hx, subgame, huniv]
    · have h := hxS (R.subtype (· ∈ S))
      simp only [subgame, Finset.subtype_map_of_mem hR] at h
      refine h.trans_eq ?_
      rw [← Finset.sum_subtype_of_mem _ hR]
      exact Finset.sum_congr rfl fun i _ => by simp
  · refine ⟨fun i => x i, ?_, fun R => ?_⟩
    · simp only [Finset.sum_coe_sort S, hx, subgame, huniv]
    · refine (hxS _ fun i hi => ?_).trans_eq (by simp)
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact j.2

/-- The core of a totally balanced game is not empty. -/
theorem IsTotallyBalanced.core_nonempty [Fintype N] (h : G.IsTotallyBalanced) :
    G.core.Nonempty :=
  let ⟨x, hx, hxS⟩ := isTotallyBalanced_iff.1 h Finset.univ
  ⟨x, hx, fun S => hxS S (Finset.subset_univ S)⟩

/-- Convex games are totally balanced, because their subgames are convex.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.55, for each subgame. -/
theorem IsConvex.isTotallyBalanced [DecidableEq N] (h : G.IsConvex) : G.IsTotallyBalanced := by
  refine fun S => IsConvex.core_nonempty fun R T => ?_
  simpa only [subgame, Finset.map_union, Finset.map_inter] using h _ _

/-- The minimum of two totally balanced games is totally balanced.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.43. -/
theorem IsTotallyBalanced.of_worth_eq_min {F : CoalitionalGame N ℝ} (hG : G.IsTotallyBalanced)
    (hH : H.IsTotallyBalanced) (h : ∀ S, F.worth S = min (G.worth S) (H.worth S)) :
    F.IsTotallyBalanced := by
  refine isTotallyBalanced_iff.2 fun S => ?_
  rcases le_total (G.worth S) (H.worth S) with hS | hS
  · obtain ⟨x, hx, hxR⟩ := isTotallyBalanced_iff.1 hG S
    exact ⟨x, by rw [hx, h, min_eq_left hS],
      fun R hR => (h R).trans_le ((min_le_left _ _).trans (hxR R hR))⟩
  · obtain ⟨x, hx, hxR⟩ := isTotallyBalanced_iff.1 hH S
    exact ⟨x, by rw [hx, h, min_eq_right hS],
      fun R hR => (h R).trans_le ((min_le_right _ _).trans (hxR R hR))⟩

/-- A minimum of additive games is totally balanced. The additive games are given by the worths of
single players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.44, one direction. -/
theorem IsTotallyBalanced.of_isLeast {A : Set (N → ℝ)}
    (h : ∀ S, IsLeast ((fun a => ∑ i ∈ S, a i) '' A) (G.worth S)) : G.IsTotallyBalanced := by
  refine isTotallyBalanced_iff.2 fun S => ?_
  obtain ⟨⟨a, ha, haS⟩, -⟩ := h S
  exact ⟨a, haS, fun R _ => (h R).2 ⟨a, ha, rfl⟩⟩

/-- **A game is totally balanced if and only if it is the minimum of finitely many additive games.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.44. -/
theorem isTotallyBalanced_iff_exists_isLeast [Finite N] : G.IsTotallyBalanced ↔
    ∃ A : Finset (N → ℝ), ∀ S, IsLeast ((fun a => ∑ i ∈ S, a i) '' (A : Set (N → ℝ)))
      (G.worth S) := by
  classical
  let := Fintype.ofFinite N
  refine ⟨fun h => ?_, fun ⟨A, hA⟩ => .of_isLeast hA⟩
  choose x hx hxR using isTotallyBalanced_iff.1 h
  -- For each coalition `S`, share its worth and give each other player a large number `c`.
  let c : ℝ := ∑ S, (|G.worth S| + ∑ T, ∑ i, |x T i|)
  let a (S : Finset N) (i : N) : ℝ := if i ∈ S then x S i else c
  have hc₀ : 0 ≤ c := Finset.sum_nonneg fun S _ => add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hc (R S : Finset N) : G.worth R - ∑ i ∈ R ∩ S, x S i ≤ c := by
    have h₁ : |G.worth R| + ∑ T, ∑ i, |x T i| ≤ c := Finset.single_le_sum
      (f := fun R => |G.worth R| + ∑ T, ∑ i, |x T i|) (fun S _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun i _ => abs_nonneg _))
      (Finset.mem_univ R)
    have h₂ : ∑ i, |x S i| ≤ ∑ T, ∑ i, |x T i| := Finset.single_le_sum
      (f := fun T => ∑ i, |x T i|) (fun T _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.mem_univ S)
    have h₃ : ∑ i ∈ R ∩ S, |x S i| ≤ ∑ i, |x S i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    have h₄ := (abs_le.1 (Finset.abs_sum_le_sum_abs (x S) (R ∩ S))).1
    have h₅ := le_abs_self (G.worth R)
    linarith
  have ha (R S : Finset N) : ∑ i ∈ R, a S i = ∑ i ∈ R ∩ S, x S i + ∑ _i ∈ R \ S, c := by
    rw [← Finset.sum_inter_add_sum_sdiff R S]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_inter.1 hi).2
    · exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.1 hi).2
  refine ⟨Finset.univ.image a, fun R => ⟨⟨a R, by simp, ?_⟩, ?_⟩⟩
  · change ∑ i ∈ R, a R i = _
    rw [ha, Finset.inter_self, Finset.sdiff_self, Finset.sum_empty, add_zero, hx]
  · rintro _ ⟨_, hb, rfl⟩
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    change G.worth R ≤ ∑ i ∈ R, a S i
    rw [ha]
    rcases (R \ S).eq_empty_or_nonempty with h | ⟨i, hi⟩
    · have hRS := Finset.sdiff_eq_empty_iff_subset.1 h
      rw [h, Finset.sum_empty, add_zero, Finset.inter_eq_left.2 hRS]
      exact hxR S R hRS
    · have := Finset.single_le_sum (f := fun _ => c) (fun _ _ => hc₀) hi
      linarith [hc R S]

end

end GameTheoryLib.CoalitionalGame
