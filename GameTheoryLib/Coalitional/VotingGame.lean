module

public import GameTheoryLib.Coalitional.Core
public import GameTheoryLib.Coalitional.MarginalVector
public import GameTheoryLib.Coalitional.ShapleyAxioms

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Voting games and power indices

In a voting game, a coalition wins or loses, and more members never turn a winning coalition into a
losing one. Winning coalitions are worth one, and losing coalitions nothing. The core shows who can
block every decision. It contains the ways to share one unit among the players with a veto.

A power index says how much influence each player has. The index of Shapley and Shubik is the
Shapley value of the voting game. It is the probability that a player turns a losing coalition into
a winning one, if the players enter in a random order. The index of Banzhaf uses a random coalition
of the others instead. In both cases, two voting games together give the same power as their union
and their intersection. This property and the power in unanimity games determine the index.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open scoped Nat

variable {N K : Type*}

section Defs

variable [Zero K] [One K]

/-- Each coalition wins, and is worth one, or loses, and is worth nothing. A coalition that contains
a winning coalition wins.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 17.2 and §19.6, where such
games are called simple and monotonic. -/
structure IsVotingGame (G : CoalitionalGame N K) : Prop where
  /-- There are only two values. -/
  eq_zero_or_eq_one : ∀ S, G.worth S = 0 ∨ G.worth S = 1
  /-- Additional members do no harm. -/
  worth_eq_one_of_subset : ∀ {S T}, S ⊆ T → G.worth S = 1 → G.worth T = 1

/-- No coalition can win without player `i`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.12. -/
@[expose]
def HasVeto (G : CoalitionalGame N K) (i : N) : Prop :=
  ∀ S, i ∉ S → G.worth S = 0

/-- In the order given by `e`, player `i` turns a losing coalition into a winning one.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §19.6. -/
@[expose]
def IsPivot [Fintype N] {ι : Type*} [LinearOrder ι] (G : CoalitionalGame N K) (e : N → ι)
    (i : N) : Prop :=
  G.worth {j | e j < e i} = 0 ∧ G.worth {j | e j ≤ e i} = 1

/-- Unanimity games are voting games. -/
theorem isVotingGame_unanimityGame [DecidableEq N] [NeZero (1 : K)] (R : Finset N) :
    (unanimityGame R : CoalitionalGame N K).IsVotingGame where
  eq_zero_or_eq_one S := by
    simp only [unanimityGame]
    split_ifs <;> simp
  worth_eq_one_of_subset {S T} h hS := by
    simp only [unanimityGame] at hS ⊢
    split_ifs at hS with hR
    · exact ite_eq_left ⟨hR.1, hR.2.trans h⟩
    · exact absurd hS.symm one_ne_zero

end Defs

/-! ### The core -/

section Core

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype N] {G : CoalitionalGame N K}

/-- **The core of a voting game.** If all players together win, then the core consists of the ways
to share one unit among the players with a veto.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.12. -/
theorem IsVotingGame.mem_core_iff (hG : G.IsVotingGame) (h : G.worth Finset.univ = 1) {x : N → K} :
    x ∈ G.core ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, ¬ G.HasVeto i → x i = 0 := by
  rw [mem_core, h]
  constructor
  · rintro ⟨hsum, hx⟩
    have h₀ (i : N) : 0 ≤ x i := by
      have := hx {i}
      rw [Finset.sum_singleton] at this
      rcases hG.eq_zero_or_eq_one {i} with h | h <;> rw [h] at this
      · exact this
      · exact zero_le_one.trans this
    refine ⟨h₀, hsum, fun i hi => ?_⟩
    simp only [HasVeto, not_forall] at hi
    obtain ⟨S, hiS, hS⟩ := hi
    have h₁ := hx S
    rw [(hG.eq_zero_or_eq_one S).resolve_left hS] at h₁
    classical
    have h₂ := Finset.sum_le_sum_of_subset_of_nonneg (f := x) (Finset.subset_univ (insert i S))
      fun j _ _ => h₀ j
    rw [Finset.sum_insert hiS, hsum] at h₂
    linarith [h₀ i]
  · rintro ⟨h₀, hsum, hx⟩
    refine ⟨hsum, fun S => ?_⟩
    rcases hG.eq_zero_or_eq_one S with hS | hS <;> rw [hS]
    · exact Finset.sum_nonneg fun i _ => h₀ i
    · rw [← hsum]
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hx i fun hv => ?_).ge
      exact zero_ne_one ((hv S hi).symm.trans hS)

/-- If all players together win, then the core is not empty if and only if some player has a
veto. -/
theorem IsVotingGame.core_nonempty_iff (hG : G.IsVotingGame) (h : G.worth Finset.univ = 1) :
    G.core.Nonempty ↔ ∃ i, G.HasVeto i := by
  constructor
  · rintro ⟨x, hx⟩
    rw [hG.mem_core_iff h] at hx
    by_contra! hv
    have := hx.2.1
    rw [Finset.sum_eq_zero fun i _ => hx.2.2 i (hv i)] at this
    exact zero_ne_one this
  · rintro ⟨i, hi⟩
    classical
    refine ⟨Pi.single i 1, (hG.mem_core_iff h).2 ⟨fun j => ?_, by simp, fun j hj => ?_⟩⟩
    · rw [Pi.single_apply]
      split_ifs
      exacts [zero_le_one, le_rfl]
    · exact Pi.single_eq_of_ne (by rintro rfl; exact hj hi) 1

end Core

/-! ### The two indices -/

section Index

variable [Field K] [Fintype N] {G : CoalitionalGame N K}

section Pivot

variable {ι : Type*} [LinearOrder ι]

open Classical in
/-- The marginal contribution of a player is one for the pivot, and zero for the others. -/
theorem IsVotingGame.marginalVector_eq (hG : G.IsVotingGame) (e : N → ι) (i : N) :
    G.marginalVector e i = if G.IsPivot e i then 1 else 0 := by
  have hsub : ({j | e j < e i} : Finset N) ⊆ ({j | e j ≤ e i} : Finset N) :=
    Finset.monotone_filter_right _ fun _ _ => le_of_lt
  simp only [marginalVector, IsPivot]
  rcases hG.eq_zero_or_eq_one {j | e j < e i} with h₁ | h₁
  · rcases hG.eq_zero_or_eq_one {j | e j ≤ e i} with h₂ | h₂ <;> simp [h₁, h₂]
  · simp [h₁, hG.worth_eq_one_of_subset hsub h₁]

/-- If all players together win, then there is exactly one pivot in each order.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §19.6. -/
theorem IsVotingGame.existsUnique_isPivot [CharZero K] (hG : G.IsVotingGame)
    (h : G.worth Finset.univ = 1) {e : N → ι} (he : Function.Injective e) :
    ∃! i, G.IsPivot e i := by
  classical
  have hsum := G.sum_marginalVector he
  simp only [hG.marginalVector_eq, h, Finset.sum_boole, Nat.cast_eq_one] at hsum
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hsum
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hi
  exact ⟨i, (hi i).2 rfl, fun j hj => (hi j).1 hj⟩

end Pivot

variable [DecidableEq N]

open Classical in
/-- **The index of Shapley and Shubik is the probability to be the pivot**, if all orders of the
players are equally likely.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 19.31. -/
theorem IsVotingGame.shapleyValue_eq_card_isPivot [CharZero K] (hG : G.IsVotingGame) (i : N) :
    G.shapleyValue i =
      ({e | G.IsPivot e i} : Finset (N ≃ Fin (Fintype.card N))).card / (Fintype.card N)! := by
  rw [shapleyValue_eq_sum_marginalVector]
  simp only [hG.marginalVector_eq, Finset.sum_boole]

/-- The Shapley value in terms of the coalitions that player `i` can join. -/
theorem shapleyValue_eq_sum_erase (G : CoalitionalGame N K) (i : N) :
    G.shapleyValue i = ∑ S ∈ (Finset.univ.erase i).powerset,
      (S.card ! * (Fintype.card N - S.card - 1)! / (Fintype.card N)! : K) *
        (G.worth (insert i S) - G.worth S) := by
  have h := G.shapleyValueOn_insert (Finset.notMem_erase i Finset.univ)
  rw [Finset.insert_erase (Finset.mem_univ i), Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)] at h
  refine h.trans (Finset.sum_congr rfl fun S _ => ?_)
  rw [Nat.sub_right_comm]

/-- The index of Shapley and Shubik counts the losing coalitions that win with player `i`. The
weights depend on the number of members.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), (19.78). -/
theorem IsVotingGame.shapleyValue_eq [DecidableEq K] (hG : G.IsVotingGame) (i : N) :
    G.shapleyValue i =
      ∑ S ∈ (Finset.univ.erase i).powerset with G.worth S = 0 ∧ G.worth (insert i S) = 1,
        (S.card ! * (Fintype.card N - S.card - 1)! / (Fintype.card N)! : K) := by
  rw [shapleyValue_eq_sum_erase, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases hG.eq_zero_or_eq_one S with h | h
  · rcases hG.eq_zero_or_eq_one (insert i S) with h' | h' <;> simp [h, h']
  · simp [h, hG.worth_eq_one_of_subset (Finset.subset_insert i S) h]

/-- The index of Banzhaf, without a normalization: the average of the marginal contributions of
player `i` to all coalitions of the others.

Reference: Straffin, *Power and Stability in Politics* (1994), §1. -/
@[expose]
def banzhafValue (G : CoalitionalGame N K) (i : N) : K :=
  (∑ S ∈ (Finset.univ.erase i).powerset, (G.worth (insert i S) - G.worth S)) /
    2 ^ (Fintype.card N - 1)

/-- In a voting game, the index of Banzhaf is the share of the coalitions of the others that lose
without player `i` and win with this player.

Reference: Straffin, *Power and Stability in Politics* (1994), §1. -/
theorem IsVotingGame.banzhafValue_eq [DecidableEq K] (hG : G.IsVotingGame) (i : N) :
    G.banzhafValue i =
      ({S ∈ (Finset.univ.erase i).powerset | G.worth S = 0 ∧ G.worth (insert i S) = 1}.card : K) /
        2 ^ (Fintype.card N - 1) := by
  rw [banzhafValue, ← Finset.sum_boole]
  refine congrArg (· / _) (Finset.sum_congr rfl fun S _ => ?_)
  rcases hG.eq_zero_or_eq_one S with h | h
  · rcases hG.eq_zero_or_eq_one (insert i S) with h' | h' <;> simp [h, h']
  · simp [h, hG.worth_eq_one_of_subset (Finset.subset_insert i S) h]

/-- The index of Banzhaf is additive. -/
theorem banzhafValue_add (G H : CoalitionalGame N K) :
    (G + H).banzhafValue = G.banzhafValue + H.banzhafValue := by
  funext i
  simp only [banzhafValue, Pi.add_apply, worth_add, ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun S _ => by ring)

/-- In the unanimity game of `R`, each member has the Banzhaf index `1 / 2 ^ (|R| - 1)`.

Reference: Straffin, *Power and Stability in Politics* (1994), §3. -/
theorem banzhafValue_unanimityGame [CharZero K] (R : Finset N) (i : N) :
    (unanimityGame R : CoalitionalGame N K).banzhafValue i =
      if i ∈ R then 1 / 2 ^ (R.card - 1) else 0 := by
  classical
  rw [(isVotingGame_unanimityGame R).banzhafValue_eq]
  split_ifs with hi
  · -- The relevant coalitions are `R \ {i}` together with any players outside of `R`.
    have hcard : {S ∈ (Finset.univ.erase i).powerset |
        (unanimityGame R : CoalitionalGame N K).worth S = 0 ∧
          (unanimityGame R : CoalitionalGame N K).worth (insert i S) = 1} =
        Finset.Icc (R.erase i) (Finset.univ.erase i) := by
      ext S
      have hne : R.Nonempty := ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_powerset, unanimityGame, hne, true_and,
        Finset.mem_Icc, ite_eq_right_iff, one_ne_zero, imp_false,
        ite_eq_left_iff, zero_ne_one, not_not, Finset.subset_insert_iff]
      constructor
      · rintro ⟨h₁, -, h₂⟩
        exact ⟨h₂, h₁⟩
      · rintro ⟨h₂, h₁⟩
        exact ⟨h₁, fun h => Finset.notMem_erase i Finset.univ (h₁ (h hi)), h₂⟩
    have hR := Finset.card_le_univ R
    have hR₀ : 0 < R.card := Finset.card_pos.2 ⟨i, hi⟩
    rw [hcard, Finset.card_Icc_finset (Finset.erase_subset_erase i (Finset.subset_univ R)),
      Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      div_eq_div_iff (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero), one_mul]
    push_cast
    rw [← pow_add]
    congr 1
    omega
  · rw [Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero, zero_div]
    rintro S - ⟨h₁, h₂⟩
    simp only [unanimityGame, Finset.subset_insert_iff_of_notMem hi] at h₁ h₂
    exact zero_ne_one (h₁.symm.trans h₂)

end Index

/-! ### Dubey's theorem -/

section Transfer

variable [Field K] [LinearOrder K]

/-- A coalition is worth the larger one of its worths in the two games. In voting games, it wins if
it wins in one of them.

Reference: Winter, *The Shapley Value* (2002), §6. -/
@[expose]
def maxGame (G H : CoalitionalGame N K) : CoalitionalGame N K where
  worth S := max (G.worth S) (H.worth S)
  worth_empty := by simp

/-- A coalition is worth the smaller one of its worths in the two games. In voting games, it wins if
it wins in both.

Reference: Winter, *The Shapley Value* (2002), §6. -/
@[expose]
def minGame (G H : CoalitionalGame N K) : CoalitionalGame N K where
  worth S := min (G.worth S) (H.worth S)
  worth_empty := by simp

/-- The worths of the union and of the intersection add up to the worths in the two games. -/
theorem maxGame_add_minGame (G H : CoalitionalGame N K) : G.maxGame H + G.minGame H = G + H :=
  ext fun S => max_add_min (G.worth S) (H.worth S)

/-- Two voting games together give the same power as their union and their intersection.

Reference: Winter, *The Shapley Value* (2002), §6, where this is called modularity. -/
@[expose]
def HasTransfer (φ : CoalitionalGame N K → N → K) : Prop :=
  ∀ G H, G.IsVotingGame → H.IsVotingGame → φ (G.maxGame H) + φ (G.minGame H) = φ G + φ H

/-- Additive rules have the transfer property. -/
theorem hasTransfer_of_map_add {φ : CoalitionalGame N K → N → K}
    (h : ∀ G H, φ (G + H) = φ G + φ H) : HasTransfer φ := fun G H _ _ => by
  rw [← h, maxGame_add_minGame, h]

variable [IsStrictOrderedRing K] [DecidableEq N]

/-- **The power in unanimity games determines the power in all voting games**, if two rules have the
transfer property. Remove a minimal winning coalition from the list of winning coalitions, and use
induction.

Reference: Straffin, *Power and Stability in Politics* (1994), §3. -/
theorem HasTransfer.eq_of_unanimityGame [Finite N] {φ ψ : CoalitionalGame N K → N → K}
    (hφ : HasTransfer φ) (hψ : HasTransfer ψ) (h : ∀ R, φ (unanimityGame R) = ψ (unanimityGame R))
    {G : CoalitionalGame N K} (hG : G.IsVotingGame) : φ G = ψ G := by
  let := Fintype.ofFinite N
  induction hn : ({S | G.worth S = 1} : Finset (Finset N)).card using Nat.strong_induction_on
    generalizing G with
  | _ n ih =>
    subst hn
    rcases ({S | G.worth S = 1} : Finset (Finset N)).eq_empty_or_nonempty with hW | hW
    · have hzero : G = unanimityGame ∅ := ext fun S => by
        have hS : G.worth S ≠ 1 := fun hS => by
          simpa [hW] using (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩ :
            S ∈ ({S | G.worth S = 1} : Finset (Finset N)))
        simp [unanimityGame, (hG.eq_zero_or_eq_one S).resolve_right hS]
      rw [hzero, h]
    · obtain ⟨R, hR⟩ := Finset.exists_minimal hW
      have hRW : G.worth R = 1 := (Finset.mem_filter.1 hR.1).2
      have hmin {S : Finset N} (hS : G.worth S = 1) (hSR : S ⊆ R) : S = R :=
        hSR.antisymm (hR.2 (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩) hSR)
      have hne : R.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
        rw [h, worth_empty] at hRW
        exact zero_ne_one hRW
      -- The game in which `R` loses, and nothing else changes.
      let H : CoalitionalGame N K :=
        ⟨fun S => if S = R then 0 else G.worth S, by simp⟩
      have hH : H.IsVotingGame := by
        refine ⟨fun S => ?_, fun {S T} hST hS => ?_⟩
        · simp only [H]
          split_ifs
          exacts [.inl rfl, hG.eq_zero_or_eq_one S]
        · simp only [H] at hS ⊢
          split_ifs at hS with hSR
          · exact absurd hS zero_ne_one
          · refine (ite_eq_right fun hTR => hSR (hmin hS (hST.trans hTR.subset))).trans
              (hG.worth_eq_one_of_subset hST hS)
      have hU := isVotingGame_unanimityGame (K := K) R
      have hUH : ((unanimityGame R).minGame H).IsVotingGame := by
        refine ⟨fun S => ?_, fun {S T} hST hS => ?_⟩
        · rcases min_choice ((unanimityGame R : CoalitionalGame N K).worth S) (H.worth S) with h | h
          · exact (hU.eq_zero_or_eq_one S).imp h.trans h.trans
          · exact (hH.eq_zero_or_eq_one S).imp h.trans h.trans
        · have h₁ : (unanimityGame R : CoalitionalGame N K).worth S = 1 :=
            (hU.eq_zero_or_eq_one S).resolve_left fun h => by
              have := hS.symm.trans_le (min_le_left _ _)
              rw [h] at this
              exact not_le.2 zero_lt_one this
          have h₂ : H.worth S = 1 := (hH.eq_zero_or_eq_one S).resolve_left fun h => by
            have := hS.symm.trans_le (min_le_right _ _)
            rw [h] at this
            exact not_le.2 zero_lt_one this
          change min _ _ = _
          rw [hU.worth_eq_one_of_subset hST h₁, hH.worth_eq_one_of_subset hST h₂, min_self]
      have hmax : (unanimityGame R).maxGame H = G := ext fun S => by
        change max _ _ = _
        simp only [unanimityGame, H, hne, true_and]
        by_cases hSR : S = R
        · simp [hSR, hRW]
        · by_cases hRS : R ⊆ S
          · simp [hSR, hRS, hG.worth_eq_one_of_subset hRS hRW]
          · rcases hG.eq_zero_or_eq_one S with h | h <;> simp [hSR, hRS, h]
      have hlt {F : CoalitionalGame N K} (hFR : F.worth R ≠ 1)
          (hF : ∀ S, F.worth S = 1 → G.worth S = 1) :
          ({S | F.worth S = 1} : Finset (Finset N)).card <
            ({S | G.worth S = 1} : Finset (Finset N)).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.monotone_filter_right _ fun S _ => hF S, fun h => hFR ?_⟩)
        have := h.symm ▸ (Finset.mem_filter.2 ⟨Finset.mem_univ R, hRW⟩ :
          R ∈ ({S | G.worth S = 1} : Finset (Finset N)))
        exact (Finset.mem_filter.1 this).2
      have hHR : H.worth R = 0 := ite_eq_left rfl
      have hHG (S : Finset N) (hS : H.worth S = 1) : G.worth S = 1 := by
        simp only [H] at hS
        split_ifs at hS with hSR
        · exact absurd hS zero_ne_one
        · exact hS
      have e₁ := ih _ (hlt (F := H) (by simp [hHR]) hHG) hH rfl
      have e₂ := ih _ (hlt (F := (unanimityGame R).minGame H) (fun h => by
          have := h.symm.trans_le (min_le_right _ _)
          rw [hHR] at this
          exact not_le.2 zero_lt_one this) fun S hS => hHG S
            ((hH.eq_zero_or_eq_one S).resolve_left fun h => by
              have := hS.symm.trans_le (min_le_right _ _)
              rw [h] at this
              exact not_le.2 zero_lt_one this)) hUH rfl
      have h₁ := hφ _ _ hU hH
      have h₂ := hψ _ _ hU hH
      rw [hmax] at h₁ h₂
      rw [e₁, e₂, h, ← h₂] at h₁
      exact add_right_cancel h₁

variable [Fintype N]

/-- The axioms of Dubey for the power in voting games: efficiency, symmetry, null players and the
transfer property.

Reference: Winter, *The Shapley Value* (2002), §6. -/
structure SatisfiesDubeyAxioms (φ : CoalitionalGame N K → N → K) : Prop where
  /-- The total power is one, unless all players together lose. -/
  sum_eq : ∀ G : CoalitionalGame N K, G.IsVotingGame → ∑ i, φ G i = G.worth Finset.univ
  /-- Interchangeable players have the same power. -/
  eq_of_areInterchangeable : ∀ G : CoalitionalGame N K, G.IsVotingGame → ∀ i j,
    G.AreInterchangeable i j → φ G i = φ G j
  /-- Null players have no power. -/
  eq_zero_of_isNullPlayer : ∀ G : CoalitionalGame N K, G.IsVotingGame → ∀ i,
    G.IsNullPlayer i → φ G i = 0
  /-- Two games together give the same power as their union and their intersection. -/
  hasTransfer : HasTransfer φ

/-- The Shapley value satisfies the axioms of Dubey. -/
theorem satisfiesDubeyAxioms_shapleyValue :
    SatisfiesDubeyAxioms (shapleyValue : CoalitionalGame N K → N → K) where
  sum_eq G _ := satisfiesShapleyAxioms_shapleyValue.sum_eq G
  eq_of_areInterchangeable G _ := satisfiesShapleyAxioms_shapleyValue.eq_of_areInterchangeable G
  eq_zero_of_isNullPlayer G _ := satisfiesShapleyAxioms_shapleyValue.eq_zero_of_isNullPlayer G
  hasTransfer := hasTransfer_of_map_add satisfiesShapleyAxioms_shapleyValue.map_add

/-- **Dubey's theorem.** On voting games, the index of Shapley and Shubik is the only rule that
satisfies the axioms. Additivity makes no sense here, because the sum of two voting games is
usually not a voting game.

Reference: Winter, *The Shapley Value* (2002), §6. -/
theorem SatisfiesDubeyAxioms.eq_shapleyValue {φ : CoalitionalGame N K → N → K}
    (h : SatisfiesDubeyAxioms φ) {G : CoalitionalGame N K} (hG : G.IsVotingGame) :
    φ G = G.shapleyValue := by
  -- In unanimity games, the first three axioms are enough.
  have key {ψ : CoalitionalGame N K → N → K} (hψ : SatisfiesDubeyAxioms ψ) (R : Finset N) (i : N) :
      ψ (unanimityGame R) i = if i ∈ R then 1 / (R.card : K) else 0 := by
    have hR := isVotingGame_unanimityGame (K := K) R
    have hnull (j : N) (hj : j ∉ R) : ψ (unanimityGame R) j = 0 :=
      hψ.eq_zero_of_isNullPlayer _ hR j fun S => by
        simp only [unanimityGame, Finset.subset_insert_iff_of_notMem hj]
    split_ifs with hi
    · have hsym (j : N) (hj : j ∈ R) : ψ (unanimityGame R) j = ψ (unanimityGame R) i := by
        refine hψ.eq_of_areInterchangeable _ hR j i fun S hjS hiS => ?_
        rcases eq_or_ne j i with rfl | hji
        · rfl
        · have h₁ : ¬ R ⊆ insert j S := fun hR =>
            (Finset.mem_insert.mp (hR hi)).elim hji.symm hiS
          have h₂ : ¬ R ⊆ insert i S := fun hR => (Finset.mem_insert.mp (hR hj)).elim hji hjS
          simp only [unanimityGame, h₁, h₂, and_false]
      have hne : R.Nonempty := ⟨i, hi⟩
      have hsum := hψ.sum_eq _ hR
      rw [← Finset.sum_subset (Finset.subset_univ R) fun j _ hj => hnull j hj,
        Finset.sum_congr rfl hsym, Finset.sum_const, nsmul_eq_mul] at hsum
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hne.card_ne_zero), mul_comm, hsum]
      simp [unanimityGame, hne]
    · exact hnull i hi
  exact h.hasTransfer.eq_of_unanimityGame satisfiesDubeyAxioms_shapleyValue.hasTransfer
    (fun R => funext fun i => (key h R i).trans (key satisfiesDubeyAxioms_shapleyValue R i).symm) hG

/-- **The theorem of Dubey and Shapley.** On voting games, the index of Banzhaf is the only rule
with the transfer property that gives each member of `R` the power `1 / 2 ^ (|R| - 1)` in the
unanimity game of `R`, and nothing to the others.

Reference: Straffin, *Power and Stability in Politics* (1994), Theorem 3.2. -/
theorem HasTransfer.eq_banzhafValue {φ : CoalitionalGame N K → N → K} (h : HasTransfer φ)
    (hR : ∀ R i, φ (unanimityGame R) i = if i ∈ R then 1 / 2 ^ (R.card - 1) else 0)
    {G : CoalitionalGame N K} (hG : G.IsVotingGame) : φ G = G.banzhafValue :=
  h.eq_of_unanimityGame (hasTransfer_of_map_add banzhafValue_add)
    (fun R => funext fun i => (hR R i).trans (banzhafValue_unanimityGame R i).symm) hG

end Transfer

end

end GameTheoryLib.CoalitionalGame
