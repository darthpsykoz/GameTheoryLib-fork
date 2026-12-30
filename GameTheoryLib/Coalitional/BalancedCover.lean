module

public import GameTheoryLib.Coalitional.Balanced
public import GameTheoryLib.Coalitional.CoalitionStructure
public import GameTheoryLib.Coalitional.TotallyBalanced
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# How much is missing for a nonempty core

If the core is empty, then all players together are not worth enough. The stable worth is the
largest sum of the worths of the coalitions with balanced weights. It is also the smallest total
payoff with which each coalition can get at least its worth. In the balanced cover of a game, all
players together have the stable worth. The core of the game is not empty if and only if the game is
its own balanced cover.

In the totally balanced cover, each coalition has the stable worth of its subgame. This is the
smallest totally balanced game in which no coalition is worth less than before.
-/

open Set

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [DecidableEq N]

section Stable

variable [Fintype N]

/-- The **stable worth** of a game is the largest weighted sum of the worths of all coalitions, for
balanced weights.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (18.81), for the coalition of
all players. -/
@[expose]
noncomputable def stableWorth (G : CoalitionalGame N ℝ) : ℝ :=
  sSup ((fun w : Finset N → ℝ => ∑ S, w S * G.worth S) '' {w | IsBalancedWeights w})

variable {G : CoalitionalGame N ℝ} {w : Finset N → ℝ} {x : N → ℝ}

private theorem IsBalancedWeights.le_one (hw : IsBalancedWeights w) {S : Finset N}
    (hS : S.Nonempty) : w S ≤ 1 := by
  obtain ⟨i, hi⟩ := hS
  rw [← hw.sum_eq_one i]
  exact Finset.single_le_sum (f := w) (fun T _ => hw.nonneg T) (by simpa using hi)

private theorem isBalancedWeights_single :
    IsBalancedWeights (Pi.single Finset.univ 1 : Finset N → ℝ) where
  nonneg S := by
    rw [Pi.single_apply]
    split <;> norm_num
  sum_eq_one i := by simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The largest weighted sum exists. -/
theorem isGreatest_stableWorth (G : CoalitionalGame N ℝ) :
    IsGreatest ((fun w : Finset N → ℝ => ∑ S, w S * G.worth S) '' {w | IsBalancedWeights w})
      G.stableWorth := by
  -- The weight of the empty coalition does not matter, so it can be zero.
  let A : Set (Finset N → ℝ) := {w | IsBalancedWeights w ∧ w ∅ = 0}
  have himage : (fun w : Finset N → ℝ => ∑ S, w S * G.worth S) '' {w | IsBalancedWeights w} =
      (fun w : Finset N → ℝ => ∑ S, w S * G.worth S) '' A := by
    refine Subset.antisymm ?_ (image_mono fun w hw => hw.1)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨Function.update w ∅ 0, ⟨⟨fun S => ?_, fun i => ?_⟩, by simp⟩, ?_⟩
    · rw [Function.update_apply]
      split
      exacts [le_rfl, hw.nonneg S]
    · rw [← hw.sum_eq_one i]
      refine Finset.sum_congr rfl fun S hS => Function.update_of_ne ?_ _ _
      rintro rfl
      simp at hS
    · refine Finset.sum_congr rfl fun S _ => ?_
      rcases eq_or_ne S ∅ with rfl | hS
      · simp
      · rw [Function.update_of_ne hS]
  have hcompact : IsCompact A := by
    refine (isCompact_Icc (a := (0 : Finset N → ℝ)) (b := fun _ => 1)).of_isClosed_subset ?_
      fun w hw => ⟨hw.1.nonneg, fun S => ?_⟩
    · have : A = (⋂ S, {w | 0 ≤ w S}) ∩ (⋂ i, {w | ∑ S with i ∈ S, w S = 1}) ∩ {w | w ∅ = 0} := by
        ext w
        simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq]
        exact and_congr_left fun _ => ⟨fun h => ⟨h.nonneg, h.sum_eq_one⟩, fun h => ⟨h.1, h.2⟩⟩
      rw [this]
      exact ((isClosed_iInter fun S => isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))).inter
          (isClosed_eq (by fun_prop) (by fun_prop))
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · exact hw.2.trans_le zero_le_one
      · exact hw.1.le_one hS
  rw [stableWorth, himage]
  refine (hcompact.image (by fun_prop)).isGreatest_sSup ?_
  rw [← himage]
  exact ⟨_, _, isBalancedWeights_single, rfl⟩

theorem IsBalancedWeights.sum_le_stableWorth (hw : IsBalancedWeights w) :
    ∑ S, w S * G.worth S ≤ G.stableWorth :=
  G.isGreatest_stableWorth.2 ⟨w, hw, rfl⟩

/-- All players together are worth at most the stable worth. -/
theorem worth_univ_le_stableWorth (G : CoalitionalGame N ℝ) :
    G.worth Finset.univ ≤ G.stableWorth := by
  simpa [Pi.single_apply] using isBalancedWeights_single.sum_le_stableWorth (G := G)

/-- If each coalition gets at least its worth, then the total payoff is at least the stable
worth. -/
theorem stableWorth_le_sum (hx : ∀ S, G.worth S ≤ ∑ i ∈ S, x i) : G.stableWorth ≤ ∑ i, x i := by
  obtain ⟨w, hw, hsum⟩ := G.isGreatest_stableWorth.1
  rw [← hsum, ← hw.sum_mul_sum x]
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hx S) (hw.nonneg S)

/-- The **balanced cover** of a game. All players together have the stable worth, and all other
coalitions keep their worth.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.33. -/
@[expose]
noncomputable def balancedCover (G : CoalitionalGame N ℝ) : CoalitionalGame N ℝ where
  worth S := if S = Finset.univ then G.stableWorth else G.worth S
  worth_empty := by
    split
    case isFalse => exact G.worth_empty
    case isTrue h =>
      obtain ⟨w, -, hsum⟩ := G.isGreatest_stableWorth.1
      have : IsEmpty N := Finset.univ_eq_empty_iff.1 h.symm
      rw [← hsum]
      exact Finset.sum_eq_zero fun S _ => by rw [S.eq_empty_of_isEmpty, G.worth_empty, mul_zero]

@[simp]
theorem worth_univ_balancedCover (G : CoalitionalGame N ℝ) :
    G.balancedCover.worth Finset.univ = G.stableWorth := ite_eq_left rfl

theorem worth_balancedCover_of_ne {S : Finset N} (hS : S ≠ Finset.univ) :
    G.balancedCover.worth S = G.worth S := ite_eq_right hS

theorem worth_le_worth_balancedCover (S : Finset N) : G.worth S ≤ G.balancedCover.worth S := by
  rcases eq_or_ne S Finset.univ with rfl | hS
  · exact G.worth_univ_le_stableWorth.trans_eq G.worth_univ_balancedCover.symm
  · exact (worth_balancedCover_of_ne hS).ge

/-- The core of the balanced cover is not empty. -/
theorem core_balancedCover_nonempty (G : CoalitionalGame N ℝ) : G.balancedCover.core.Nonempty := by
  refine core_nonempty_iff_isBalanced.2 fun w hw => ?_
  rw [worth_univ_balancedCover]
  set a := w Finset.univ
  have hsplit (H : CoalitionalGame N ℝ) : ∑ S, w S * H.worth S = a * H.worth Finset.univ +
      ∑ S ∈ Finset.univ.erase Finset.univ, w S * H.worth S :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hrest : ∑ S ∈ Finset.univ.erase Finset.univ, w S * G.balancedCover.worth S =
      ∑ S ∈ Finset.univ.erase Finset.univ, w S * G.worth S :=
    Finset.sum_congr rfl fun S hS => by rw [worth_balancedCover_of_ne (Finset.ne_of_mem_erase hS)]
  rw [hsplit, hrest, worth_univ_balancedCover]
  rcases isEmpty_or_nonempty N with hN | hN
  · have h0 (S : Finset N) : G.worth S = 0 := by rw [S.eq_empty_of_isEmpty, G.worth_empty]
    have : G.stableWorth = 0 := by
      rw [← worth_univ_balancedCover, (Finset.univ : Finset N).eq_empty_of_isEmpty, worth_empty]
    simp [h0, this]
  have ha : a ≤ 1 := hw.le_one Finset.univ_nonempty
  rcases ha.eq_or_lt with ha | ha
  · -- All players always work together.
    have h0 : ∑ S ∈ Finset.univ.erase Finset.univ, w S * G.worth S = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      · have h := hw.sum_eq_one i
        rw [← Finset.add_sum_erase _ _ (by simp : Finset.univ ∈ ({S | i ∈ S} : Finset (Finset N)))]
          at h
        have h' := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => hw.nonneg T).1
          (by linarith : ∑ T ∈ ({S | i ∈ S} : Finset (Finset N)).erase Finset.univ, w T = 0) S
          (by simpa [hi] using Finset.ne_of_mem_erase hS)
        rw [h', zero_mul]
    rw [h0, ha]
    linarith
  · -- Without the coalition of all players, the other weights can be enlarged.
    have hpos : 0 < 1 - a := sub_pos.2 ha
    have hw' : IsBalancedWeights fun S => if S = Finset.univ then 0 else w S / (1 - a) := by
      refine ⟨fun S => ?_, fun i => ?_⟩
      · split
        exacts [le_rfl, div_nonneg (hw.nonneg S) hpos.le]
      · have h := hw.sum_eq_one i
        have hmem : Finset.univ ∈ ({S | i ∈ S} : Finset (Finset N)) := by simp
        rw [← Finset.add_sum_erase _ _ hmem] at h ⊢
        rw [ite_eq_left rfl, zero_add, Finset.sum_congr rfl fun S hS =>
          ite_eq_right (Finset.ne_of_mem_erase hS), ← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
        linarith
    have h := hw'.sum_le_stableWorth (G := G)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)] at h
    simp only [↓reduceIte, zero_mul, zero_add] at h
    rw [Finset.sum_congr rfl fun S hS => by rw [ite_eq_right (Finset.ne_of_mem_erase hS),
      div_mul_eq_mul_div], ← Finset.sum_div, div_le_iff₀ hpos] at h
    linarith

/-- The stable worth is the smallest total payoff with which each coalition gets at least its
worth. -/
theorem isLeast_stableWorth (G : CoalitionalGame N ℝ) :
    IsLeast ((fun x : N → ℝ => ∑ i, x i) '' {x | ∀ S, G.worth S ≤ ∑ i ∈ S, x i})
      G.stableWorth := by
  obtain ⟨x, hx, hxS⟩ := G.core_balancedCover_nonempty
  refine ⟨⟨x, fun S => (worth_le_worth_balancedCover S).trans (hxS S), ?_⟩, ?_⟩
  · exact hx.trans G.worth_univ_balancedCover
  · rintro _ ⟨y, hy, rfl⟩
    exact stableWorth_le_sum hy

/-- **The core is not empty if and only if all players together have the stable worth.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.34. -/
theorem core_nonempty_iff_stableWorth_eq :
    G.core.Nonempty ↔ G.stableWorth = G.worth Finset.univ := by
  constructor
  · rintro ⟨x, hx, hxS⟩
    exact ((stableWorth_le_sum hxS).trans_eq hx).antisymm G.worth_univ_le_stableWorth
  · intro h
    obtain ⟨⟨x, hxS, hx⟩, -⟩ := G.isLeast_stableWorth
    exact ⟨x, hx.trans h, hxS⟩

end Stable

/-- The **totally balanced cover** of a game. Each coalition has the stable worth of its subgame.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.35. -/
@[expose]
noncomputable def totallyBalancedCover (G : CoalitionalGame N ℝ) : CoalitionalGame N ℝ where
  worth S := (G.subgame S).stableWorth
  worth_empty := by
    rw [← worth_univ_balancedCover, (Finset.univ : Finset (∅ : Finset N)).eq_empty_of_isEmpty,
      worth_empty]

variable {G H : CoalitionalGame N ℝ} {S : Finset N}

omit [DecidableEq N] in
private theorem worth_subgame_univ : (G.subgame S).worth Finset.univ = G.worth S := by
  simp only [subgame]
  congr 1
  ext i
  simp

/-- A coalition `S` needs the worth in the totally balanced cover to give each smaller coalition at
least its worth. -/
theorem isLeast_worth_totallyBalancedCover (G : CoalitionalGame N ℝ) (S : Finset N) :
    IsLeast ((fun x : N → ℝ => ∑ i ∈ S, x i) '' {x | ∀ R ⊆ S, G.worth R ≤ ∑ i ∈ R, x i})
      (G.totallyBalancedCover.worth S) := by
  obtain ⟨⟨x, hxR, hx⟩, hle⟩ := (G.subgame S).isLeast_stableWorth
  refine ⟨⟨fun i => if h : i ∈ S then x ⟨i, h⟩ else 0, fun R hR => ?_, ?_⟩, ?_⟩
  · have h := hxR (R.subtype (· ∈ S))
    simp only [subgame, Finset.subtype_map_of_mem hR] at h
    refine h.trans_eq ?_
    rw [← Finset.sum_subtype_of_mem _ hR]
    exact Finset.sum_congr rfl fun i _ => by simp
  · change ∑ i ∈ S, _ = _
    rw [← Finset.sum_coe_sort S]
    exact (Finset.sum_congr rfl fun i _ => by simp).trans hx
  · rintro _ ⟨y, hy, rfl⟩
    refine hle ⟨fun i => y i, fun R => ?_, Finset.sum_coe_sort S y⟩
    refine (hy _ fun i hi => ?_).trans_eq (by simp)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact j.2

/-- No coalition is worth less in the totally balanced cover.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.31 (b). -/
theorem worth_le_worth_totallyBalancedCover (S : Finset N) :
    G.worth S ≤ G.totallyBalancedCover.worth S :=
  worth_subgame_univ.symm.trans_le (worth_univ_le_stableWorth _)

/-- The totally balanced cover is totally balanced.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.31 (a). -/
theorem isTotallyBalanced_totallyBalancedCover (G : CoalitionalGame N ℝ) :
    G.totallyBalancedCover.IsTotallyBalanced := by
  refine isTotallyBalanced_iff.2 fun S => ?_
  obtain ⟨⟨x, hxR, hx⟩, -⟩ := G.isLeast_worth_totallyBalancedCover S
  exact ⟨x, hx, fun R hR => (G.isLeast_worth_totallyBalancedCover R).2
    ⟨x, fun T hT => hxR T (hT.trans hR), rfl⟩⟩

/-- The totally balanced cover is the smallest totally balanced game in which no coalition is worth
less.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.31 (c). -/
theorem worth_totallyBalancedCover_le (hH : H.IsTotallyBalanced)
    (h : ∀ S, G.worth S ≤ H.worth S) (S : Finset N) :
    G.totallyBalancedCover.worth S ≤ H.worth S := by
  obtain ⟨x, hx, hxR⟩ := isTotallyBalanced_iff.1 hH S
  exact (G.isLeast_worth_totallyBalancedCover S).2
    ⟨x, fun R hR => (h R).trans (hxR R hR), hx⟩

/-- **A game is totally balanced if and only if it is its own totally balanced cover.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.36. -/
theorem totallyBalancedCover_eq_iff : G.totallyBalancedCover = G ↔ G.IsTotallyBalanced :=
  ⟨fun h => h ▸ G.isTotallyBalanced_totallyBalancedCover, fun h => ext fun S =>
    (worth_totallyBalancedCover_le h (fun _ => le_rfl) S).antisymm
      (worth_le_worth_totallyBalancedCover S)⟩

/-- Every totally balanced game is superadditive. -/
theorem IsTotallyBalanced.isSuperadditive (h : G.IsTotallyBalanced) : G.IsSuperadditive := by
  intro S T hST
  obtain ⟨x, hx, hxR⟩ := isTotallyBalanced_iff.1 h (S ∪ T)
  rw [← hx, Finset.sum_union hST]
  exact add_le_add (hxR S Finset.subset_union_left) (hxR T Finset.subset_union_right)

/-- The superadditive cover is at most the totally balanced cover. -/
theorem worth_superadditiveCover_le_worth_totallyBalancedCover (S : Finset N) :
    G.superadditiveCover.worth S ≤ G.totallyBalancedCover.worth S :=
  worth_superadditiveCover_le G.isTotallyBalanced_totallyBalancedCover.isSuperadditive
    worth_le_worth_totallyBalancedCover S

end

end GameTheoryLib.CoalitionalGame
