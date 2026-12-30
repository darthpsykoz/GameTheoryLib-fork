module

public import GameTheoryLib.Coalitional.Market
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Bool.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A market for gloves

Each player owns one glove, for the left hand or for the right hand. A pair of gloves is worth one
unit of money, and a single glove is worth nothing. This is a market with two goods. If there are
fewer left gloves than right gloves, then the core consists of one vector, and the owners of the
left gloves get everything. This extends `GameTheoryLib.Examples.Coalitional.Glove`, where there are
one left glove and two right gloves.

A second game shows that a nonempty core of the whole game is not enough for a market.
-/

namespace GameTheoryLib.Examples.GloveMarket

open CoalitionalGame Set
open scoped Finset

public section

variable {N : Type*} {hand : N → Bool}

/-- The market for gloves. Player `i` owns a left glove if `hand i` is true, and a right glove
otherwise. -/
@[expose]
def market (hand : N → Bool) : Market N Bool where
  endowment i := Pi.single (hand i) 1
  endowment_nonneg _ := Pi.single_nonneg.2 zero_le_one
  production _ x := min (x true) (x false)
  continuousOn_production _ := by fun_prop
  concaveOn_production _ := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb _ => le_min ?_ ?_⟩
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)

/-- A coalition is worth the number of pairs that it can make. -/
theorem worth_eq (S : Finset N) : (market hand).game.worth S =
    min (#{i ∈ S | hand i = true} : ℝ) #{i ∈ S | hand i = false} := by
  rw [Market.worth_game_of_superadditive (u := fun x => min (x true) (x false)) (fun _ => rfl)
    (by simp) fun x y _ _ => le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
      (add_le_add (min_le_right _ _) (min_le_right _ _))]
  have h (b : Bool) : (∑ i ∈ S, (market hand).endowment i) b = (#{i ∈ S | hand i = b} : ℝ) := by
    simp only [market, Finset.sum_apply, Pi.single_apply, Finset.sum_boole, @eq_comm _ b]
  rw [h, h]

/-- If there are fewer left gloves than right gloves, then the owners of the left gloves get
everything in the core. -/
theorem core_eq [Fintype N] (h : #{i | hand i = true} < #{i | hand i = false}) :
    (market hand).game.core = {fun i => if hand i then 1 else 0} := by
  classical
  have huniv : (market hand).game.worth Finset.univ = #{i | hand i = true} := by
    rw [worth_eq, min_eq_left (Nat.cast_le.2 h.le)]
  refine Subset.antisymm (fun x ⟨hx, hS⟩ => ?_) (singleton_subset_iff.2 ⟨?_, fun S => ?_⟩)
  · have hright (j : N) (hj : hand j = false) : x j = 0 := by
      have h₁ := hS {j}
      have h₂ := hS (Finset.univ.erase j)
      rw [worth_eq] at h₁ h₂
      rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hj]),
        Finset.card_erase_of_mem (by simpa using hj),
        min_eq_left (Nat.cast_le.2 (Nat.le_sub_one_of_lt h))] at h₂
      have h₃ := Finset.sum_erase_add _ x (Finset.mem_univ j)
      simp only [Finset.sum_singleton, Finset.filter_singleton, hj] at h₁
      norm_num at h₁
      linarith
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (h.trans_le' (Nat.zero_le _))
    replace hj : hand j = false := by simpa using hj
    have hleft (i : N) (hi : hand i = true) : 1 ≤ x i := by
      have hij : i ≠ j := fun h => by simp [h, hj] at hi
      have h₁ := hS {i, j}
      rw [worth_eq, Finset.sum_pair hij, hright j hj, add_zero] at h₁
      simpa [Finset.filter_insert, Finset.filter_singleton, hi, hj] using h₁
    have hle (i : N) : (if hand i then 1 else 0 : ℝ) ≤ x i := by
      by_cases hi : hand i
      · simpa [hi] using hleft i hi
      · simpa [hi] using (hright i (by simpa using hi)).ge
    have hsum : ∑ i, (if hand i then 1 else 0 : ℝ) = ∑ i, x i := by
      rw [hx, huniv]
      simp
    exact funext fun i =>
      ((Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 hsum i (Finset.mem_univ i)).symm
  · rw [huniv]
    simp
  · rw [worth_eq]
    exact (min_le_left _ _).trans_eq (by simp)

/-- Three players get `10` each on their own, `15` in pairs, and `90` together. -/
@[expose]
def pairsLose : CoalitionalGame (Fin 3) ℝ where
  worth S := match #S with
    | 0 => 0
    | 1 => 10
    | 2 => 15
    | _ => 90
  worth_empty := rfl

/-- The core of this game is not empty, but two players would not work together. So the game does
not come from a market.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 18.32. -/
theorem pairsLose_core_nonempty_and_not_isTotallyBalanced :
    pairsLose.core.Nonempty ∧ ¬ pairsLose.IsTotallyBalanced := by
  constructor
  · refine ⟨fun _ => 30, by norm_num [pairsLose], fun S => ?_⟩
    have hS : #S ≤ 3 := card_finset_fin_le S
    simp only [pairsLose, Finset.sum_const, nsmul_eq_mul]
    interval_cases #S <;> norm_num
  · intro h
    obtain ⟨x, hx, hR⟩ := isTotallyBalanced_iff.1 h {0, 1}
    have h₀ := hR {0} (by simp)
    have h₁ := hR {1} (by simp)
    rw [Finset.sum_pair (by decide)] at hx
    simp [pairsLose] at hx h₀ h₁
    linarith

end

end GameTheoryLib.Examples.GloveMarket
