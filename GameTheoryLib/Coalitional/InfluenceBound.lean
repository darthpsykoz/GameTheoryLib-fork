module

public import GameTheoryLib.Coalitional.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SetFamily.Compression.Down
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Not all players can have a small influence

Let `p` be the probability that a random vote gives the answer yes. If `p` is not close to zero or
one, then the votes must matter. This file proves a bound of Hart: the influences of all players
together are at least `2 * p * log₂ (1 / p)` (`le_sum_influence`). For `p = 1 / 2`, the sum is at
least one. So some player has at least the influence `1 / n`, where `n` is the number of players
(`exists_one_div_le_influence`).

The bound for the sum cannot be better. There is equality if the answer is yes exactly when all
members of a fixed group vote yes (`sum_influence_superset`). For a group with one member, this is
a dictator.

In other words, the groups of players are the corners of a cube, and between `m` corners there are
at most `m * log₂ m / 2` edges of the cube. The proof divides the cube into two halves
and uses induction.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, §4.1, page 1375, states this result of Hart (1976) for `p = 1 / 2`, without a proof. The
proof here is our own.
-/

namespace GameTheoryLib.Coalitional

public section

open Finset

section Edges

variable {N : Type*} [DecidableEq N]

/-- The inequality for the two halves of the cube. -/
private theorem mul_logb_add_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.logb 2 a + b * Real.logb 2 b + 2 * a ≤ (a + b) * Real.logb 2 (a + b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hb : 0 < b := ha.trans_le hab
  have h₁ : Real.logb 2 a + 1 ≤ Real.logb 2 (a + b) := by
    rw [← Real.logb_self_eq_one one_lt_two, ← Real.logb_mul ha.ne' two_ne_zero]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have h₂ : Real.logb 2 b + a / b ≤ Real.logb 2 (a + b) := by
    have h₃ : (2 : ℝ) ^ (a / b) ≤ 1 + a / b := by
      have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (p := a / b) (by positivity)
        ((div_le_one hb).2 hab)
      norm_num at this
      exact this
    have h₄ : a + b = b * (1 + a / b) := by field_simp; ring
    rw [h₄, Real.logb_mul hb.ne' (by positivity)]
    gcongr
    exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 h₃
  have h₅ : b * (a / b) = a := mul_div_cancel₀ a hb.ne'
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_left h₂ hb.le]

/-- The groups in `W` that stay in `W` if player `i` changes the vote. -/
private def keep (i : N) (W : Finset (Finset N)) : Finset (Finset N) :=
  {S ∈ W | (if i ∈ S then S.erase i else insert i S) ∈ W}

private theorem card_keep_self (i : N) (W : Finset (Finset N)) :
    #(keep i W) = 2 * #(W.memberSubfamily i ∩ W.nonMemberSubfamily i) := by
  have hmem : (keep i W).memberSubfamily i = W.memberSubfamily i ∩ W.nonMemberSubfamily i := by
    ext S
    by_cases hi : i ∈ S <;> simp [keep, hi]
  have hnon : (keep i W).nonMemberSubfamily i = W.memberSubfamily i ∩ W.nonMemberSubfamily i := by
    ext S
    by_cases hi : i ∈ S <;> simp [keep, hi, and_comm]
  rw [← card_memberSubfamily_add_card_nonMemberSubfamily i, hmem, hnon, two_mul]

private theorem card_keep_of_ne {i j : N} (hij : i ≠ j) (W : Finset (Finset N)) :
    #(keep i W) = #(keep i (W.memberSubfamily j)) + #(keep i (W.nonMemberSubfamily j)) := by
  have hmem : (keep i W).memberSubfamily j = keep i (W.memberSubfamily j) := by
    ext S
    by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;>
      simp [keep, hj, hi, hij, hij.symm, erase_insert_of_ne, Finset.insert_comm]
  have hnon : (keep i W).nonMemberSubfamily j = keep i (W.nonMemberSubfamily j) := by
    ext S
    by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;> simp [keep, hj, hi, hij.symm]
  rw [← card_memberSubfamily_add_card_nonMemberSubfamily j, hmem, hnon]

/-- **The edge inequality for the cube.** Let `W` be a family of `m` groups. For each player `i`,
count the groups in `W` that stay in `W` if `i` enters or leaves. The sum of these numbers is at
most `m * log₂ m`. -/
private theorem sum_card_keep_le (V : Finset N) (W : Finset (Finset N)) (hW : ∀ S ∈ W, S ⊆ V) :
    ∑ i ∈ V, (#(keep i W) : ℝ) ≤ #W * Real.logb 2 #W := by
  induction V using Finset.induction_on generalizing W with
  | empty =>
    rw [sum_empty]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rcases Nat.eq_zero_or_pos #W with h | h
    · simp [h]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  | insert j V hj ih =>
    have h₁ := ih (W.memberSubfamily j) fun S hS => by
      obtain ⟨hS, hjS⟩ := mem_memberSubfamily.1 hS
      exact (subset_insert_iff_of_notMem hjS).1 ((subset_insert _ _).trans (hW _ hS))
    have h₂ := ih (W.nonMemberSubfamily j) fun S hS => by
      obtain ⟨hS, hjS⟩ := mem_nonMemberSubfamily.1 hS
      exact (subset_insert_iff_of_notMem hjS).1 (hW _ hS)
    have h₃ : ∑ i ∈ V, (#(keep i W) : ℝ) = ∑ i ∈ V, (#(keep i (W.memberSubfamily j)) : ℝ) +
        ∑ i ∈ V, (#(keep i (W.nonMemberSubfamily j)) : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [card_keep_of_ne (fun h : i = j => hj (h ▸ hi)), Nat.cast_add]
    rw [sum_insert hj, h₃, card_keep_self,
      ← card_memberSubfamily_add_card_nonMemberSubfamily j W]
    have h₄ : (#(W.memberSubfamily j ∩ W.nonMemberSubfamily j) : ℝ) ≤ #(W.memberSubfamily j) :=
      Nat.cast_le.2 (card_le_card inter_subset_left)
    have h₅ : (#(W.memberSubfamily j ∩ W.nonMemberSubfamily j) : ℝ) ≤ #(W.nonMemberSubfamily j) :=
      Nat.cast_le.2 (card_le_card inter_subset_right)
    push_cast
    rcases le_total (#(W.memberSubfamily j) : ℝ) #(W.nonMemberSubfamily j) with h | h
    · linarith [mul_logb_add_le (Nat.cast_nonneg _) h]
    · have := mul_logb_add_le (Nat.cast_nonneg _) h
      rw [add_comm (#(W.nonMemberSubfamily j) : ℝ)] at this
      linarith

end Edges

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The influence of a player counts the groups in `W` that leave `W` if the player changes the
vote. -/
private theorem influence_singleton_eq_keep (W : Finset (Finset N)) (i : N) :
    influence W {i} = 2 * (#W - #(keep i W)) / 2 ^ Fintype.card N := by
  set flip : Finset N → Finset N := fun S => if i ∈ S then S.erase i else insert i S with hflip
  have hinv (S : Finset N) : flip (flip S) = S := by
    by_cases hi : i ∈ S <;> simp [hflip, hi]
  have hmem (S : Finset N) : (S.erase i ∈ W ↔ insert i S ∈ W) ↔ (S ∈ W ↔ flip S ∈ W) := by
    by_cases hi : i ∈ S
    · simp [hflip, hi, iff_comm]
    · simp [hflip, hi]
  have hkeep : #(W.filter fun S => flip S ∉ W) = #W - #(keep i W) := by
    have := card_filter_add_card_filter_not (s := W) fun S => flip S ∈ W
    rw [← this, keep, Nat.add_sub_cancel_left]
  have hle : #(keep i W) ≤ #W := card_le_card (filter_subset _ _)
  have hout : #({S | S ∉ W ∧ flip S ∈ W} : Finset (Finset N)) = #(W.filter fun S => flip S ∉ W) :=
    card_nbij' flip flip (fun S hS => by simpa [hinv, and_comm] using hS)
      (fun S hS => by simpa [hinv, and_comm] using hS) (fun S _ => hinv S) fun S _ => hinv S
  have hset : ({S | ¬(S.erase i ∈ W ↔ insert i S ∈ W)} : Finset (Finset N)) =
      (W.filter fun S => flip S ∉ W) ∪ ({S | S ∉ W ∧ flip S ∈ W} : Finset (Finset N)) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_union, hmem]
    tauto
  have hdisj : Disjoint (W.filter fun S => flip S ∉ W)
      ({S | S ∉ W ∧ flip S ∈ W} : Finset (Finset N)) :=
    disjoint_left.2 fun S hS hS' => (mem_filter.1 hS').2.1 (mem_filter.1 hS).1
  rw [influence_singleton, hset, card_union_of_disjoint hdisj, hout, hkeep, ← two_mul,
    Nat.cast_mul, Nat.cast_sub hle, Nat.cast_ofNat]

/-- **Hart's bound for the influences.** Let `p` be the probability that a random vote gives the
answer yes. Then the influences of all players together are at least `2 * p * log₂ (1 / p)`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.1, page 1375 (Hart 1976). -/
theorem le_sum_influence (W : Finset (Finset N)) {p : ℝ} (hp : p = #W / 2 ^ Fintype.card N) :
    2 * p * Real.logb 2 (1 / p) ≤ ∑ i, influence W {i} := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp only [hp, card_empty, Nat.cast_zero, zero_div, mul_zero, zero_mul]
    exact sum_nonneg fun i _ => influence_nonneg _ _
  have hW' : (0 : ℝ) < #W := by exact_mod_cast hW.card_pos
  have h₁ := sum_card_keep_le univ W fun S _ => subset_univ S
  have h₂ : Real.logb 2 (1 / p) = Fintype.card N - Real.logb 2 #W := by
    rw [hp, one_div_div, Real.logb_div (by positivity) hW'.ne', Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  rw [sum_congr rfl fun i _ => influence_singleton_eq_keep W i, ← sum_div, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h₂, hp, mul_div_assoc', div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

/-- **Some vote matters.** If yes and no have the same probability in a random vote, then some
player has at least the influence `1 / n`, where `n` is the number of players.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.1, page 1375. The source also
states the better bound `c * log n / n` of Kahn, Kalai and Linial, which is not proved here. -/
theorem exists_one_div_le_influence (W : Finset (Finset N)) (hW : 2 * #W = 2 ^ Fintype.card N) :
    ∃ i, 1 / (Fintype.card N : ℝ) ≤ influence W {i} := by
  have hp : (1 / 2 : ℝ) = #W / 2 ^ Fintype.card N := by
    rw [eq_div_iff (by positivity)]
    have : (2 * #W : ℝ) = 2 ^ Fintype.card N := by exact_mod_cast hW
    linarith
  have h₁ := le_sum_influence W hp
  norm_num at h₁
  have hN : 0 < Fintype.card N := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at hW
    omega
  have : Nonempty N := Fintype.card_pos_iff.1 hN
  by_contra! h
  have h₂ := sum_lt_sum_of_nonempty univ_nonempty fun i (_ : i ∈ (univ : Finset N)) => h i
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel (by positivity)] at h₂
  linarith

/-- **The bound cannot be better.** If the answer is yes exactly when all members of `R` vote yes,
then there is equality in Hart's bound. The probability of yes is `1 / 2 ^ r`, and the influences
have the sum `2 * r / 2 ^ r`, where `r` is the size of `R`. -/
theorem sum_influence_superset (R : Finset N) :
    (#{S : Finset N | R ⊆ S} : ℝ) / 2 ^ Fintype.card N = 1 / 2 ^ #R ∧
      ∑ i, influence {S : Finset N | R ⊆ S} {i} = 2 * (1 / 2 ^ #R) * Real.logb 2 (2 ^ #R) := by
  set W : Finset (Finset N) := {S | R ⊆ S}
  have hp : (#W : ℝ) / 2 ^ Fintype.card N = 1 / 2 ^ #R := by
    have h₁ : W = Icc R univ := by ext S; simp [W]
    have h₂ : #R ≤ Fintype.card N := card_le_univ R
    rw [h₁, card_Icc_finset (subset_univ R), card_univ, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_div_iff (by positivity) (by positivity), ← pow_add, Nat.sub_add_cancel h₂, one_mul]
  refine ⟨hp, ?_⟩
  have hinf (i : N) : influence W {i} = if i ∈ R then 2 * (1 / 2 ^ #R) else 0 := by
    rw [influence_singleton_eq_keep, ← hp]
    split_ifs with hi
    · have h₁ : keep i W = ∅ := by
        refine eq_empty_of_forall_notMem fun S hS => ?_
        obtain ⟨hS, hS'⟩ := mem_filter.1 hS
        have hiS : i ∈ S := (mem_filter.1 hS).2 hi
        rw [ite_eq_left hiS] at hS'
        exact absurd ((mem_filter.1 hS').2 hi) (by simp)
      rw [h₁, card_empty, Nat.cast_zero, sub_zero, mul_div_assoc]
    · have h₁ : keep i W = W := by
        refine filter_true_of_mem fun S hS => mem_filter.2 ⟨mem_univ _, ?_⟩
        have hS := (mem_filter.1 hS).2
        split_ifs
        · exact subset_erase.2 ⟨hS, hi⟩
        · exact hS.trans (subset_insert _ _)
      rw [h₁, sub_self, mul_zero, zero_div]
  rw [sum_congr rfl fun i _ => hinf i, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  ring

end

end GameTheoryLib.Coalitional
