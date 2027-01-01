module

public import GameTheoryLib.Coalitional.NTU
public import GameTheoryLib.Coalitional.ShapleyConsistency

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The consistent value of Maschler and Owen

The members of a coalition can often exchange payoffs, but not one for one. In a *hyperplane game*,
each coalition has its own fixed rates. If all rates are one, then this is a game with transferable
utility.

The players arrive one after the other, and everybody takes as much as possible after all earlier
players are paid. The *consistent value* is the average over all orders.

If all rates are one, then this is the Shapley value (`consistentValue_toHyperplane`). In general,
it is determined by efficiency and balanced contributions (`eq_consistentValue_iff`).
-/

namespace GameTheoryLib

open Finset

@[expose] public section

/-- A **hyperplane game**. The members of each coalition `S` can reach all payoffs `x` such that the
sum of `weight S i * x i` is at most `worth S`. The empty coalition has no meaning.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
§8.3, after Maschler and Owen (1989). -/
structure HyperplaneGame (N : Type*) where
  /-- The rates at which the members exchange payoffs. -/
  weight : Finset N → N → ℝ
  /-- What the members can share, measured with these rates. -/
  worth : Finset N → ℝ
  /-- The rates are positive. -/
  weight_pos : ∀ S, ∀ i ∈ S, 0 < weight S i

/-- A game with transferable utility. All rates are one. -/
def CoalitionalGame.toHyperplane {N : Type*} (G : CoalitionalGame N ℝ) : HyperplaneGame N where
  weight _ _ := 1
  worth := G.worth
  weight_pos _ _ _ := one_pos

namespace HyperplaneGame

variable {N : Type*}

/-- The payoffs that a coalition can reach. -/
def feasible (G : HyperplaneGame N) (S : Finset N) : Set (N → ℝ) :=
  {x | ∑ i ∈ S, G.weight S i * x i ≤ G.worth S}

/-- A hyperplane game is a game without transferable utility. -/
def toNTUGame (G : HyperplaneGame N) : NTUGame N where
  feasible := G.feasible
  isClosed_feasible _ := isClosed_le
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)) continuous_const
  mem_of_le S _ hx _ h := (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (h i hi) (G.weight_pos S i hi).le).trans hx

variable [DecidableEq N]

/-- The largest payoff of player `i` in the coalition `S` if the other members get `y`. -/
noncomputable def marginal (G : HyperplaneGame N) (y : N → ℝ) (S : Finset N) (i : N) : ℝ :=
  (G.worth S - ∑ j ∈ S.erase i, G.weight S j * y j) / G.weight S i

/-- All orders in which the members of `S` can arrive. -/
noncomputable def orders (S : Finset N) : Finset (List N) := S.toList.permutations.toFinset

/-- The payoffs if the players arrive in a fixed order. The list begins with the last player. Each
player takes as much as possible after all earlier players are paid. -/
noncomputable def marginalPayoff (G : HyperplaneGame N) : List N → N → ℝ
  | [] => 0
  | i :: l => Function.update (G.marginalPayoff l) i
      (G.marginal (G.marginalPayoff l) (insert i l.toFinset) i)

/-- The **consistent value** in the game of the players in `S`: the average payoff if all orders of
arrival have the same probability.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
§8.3, after Maschler and Owen (1989). -/
noncomputable def consistentValue (G : HyperplaneGame N) (S : Finset N) (i : N) : ℝ :=
  (∑ l ∈ orders S, G.marginalPayoff l i) / (S.card.factorial : ℝ)

end HyperplaneGame

end

section Basic

variable {N : Type*} [DecidableEq N] {G H : HyperplaneGame N} {S U : Finset N} {i j : N}

namespace HyperplaneGame

public theorem le_marginal_iff (hi : i ∈ S) {y : N → ℝ} {t : ℝ} :
    t ≤ G.marginal y S i ↔ Function.update y i t ∈ G.feasible S := by
  have h : ∑ j ∈ S.erase i, G.weight S j * Function.update y i t j =
      ∑ j ∈ S.erase i, G.weight S j * y j := sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [marginal, le_div_iff₀ (G.weight_pos S i hi), feasible, Set.mem_ofPred_eq,
    ← add_sum_erase S _ hi, Function.update_self, h]
  constructor <;> intro h <;> linarith

private theorem mem_orders {l : List N} : l ∈ orders S ↔ S.val = (l : Multiset N) := by
  rw [orders, List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, coe_toList, eq_comm]

/-- All orders of `S` in which some player is the last one. -/
private theorem sum_lists (hS : S.Nonempty) (f : List N → ℝ) :
    ∑ l ∈ orders S, f l = ∑ i ∈ S, ∑ l ∈ orders (S.erase i), f (i :: l) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => p.1 :: p.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨i, l⟩ h
    obtain ⟨hi, hl⟩ := mem_sigma.1 h
    rw [mem_orders] at hl ⊢
    have hl' : (S.erase i).val = (l : Multiset N) := hl
    change S.val = ((i :: l : List N) : Multiset N)
    rw [← Multiset.cons_coe, ← hl', erase_val, Multiset.cons_erase hi]
  · rintro ⟨i, l⟩ - ⟨j, l'⟩ - h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl
  · intro l hl
    rw [mem_orders] at hl
    cases l with
    | nil =>
      have : S = ∅ := val_eq_zero.1 hl
      exact absurd this hS.ne_empty
    | cons i l =>
      have hl' : S.val = i ::ₘ (l : Multiset N) := hl
      have hi : i ∈ S := by
        rw [← mem_val, hl']
        exact Multiset.mem_cons_self _ _
      refine ⟨⟨i, l⟩, mem_sigma.2 ⟨hi, ?_⟩, rfl⟩
      rw [mem_orders]
      change (S.erase i).val = (l : Multiset N)
      rw [erase_val, hl', Multiset.erase_cons_head]

private theorem factorial_mul (G : HyperplaneGame N) (S : Finset N) (i : N) :
    (S.card.factorial : ℝ) * G.consistentValue S i = ∑ l ∈ orders S, G.marginalPayoff l i := by
  rw [consistentValue, mul_div_cancel₀]
  exact_mod_cast S.card.factorial_ne_zero

private theorem card_lists (S : Finset N) : ((orders S).card : ℝ) = S.card.factorial := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [orders]
    · have h := sum_lists hS fun _ => 1
      simp only [sum_const, nsmul_eq_mul, mul_one] at h
      rw [h, sum_congr rfl fun i hi => (ih _ (erase_ssubset hi)).trans
        (by rw [card_erase_of_mem hi]), sum_const, nsmul_eq_mul, ← Nat.cast_mul,
        Nat.mul_factorial_pred hS.card_pos.ne']

/-- **The last player.** Each member is the last one with the same probability. -/
public theorem card_mul_consistentValue (G : HyperplaneGame N) (hi : i ∈ S) :
    (S.card : ℝ) * G.consistentValue S i = G.marginal (G.consistentValue (S.erase i)) S i +
      ∑ j ∈ S.erase i, G.consistentValue (S.erase j) i := by
  have hS : S.Nonempty := ⟨i, hi⟩
  have hf : ((S.card - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc (j : N) (hj : j ∈ S) : (((S.erase j).card.factorial : ℕ) : ℝ) =
      (S.card - 1).factorial := by rw [card_erase_of_mem hj]
  have h := G.factorial_mul S i
  rw [sum_lists hS, ← add_sum_erase S _ hi, ← Nat.mul_factorial_pred hS.card_pos.ne',
    Nat.cast_mul] at h
  have h₁ : ∑ l ∈ orders (S.erase i), G.marginalPayoff (i :: l) i =
      (S.card - 1).factorial * G.marginal (G.consistentValue (S.erase i)) S i := by
    have hset (l : List N) (hl : l ∈ orders (S.erase i)) :
        G.marginalPayoff (i :: l) i = G.marginal (G.marginalPayoff l) S i := by
      have hl' : (S.erase i).val = (l : Multiset N) := mem_orders.1 hl
      have : l.toFinset = S.erase i := by
        ext k
        rw [List.mem_toFinset, ← mem_val, hl', Multiset.mem_coe]
      rw [marginalPayoff, Function.update_self, this, insert_erase hi]
    rw [sum_congr rfl hset]
    simp only [marginal]
    rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, card_lists, sum_comm, hc i hi,
      ← mul_div_assoc, mul_sub, mul_sum]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, ← factorial_mul, hc i hi]
    ring
  have h₂ : ∑ j ∈ S.erase i, ∑ l ∈ orders (S.erase j), G.marginalPayoff (j :: l) i =
      (S.card - 1).factorial * ∑ j ∈ S.erase i, G.consistentValue (S.erase j) i := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← hc j (mem_of_mem_erase hj), factorial_mul]
    exact sum_congr rfl fun l _ => by
      rw [marginalPayoff, Function.update_of_ne (ne_of_mem_erase hj).symm]
  rw [h₁, h₂, ← mul_add] at h
  refine mul_left_cancel₀ hf (Eq.trans ?_ h)
  ring

/-- **The payoffs are efficient.** -/
public theorem sum_weight_mul_consistentValue (G : HyperplaneGame N) (hS : S.Nonempty) :
    ∑ i ∈ S, G.weight S i * G.consistentValue S i = G.worth S := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  refine mul_left_cancel₀ hc ?_
  have h (i : N) (hi : i ∈ S) : (S.card : ℝ) * (G.weight S i * G.consistentValue S i) =
      G.worth S - ∑ j ∈ S.erase i, G.weight S j * G.consistentValue (S.erase i) j +
        ∑ j ∈ S.erase i, G.weight S i * G.consistentValue (S.erase j) i := by
    rw [mul_left_comm, G.card_mul_consistentValue hi, mul_add, marginal,
      mul_div_cancel₀ _ (G.weight_pos S i hi).ne', mul_sum]
  rw [mul_sum, sum_congr rfl h, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hswap : ∑ i ∈ S, ∑ j ∈ S.erase i, G.weight S i * G.consistentValue (S.erase j) i =
      ∑ i ∈ S, ∑ j ∈ S.erase i, G.weight S j * G.consistentValue (S.erase i) j :=
    sum_comm' fun i j => by
      simp only [mem_erase]
      tauto
  rw [hswap]
  ring

/-- **Balanced contributions.** Compare what player `i` loses if others leave, and what the others
lose if `i` leaves. With the rates of the coalition, both sums are equal. Together with efficiency,
this determines the consistent value.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Theorem 8.4.3 for hyperplane games, after Hart and Mas-Colell (1996). -/
public theorem eq_consistentValue_iff {x : Finset N → N → ℝ} :
    (∀ S : Finset N, ∀ i ∈ S, x S i = G.consistentValue S i) ↔
      (∀ S : Finset N, S.Nonempty → ∑ i ∈ S, G.weight S i * x S i = G.worth S) ∧
        ∀ S : Finset N, ∀ i ∈ S, ∑ j ∈ S.erase i, G.weight S i * (x S i - x (S.erase j) i) =
          ∑ j ∈ S.erase i, G.weight S j * (x S j - x (S.erase i) j) := by
  -- With efficiency, the second condition is the recursion for the last player.
  have key {y : Finset N → N → ℝ} {S : Finset N} {i : N} (hi : i ∈ S)
      (he : ∑ i ∈ S, G.weight S i * y S i = G.worth S) :
      (∑ j ∈ S.erase i, G.weight S i * (y S i - y (S.erase j) i) =
          ∑ j ∈ S.erase i, G.weight S j * (y S j - y (S.erase i) j)) ↔
        (S.card : ℝ) * y S i = G.marginal (y (S.erase i)) S i +
          ∑ j ∈ S.erase i, y (S.erase j) i := by
    have hw := G.weight_pos S i hi
    rw [← add_sum_erase S _ hi] at he
    have hcard : ((S.erase i).card : ℝ) = S.card - 1 := by
      rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.2 ⟨i, hi⟩), Nat.cast_one]
    have hm : G.weight S i * G.marginal (y (S.erase i)) S i =
        G.worth S - ∑ j ∈ S.erase i, G.weight S j * y (S.erase i) j := by
      rw [marginal, mul_div_cancel₀ _ hw.ne']
    simp only [mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum]
    constructor
    · intro h
      refine mul_left_cancel₀ hw.ne' ?_
      linear_combination h - hm + he
    · intro h
      linear_combination G.weight S i * h + hm - he
  constructor
  · intro h
    have hx (S : Finset N) (hS : S.Nonempty) : ∑ i ∈ S, G.weight S i * x S i = G.worth S := by
      rw [sum_congr rfl fun i hi => by rw [h S i hi], G.sum_weight_mul_consistentValue hS]
    refine ⟨hx, fun S i hi => (key hi (hx S ⟨i, hi⟩)).2 ?_⟩
    rw [h S i hi, G.card_mul_consistentValue hi]
    congr 1
    · rw [marginal, marginal, sum_congr rfl fun j hj => by rw [← h _ j hj]]
    · exact sum_congr rfl fun j hj =>
        (h _ i (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hi⟩)).symm
  · rintro ⟨hx, hbal⟩ S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro i hi
      have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨i, hi⟩).ne'
      refine mul_left_cancel₀ hc ?_
      rw [(key hi (hx S ⟨i, hi⟩)).1 (hbal S i hi), G.card_mul_consistentValue hi, marginal,
        marginal, sum_congr rfl fun j hj => by rw [ih _ (erase_ssubset hi) j hj],
        sum_congr rfl fun j hj => ih _ (erase_ssubset (mem_of_mem_erase hj)) i
          (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hi⟩)]

/-- The consistent value only depends on the payoffs that the coalitions can reach. -/
public theorem consistentValue_congr
    (h : ∀ T ⊆ S, T.Nonempty → G.feasible T = H.feasible T) (hi : i ∈ S) :
    G.consistentValue S i = H.consistentValue S i := by
  induction S using Finset.strongInduction generalizing i with
  | H S ih =>
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨i, hi⟩).ne'
    have ih' (k : N) (hk : k ∈ S) (j : N) (hj : j ∈ S.erase k) :
        G.consistentValue (S.erase k) j = H.consistentValue (S.erase k) j :=
      ih _ (erase_ssubset hk) (fun T hT => h T (hT.trans (erase_subset _ _))) hj
    refine mul_left_cancel₀ hc ?_
    rw [G.card_mul_consistentValue hi, H.card_mul_consistentValue hi]
    congr 1
    · rw [show G.marginal (G.consistentValue (S.erase i)) S i =
          G.marginal (H.consistentValue (S.erase i)) S i by
        rw [marginal, marginal, sum_congr rfl fun j hj => by rw [ih' i hi j hj]]]
      refine eq_of_forall_le_iff fun t => ?_
      rw [le_marginal_iff hi, le_marginal_iff hi, h S subset_rfl ⟨i, hi⟩]
    · exact sum_congr rfl fun j hj =>
        ih' j (mem_of_mem_erase hj) i (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hi⟩)

/-- **With transferable utility, the consistent value is the Shapley value.** -/
public theorem consistentValue_toHyperplane (G : CoalitionalGame N ℝ) (hi : i ∈ S) :
    G.toHyperplane.consistentValue S i = G.shapleyValueOn S i := by
  refine (eq_consistentValue_iff.2 ⟨fun S _ => ?_, fun S i _ => ?_⟩ S i hi).symm
  · simpa [CoalitionalGame.toHyperplane] using G.sum_shapleyValueOn S
  · exact sum_congr rfl fun j _ => by
      simp only [CoalitionalGame.toHyperplane, one_mul, G.shapleyValueOn_sub_erase S i j]

/-- If only the worth of the largest coalition changes, then all members share the change. -/
public theorem consistentValue_sub (hw : G.weight S = H.weight S)
    (h : ∀ T ⊂ S, T.Nonempty → G.feasible T = H.feasible T) (hi : i ∈ S) :
    G.consistentValue S i - H.consistentValue S i =
      (G.worth S - H.worth S) / (S.card * G.weight S i) := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨i, hi⟩).ne'
  have hp := G.weight_pos S i hi
  have ih (k : N) (hk : k ∈ S) (j : N) (hj : j ∈ S.erase k) :
      G.consistentValue (S.erase k) j = H.consistentValue (S.erase k) j :=
    consistentValue_congr (fun T hT => h T (hT.trans_ssubset (erase_ssubset hk))) hj
  have h₁ := G.card_mul_consistentValue hi
  have h₂ := H.card_mul_consistentValue hi
  rw [marginal, sum_congr rfl fun j hj => by rw [ih i hi j hj],
    sum_congr rfl fun j hj => ih j (mem_of_mem_erase hj) i
      (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hi⟩)] at h₁
  rw [marginal, ← hw] at h₂
  have h₃ := congrArg₂ (· - ·) h₁ h₂
  rw [add_sub_add_right_eq_sub, ← sub_div, sub_sub_sub_cancel_right, ← mul_sub] at h₃
  rw [eq_div_iff (mul_pos (by positivity) hp).ne', ← mul_assoc, mul_comm (_ - _) (S.card : ℝ), h₃,
    div_mul_cancel₀ _ hp.ne']

end HyperplaneGame

end Basic

end GameTheoryLib
