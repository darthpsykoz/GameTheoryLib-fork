module

public import GameTheoryLib.Coalitional.AverageConsistency

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two players with different coins

Alone, both players get nothing. Together, they get two coins of player `0`. For each coin that
player `0` gives away, player `1` only gets half a coin.

* At the consistent value, player `0` gets one coin, and player `1` gets half a coin
  (`consistentValue_coins`). Measured with the rates, both get the same.
* The Handbook calls two players substitutes if they can replace each other in coalitions with only
  one of them. In this sense, both players are substitutes here, so they should get the same number
  of coins. But then the number would depend on the units of the coins. So no efficient and
  covariant rule is symmetric in this sense (`no_rule`). For this reason, `AreSubstitutes` also
  looks at coalitions with both players.
-/

namespace GameTheoryLib.Examples.CoinExchange

open Finset HyperplaneGame

@[expose] public section

/-- Two coins of player `0` can be shared. Player `1` uses coins that are twice as expensive. -/
def coins : HyperplaneGame (Fin 2) where
  weight _ i := if i = 0 then 1 else 2
  worth S := if S = univ then 2 else 0
  weight_pos _ i _ := by split_ifs <;> norm_num

/-- The notion of substitutes as it is printed. It only looks at coalitions with one of both
players.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
§8.3. -/
def AreWeakSubstitutes {N : Type*} [DecidableEq N] (G : HyperplaneGame N) (U : Finset N)
    (i j : N) : Prop :=
  ∀ S ⊆ U \ {i, j}, ∀ (x : N → ℝ) (t : ℝ),
    Function.update x i t ∈ G.feasible (insert i S) ↔
      Function.update x j t ∈ G.feasible (insert j S)

end

private theorem weight_zero (S : Finset (Fin 2)) : coins.weight S 0 = 1 := by simp [coins]

private theorem weight_one (S : Finset (Fin 2)) : coins.weight S 1 = 2 := by simp [coins]

private theorem worth_univ : coins.worth univ = 2 := by simp [coins]

private theorem worth_singleton (i : Fin 2) : coins.worth {i} = 0 := by
  have : ({i} : Finset (Fin 2)) ≠ univ := by
    revert i
    decide
  simp only [coins, ite_eq_right this]

private theorem eq_empty {S : Finset (Fin 2)} (hS : S ⊆ univ \ {0, 1}) : S = ∅ := by
  rw [show (univ : Finset (Fin 2)) \ {0, 1} = ∅ by decide] at hS
  exact subset_empty.1 hS

public theorem consistentValue_coins :
    coins.consistentValue univ 0 = 1 ∧ coins.consistentValue univ 1 = 1 / 2 := by
  have hone (i : Fin 2) : coins.consistentValue {i} i = 0 := by
    have h := coins.sum_weight_mul_consistentValue (singleton_nonempty i)
    rw [sum_singleton] at h
    exact (mul_eq_zero.1 (h.trans (worth_singleton i))).resolve_left
      (coins.weight_pos {i} i (by simp)).ne'
  have h₀ := coins.card_mul_consistentValue (mem_univ 0)
  have h₁ := coins.card_mul_consistentValue (mem_univ 1)
  rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide] at h₀
  rw [show (univ : Finset (Fin 2)).erase 1 = {0} by decide] at h₁
  simp only [marginal, show (univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (univ : Finset (Fin 2)).erase 1 = {0} by decide, sum_singleton, hone, weight_zero,
    weight_one, worth_univ, card_univ, Fintype.card_fin] at h₀ h₁
  norm_num at h₀ h₁
  constructor <;> linarith

/-- **With the printed notion of substitutes, no rule is left.** -/
public theorem no_rule : ¬ ∃ φ : HyperplaneGame (Fin 2) → Finset (Fin 2) → Fin 2 → ℝ,
    (∀ G S, S.Nonempty → ∑ i ∈ S, G.weight S i * φ G S i = G.worth S) ∧
      (∀ G S, ∀ i ∈ S, ∀ j ∈ S, AreWeakSubstitutes G S i j → φ G S i = φ G S j) ∧
        ∀ G c a hc S, ∀ i ∈ S, φ (G.affine c a hc) S i = c i * φ G S i + a i := by
  rintro ⟨φ, heff, hsym, hcov⟩
  have hc (i : Fin 2) : (0 : ℝ) < if i = 0 then 1 else 2 := by split_ifs <;> norm_num
  have h₁ := hsym coins univ 0 (mem_univ _) 1 (mem_univ _) fun S hS x t => by
    rw [eq_empty hS]
    simp only [insert_empty_eq, feasible, Set.mem_ofPred_eq, sum_singleton, worth_singleton,
      weight_zero, weight_one, Function.update_self]
    constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
  have h₂ := hsym (coins.affine _ 0 hc) univ 0 (mem_univ _) 1 (mem_univ _) fun S hS x t => by
    rw [eq_empty hS]
    simp only [insert_empty_eq, feasible, affine, Set.mem_ofPred_eq, sum_singleton, worth_singleton,
      weight_zero, weight_one, Function.update_self]
    constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
  rw [hcov _ _ _ _ _ 0 (mem_univ _), hcov _ _ _ _ _ 1 (mem_univ _)] at h₂
  have h₃ := heff coins univ univ_nonempty
  rw [Fin.sum_univ_two, weight_zero, weight_one, worth_univ] at h₃
  norm_num at h₁ h₂
  linarith

end GameTheoryLib.Examples.CoinExchange
