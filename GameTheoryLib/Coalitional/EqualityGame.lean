module

public import GameTheoryLib.Coalitional.CoinFlipping
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The equality game

Two players draw random numbers, and they want to know if the numbers are equal. If one player tells
the number first, then the other one can always claim to have the same number. A better protocol
uses more steps. A number from a set with `m * m` elements is a pair `(a, b)`. The first player
tells `a`, then the second player tells the own pair, and then the first player tells `b`. If one of
the players cheats, then the numbers are equal with a probability of at most `1 / m`
(`EqualityGame.card_second_cheats_le`, `EqualityGame.card_first_cheats_le`). In the honest case, the
probability is `1 / m ^ 2`.

No protocol in which two players flip coins is better: if the answer yes has the probability `p`,
then one player can raise it to at least `√p` (`CoinGame.exists_sqrt_le_best`). This bound is sharp
(`CoinGame.exists_best_eq`).

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, Example 4.7, page 1384.
-/

namespace GameTheoryLib.Coalitional

public section

open Finset

namespace EqualityGame

/-- If the first player tells the whole number first, then the second player can always claim to
have the same number. -/
theorem card_one_step {X : Type*} [Fintype X] [DecidableEq X] :
    ∃ reply : X → X, #{x | reply x = x} = Fintype.card X :=
  ⟨id, by simp⟩

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- **The second player cheats.** The first player has a random pair `x` and tells `x.1`. Each reply
of the second player is equal to `x` for at most one pair for each first part. So the probability is
at most `1 / card B`. -/
theorem card_second_cheats_le (reply : A → A × B) : #{x : A × B | reply x.1 = x} ≤
    Fintype.card A := by
  rw [← card_univ]
  refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) fun x hx y hy h => ?_
  have hx' : reply x.1 = x := by simpa using hx
  have hy' : reply y.1 = y := by simpa using hy
  rw [← hx', ← hy', h]

/-- **The first player cheats.** The first player tells some `a`. The second player has a random
pair `y` and tells it. Then the first player tells the second part. The two pairs are equal for at
most `card B` pairs `y`. So the probability is at most `1 / card A`. -/
theorem card_first_cheats_le (a : A) (reply : A × B → B) :
    #{y : A × B | (a, reply y) = y} ≤ Fintype.card B := by
  rw [← card_univ]
  refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_coe.2 (mem_univ _)) fun x hx y hy h => ?_
  have hx' : (a, reply x) = x := by simpa using hx
  have hy' : (a, reply y) = y := by simpa using hy
  have hx₁ : a = x.1 := congrArg Prod.fst hx'
  have hy₁ : a = y.1 := congrArg Prod.fst hy'
  exact Prod.ext (hx₁.symm.trans hy₁) h

end EqualityGame

namespace CoinGame

/-- **One of two players can cheat.** Let two players flip coins, and let `p` be the probability of
an answer in the fair game. Then one of the players can raise this probability to at least `√p`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), page 1384. -/
theorem exists_sqrt_le_best (y : Bool) (G : CoinGame (Fin 2)) :
    ∃ i, √(best ∅ y G) ≤ best {i} y G := by
  have h := pow_le_prod_best (fun i : Fin 2 => {i}) one_ne_zero
    (fun i => by fin_cases i <;> decide) y G
  rw [pow_one, Fin.prod_univ_two] at h
  by_contra! hlt
  have h₀ := (best_mem_Icc ∅ y G).1
  have h₁ := mul_lt_mul'' (hlt 0) (hlt 1) (best_mem_Icc {0} y G).1 (best_mem_Icc {1} y G).1
  rw [Real.mul_self_sqrt h₀] at h₁
  exact absurd h (not_le.2 h₁)

/-- Player `i` flips `k` coins. If all of them show heads, then the game goes on with `G`. Otherwise
the answer is no. -/
@[expose] def allHeads {N : Type*} (i : N) (G : CoinGame N) : ℕ → CoinGame N
  | 0 => G
  | k + 1 => .node i (allHeads i G k) (.leaf false)

/-- The best probability after `k` coins of one player. -/
theorem best_allHeads {N : Type*} [DecidableEq N] (S : Finset N) (i : N) (G : CoinGame N) (k : ℕ) :
    best S true (allHeads i G k) = if i ∈ S then best S true G else best S true G / 2 ^ k := by
  induction k with
  | zero => simp [allHeads]
  | succ k ih =>
    have h₀ : 0 ≤ best S true G := (best_mem_Icc S true G).1
    by_cases h : i ∈ S
    · simp only [allHeads, best, ih, h, ite_true]
      simpa using h₀
    · simp only [allHeads, best, ih, h, ite_false]
      simp only [Bool.false_eq_true, ite_false]
      rw [pow_succ]
      ring

/-- **The bound is sharp.** For each `k`, there is a game in which yes has the probability
`1 / 4 ^ k`, and no player alone can raise this to more than `1 / 2 ^ k`, its square root. -/
theorem exists_best_eq (k : ℕ) : ∃ G : CoinGame (Fin 2), best ∅ true G = 1 / 4 ^ k ∧
    ∀ i, best {i} true G = 1 / 2 ^ k := by
  refine ⟨allHeads 1 (allHeads 0 (.leaf true) k) k, ?_, fun i => ?_⟩
  · simp only [best_allHeads, notMem_empty, ite_false, best, ite_true]
    rw [div_div, ← mul_pow]
    norm_num
  · fin_cases i <;> simp [best_allHeads, best]

end CoinGame

end

end GameTheoryLib.Coalitional
