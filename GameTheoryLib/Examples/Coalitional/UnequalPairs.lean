module

public import GameTheoryLib.Coalitional.ThreePlayers
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three players with unequal pairs

A single player makes nothing. Players 0 and 1 together make `3`, players 0 and 2 make `4`, and
players 1 and 2 make `5`. All three together also make `5`. The core is empty. The bargaining set
for the coalition of all players has only one element: the players get `2/3`, `5/3` and `8/3`
(`bargainingSet_eq`).

The second game shows that 0-monotonicity is needed. Players 0 and 1 together make `10`, all three
together make `1`, and all other coalitions make nothing. The core is empty, but players 0 and 1 can
share the `1` in every way, and this is in the bargaining set (`mem_bargainingSet_crowd`).
-/

namespace GameTheoryLib.Examples.UnequalPairs

open CoalitionalGame Finset

public section

/-- What each coalition makes. -/
@[expose]
def money (S : Finset (Fin 3)) : ℕ :=
  if S = {0, 1} then 3 else if S = {0, 2} then 4 else if S.card ≤ 1 then 0 else 5

/-- The coalitions with two players have different worths. -/
@[expose]
def game : CoalitionalGame (Fin 3) ℝ where
  worth S := money S
  worth_empty := by rw [show money ∅ = 0 by decide, Nat.cast_zero]

private theorem worth_eq {S : Finset (Fin 3)} {n : ℕ} (h : money S = n) : game.worth S = n :=
  congrArg Nat.cast h

private theorem worth_univ : game.worth univ = 5 := worth_eq (by decide)

private theorem worth_erase (i : Fin 3) : game.worth (univ.erase i) = ![5, 4, 3] i := by
  fin_cases i <;> exact worth_eq (by decide)

theorem isZeroMonotonic : game.IsZeroMonotonic := by
  have h : ∀ S : Finset (Fin 3), ∀ i ∉ S, money S + money {i} ≤ money (insert i S) := by decide
  intro S i hi
  simp only [game]
  exact_mod_cast h S i hi

theorem core_eq_empty : game.core = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h₀ := hx.1
  have h (i : Fin 3) : ![5, 4, 3] i + x i ≤ 5 := by
    have h₁ := hx.2 (univ.erase i)
    rw [worth_erase] at h₁
    rw [worth_univ, ← add_sum_erase _ x (mem_univ i)] at h₀
    linarith
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  rw [worth_univ, Fin.sum_univ_three] at h₀
  simp only [Matrix.cons_val] at h₁ h₂ h₃
  linarith

/-- The bargaining set has only one element. -/
theorem bargainingSet_eq : game.bargainingSet ⊤ = {![2 / 3, 5 / 3, 8 / 3]} := by
  rw [bargainingSet_top_eq_singleton (Fintype.card_fin 3) isZeroMonotonic core_eq_empty]
  congr 1
  funext i
  simp only [equalExcess, worth_erase, worth_univ, Fin.sum_univ_three, Matrix.cons_val]
  fin_cases i <;> norm_num

/-- What each coalition makes if player 2 is one too many. -/
@[expose]
def crowdMoney (S : Finset (Fin 3)) : ℕ := if S = {0, 1} then 10 else if S = univ then 1 else 0

/-- Only players 0 and 1 without player 2 can make much. -/
@[expose]
def crowd : CoalitionalGame (Fin 3) ℝ where
  worth S := crowdMoney S
  worth_empty := by rw [show crowdMoney ∅ = 0 by decide, Nat.cast_zero]

private theorem crowd_eq {S : Finset (Fin 3)} {n : ℕ} (h : crowdMoney S = n) :
    crowd.worth S = n :=
  congrArg Nat.cast h

theorem not_isZeroMonotonic_crowd : ¬ crowd.IsZeroMonotonic := by
  intro h
  have h₁ := h {0, 1} 2 (by decide)
  rw [crowd_eq (n := 10) (by decide), crowd_eq (n := 0) (by decide),
    crowd_eq (n := 1) (by decide)] at h₁
  norm_num at h₁

/-- Without 0-monotonicity, the core can be empty and the bargaining set can have many elements. -/
theorem mem_bargainingSet_crowd {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    crowd.core = ∅ ∧ ![a, 1 - a, 0] ∈ crowd.bargainingSet ⊤ := by
  have hpair : crowd.worth {0, 1} = 10 := crowd_eq (by decide)
  have huniv : crowd.worth univ = 1 := (crowd_eq (n := 1) (by decide)).trans Nat.cast_one
  have hsingle (i : Fin 3) : crowd.worth {i} = 0 := by
    fin_cases i <;> exact (crowd_eq (n := 0) (by decide)).trans Nat.cast_zero
  have hx (i : Fin 3) : 0 ≤ ![a, 1 - a, 0] i := by
    fin_cases i
    · exact h₀
    · exact sub_nonneg.2 h₁
    · exact le_rfl
  have hsum : ∑ i, ![a, 1 - a, 0] i = 1 := by
    simp [Fin.sum_univ_three]
  constructor
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h := hx.1
    have h' := hx.2 {0, 1}
    have h₂ := hx.2 {2}
    rw [huniv, Fin.sum_univ_three] at h
    rw [hpair, sum_pair (by decide)] at h'
    rw [hsingle, sum_singleton] at h₂
    linarith
  · refine ⟨?_, fun _ _ k _ l _ C y h => ?_⟩
    · rw [imputationsFor_top]
      exact ⟨hsum.trans huniv.symm, fun i => (hsingle i).trans_le (hx i)⟩
    · have hpos := h.1.excess_pos
      have hC : C = {0, 1} := by
        by_contra hC
        by_cases hu : C = univ
        · rw [hu, excess, huniv, hsum] at hpos
          linarith
        · have h₂ : crowd.worth C = 0 := by simp [crowd, crowdMoney, hC, hu]
          rw [excess, h₂] at hpos
          linarith [sum_nonneg fun i (_ : i ∈ C) => hx i]
      subst hC
      have hl : l = 2 := by
        have := h.1.2.1
        fin_cases l <;> simp_all
      subst hl
      have hk : k ≠ 2 := fun hk => h.1.2.1 (hk ▸ h.1.1)
      -- Player 2 is alone and keeps nothing.
      refine h.2 ⟨{2}, 0, by simp, by simpa using hk, by simp [hsingle], ?_, ?_⟩
      · simp
      · simp

end

end GameTheoryLib.Examples.UnequalPairs
