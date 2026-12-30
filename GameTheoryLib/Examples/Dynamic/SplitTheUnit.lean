module

public import GameTheoryLib.Coalitional.Bargaining.Nash
public import GameTheoryLib.Dynamic.AlternatingOffers

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two ways to split one unit

Two players split one unit and get nothing if they do not agree. In the Nash bargaining solution
each of them gets one half. With alternating offers and equal discount rates, the first player gets
a little more. This advantage goes away if the offers follow each other quickly.
-/

namespace GameTheoryLib.Examples.SplitTheUnit

open AlternatingOffers BargainingGame Filter
open scoped Topology

public section

/-- The players can agree on every division of at most one unit. -/
@[expose]
def game : BargainingGame Bool where
  alternatives := {x | (∀ i, 0 ≤ x i) ∧ x true + x false ≤ 1}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Bool → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have h : IsClosed {x : Bool → ℝ | x true + x false ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      refine IsClosed.inter (s₁ := {x : Bool → ℝ | ∀ i, 0 ≤ x i}) ?_ h
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · intro x hx
      refine ⟨hx.1, fun i => ?_⟩
      have h₁ := hx.1 true
      have h₂ := hx.1 false
      have h₃ := hx.2
      cases i <;> simp only [Pi.one_apply] <;> linarith
  convex := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left hx.2 ha
    have h₂ := mul_le_mul_of_nonneg_left hy.2 hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  disagreement_mem := ⟨fun _ => le_rfl, by norm_num⟩
  exists_lt := ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num⟩, fun _ => by
    simp only [Pi.zero_apply]
    norm_num⟩

/-- In the Nash solution, each player gets one half. -/
theorem nashSolution_eq : game.nashSolution = fun _ => 1 / 2 := by
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le (G := game) ?_ ?_).2 ?_)).symm
  · exact ⟨fun _ => by norm_num, by norm_num⟩
  · intro i
    simp only [game, Pi.zero_apply]
    norm_num
  · intro y hy
    have h := hy.2
    simp only [game, Pi.zero_apply, sub_zero, Fintype.sum_bool, Fintype.card_bool]
    push_cast
    linarith

/-- With equal discount rates and quick offers, the player who makes the first offer gets the share
in the Nash solution.

Reference: Binmore, Osborne & Rubinstein, *Noncooperative Models of Bargaining* (Handbook of Game
Theory, Vol. 1, 1992), §2.3. -/
theorem tendsto_proposerShare_nashSolution {r : ℝ} (hr : 0 < r) (i : Bool) :
    Tendsto (fun t => proposerShare (fun _ => Real.exp (-(r * t))) i) (𝓝[>] 0)
      (𝓝 (game.nashSolution i)) := by
  have h := tendsto_proposerShare (r := fun _ => r) (fun _ => hr) i
  have hhalf : r / (r + r) = 1 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rwa [hhalf, ← congrFun nashSolution_eq i] at h

end

end GameTheoryLib.Examples.SplitTheUnit
