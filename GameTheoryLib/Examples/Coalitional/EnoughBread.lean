module

public import GameTheoryLib.Coalitional.SatiatedMarket

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two traders who can have enough bread

There is only one good, and each trade is a number between `-5` and `5`.

**No equilibrium without dividends** (`market`). The best trade of the first trader is to get `1`,
and the best trade of the second trader is to give away `2`. There is no competitive equilibrium
(`not_isDividendEquilibrium_zero`). If both traders get the dividend `1` and the price is `-1`, then
there is an equilibrium: one unit changes hands (`isDividendEquilibrium`).

**An equilibrium that is not efficient** (`lazyMarket`). The first trader does not care about trades
between `-1` and `1`. The second trader always wants more. Then no trade is a competitive
equilibrium (`lazy_isDividendEquilibrium`). But it is not efficient, because the first trader could
give one unit to the second one (`lazy_not_isEfficient`).

Reference: Mertens, *Some Other Economic Applications of the Value*, in *Handbook of Game Theory* 3
(2002), ch. 58, §5.1, Example. The second market is our own.
-/

namespace GameTheoryLib.Examples.EnoughBread

public section

open Set SatiatedMarket
open scoped InnerProductSpace

/-- The best trades of the two traders. -/
@[expose]
def best : Fin 2 → ℝ := ![1, -2]

/-- The negative square of the distance to `p` is concave. -/
theorem concaveOn_neg_sq (p : ℝ) : ConcaveOn ℝ (Icc (-5) 5) fun x => -(x - p) ^ 2 := by
  refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
  simp only [smul_eq_mul]
  nlinarith

/-- The market from the source: a trade is better if it is closer to the best trade. -/
@[expose]
def market : SatiatedMarket (Fin 2) ℝ where
  trades _ := Icc (-5) 5
  utility t x := -(x - best t) ^ 2
  isCompact_trades _ := isCompact_Icc
  convex_trades _ := convex_Icc _ _
  zero_mem_trades _ := by norm_num
  concaveOn_utility t := concaveOn_neg_sq (best t)
  continuousOn_utility _ := by fun_prop

private theorem inner_eq (q x : ℝ) : ⟪q, x⟫_ℝ = x * q := by simp

/-- **No competitive equilibrium.** Without dividends, no price gives an equilibrium. -/
theorem not_isDividendEquilibrium_zero (q : ℝ) (x : Fin 2 → ℝ) :
    ¬ market.IsDividendEquilibrium q (fun _ => 0) x := by
  rintro ⟨⟨-, hsum⟩, h⟩
  rw [Fin.sum_univ_two] at hsum
  obtain ⟨h₀, h₀'⟩ := h 0
  obtain ⟨h₁, h₁'⟩ := h 1
  have h₂ := h₀' 1 (by norm_num [market])
  have h₃ := h₁' (-2) (by norm_num [market])
  simp only [inner_eq, market, best, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁ h₂ h₃
  by_cases hq : 0 ≤ q
  · have h₄ : x 1 = -2 := by nlinarith [h₃ (by linarith), sq_nonneg (x 1 + 2)]
    have h₅ : x 0 = 2 := by linarith
    have h₆ : q = 0 := by rw [h₅] at h₀; linarith
    have := h₂ (by rw [h₆]; norm_num)
    rw [h₅] at this
    norm_num at this
  · have h₄ : x 0 = 1 := by nlinarith [h₂ (by linarith), sq_nonneg (x 0 - 1)]
    have h₅ : x 1 = -1 := by linarith
    rw [h₅] at h₁
    linarith

/-- **An equilibrium with dividends.** The price is `-1`, and both traders get the dividend `1`. -/
theorem isDividendEquilibrium : market.IsDividendEquilibrium (-1) (fun _ => 1) ![1, -1] := by
  refine ⟨⟨fun t => ?_, by simp [Fin.sum_univ_two]⟩, fun t => ?_⟩
  · fin_cases t <;> norm_num [market]
  · have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
    rcases ht with rfl | rfl <;> refine ⟨by norm_num [inner_eq], fun y _ hyq => ?_⟩ <;>
      rw [inner_eq] at hyq <;>
      simp only [market, best, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      nlinarith [sq_nonneg (y - 1)]

/-- The first trader only cares about large trades, and the second trader always wants more. -/
@[expose]
def lazyUtility (t : Fin 2) (x : ℝ) : ℝ := if t = 0 then min 0 (1 - |x|) else x

/-- A market in which the first trader has many best trades. -/
@[expose]
def lazyMarket : SatiatedMarket (Fin 2) ℝ where
  trades _ := Icc (-5) 5
  utility := lazyUtility
  isCompact_trades _ := isCompact_Icc
  convex_trades _ := convex_Icc _ _
  zero_mem_trades _ := by norm_num
  concaveOn_utility t := by
    by_cases ht : t = 0
    · rw [show lazyUtility t = fun x => min 0 (1 - |x|) by ext; simp [lazyUtility, ht]]
      refine (concaveOn_const 0 (convex_Icc _ _)).inf
        ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
      have := abs_add_le (a * x) (b * y)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at this
      simp only [smul_eq_mul]
      nlinarith
    · rw [show lazyUtility t = fun x => x by ext; simp [lazyUtility, ht]]
      exact concaveOn_id (convex_Icc _ _)
  continuousOn_utility t := by
    by_cases ht : t = 0
    · rw [show lazyUtility t = fun x => min 0 (1 - |x|) by ext; simp [lazyUtility, ht]]
      fun_prop
    · rw [show lazyUtility t = fun x => x by ext; simp [lazyUtility, ht]]
      fun_prop

/-- It is a competitive equilibrium that nobody trades. -/
theorem lazy_isDividendEquilibrium :
    lazyMarket.IsDividendEquilibrium 1 (fun _ => 0) fun _ => 0 := by
  refine ⟨⟨fun t => by norm_num [lazyMarket], by simp⟩, fun t => ⟨by simp, fun y _ hyq => ?_⟩⟩
  rw [inner_eq, mul_one] at hyq
  by_cases ht : t = 0
  · simp [lazyMarket, lazyUtility, ht]
  · simpa [lazyMarket, lazyUtility, ht] using hyq

/-- **The equilibrium is not efficient.** -/
theorem lazy_not_isEfficient : ¬ lazyMarket.IsEfficient fun _ => 0 := by
  rintro ⟨-, h⟩
  have := h ![-1, 1] ⟨fun t => by fin_cases t <;> norm_num [lazyMarket],
    by simp [Fin.sum_univ_two]⟩ (fun t => by
      have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
      rcases ht with rfl | rfl <;> norm_num [lazyMarket, lazyUtility]) 1
  norm_num [lazyMarket, lazyUtility] at this

end

end GameTheoryLib.Examples.EnoughBread
