module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/-!
# Voluntary gifts for a public good

Each player can give money for a public good, for example for a street lamp. All players benefit
from the total amount. But each player only looks at the own benefit and the own gift, and hopes
that the others pay. This is called *free riding*.

In each equilibrium, the total amount is not larger than any efficient amount
(`total_gift_le_of_isNashEquilibrium`). The reason is that a player who gives something has a
marginal benefit of at least one. Then the sum of all marginal benefits is larger than one.

Compare with the personal prices in `Coalitional/LindahlPrices`, where the amount is efficient.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory* 2 (1994), ch. 33,
§2.2, for the problem of free riding. The theorem is well known, and the proof is our own.
-/

namespace GameTheoryLib

public section

open Finset
open scoped NNReal

variable {N : Type*} [Fintype N]

/-- The player `i` gives the amount `z i`, and the total amount `Y` has the benefit `b i Y`. -/
@[expose] def giftGame (b : N → ℝ → ℝ) : StrategicGame N ℝ where
  strategy _ := ℝ≥0
  payoff z i := b i (∑ j, (z j : ℝ)) - z i

/-- **Gifts are too small.** In an equilibrium, the total amount is not larger than any amount that
maximizes the sum of all benefits minus the cost. -/
theorem total_gift_le_of_isNashEquilibrium [DecidableEq N] [Nontrivial N] {b : N → ℝ → ℝ}
    (hb : ∀ i, ConcaveOn ℝ (Set.Ici 0) (b i)) (hmono : ∀ i, StrictMonoOn (b i) (Set.Ici 0))
    {z : N → ℝ≥0} (hz : (giftGame b).IsNashEquilibrium z) {Y : ℝ} (hY : 0 ≤ Y)
    (hmax : IsMaxOn (fun Y => ∑ i, b i Y - Y) (Set.Ici 0) Y) : ∑ i, (z i : ℝ) ≤ Y := by
  by_contra! hlt
  set T := ∑ i, (z i : ℝ) with hT
  have hT₀ : 0 < T := hY.trans_lt hlt
  -- Somebody gives something.
  obtain ⟨i, hi⟩ : ∃ i, 0 < z i := by
    by_contra! h
    exact hT₀.ne' (sum_eq_zero fun i _ => by simp [le_antisymm (h i) zero_le])
  have hi' : (0 : ℝ) < z i := hi
  -- This player can give a little less.
  set δ : ℝ := min (z i) (T - Y) with hδ
  have hδ₀ : 0 < δ := lt_min hi' (sub_pos.2 hlt)
  have hδi : δ ≤ z i := min_le_left _ _
  have hδY : δ ≤ T - Y := min_le_right _ _
  obtain ⟨g, hg⟩ : ∃ g : ℝ≥0, (g : ℝ) = z i - δ := ⟨⟨z i - δ, sub_nonneg.2 hδi⟩, rfl⟩
  have h₁ : b i (∑ j, ((Function.update z i g : N → ℝ≥0) j : ℝ)) -
      ((Function.update z i g : N → ℝ≥0) i : ℝ) ≤ b i T - z i := hz i g
  have hsum : ∑ j, ((Function.update z i g : N → ℝ≥0) j : ℝ) = T - δ := by
    rw [hT, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => (z j : ℝ)) (mem_univ i),
      Function.update_self, sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj)], hg]
    ring
  have h₂ : b i (T - δ) + δ ≤ b i T := by
    rw [hsum, Function.update_self, hg] at h₁
    linarith
  -- So the benefit of this player alone is large enough to pay for the whole difference.
  have h₃ : T - Y ≤ b i T - b i Y := by
    rcases hδY.eq_or_lt with h | h
    · rw [h, sub_sub_cancel] at h₂
      linarith
    · have h₄ := (hb i).slope_anti_adjacent (x := Y) (y := T - δ) (z := T) hY hT₀.le
        (by linarith) (by linarith)
      rw [sub_sub_cancel, div_le_div_iff₀ hδ₀ (by linarith)] at h₄
      have h₅ : δ * (T - δ - Y) ≤ (b i T - b i (T - δ)) * (T - δ - Y) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h₆ : T - δ - Y ≤ b i (T - δ) - b i Y :=
        le_of_mul_le_mul_right (by linarith) hδ₀
      linarith
  -- The other players also benefit.
  obtain ⟨j, hj⟩ := exists_ne i
  have h₄ := isMaxOn_iff.1 hmax T hT₀.le
  have h₅ : ∑ j ∈ univ.erase i, b j Y < ∑ j ∈ univ.erase i, b j T :=
    sum_lt_sum_of_nonempty ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩ fun j _ => hmono j hY hT₀.le hlt
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => b j Y) (mem_univ i)] at h₄
  linarith

end

end GameTheoryLib
