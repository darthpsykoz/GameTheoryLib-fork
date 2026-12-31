module

public import GameTheoryLib.NormalForm.Potential.MovingCosts

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Filling a channel together

Two users share a channel with the capacity `1`. Both want the total load to be exactly the
capacity. So each way to divide the capacity is a Nash equilibrium.

At the start, there is no load, and the users change their loads in turns. A user who can change for
free fills the channel at once, and the other user gets nothing. Now let a change by `d` cost
`α * d ^ 2` with `α > 0`. Then the play still converges to a Nash equilibrium. But the user who
starts gets only the share `(1 + α) / (1 + 2 * α)`, and the other user gets `α / (1 + 2 * α)`. With
higher costs, the shares are closer to each other.

With a fixed cost for each change, the users can stop too early.
-/

namespace GameTheoryLib.Examples.FillTheChannel

@[expose] public section

open Filter Function StrategicGame Topology

/-- Both users lose the square of the unused capacity or of the overload. -/
abbrev game : StrategicGame Bool ℝ where
  strategy _ := ℝ
  payoff σ _ := -(σ false + σ true - 1) ^ 2

/-- The payoff is also a potential. -/
theorem isExactPotential : game.IsExactPotential fun σ => -(σ false + σ true - 1) ^ 2 :=
  fun _ _ _ => rfl

/-- **Each way to divide the capacity is a Nash equilibrium**, and there are no others. -/
theorem isNashEquilibrium_iff {σ : game.Profile} :
    game.IsNashEquilibrium σ ↔ σ false + σ true = 1 := by
  constructor
  · intro h
    have := h false (1 - σ true)
    simp only [deviate, update_self, ne_eq, Bool.true_eq_false, not_false_eq_true,
      update_of_ne] at this
    nlinarith
  · intro h i a
    simp only [h, sub_self]
    nlinarith [sq_nonneg (deviate σ i a false + deviate σ i a true - 1)]

/-- **Fixed costs.** If each change costs `κ`, then the users stop as soon as the square of the
unused capacity is at most `κ`. -/
theorem isEquilibriumWithCosts_iff {κ : ℝ} (hκ : 0 ≤ κ) {σ : game.Profile} :
    game.IsEquilibriumWithCosts (fun _ (a b : ℝ) => if a = b then 0 else κ) σ ↔
      (σ false + σ true - 1) ^ 2 ≤ κ := by
  constructor
  · intro h
    have := h false (1 - σ true)
    simp only [deviate, update_self, ne_eq, Bool.true_eq_false, not_false_eq_true,
      update_of_ne] at this
    split_ifs at this <;> nlinarith
  · intro h i a
    rcases eq_or_ne (σ i) a with rfl | ha
    · simp
    · simp only [ha, ite_false]
      nlinarith [sq_nonneg (deviate σ i a false + deviate σ i a true - 1)]

/-- The best choice against the load `y`, if the old load is `x`. -/
private theorem eq_of_forall_le {α x y z : ℝ} (hα : 0 < α)
    (h : ∀ a, -(a + y - 1) ^ 2 - α * dist x a ^ 2 ≤ -(z + y - 1) ^ 2 - α * dist x z ^ 2) :
    z = (1 - y + α * x) / (1 + α) := by
  have hα' : 1 + α ≠ 0 := by positivity
  have h₁ := h ((1 - y + α * x) / (1 + α))
  rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at h₁
  set w := (1 - y + α * x) / (1 + α) with hw
  have hw' : w * (1 + α) = 1 - y + α * x := div_mul_cancel₀ _ hα'
  have h₂ : (1 + α) * (z - w) ^ 2 ≤ 0 := by
    have : (1 + α) * (z - w) ^ 2 = (-(w + y - 1) ^ 2 - α * (x - w) ^ 2) -
        (-(z + y - 1) ^ 2 - α * (x - z) ^ 2) := by
      linear_combination (2 * w - 2 * z) * hw'
    linarith
  have h₃ : (z - w) ^ 2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right h₂ (by positivity)) (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₃)

variable {α : ℝ} {p : ℕ → game.Profile}

/-- The loads after `k` turns of both users. -/
theorem loads_eq (hα : 0 < α) (hp : IsCostlyPlay (fun _ => game.payoff)
    (fun _ _ (a b : ℝ) => α * dist a b ^ 2) p Nat.bodd) (h₀ : p 0 = fun _ => 0) (k : ℕ) :
    p (2 * k) false = (1 + α) / (1 + 2 * α) * (1 - ((α / (1 + α)) ^ 2) ^ k) ∧
      p (2 * k) true = α / (1 + 2 * α) * (1 - ((α / (1 + α)) ^ 2) ^ k) := by
  have hα₁ : 1 + α ≠ 0 := by positivity
  have hα₂ : 1 + 2 * α ≠ 0 := by positivity
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    have hm₁ : (2 * k).bodd = false := by simp
    have hm₂ : (2 * k + 1).bodd = true := by simp
    have hb₁ := hp.isBest (2 * k)
    have hs₁ := hp.stay (2 * k)
    have hb₂ := hp.isBest (2 * k + 1)
    have hs₂ := hp.stay (2 * k + 1)
    rw [hm₁] at hb₁ hs₁
    rw [hm₂] at hb₂ hs₂
    have ht := hs₁ true (by simp)
    have hf := hs₂ false (by simp)
    have h₁ : p (2 * k + 1) false = (1 - p (2 * k) true + α * p (2 * k) false) / (1 + α) :=
      eq_of_forall_le hα fun a => by simpa [ht] using hb₁ a
    have h₂ : p (2 * k + 1 + 1) true =
        (1 - p (2 * k + 1) false + α * p (2 * k + 1) true) / (1 + α) :=
      eq_of_forall_le hα fun a => by
        simpa [hf, add_comm (p (2 * k + 1) false)] using hb₂ a
    have hq : ((α / (1 + α)) ^ 2) ^ (k + 1) = ((α / (1 + α)) ^ 2) ^ k * (α / (1 + α)) ^ 2 :=
      pow_succ _ _
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, hf, h₂, h₁, ht, ih.1, ih.2, hq]
    generalize ((α / (1 + α)) ^ 2) ^ k = q
    constructor <;> field_simp <;> ring

/-- **The shares in the end.** The user who starts gets more, but less than everything. -/
theorem tendsto_loads (hα : 0 < α) (hp : IsCostlyPlay (fun _ => game.payoff)
    (fun _ _ (a b : ℝ) => α * dist a b ^ 2) p Nat.bodd) (h₀ : p 0 = fun _ => 0) :
    Tendsto (fun k => p (2 * k) false) atTop (𝓝 ((1 + α) / (1 + 2 * α))) ∧
      Tendsto (fun k => p (2 * k) true) atTop (𝓝 (α / (1 + 2 * α))) := by
  have hq : α / (1 + α) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hq' : (α / (1 + α)) ^ 2 < 1 := pow_lt_one₀ (by positivity) hq two_ne_zero
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (α / (1 + α))) hq').const_sub 1
  rw [sub_zero] at h
  constructor
  · simpa only [(loads_eq hα hp h₀ _).1, mul_one] using h.const_mul ((1 + α) / (1 + 2 * α))
  · simpa only [(loads_eq hα hp h₀ _).2, mul_one] using h.const_mul (α / (1 + 2 * α))

end

end GameTheoryLib.Examples.FillTheChannel
