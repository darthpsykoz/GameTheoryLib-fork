module

public import GameTheoryLib.Population.Tolls

import Mathlib.Tactic.Linarith

/-!
# The price of anarchy in load games

In a load game, the payoff of an action depends on the share of the population that uses it. Let the
payoffs be nonnegative and fall with the share, but let the total payoff of the users of each action
increase with the share. Then the total payoff at each equilibrium is at least half of the total
payoff in any other state.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Set

variable {A : Type*} {c : A → ℝ → ℝ} {x : StdSimplex ℝ A}

/-- **The price of anarchy is at most two**, if payoffs fall with the share and the total payoff of
each action increases with its share.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.29), for the definition of this ratio. The source has no bound. -/
theorem IsNashEquilibrium.welfare_le_two_mul [Finite A]
    (hanti : ∀ a, AntitoneOn (c a) (Icc 0 1)) (hnonneg : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ c a s)
    (hmono : ∀ a, MonotoneOn (fun s => s * c a s) (Icc 0 1))
    (hx : (loadGame c).IsNashEquilibrium x) (y : StdSimplex ℝ A) :
    (loadGame c).welfare y ≤ 2 * (loadGame c).welfare x := by
  let := Fintype.ofFinite A
  have hmem (z : StdSimplex ℝ A) (a : A) : z.weights a ∈ Icc (0 : ℝ) 1 :=
    ⟨z.weights_nonneg a, z.weights_apply_le_one a⟩
  have hle (a : A) : c a (x.weights a) ≤ (loadGame c).welfare x := by
    have := hx (.single a)
    rwa [groupPayoff_single] at this
  have hterm (a : A) : y.weights a * c a (y.weights a) ≤
      (x.weights a + y.weights a) * (loadGame c).welfare x := by
    have hx₀ := x.weights_nonneg a
    have hy₀ := y.weights_nonneg a
    have hr := (hnonneg a _ (hmem x a)).trans (hle a)
    rw [add_mul]
    rcases le_total (y.weights a) (x.weights a) with h | h
    · have h₁ : y.weights a * c a (y.weights a) ≤ x.weights a * c a (x.weights a) :=
        hmono a (hmem y a) (hmem x a) h
      linarith [mul_le_mul_of_nonneg_left (hle a) hx₀, mul_nonneg hy₀ hr]
    · linarith [mul_le_mul_of_nonneg_left ((hanti a (hmem x a) (hmem y a) h).trans (hle a)) hy₀,
        mul_nonneg hx₀ hr]
  calc (loadGame c).welfare y = ∑ a, y.weights a * c a (y.weights a) := groupPayoff_eq_sum _ _ _
    _ ≤ ∑ a, (x.weights a + y.weights a) * (loadGame c).welfare x :=
      Finset.sum_le_sum fun a _ => hterm a
    _ = 2 * (loadGame c).welfare x := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, x.total_of_fintype, y.total_of_fintype]
      norm_num

end

end GameTheoryLib.PopulationGame
