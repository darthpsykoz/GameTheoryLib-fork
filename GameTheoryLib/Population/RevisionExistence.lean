module

public import GameTheoryLib.Population.Revision

import GameTheoryLib.MathlibExtras.SimplexFlow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of paths for rules of changing the action

If the rates of a rule are not negative and Lipschitz in the state, then a path starts at each
state, and it exists for all nonnegative times (`exists_isRevisionPath`). If the payoffs are
Lipschitz, then this holds for the excess payoff rule and for the comparison rule with an exponent
of at least `1`.

The drift adds up to zero, and the drift of an action that is not in use is not negative. So this is
a case of `MathlibExtras.exists_simplexPath`.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity MathlibExtras Set
open scoped NNReal

variable {A : Type*} [Fintype A] {G : PopulationGame A} {K : ℝ}
  {ρ : StdSimplex ℝ A → A → A → ℝ}

/-- The rates of a rule change by at most `K` times the `ℓ¹` distance of the states. -/
@[expose]
def IsLipschitzRule (ρ : StdSimplex ℝ A → A → A → ℝ) (K : ℝ) : Prop :=
  ∀ x y b a, |ρ x b a - ρ y b a| ≤ K * l1Dist x y

/-! ### Existence -/

/-- **Existence.** If the rates of a rule are not negative and Lipschitz in the state, then a path
starts at each state, and it exists for all nonnegative times. -/
theorem IsLipschitzRule.exists_isRevisionPath (hK : IsLipschitzRule ρ K)
    (hρ : ∀ x b a, 0 ≤ ρ x b a) (p : StdSimplex ℝ A) :
    ∃ x, IsRevisionPath ρ x ∧ x 0 = p := by
  have h₁ (b a : A) : IsLipschitzOnStates fun x : Unit → StdSimplex ℝ A => ρ (x ()) b a :=
    ⟨K, fun x y => (hK (x ()) (y ()) b a).trans_eq (by rw [Fintype.sum_unique])⟩
  have hw (a : A) : IsLipschitzOnStates fun x : Unit → StdSimplex ℝ A => (x ()).weights a :=
    IsLipschitzOnStates.weights (A := fun _ => A) () a
  have h₂ (a : A) : IsLipschitzOnStates fun x : Unit → StdSimplex ℝ A => drift ρ (x ()) a :=
    (IsLipschitzOnStates.sum _ fun b _ => (hw b).mul (h₁ b a)).sub
      ((hw a).mul (IsLipschitzOnStates.sum _ fun b _ => h₁ a b))
  obtain ⟨y, hy₀, hy⟩ := exists_simplexPath (Θ := Unit) (A := fun _ => A)
    (D := fun x _ a => drift ρ (x ()) a) (fun _ a => h₂ a)
    (fun x _ => sum_drift ρ (x ())) (fun x _ a ha => by
      rw [drift, ha, zero_mul, sub_zero]
      exact Finset.sum_nonneg fun b _ => mul_nonneg ((x ()).weights_nonneg b) (hρ _ b a))
    fun _ => p
  exact ⟨fun t => y t (), fun t ht a => hy t ht () a, congrFun hy₀ ()⟩

/-! ### The three rules -/

private theorem abs_max_sub_le (c r s : ℝ) : |max c r - max c s| ≤ |r - s| := by
  rw [max_comm c, max_comm c]
  exact abs_max_sub_max_le_abs r s c

private theorem abs_groupPayoff_sub_le (hK : G.IsLipschitz K) (p : StdSimplex ℝ A) :
    ∃ D, ∀ x y, |G.groupPayoff x x - G.groupPayoff y y| ≤ D * l1Dist x y := by
  let M : ℝ := ∑ a, |G.payoff p a| + |K| * 2
  have hM (x : StdSimplex ℝ A) (a : A) : |G.payoff x a| ≤ M := by
    have h₁ := (hK x p a).trans (mul_le_mul (le_abs_self K) (l1Dist_le_two x p)
      (l1Dist_nonneg _ _) (abs_nonneg K))
    have h₂ : |G.payoff p a| ≤ ∑ a, |G.payoff p a| :=
      Finset.single_le_sum (f := fun a => |G.payoff p a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    have h₃ := abs_add_le (G.payoff x a - G.payoff p a) (G.payoff p a)
    rw [sub_add_cancel] at h₃
    simp only [M]
    linarith
  refine ⟨K + M, fun x y => ?_⟩
  have h₁ : G.groupPayoff x x - G.groupPayoff y y =
      ∑ a, (x.weights a * (G.payoff x a - G.payoff y a) +
        (x.weights a - y.weights a) * G.payoff y a) := by
    rw [groupPayoff_eq_sum, groupPayoff_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h₂ (a : A) : |x.weights a * (G.payoff x a - G.payoff y a) +
      (x.weights a - y.weights a) * G.payoff y a| ≤
        x.weights a * (K * l1Dist x y) + |x.weights a - y.weights a| * M := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (x.weights_nonneg a)]
      exact mul_le_mul_of_nonneg_left (hK x y a) (x.weights_nonneg a)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM y a) (abs_nonneg _)
  rw [h₁]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h₂ a)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, x.total_of_fintype, ← l1Dist]
  ring

/-- If payoffs are Lipschitz, then a path of the excess payoff rule starts at each state. -/
theorem IsLipschitz.exists_isRevisionPath_excessPayoffRule (hK : G.IsLipschitz K)
    (p : StdSimplex ℝ A) : ∃ x, IsRevisionPath G.excessPayoffRule x ∧ x 0 = p := by
  obtain ⟨D, hD⟩ := abs_groupPayoff_sub_le hK p
  refine IsLipschitzRule.exists_isRevisionPath (K := K + D) (fun x y b a => ?_)
    (fun x b a => le_max_left _ _) p
  refine (abs_max_sub_le _ _ _).trans ?_
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hK x y a) (hD x y))

/-- If payoffs are Lipschitz, then a path of the comparison rule starts at each state, for each
exponent of at least `1`. -/
theorem IsLipschitz.exists_isRevisionPath_comparisonRule (hK : G.IsLipschitz K) {γ : ℝ}
    (hγ : 1 ≤ γ) (p : StdSimplex ℝ A) :
    ∃ x, IsRevisionPath (G.comparisonRule γ) x ∧ x 0 = p := by
  -- All differences of payoffs are at most `R`.
  obtain ⟨R, hR⟩ : ∃ R, ∀ x b a, max 0 (G.payoff x a - G.payoff x b) ≤ R := by
    have hc (s : A × A) : Continuous fun x => max 0 (G.payoff x s.1 - G.payoff x s.2) :=
      continuous_const.max ((hK.continuous_payoff s.1).sub (hK.continuous_payoff s.2))
    choose C hC using fun s => (isCompact_range (hc s)).bddAbove
    obtain ⟨R, hR⟩ := (Set.finite_range C).bddAbove
    exact ⟨R, fun x b a => (hC (a, b) ⟨x, rfl⟩).trans (hR ⟨(a, b), rfl⟩)⟩
  have hpow {r s : ℝ} (hr : r ∈ Icc 0 R) (hs : s ∈ Icc 0 R) :
      |r ^ γ - s ^ γ| ≤ γ * R ^ (γ - 1) * |r - s| := by
    refine (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ => r ^ γ) (f' := fun r => γ * r ^ (γ - 1))
      (fun q _ => (Real.hasDerivAt_rpow_const (.inr hγ)).hasDerivWithinAt) (fun q hq => ?_) hs hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hq.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.1 hq.2 (by linarith)) (by linarith)
  refine IsLipschitzRule.exists_isRevisionPath (K := γ * R ^ (γ - 1) * (2 * K))
    (fun x y b a => ?_) (fun x b a => Real.rpow_nonneg (le_max_left _ _) _) p
  have hR₀ : 0 ≤ R := (le_max_left _ _).trans (hR p b a)
  refine (hpow ⟨le_max_left _ _, hR x b a⟩ ⟨le_max_left _ _, hR y b a⟩).trans ?_
  rw [mul_assoc (γ * R ^ (γ - 1))]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_le _ _ _).trans ?_)
    (mul_nonneg (by linarith) (Real.rpow_nonneg hR₀ _))
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith [hK x y a, hK x y b]

end

end GameTheoryLib.PopulationGame
