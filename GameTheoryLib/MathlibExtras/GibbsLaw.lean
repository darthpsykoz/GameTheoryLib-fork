module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-!
# Gibbs laws

In the Gibbs law of a function `u` on a finite set, the point `a` has a probability proportional to
`exp (u a / η)`. If the noise `η > 0` goes to zero, then only the points where `u` is maximal
remain, and they have the same probability in the limit.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter
open scoped Topology

variable {A : Type*} [Fintype A] [Nonempty A] {η : ℝ} {u : A → ℝ}

private theorem sum_exp_pos (η : ℝ) (u : A → ℝ) : 0 < ∑ b, Real.exp (u b / η) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The law on `A` with probabilities proportional to `exp (u a / η)`. -/
noncomputable def gibbs (η : ℝ) (u : A → ℝ) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a => Real.exp (u a / η) / ∑ b, Real.exp (u b / η)
  nonneg a := div_nonneg (Real.exp_pos _).le (sum_exp_pos η u).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, Real.exp (u a / η) / ∑ b, Real.exp (u b / η) = 1
    rw [← Finset.sum_div]
    exact div_self (sum_exp_pos η u).ne'

/-- The probabilities of the Gibbs law. -/
theorem gibbs_weights (η : ℝ) (u : A → ℝ) (a : A) :
    (gibbs η u).weights a = Real.exp (u a / η) / ∑ b, Real.exp (u b / η) := by
  rfl

/-- All points have a positive probability in the Gibbs law. -/
theorem gibbs_weights_pos (η : ℝ) (u : A → ℝ) (a : A) : 0 < (gibbs η u).weights a := by
  exact div_pos (Real.exp_pos _) (sum_exp_pos η u)

open Classical in
/-- **Little noise.** If the noise goes to zero, then the Gibbs law converges to the uniform law on
the points where `u` is maximal. -/
theorem tendsto_gibbs_weights (u : A → ℝ) (a : A) :
    Tendsto (fun η => (gibbs η u).weights a) (𝓝[>] 0)
      (𝓝 (if ∀ b, u b ≤ u a then 1 / ({b | ∀ c, u c ≤ u b} : Finset A).card else 0)) := by
  obtain ⟨m, hm⟩ := Finite.exists_max u
  have hmax (b : A) : (∀ c, u c ≤ u b) ↔ u b = u m :=
    ⟨fun h => le_antisymm (hm b) (h m), fun h c => h ▸ hm c⟩
  have hterm (b : A) : Tendsto (fun η => Real.exp ((u b - u m) / η)) (𝓝[>] 0)
      (𝓝 (if ∀ c, u c ≤ u b then 1 else 0)) := by
    simp only [hmax]
    split_ifs with h
    · simp only [h, sub_self, zero_div, Real.exp_zero]
      exact tendsto_const_nhds
    · have h₁ : Tendsto (fun η => (u b - u m) * η⁻¹) (𝓝[>] 0) atBot :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.2 ((hm b).lt_of_ne h))
      exact Real.tendsto_exp_atBot.comp h₁
  have hcard : (∑ b, if ∀ c, u c ≤ u b then (1 : ℝ) else 0) =
      ({b | ∀ c, u c ≤ u b} : Finset A).card := by
    rw [Finset.sum_boole]
  have hcard₀ : (({b | ∀ c, u c ≤ u b} : Finset A).card : ℝ) ≠ 0 := by
    have : m ∈ ({b | ∀ c, u c ≤ u b} : Finset A) := by simpa using hm
    exact_mod_cast (Finset.card_pos.2 ⟨m, this⟩).ne'
  have hlim := (hterm a).div (tendsto_finsetSum Finset.univ fun b _ => hterm b)
    (by rwa [hcard])
  rw [hcard, ite_div, zero_div] at hlim
  refine hlim.congr fun η => ?_
  have h (b : A) : Real.exp ((u b - u m) / η) = Real.exp (u b / η) / Real.exp (u m / η) := by
    rw [sub_div, Real.exp_sub]
  simp only [Pi.div_apply, h, ← Finset.sum_div]
  rw [gibbs_weights, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

end

end GameTheoryLib.MathlibExtras
