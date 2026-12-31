module

public import GameTheoryLib.NormalForm.EquilibriumManifold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equilibria that disappear after a small change of the payoffs

Two players start a project together. If both take part, then each of them receives `t`. Otherwise
nobody receives anything. If `t` is zero, then every mixed profile is an equilibrium. If `t` is
positive, then only two equilibria are left: both take part, or nobody does. If `t` is negative,
then a profile is an equilibrium if and only if at least one of the players never takes part.

So a small change of the payoffs can remove an equilibrium, and no equilibrium remains near it. The
set of equilibria is upper hemicontinuous, but it is not lower hemicontinuous.
-/

namespace GameTheoryLib.Examples.TippingPoint

open Convexity Filter MathlibExtras StrategicGame Topology

public section

/-- Both players receive `t` if both take part, which is the action `true`. -/
@[expose]
def pay (t : ℝ) (a : Bool → Bool) (_ : Bool) : ℝ := if a = fun _ => true then t else 0

/-- The expected payoff is `t` times the probability that both players take part. -/
theorem expectedPayoff_eq (t : ℝ) (σ : Bool → MixedStrategy Bool) (i : Bool) :
    (ofPayoffFun (pay t)).expectedPayoff σ i = t * ((σ i).weights true * (σ !i).weights true) := by
  refine ((ofPayoffFun (pay t)).expectedPayoff_eq_sum σ i).trans ?_
  refine (Finset.sum_eq_single (fun _ => true) (fun a _ ha => ?_) (by simp)).trans ?_
  · simp [pay, ha]
  · simp only [pay, Fintype.prod_bool, ite_true]
    cases i <;> simp only [Bool.not_true, Bool.not_false] <;> ring

variable {t : ℝ} {σ : Bool → MixedStrategy Bool}

/-- No player gains if they change the probability to take part. -/
theorem isNashEquilibrium_iff : (ofPayoffFun (pay t)).mixedExtension.IsNashEquilibrium σ ↔
    ∀ i (q : MixedStrategy Bool), t * (q.weights true * (σ !i).weights true) ≤
      t * ((σ i).weights true * (σ !i).weights true) := by
  refine forall_congr' fun i => forall_congr' fun q => ?_
  have h₁ := expectedPayoff_eq t (Function.update σ i q) i
  rw [Function.update_self, Function.update_of_ne (by simp)] at h₁
  exact iff_of_eq (congrArg₂ (· ≤ ·) h₁ (expectedPayoff_eq t σ i))

/-- If the project pays nothing, then every mixed profile is an equilibrium. -/
theorem isNashEquilibrium_zero (σ : Bool → MixedStrategy Bool) :
    (ofPayoffFun (pay 0)).mixedExtension.IsNashEquilibrium σ :=
  isNashEquilibrium_iff.mpr fun i q => by simp

/-- If the project pays a positive amount, then in every equilibrium both players take part for
sure, or nobody ever does. -/
theorem isNashEquilibrium_iff_of_pos (ht : 0 < t) :
    (ofPayoffFun (pay t)).mixedExtension.IsNashEquilibrium σ ↔
      (∀ i, (σ i).weights true = 0) ∨ ∀ i, (σ i).weights true = 1 := by
  rw [isNashEquilibrium_iff]
  constructor
  · intro h
    have key (i : Bool) (hi : (σ !i).weights true ≠ 0) : (σ i).weights true = 1 := by
      have h₀ := lt_of_le_of_ne ((σ !i).weights_nonneg true) hi.symm
      have := h i (.single true)
      rw [StdSimplex.weights_single, Finsupp.single_eq_same] at this
      exact le_antisymm ((σ i).weights_apply_le_one true)
        (le_of_mul_le_mul_right (le_of_mul_le_mul_left this ht) h₀)
    by_cases h₀ : (σ false).weights true = 0
    · refine .inl fun i => ?_
      cases i
      · exact h₀
      · by_contra h₁
        have := key false h₁
        rw [h₀] at this
        exact zero_ne_one this
    · have h₁ := key true h₀
      refine .inr fun i => ?_
      cases i
      · exact key false (by rw [Bool.not_false, h₁]; exact one_ne_zero)
      · exact h₁
  · rintro (h | h) i q
    · simp [h]
    · rw [h, h, mul_one, mul_one]
      exact mul_le_mul_of_nonneg_left (q.weights_apply_le_one true) ht.le

/-- If the project pays a negative amount, then a profile is an equilibrium if and only if some
player never takes part. -/
theorem isNashEquilibrium_iff_of_neg (ht : t < 0) :
    (ofPayoffFun (pay t)).mixedExtension.IsNashEquilibrium σ ↔ ∃ i, (σ i).weights true = 0 := by
  rw [isNashEquilibrium_iff]
  constructor
  · intro h
    have := h true (.single false)
    have h₀ : (σ true).weights true * (σ false).weights true ≤ 0 := by
      have : t * ((0 : ℝ) * (σ false).weights true) ≤
          t * ((σ true).weights true * (σ false).weights true) := by simpa using this
      exact (mul_le_mul_left_of_neg ht).mp (by simpa using this)
    rcases mul_eq_zero.mp (le_antisymm h₀ (mul_nonneg ((σ true).weights_nonneg true)
      ((σ false).weights_nonneg true))) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨j, hj⟩ i q
    have h₀ : (σ i).weights true * (σ !i).weights true = 0 := by
      cases i <;> cases j <;> simp_all
    rw [h₀, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ht.le
      (mul_nonneg (q.weights_nonneg true) ((σ !i).weights_nonneg true))

/-- The set of equilibria is not lower hemicontinuous at the game that pays nothing. In this game,
both players can toss a coin. But no equilibrium of a game with a small positive payoff is near this
profile. -/
theorem not_lowerHemicontinuousAt : ¬ LowerHemicontinuousAt
    (fun u : (Bool → Bool) → Bool → ℝ => {σ : Bool → MixedStrategy Bool |
      (ofPayoffFun u).mixedExtension.IsNashEquilibrium σ}) (pay 0) := by
  intro h
  let U : Set (Bool → MixedStrategy Bool) :=
    {σ | (σ true).weights true ∈ Set.Ioo (0 : ℝ) 1}
  have hU : IsOpen U := isOpen_Ioo.preimage (by fun_prop)
  have hmem : (fun _ => .barycenter : Bool → MixedStrategy Bool) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, StdSimplex.weights_barycenter_apply]
    norm_num
  have hev := lowerHemicontinuousAt_iff.mp h U hU
    ⟨_, isNashEquilibrium_zero _, hmem⟩
  have hc : Continuous pay := continuous_pi fun a => continuous_pi fun i => by
    by_cases ha : a = fun _ => true
    · simpa [pay, ha] using continuous_id'
    · simpa [pay, ha] using continuous_const
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ⟨σ, hσ, hσU⟩, ht⟩ :=
    (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually hev |>.and hpos).exists
  rcases (isNashEquilibrium_iff_of_pos ht).mp hσ with h | h
  · exact hσU.1.ne' (h true)
  · exact hσU.2.ne (h true)

end

end GameTheoryLib.Examples.TippingPoint
