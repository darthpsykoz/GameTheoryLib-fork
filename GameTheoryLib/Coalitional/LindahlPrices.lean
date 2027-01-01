module

public import GameTheoryLib.Coalitional.PublicGoods
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import GameTheoryLib.MathlibExtras.SumRule
import Mathlib.Tactic.Linarith

/-!
# Personal prices when utility is money

There is one private good, money, and the utility is money plus the benefit from the public goods. A
bundle `y` of public goods costs `c y`. Then the best bundle maximizes the sum of all benefits minus
the cost.

A Lindahl equilibrium exists for each best bundle (`exists_isLindahl_iff`). The personal price of a
player is a marginal benefit. All personal prices add up to the cost. This is Samuelson's
condition. If the benefits increase, then the equilibrium is also stable
(`exists_isLindahl_isStable`).

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory* 2 (1994), ch. 33,
§2.1, Theorems 2.1C and 2.1D, after Foley (1970). The chapter has general preferences. Here the
prices come from a sum rule for concave functions, and not from a fixed point.
-/

namespace GameTheoryLib

public section

open Finset

namespace PublicEconomy

variable {N B : Type*} [Fintype N] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The economy with money as the only private good. The player `i` has the money `m i`, and the
benefit `b i y` from the public goods `y` in `C`. The public goods `y` cost `c y`. Money can be
negative, which means debts. -/
@[expose] def withMoney (m : N → ℝ) (C : Set B) (b : N → B → ℝ) (c : B →L[ℝ] ℝ) :
    PublicEconomy N ℝ B where
  consumption _ := {z | z.2 ∈ C}
  endowment := m
  technology := {z | z.2 ∈ C ∧ z.1 ≤ -c z.2}
  utility i x y := x + b i y

variable {m : N → ℝ} {C : Set B} {b : N → B → ℝ} {c : B →L[ℝ] ℝ} {q : N → B →L[ℝ] ℝ} {y : B}

/-- Personal prices that add up to the cost give a Lindahl equilibrium if all players want the same
bundle. -/
theorem isLindahl_withMoney (hy : y ∈ C) (hq : ∑ i, q i = c)
    (hmax : ∀ i, IsMaxOn (fun y => b i y - q i y) C y) :
    (withMoney m C b c).IsLindahl LinearMap.id (fun i => (q i : B →ₗ[ℝ] ℝ))
      (fun i => m i - q i y) y := by
  have hsum (y : B) : ∑ i, q i y = c y := by rw [← hq, _root_.sum_apply]
  refine ⟨⟨fun i _ => hy, hy, ?_⟩, fun z hz => ?_, fun i => ?_, fun i z hz h => ?_⟩
  · simp [withMoney, sum_sub_distrib, hsum]
  · have h := hz.2
    simp only [LinearMap.id_apply, ContinuousLinearMap.coe_coe, hsum]
    linarith
  · simp [withMoney]
  · have h₁ := isMaxOn_iff.1 (hmax i) z.2 hz
    simp only [withMoney, LinearMap.id_apply, ContinuousLinearMap.coe_coe] at h ⊢
    linarith

/-- **Lindahl equilibria and best bundles.** Let the benefits be concave. There are personal prices
for the bundle `y` if and only if it maximizes the sum of all benefits minus the cost.

Reference: Kurz, *Game Theory and Public Economics* (1994), Theorem 2.1C, for utility in money. -/
theorem exists_isLindahl_iff [Nonempty N] (hC : Convex ℝ C) (hC' : (interior C).Nonempty)
    (hb : ∀ i, ConcaveOn ℝ C (b i)) (hb' : ∀ i, ContinuousOn (b i) (interior C)) (hy : y ∈ C) :
    (∃ q : N → B →L[ℝ] ℝ, ∑ i, q i = c ∧ (withMoney m C b c).IsLindahl LinearMap.id
      (fun i => (q i : B →ₗ[ℝ] ℝ)) (fun i => m i - q i y) y) ↔
      IsMaxOn (fun y => ∑ i, b i y - c y) C y := by
  constructor
  · rintro ⟨q, hq, h⟩
    refine isMaxOn_iff.2 fun y' hy' => ?_
    have h₁ (i : N) : b i y' - q i y' ≤ b i y - q i y := by
      by_contra! hlt
      have h₂ := h.lt_of_better i (m i - q i y', y') hy' (by
        simp only [withMoney]
        linarith)
      simp [withMoney] at h₂
    have h₂ := sum_le_sum fun i (_ : i ∈ univ) => h₁ i
    rw [sum_sub_distrib, sum_sub_distrib] at h₂
    simpa only [← hq, _root_.sum_apply] using h₂
  · intro h
    obtain ⟨q, hq, hmax⟩ := MathlibExtras.exists_sum_eq_and_isMaxOn hC hC' hb hb' hy h
    exact ⟨q, hq, isLindahl_withMoney hy hq hmax⟩

/-- **A stable program with personal prices.** If all benefits increase when a possible bundle is
added, then each best bundle has personal prices, and no coalition can do better.

Reference: Kurz, *Game Theory and Public Economics* (1994), Theorems 2.1C and 2.1D, for utility in
money. -/
theorem exists_isLindahl_isStable [Nonempty N] (hC : Convex ℝ C) (hC' : (interior C).Nonempty)
    (hb : ∀ i, ConcaveOn ℝ C (b i)) (hb' : ∀ i, ContinuousOn (b i) (interior C)) (hy : y ∈ C)
    (hadd : ∀ z ∈ C, y + z ∈ C) (hmono : ∀ i, ∀ z ∈ C, b i y ≤ b i (y + z))
    (h : IsMaxOn (fun y => ∑ i, b i y - c y) C y) :
    ∃ q : N → B →L[ℝ] ℝ, ∑ i, q i = c ∧ (withMoney m C b c).IsLindahl LinearMap.id
      (fun i => (q i : B →ₗ[ℝ] ℝ)) (fun i => m i - q i y) y ∧
      (withMoney m C b c).IsStable (fun i => m i - q i y) y := by
  obtain ⟨q, hq, hmax⟩ := MathlibExtras.exists_sum_eq_and_isMaxOn hC hC' hb hb' hy h
  have hL := isLindahl_withMoney (m := m) hy hq hmax
  refine ⟨q, hq, hL, hL.isStable fun i z hz => ?_⟩
  have h₁ := isMaxOn_iff.1 (hmax i) _ (hadd z.2 hz.1)
  simp only [map_add] at h₁
  rw [ContinuousLinearMap.coe_coe]
  linarith [hmono i z.2 hz.1]

end PublicEconomy

end

end GameTheoryLib
