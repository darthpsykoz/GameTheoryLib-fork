module

public import GameTheoryLib.MathlibExtras.RelativeEntropy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Growth rates

A function `f` has the growth rate `g` if `f' = f * g`. Bounds on the growth rate give exponential
bounds for the function. If the weights of a point of a simplex have growth rates, then the relative
entropy has a simple derivative. The replicator dynamics use these facts.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter Set

/-- A function on `[0, ∞)` whose derivative is never negative is monotone. -/
theorem monotoneOn_Ici {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hf t ht).continuousWithinAt) (f' := f') (fun t ht => ?_) fun t ht => ?_
  all_goals rw [interior_Ici] at ht
  · rw [interior_Ici]
    exact (hf t ht.le).mono Ioi_subset_Ici_self
  · exact hf' t ht.le

/-- If the growth rate of a nonnegative function is at least `c`, then the function grows at least
exponentially with the rate `c`. -/
theorem mul_exp_le {f g : ℝ → ℝ} {c t : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f t * g t) (Ici 0) t) (hf₀ : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hg : ∀ t, 0 ≤ t → c ≤ g t) (ht : 0 ≤ t) : f 0 * Real.exp (c * t) ≤ f t := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun s => f s * Real.exp (-(c * s)))
      (f s * Real.exp (-(c * s)) * (g s - c)) (Ici 0) s := by
    have h₁ : HasDerivAt (fun s => Real.exp (-(c * s))) (Real.exp (-(c * s)) * -c) s := by
      simpa using (((hasDerivAt_id s).const_mul c).neg).exp
    exact ((hf s hs).mul h₁.hasDerivWithinAt).congr_deriv (by ring)
  have h₁ := monotoneOn_Ici hd (fun s hs => mul_nonneg
    (mul_nonneg (hf₀ s hs) (Real.exp_pos _).le) (sub_nonneg.mpr (hg s hs))) self_mem_Ici ht ht
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁
  calc f 0 * Real.exp (c * t) ≤ f t * Real.exp (-(c * t)) * Real.exp (c * t) :=
        mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = f t := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- If the growth rate of a nonnegative function is at most `c`, then the function grows at most
exponentially with the rate `c`. -/
theorem le_mul_exp {f g : ℝ → ℝ} {c t : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f t * g t) (Ici 0) t) (hf₀ : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hg : ∀ t, 0 ≤ t → g t ≤ c) (ht : 0 ≤ t) : f t ≤ f 0 * Real.exp (c * t) := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun s => -(f s * Real.exp (-(c * s))))
      (f s * Real.exp (-(c * s)) * (c - g s)) (Ici 0) s := by
    have h₁ : HasDerivAt (fun s => Real.exp (-(c * s))) (Real.exp (-(c * s)) * -c) s := by
      simpa using (((hasDerivAt_id s).const_mul c).neg).exp
    exact ((hf s hs).mul h₁.hasDerivWithinAt).neg.congr_deriv (by ring)
  have h₁ := monotoneOn_Ici hd (fun s hs => mul_nonneg
    (mul_nonneg (hf₀ s hs) (Real.exp_pos _).le) (sub_nonneg.mpr (hg s hs))) self_mem_Ici ht ht
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁
  calc f t = f t * Real.exp (-(c * t)) * Real.exp (c * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ f 0 * Real.exp (c * t) :=
        mul_le_mul_of_nonneg_right (neg_le_neg_iff.1 h₁) (Real.exp_pos _).le

/-- A bounded positive function cannot grow with a rate of at least `c > 0` forever. -/
theorem exists_rate_lt {f g : ℝ → ℝ} {c C : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f t * g t) (Ici 0) t) (hf₀ : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hC : ∀ t, 0 ≤ t → f t ≤ C) (h₀ : 0 < f 0) (hc : 0 < c) : ∃ t, 0 ≤ t ∧ g t < c := by
  by_contra! hge
  have hinf : Tendsto (fun t => f 0 * Real.exp (c * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop h₀
  obtain ⟨t, ht, ht₀⟩ := ((hinf.eventually_gt_atTop C).and (eventually_ge_atTop 0)).exists
  exact absurd ((mul_exp_le hf hf₀ hge ht₀).trans (hC t ht₀)) (not_le.mpr ht)

/-- Let the weights of a point `x` of a simplex have the growth rates `v a - c`. Then the relative
entropy of `p` with respect to `x` changes with the rate `c` minus the average of `v` under `p`. -/
theorem hasDerivWithinAt_relEntropy_of_rate {A : Type*} [Fintype A] {x : ℝ → StdSimplex ℝ A}
    {v : A → ℝ} {c t : ℝ} {s : Set ℝ} {p : StdSimplex ℝ A}
    (h : ∀ a, HasDerivWithinAt (fun t => (x t).weights a) ((x t).weights a * (v a - c)) s t)
    (hp : ∀ a, 0 < p.weights a → 0 < (x t).weights a) :
    HasDerivWithinAt (fun t => relEntropy p (x t)) (c - p.iConvexComb v) s t := by
  have hsum : c - p.iConvexComb v = ∑ a, p.weights a * (c - v a) := by
    rw [iConvexComb_eq_univ_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype,
      one_mul]
  rw [hsum]
  refine HasDerivWithinAt.fun_sum fun a _ => ?_
  rcases (p.weights_nonneg a).eq_or_lt with ha | ha
  · simp only [← ha, zero_mul]
    exact hasDerivWithinAt_const _ _ _
  · have hx := hp a ha
    have h₁ := ((hasDerivWithinAt_const t s (p.weights a)).fun_div (h a) hx.ne').log
      (div_pos ha hx).ne'
    refine (h₁.const_mul (p.weights a)).congr_deriv ?_
    have h₂ := hx.ne'
    have h₃ := ha.ne'
    field_simp
    ring

end

end GameTheoryLib.MathlibExtras
