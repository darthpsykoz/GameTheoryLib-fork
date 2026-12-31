module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Functions that lose energy

Let `V` be a function on `[0, ∞)` that is never negative, and let it fall with the rate `g ≥ 0`. If
`g` is uniformly continuous, then `g` tends to zero. This is a form of Barbalat's lemma. It shows
where a path goes if there is a function that never grows along it.

If a path in a product of simplices has a bounded speed, then every continuous function of the path
is uniformly continuous in time.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter Set
open scoped Topology

/-- **Barbalat's lemma.** Let `V` be a nonnegative function on `[0, ∞)` with the derivative `-g`. If
`g` is nonnegative and uniformly continuous, then `g` tends to zero. -/
theorem tendsto_zero_of_hasDerivWithinAt_neg {V g : ℝ → ℝ}
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (-g t) (Ici 0) t) (hV₀ : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hg₀ : ∀ t, 0 ≤ t → 0 ≤ g t) (hg : UniformContinuousOn g (Ici 0)) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  by_contra! h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨d, hd, hgd⟩ := Metric.uniformContinuousOn_iff.1 hg (e / 2) (half_pos he)
  have hbdd : BddBelow (V '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hV₀ t ht⟩
  -- After the time `T`, the function `V` cannot fall by `e * d / 4`.
  obtain ⟨_, ⟨T, hT, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ((nonempty_Ici (a := (0 : ℝ))).image V)
    (lt_add_of_pos_right (sInf (V '' Ici 0)) (show 0 < e / 2 * (d / 2) by positivity))
  obtain ⟨t, ht, hge⟩ := h (max T 0)
  have ht₀ : 0 ≤ t := (le_max_right _ _).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg₀ t ht₀)] at hge
  have hanti {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : ∀ s ∈ Icc a b, c ≤ g s) :
      V b + c * b ≤ V a + c * a := by
    have hder (s : ℝ) (hs : s ∈ Icc a b) :
        HasDerivWithinAt (fun s => V s + c * s) (-g s + c * 1) (Icc a b) s :=
      ((hV s (ha.trans hs.1)).mono fun r (hr : r ∈ Icc a b) => mem_Ici.2 (ha.trans hr.1)).add
        ((hasDerivAt_id s).const_mul c).hasDerivWithinAt
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (f' := fun s => -g s + c * 1)
      (fun s hs => (hder s hs).continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).mono interior_subset)
      (fun s hs => by linarith [hc s (interior_subset hs)]) (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab) hab
  have h₁ := hanti (c := 0) hT ((le_max_left _ _).trans ht) fun s hs => hg₀ s (le_trans hT hs.1)
  have h₂ := hanti (a := t) (b := t + d / 2) (c := e / 2) ht₀ (by linarith) fun s hs => by
    have := hgd s (ht₀.trans hs.1) t ht₀ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  have h₃ : sInf (V '' Ici 0) ≤ V (t + d / 2) :=
    csInf_le hbdd ⟨t + d / 2, add_nonneg ht₀ (by linarith), rfl⟩
  linarith

/-- Let a path in a product of simplices have a bounded speed. Then every continuous function of the
path is uniformly continuous in time. -/
theorem uniformContinuousOn_comp_path {Θ : Type*} {A : Θ → Type*} [Finite Θ] [∀ θ, Finite (A θ)]
    {φ : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hφ : Continuous φ) {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)}
    {v : ℝ → ∀ θ, A θ → ℝ} {C : ℝ}
    (hy : ∀ t, 0 ≤ t → ∀ θ a, HasDerivWithinAt (fun s => (y s θ).weights a) (v t θ a) (Ici 0) t)
    (hC : ∀ t, 0 ≤ t → ∀ θ a, |v t θ a| ≤ C) :
    UniformContinuousOn (fun t => φ (y t)) (Ici 0) := by
  have := Fintype.ofFinite Θ
  have := fun θ => Fintype.ofFinite (A θ)
  let f (x : ∀ θ, StdSimplex ℝ (A θ)) : (Σ θ, A θ) → ℝ := fun p => (x p.1).weights p.2
  have hf : Continuous f := continuous_pi fun p =>
    (StdSimplex.continuous_weights_apply ℝ p.2).comp (continuous_apply p.1)
  have hinj : Function.Injective f := fun x z h => funext fun θ =>
    StdSimplex.weights_inj.1 (Finsupp.ext fun a => congrFun h ⟨θ, a⟩)
  have hemb := hf.isClosedEmbedding hinj
  have : Nonempty (∀ θ, StdSimplex ℝ (A θ)) := ⟨y 0⟩
  have hinv (x : ∀ θ, StdSimplex ℝ (A θ)) : Function.invFun f (f x) = x :=
    Function.leftInverse_invFun hinj x
  have hcont : ContinuousOn (fun u => φ (Function.invFun f u)) (range f) := by
    rw [continuousOn_iff_continuous_domRestrict,
      hemb.isEmbedding.toHomeomorph.isQuotientMap.continuous_iff]
    refine hφ.congr fun x => ?_
    exact congrArg φ (hinv x).symm
  have huni := (isCompact_range hf).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huni ⊢
  intro e he
  obtain ⟨d, hd, h⟩ := huni e he
  have hC₁ : 0 < |C| + 1 := by positivity
  refine ⟨d / (|C| + 1), div_pos hd hC₁, fun s hs t ht hst => ?_⟩
  have := h (f (y s)) ⟨_, rfl⟩ (f (y t)) ⟨_, rfl⟩ ?_
  · simpa only [hinv] using this
  rw [lt_div_iff₀ hC₁] at hst
  refine (dist_pi_le_iff (by positivity)).2 (fun p => ?_) |>.trans_lt hst
  have h₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s => (y s p.1).weights p.2) (C := |C| + 1) (fun r hr => hy r hr p.1 p.2)
    (fun r hr => (hC r hr p.1 p.2).trans (by linarith [le_abs_self C])) (convex_Ici 0) ht hs
  rw [mul_comm]
  exact h₁

end

end GameTheoryLib.MathlibExtras
