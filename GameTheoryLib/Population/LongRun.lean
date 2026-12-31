module

public import GameTheoryLib.Population.Revision

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Functions that increase along a path

Let a function `P` of the state increase along a path at least at the rate `g`, where `g` is a
continuous function of the state and never negative. Then `g` is zero in each state that the path
comes close to again and again (`IsRevisionPath.eq_zero_of_mapClusterPt`). This is a version of
LaSalle's invariance principle. It does not use that paths are unique.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter Set
open scoped Topology

variable {A : Type*} [Fintype A] {P g : StdSimplex ℝ A → ℝ}
  {ρ : StdSimplex ℝ A → A → A → ℝ} {x : ℝ → StdSimplex ℝ A} {z : StdSimplex ℝ A}

private theorem monotoneOn_of_deriv {f f' : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S) {T : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (hf' : ∀ t ∈ Icc S T, 0 ≤ f' t) :
    MonotoneOn f (Icc S T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc S T)
    (fun t ht => (hf t (hS.trans ht.1)).continuousWithinAt.mono fun s hs => hS.trans hs.1)
    (f' := f') (fun t ht => ?_) fun t ht => hf' t (interior_subset ht)
  have ht' := interior_subset ht
  exact (hf t (hS.trans ht'.1)).mono fun s hs => hS.trans (interior_subset hs).1

/-- **Limit points of a path.** Let `P` increase along the path at least at the rate `g`, where `g`
is continuous and never negative. If the path comes close to the state `z` again and again, then
`g z = 0`. -/
theorem IsRevisionPath.eq_zero_of_mapClusterPt (hx : IsRevisionPath ρ x) (hPc : Continuous P)
    (hg : Continuous g) (hd : ∀ a, Continuous fun x => drift ρ x a) (hg₀ : ∀ y, 0 ≤ g y)
    (hP : ∀ t, 0 ≤ t → ∃ r, HasDerivWithinAt (fun s => P (x s)) r (Ici 0) t ∧ g (x t) ≤ r)
    (hz : MapClusterPt z atTop x) : g z = 0 := by
  by_contra hne
  have hgz : 0 < g z := (hg₀ z).lt_of_ne (Ne.symm hne)
  choose! P' hP' hgP using hP
  -- Close to `z`, the potential increases at least at the rate `c`.
  let c := g z / 2
  have hc : 0 < c := half_pos hgz
  have hnhds : {y | c < g y} ∈ 𝓝 z := (isOpen_lt continuous_const hg).mem_nhds (half_lt_self hgz)
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ A).isInducing.nhds_eq_comap] at hnhds
  obtain ⟨r, hr, hball⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 hnhds
  replace hball (y : StdSimplex ℝ A) (hy : ∀ a, |y.weights a - z.weights a| < r) : c < g y :=
    hball ((dist_pi_lt_iff hr).2 hy)
  -- The shares change at most at the rate `M`.
  obtain ⟨M, hM₀, hM⟩ : ∃ M > 0, ∀ y a, |drift ρ y a| ≤ M := by
    choose C hC using fun a => (isCompact_range (hd a).abs).bddAbove
    obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
    exact ⟨max D 1, lt_max_of_lt_right one_pos, fun y a =>
      ((hC a ⟨y, rfl⟩).trans (hD ⟨a, rfl⟩)).trans (le_max_left _ _)⟩
  let τ := r / (2 * M)
  have hτ : 0 < τ := by positivity
  have hmove {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (a : A) :
      |(x t).weights a - (x s).weights a| ≤ M * (t - s) := by
    have h₁ := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (x t).weights a) (fun q (hq : q ∈ Icc s t) =>
        (hx q (hs.trans hq.1) a).mono fun p (hp : p ∈ Icc s t) => hs.trans hp.1)
      (fun q _ => hM (x q) a) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at h₁
  have hgain {s : ℝ} (hs : 0 ≤ s) (hsz : ∀ a, |(x s).weights a - z.weights a| < r / 2) :
      P (x s) + c * τ ≤ P (x (s + τ)) := by
    have h₁ := monotoneOn_of_deriv (S := s) (T := s + τ) (f := fun t => P (x t) - c * t) hs
      (fun t ht => (hP' t ht).sub
        (((hasDerivAt_id t).const_mul c).hasDerivWithinAt)) (fun t ht => ?_)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    · simp only at h₁
      linarith
    · have h₂ := hball (x t) fun a => by
        have h₃ := hmove hs ht.1 a
        have h₄ : M * (t - s) ≤ r / 2 := by
          calc M * (t - s) ≤ M * τ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM₀.le
            _ = r / 2 := by simp only [τ]; field_simp
        have h₅ := abs_sub_le ((x t).weights a) ((x s).weights a) (z.weights a)
        linarith [hsz a]
      simp only [mul_one]
      linarith [hgP t (hs.trans ht.1)]
  -- But the potential has a limit.
  obtain ⟨B, hB⟩ := (isCompact_range hPc).bddAbove
  have hmono : MonotoneOn (fun t => P (x t)) (Ici 0) := fun s hs t _ hst =>
    monotoneOn_of_deriv hs hP' (fun r hr => (hg₀ _).trans (hgP r (hs.trans hr.1)))
      ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hlim : Tendsto (fun t => P (x (max t 0))) atTop
      (𝓝 (⨆ t, P (x (max t 0)))) :=
    tendsto_atTop_ciSup (fun s t hst => hmono (le_max_right _ _) (le_max_right _ _)
      (max_le_max_right 0 hst)) ⟨B, by rintro _ ⟨t, rfl⟩; exact hB ⟨_, rfl⟩⟩
  have hdiff : Tendsto (fun t => P (x (max (t + τ) 0)) - P (x (max t 0))) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_atTop_add_const_right _ τ tendsto_id)).sub hlim
  have hsmall := (hdiff.eventually_lt_const (mul_pos hc hτ)).and (eventually_ge_atTop 0)
  have hnear : ∀ᶠ y in 𝓝 z, ∀ a, |y.weights a - z.weights a| < r / 2 := by
    refine eventually_all.2 fun a => ?_
    have h₁ : Continuous fun y : StdSimplex ℝ A => |y.weights a - z.weights a| :=
      ((StdSimplex.continuous_weights_apply ℝ a).sub continuous_const).abs
    exact (h₁.tendsto z).eventually_lt_const (by simpa using half_pos hr)
  obtain ⟨s, hs, hs', hs₀⟩ := ((mapClusterPt_iff_frequently.1 hz _ hnear).and_eventually
    hsmall).exists
  rw [max_eq_left hs₀, max_eq_left (by linarith)] at hs'
  linarith [hgain hs₀ hs]

end

end GameTheoryLib.PopulationGame
