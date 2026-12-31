module

public import GameTheoryLib.MathlibExtras.SimplexFlow

import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Differential equations on a product of simplices: dependence on the start

A state consists of a distribution on a finite set `A θ` for each `θ`. The weights change with
rates that are Lipschitz in the state. By Grönwall's inequality, the distance between two paths
grows or falls at most exponentially (`IsSimplexPath.exists_abs_sub_le`). This has the following
consequences.

* Two paths that meet at one time are equal at all times (`IsSimplexPath.eq_of_eq`).
* For each fixed time, the present state depends continuously on the start
  (`IsSimplexPath.eventually_mem`).
* Let `p` be a stable state that attracts all paths that start in a compact set. Then it attracts
  them uniformly (`exists_forall_mem_of_isCompact`): after some time, all of them are close to `p`.

For the existence of the paths see `GameTheoryLib.MathlibExtras.SimplexFlow`.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter Set
open scoped NNReal Topology

variable {Θ : Type*} {A : Θ → Type*} {D : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → ℝ}
  {y z : ℝ → ∀ θ, StdSimplex ℝ (A θ)}

/-- From the time `0` on, the weights along the path `y` change with the rates `D`. -/
@[expose] def IsSimplexPath (D : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → ℝ)
    (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  ∀ t, 0 ≤ t → ∀ θ a, HasDerivWithinAt (fun s => (y s θ).weights a) (D (y t) θ a) (Ici 0) t

namespace IsSimplexPath

/-- A later part of a path is a path. -/
theorem shift (h : IsSimplexPath D y) {T : ℝ} (hT : 0 ≤ T) :
    IsSimplexPath D fun t => y (t + T) := by
  intro t ht θ a
  have h₁ := h (t + T) (add_nonneg ht hT) θ a
  have h₂ := h₁.scomp t (((hasDerivAt_id t).add_const T).hasDerivWithinAt (s := Ici 0))
    fun s (hs : 0 ≤ s) => add_nonneg hs hT
  exact h₂.congr_deriv (one_smul ℝ _)

variable [Fintype Θ] [∀ θ, Fintype (A θ)]

/-- The weights of a state as one vector. -/
private def toVec (x : ∀ θ, StdSimplex ℝ (A θ)) : (Σ θ, A θ) → ℝ := fun q => (x q.1).weights q.2

omit [Fintype Θ] [∀ θ, Fintype (A θ)] in
private theorem toVec_injective :
    Function.Injective (toVec : (∀ θ, StdSimplex ℝ (A θ)) → (Σ θ, A θ) → ℝ) := fun _ _ h =>
  funext fun θ => StdSimplex.weights_inj.1 (Finsupp.ext fun a => congrFun h ⟨θ, a⟩)

private theorem sum_l1Dist_le (x y : ∀ θ, StdSimplex ℝ (A θ)) :
    ∑ θ, l1Dist (x θ) (y θ) ≤ Fintype.card (Σ θ, A θ) * ‖toVec x - toVec y‖ := by
  simp only [l1Dist]
  rw [← Fintype.sum_sigma' (f := fun θ a => |(x θ).weights a - (y θ).weights a|),
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun q _ => norm_le_pi_norm (toVec x - toVec y) q

/-- The rates as a vector field. Only its values at states matter. -/
private theorem exists_field (hD : ∀ θ a, IsLipschitzOnStates fun x => D x θ a) :
    ∃ (v : ((Σ θ, A θ) → ℝ) → (Σ θ, A θ) → ℝ) (L : ℝ≥0), LipschitzOnWith L v (range toVec) ∧
      ∀ x q, v (toVec x) q = D x q.1 q.2 := by
  classical
  let v (w : (Σ θ, A θ) → ℝ) (q : Σ θ, A θ) : ℝ :=
    if h : ∃ x, toVec x = w then D h.choose q.1 q.2 else 0
  have hv (x : ∀ θ, StdSimplex ℝ (A θ)) (q : Σ θ, A θ) : v (toVec x) q = D x q.1 q.2 := by
    have h : ∃ x', toVec x' = toVec x := ⟨x, rfl⟩
    rw [show v (toVec x) q = D h.choose q.1 q.2 from dite_eq_left h,
      toVec_injective h.choose_spec]
  choose K hK using fun q : Σ θ, A θ => hD q.1 q.2
  let L : ℝ≥0 := ⟨∑ q, |K q|, by positivity⟩
  refine ⟨v, L * Fintype.card (Σ θ, A θ), LipschitzOnWith.of_dist_le_mul ?_, hv⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro q
  rw [Pi.sub_apply, hv, hv, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
  exact (hK q x y).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun q => |K q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q))) (sum_l1Dist_le x y)
      (Finset.sum_nonneg fun _ _ => l1Dist_nonneg _ _) L.coe_nonneg)

/-- **Two paths move apart, or come closer, at most exponentially.** If the weights of two paths
differ by at most `δ` at the time `s`, then they differ by at most `δ * exp (L * |t - s|)` at the
time `t`. This holds for later times and for earlier times. -/
theorem exists_abs_sub_le (hD : ∀ θ a, IsLipschitzOnStates fun x => D x θ a) :
    ∃ L : ℝ≥0, ∀ y z, IsSimplexPath D y → IsSimplexPath D z → ∀ s t δ, 0 ≤ s → 0 ≤ t →
      (∀ θ a, |(y s θ).weights a - (z s θ).weights a| ≤ δ) →
        ∀ θ a, |(y t θ).weights a - (z t θ).weights a| ≤ δ * Real.exp (L * |t - s|) := by
  obtain ⟨v, L, hL, hv⟩ := exists_field hD
  refine ⟨L, fun y z hy hz s t δ hs ht hδ θ a => ?_⟩
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hδ θ a)
  have hd {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} (hy : IsSimplexPath D y) (r : ℝ) (hr : 0 ≤ r) :
      HasDerivWithinAt (fun r => toVec (y r)) (v (toVec (y r))) (Ici 0) r := by
    rw [show v (toVec (y r)) = fun q => D (y r) q.1 q.2 from funext (hv _)]
    exact hasDerivWithinAt_pi.2 fun q => hy r hr q.1 q.2
  have hd₀ : dist (toVec (y s)) (toVec (z s)) ≤ δ := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hδ₀]
    exact fun q => hδ q.1 q.2
  suffices h : dist (toVec (y t)) (toVec (z t)) ≤ δ * Real.exp (L * |t - s|) by
    rw [dist_eq_norm] at h
    exact (norm_le_pi_norm (toVec (y t) - toVec (z t)) ⟨θ, a⟩).trans h
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact dist_le_of_trajectories_ODE_of_mem (a := s) (b := t) (v := fun _ => v)
      (s := fun _ => range toVec) (f := fun r => toVec (y r)) (g := fun r => toVec (z r))
      (fun _ _ => hL)
      (fun r hr => (hd hy r (hs.trans hr.1)).continuousWithinAt.mono fun q hq => hs.trans hq.1)
      (fun r hr => (hd hy r (hs.trans hr.1)).mono (Ici_subset_Ici.2 (hs.trans hr.1)))
      (fun r _ => ⟨y r, rfl⟩)
      (fun r hr => (hd hz r (hs.trans hr.1)).continuousWithinAt.mono fun q hq => hs.trans hq.1)
      (fun r hr => (hd hz r (hs.trans hr.1)).mono (Ici_subset_Ici.2 (hs.trans hr.1)))
      (fun r _ => ⟨z r, rfl⟩) hd₀ t ⟨hst, le_rfl⟩
  · -- Backwards in time, the same argument works with the opposite rates.
    have hback {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} (hy : IsSimplexPath D y) (r : ℝ) (hr : r ≤ 0) :
        HasDerivWithinAt (fun r => toVec (y (-r))) (-v (toVec (y (-r)))) (Iic 0) r :=
      ((hd hy (-r) (neg_nonneg.2 hr)).scomp r ((hasDerivAt_neg r).hasDerivWithinAt (s := Iic 0))
        fun _ (hq : _ ≤ 0) => neg_nonneg.2 hq).congr_deriv (neg_one_smul ℝ _)
    have hright {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} (hy : IsSimplexPath D y) (r : ℝ) (hr : r < 0) :
        HasDerivWithinAt (fun r => toVec (y (-r))) (-v (toVec (y (-r)))) (Ici r) r :=
      ((hback hy r hr.le).hasDerivAt (Iic_mem_nhds hr)).hasDerivWithinAt
    have h := dist_le_of_trajectories_ODE_of_mem (a := -s) (b := -t) (v := fun _ => -v)
      (s := fun _ => range toVec) (f := fun r => toVec (y (-r))) (g := fun r => toVec (z (-r)))
      (δ := δ) (fun _ _ => hL.neg)
      (fun r hr => (hback hy r (hr.2.trans (neg_nonpos.2 ht))).continuousWithinAt.mono
        fun q hq => hq.2.trans (neg_nonpos.2 ht))
      (fun r hr => hright hy r (hr.2.trans_le (neg_nonpos.2 ht))) (fun r _ => ⟨y (-r), rfl⟩)
      (fun r hr => (hback hz r (hr.2.trans (neg_nonpos.2 ht))).continuousWithinAt.mono
        fun q hq => hq.2.trans (neg_nonpos.2 ht))
      (fun r hr => hright hz r (hr.2.trans_le (neg_nonpos.2 ht))) (fun r _ => ⟨z (-r), rfl⟩)
      (by simpa only [neg_neg] using hd₀) (-t) ⟨neg_le_neg hts, le_rfl⟩
    simp only [neg_neg] at h
    rwa [abs_of_nonpos (sub_nonpos.2 hts), neg_sub, show s - t = -t - -s by ring]

/-- **Paths do not meet.** If two paths are in the same state at one time, then they are in the same
state at each time. -/
theorem eq_of_eq (hD : ∀ θ a, IsLipschitzOnStates fun x => D x θ a) (hy : IsSimplexPath D y)
    (hz : IsSimplexPath D z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : y s = z s) : y t = z t := by
  obtain ⟨L, hL⟩ := exists_abs_sub_le hD
  refine funext fun θ => StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
  have h₁ := hL y z hy hz s t 0 hs ht (fun θ a => by rw [h, sub_self, abs_zero]) θ a
  rw [zero_mul] at h₁
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h₁)

/-- **The present state depends continuously on the start.** A path that starts close to the start
of `y` is close to `y` at the time `t`. -/
theorem eventually_mem (hD : ∀ θ a, IsLipschitzOnStates fun x => D x θ a) (hy : IsSimplexPath D y)
    {t : ℝ} (ht : 0 ≤ t) {U : Set (∀ θ, StdSimplex ℝ (A θ))} (hU : U ∈ 𝓝 (y t)) :
    ∀ᶠ x in 𝓝 (y 0), ∀ z, IsSimplexPath D z → z 0 = x → z t ∈ U := by
  obtain ⟨L, hL⟩ := exists_abs_sub_le hD
  obtain ⟨δ, hδ, hsub⟩ := (nhds_basis_weights_pi (y t)).mem_iff.1 hU
  have he := Real.exp_pos (L * |t - 0|)
  filter_upwards [(nhds_basis_weights_pi (y 0)).mem_of_mem
    (show 0 < δ / 2 / Real.exp (L * |t - 0|) by positivity)] with x hx z hz hzx
  subst hzx
  refine hsub fun θ a => (hL z y hz hy 0 t _ le_rfl ht (fun θ a => (hx θ a).le) θ a).trans_lt ?_
  rw [div_mul_cancel₀ _ he.ne']
  exact half_lt_self hδ

end IsSimplexPath

/-- **Uniform attraction.** Paths that start close to `p` stay close to `p`. The set `K` of starts
is compact, and from each start in `K` a path converges to `p`. Then after some time, all paths that
start in `K` are close to `p`. -/
theorem exists_forall_mem_of_isCompact [Fintype Θ] [∀ θ, Fintype (A θ)]
    (hD : ∀ θ a, IsLipschitzOnStates fun x => D x θ a)
    {p : ∀ θ, StdSimplex ℝ (A θ)} {K U : Set (∀ θ, StdSimplex ℝ (A θ))} (hK : IsCompact K)
    (hp : ∀ᶠ x in 𝓝 p, ∀ y, IsSimplexPath D y → y 0 = x → ∀ t, 0 ≤ t → y t ∈ U)
    (h : ∀ x ∈ K, ∃ y, IsSimplexPath D y ∧ y 0 = x ∧ Tendsto y atTop (𝓝 p)) :
    ∃ T, 0 ≤ T ∧ ∀ y, IsSimplexPath D y → y 0 ∈ K → ∀ t, T ≤ t → y t ∈ U := by
  let P (T : ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
    ∀ y, IsSimplexPath D y → y 0 = x → ∀ t, T ≤ t → y t ∈ U
  suffices hall : ∃ T, 0 ≤ T ∧ ∀ x ∈ K, P T x by
    obtain ⟨T, hT, hx⟩ := hall
    exact ⟨T, hT, fun y hy hyK => hx _ hyK y hy rfl⟩
  refine hK.induction_on (p := fun S => ∃ T, 0 ≤ T ∧ ∀ x ∈ S, P T x)
    ⟨0, le_rfl, fun x hx => hx.elim⟩ ?_ ?_ fun x hx => ?_
  · rintro S S' hS ⟨T, hT, h⟩
    exact ⟨T, hT, fun x hx => h x (hS hx)⟩
  · rintro S S' ⟨T, hT, h⟩ ⟨T', hT', h'⟩
    refine ⟨max T T', hT.trans (le_max_left _ _), ?_⟩
    rintro x (hx | hx) y hy hyx t ht
    · exact h x hx y hy hyx t ((le_max_left _ _).trans ht)
    · exact h' x hx y hy hyx t ((le_max_right _ _).trans ht)
  · -- At some time, the path from `x` is so close to `p` that it stays in `U`.
    obtain ⟨y, hy, rfl, hlim⟩ := h x hx
    obtain ⟨s, hs, hs₀⟩ := ((hlim.eventually (eventually_eventually_nhds.2 hp)).and
      (eventually_ge_atTop 0)).exists
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hy.eventually_mem hD hs₀ hs), s, hs₀, ?_⟩
    intro x' hx' z hz hzx t ht
    have h₁ := hx' z hz hzx (fun r => z (r + s)) (hz.shift hs₀) (by rw [zero_add]) (t - s)
      (sub_nonneg.2 ht)
    rwa [sub_add_cancel] at h₁

end

end GameTheoryLib.MathlibExtras
