module

public import GameTheoryLib.Population.PlayingTheField
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuously stable strategies

Strategies are numbers, and a population uses a strategy `r` that is close to `p`. Which mutants
earn more than the population, if they are rare and close to `r`? The strategy `p` is *continuously
stable* if these are exactly the mutants on the side of `p`. So small mutations move the population
to `p`, and not away from it.

Let `E q r` be the payoff of a rare mutant `q` in the population `r`. The slope of `E q r` in `q` at
`q = r` shows which mutants enter.

* If `p` is continuously stable, then this slope is zero at `p`, and its derivative `E₁₁ + E₁₂` at
  `p` is not positive (`IsContinuouslyStable.deriv_invasionSlope_nonpos`, `deriv_invasionSlope`).
* If the slope is zero and `E₁₁ + E₁₂ < 0`, then `p` is continuously stable
  (`isContinuouslyStable_of_deriv_neg`).

In the second case, a population that starts close to `p` and moves with the speed of the slope
comes to `p` exponentially fast (`exists_forall_abs_sub_le`). It also follows small changes of the
payoffs: there is again a continuously stable strategy close to `p`, and the population comes to it
(`exists_track`).

Continuous stability says nothing about mutants in the population `p` itself. This is a separate
condition, see `GameTheoryLib.Examples.Population.MovingTarget`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, page 947, describe this concept of Eshel (1983) and the condition `E₁₁ + E₁₂ ≤ 0`
without proofs. The proofs and the two results on moving populations are our own.
-/

namespace GameTheoryLib.FieldGame

public section

open Filter Set
open scoped Topology

variable {G : FieldGame ℝ} {p : ℝ}

/-- How fast the payoff of a rare mutant rises, if its strategy moves up from the strategy `r` of
the population. -/
@[expose] noncomputable def invasionSlope (G : FieldGame ℝ) (r : ℝ) : ℝ :=
  deriv (fun q => G.payoff q r r 0) r

/-- Suppose that the whole population uses a strategy `r ≠ p` close to `p`. A rare mutant `q` close
to `r` earns more than the population if and only if `q` is on the same side of `r` as `p`.

How close `q` must be to `r` can depend on `r`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), page 947. There, `p`
is also evolutionarily stable. Here this is a separate condition. -/
@[expose] def IsContinuouslyStable (G : FieldGame ℝ) (p : ℝ) : Prop :=
  p ∈ interior G.strategies ∧ ∀ᶠ r in 𝓝[≠] p, ∀ᶠ q in 𝓝[≠] r,
    G.payoff r r r 0 < G.payoff q r r 0 ↔ 0 < (q - r) * (p - r)

/-- The population moves to better strategies, with the speed of the slope of the payoff. -/
@[expose] def IsAdaptivePath (G : FieldGame ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (G.invasionSlope (x t)) (Ici 0) t

/-- In an evolutionarily stable population inside the strategy set, the slope is zero. -/
theorem IsEvolutionarilyStable.invasionSlope_eq_zero (h : G.IsEvolutionarilyStable p)
    (hp : p ∈ interior G.strategies) : G.invasionSlope p = 0 :=
  IsLocalMax.deriv_eq_zero <| Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hp)
    fun q hq => h.2.1 q hq

/-- The sign of the derivative tells on which side a function is larger. -/
private theorem eventually_lt_iff {f : ℝ → ℝ} {m r : ℝ} (h : HasDerivAt f m r) (hm : m ≠ 0) :
    ∀ᶠ q in 𝓝[≠] r, f r < f q ↔ 0 < (q - r) * m := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 h
  have hsign : ∀ᶠ q in 𝓝[≠] r, 0 < slope f r q * m := by
    refine (hslope.mul_const m).eventually_const_lt ?_
    exact mul_self_pos.2 hm
  filter_upwards [hsign, self_mem_nhdsWithin] with q hq hqr
  have hqr' : q - r ≠ 0 := sub_ne_zero.2 hqr
  have h₁ : (f q - f r) * ((q - r) * m) = (slope f r q * m) * (q - r) ^ 2 := by
    rw [slope_def_field]
    field_simp
  have h₂ : 0 < (f q - f r) * ((q - r) * m) := by
    rw [h₁]
    positivity
  rw [← sub_pos]
  exact ⟨fun h => (pos_iff_pos_of_mul_pos h₂).1 h, fun h => (pos_iff_pos_of_mul_pos h₂).2 h⟩

section Smooth

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {F : Θ → FieldGame ℝ} {θ₀ : Θ}

/-- The payoff of a rare mutant, as a function of the parameter, the mutant and the population. -/
private def rare (F : Θ → FieldGame ℝ) (z : Θ × ℝ × ℝ) : ℝ := (F z.1).payoff z.2.1 z.2.2 z.2.2 0

private theorem hasDerivAt_rare {θ : Θ} {q r : ℝ} (h : DifferentiableAt ℝ (rare F) (θ, q, r)) :
    HasDerivAt (fun q => (F θ).payoff q r r 0) (fderiv ℝ (rare F) (θ, q, r) (0, 1, 0)) q :=
  HasFDerivAt.comp_hasDerivAt (l := rare F) (f := fun q => (θ, q, r)) q h.hasFDerivAt
    ((hasDerivAt_const q θ).prodMk ((hasDerivAt_id q).prodMk (hasDerivAt_const q r)))

/-- Close to a point with smooth payoffs, the slope is a smooth function of the parameter and the
population. If its derivative is negative there, then it falls at a positive rate nearby. -/
private theorem exists_box (hF : ContDiffAt ℝ 2 (rare F) (θ₀, p, p))
    (hneg : deriv (F θ₀).invasionSlope p < 0) :
    ∃ c > 0, ∃ δ > 0, ∀ θ, dist θ θ₀ < δ → ∀ r, |r - p| < δ →
      ContDiffAt ℝ 2 (rare F) (θ, r, r) ∧ ∃ d < -c, HasDerivAt (F θ).invasionSlope d r := by
  set D : Θ × ℝ → ℝ := fun z => fderiv ℝ (rare F) (z.1, z.2, z.2) (0, 1, 0)
  have hdiag : ContDiff ℝ 2 fun z : Θ × ℝ => (z.1, z.2, z.2) := by fun_prop
  have hD : ContDiffAt ℝ 1 D (θ₀, p) := by
    have h₁ : ContDiffAt ℝ 1 (fun z => fderiv ℝ (rare F) z (0, 1, 0)) (θ₀, p, p) :=
      (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact ContDiffAt.comp (θ₀, p) h₁ (hdiag.of_le (by norm_num)).contDiffAt
  have hsmooth : ∀ᶠ z : Θ × ℝ in 𝓝 (θ₀, p), ContDiffAt ℝ 2 (rare F) (z.1, z.2, z.2) :=
    (hdiag.continuous.tendsto (θ₀, p)).eventually (hF.eventually (by simp))
  have hslope : ∀ᶠ z : Θ × ℝ in 𝓝 (θ₀, p), (F z.1).invasionSlope z.2 = D z :=
    hsmooth.mono fun z hz => (hasDerivAt_rare (hz.differentiableAt (by simp))).deriv
  have hderiv : ∀ᶠ z : Θ × ℝ in 𝓝 (θ₀, p),
      HasDerivAt (F z.1).invasionSlope (fderiv ℝ D z (0, 1)) z.2 := by
    filter_upwards [hslope.eventually_nhds, hD.eventually (by simp)] with z hz hz'
    have h₁ : HasDerivAt (fun r => D (z.1, r)) (fderiv ℝ D z (0, 1)) z.2 :=
      HasFDerivAt.comp_hasDerivAt (l := D) (f := fun r => (z.1, r)) z.2
        (hz'.differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    refine h₁.congr_of_eventuallyEq ?_
    exact ((Continuous.prodMk_right z.1).tendsto z.2).eventually hz
  have h₀ : fderiv ℝ D (θ₀, p) (0, 1) = deriv (F θ₀).invasionSlope p :=
    hderiv.self_of_nhds.deriv.symm
  have hcont : ContinuousAt (fun z => fderiv ℝ D z (0, 1)) (θ₀, p) :=
    ((hD.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  set c := -deriv (F θ₀).invasionSlope p / 2
  have hc : 0 < c := by simp only [c]; linarith
  have hlt : ∀ᶠ z in 𝓝 (θ₀, p), fderiv ℝ D z (0, 1) < -c := by
    refine hcont.eventually_lt_const ?_
    change fderiv ℝ D (θ₀, p) (0, 1) < -c
    rw [h₀]
    simp only [c]
    linarith
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hsmooth.and (hderiv.and hlt))
  refine ⟨c, hc, δ, hδ, fun θ hθ r hr => ?_⟩
  have h₁ := @h (θ, r) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hθ, by rwa [Real.dist_eq]⟩)
  exact ⟨h₁.1, _, h₁.2.2, h₁.2.1⟩

private theorem continuousAt_invasionSlope {r : ℝ} (h : ContDiffAt ℝ 2 (rare F) (θ₀, r, r)) :
    ContinuousAt (fun θ => (F θ).invasionSlope r) θ₀ := by
  have hg : Continuous fun θ : Θ => (θ, r, r) := by fun_prop
  have h₁ : ContinuousAt (fun z => fderiv ℝ (rare F) z (0, 1, 0)) (θ₀, r, r) :=
    ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  refine (ContinuousAt.comp (f := fun θ : Θ => (θ, r, r)) h₁ hg.continuousAt).congr ?_
  filter_upwards [(hg.tendsto θ₀).eventually (h.eventually (by simp))] with θ hθ
  exact (hasDerivAt_rare (hθ.differentiableAt (by simp))).deriv.symm

end Smooth

private theorem rare_const (h : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => G.payoff z.1 z.2 z.2 0) (p, p)) :
    ContDiffAt ℝ 2 (rare fun _ : ℝ => G) (0, p, p) :=
  ContDiffAt.comp (0, p, p) (g := fun z : ℝ × ℝ => G.payoff z.1 z.2 z.2 0) h contDiffAt_snd

private theorem deriv_invasionSlope_aux
    (h : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => G.payoff z.1 z.2 z.2 0) (p, p)) :
    DifferentiableAt ℝ G.invasionSlope p ∧
    deriv G.invasionSlope p = deriv (fun q => deriv (fun s => G.payoff s p p 0) q) p +
      deriv (fun r => deriv (fun s => G.payoff s r r 0) p) p := by
  set f : ℝ × ℝ → ℝ := fun z => G.payoff z.1 z.2 z.2 0
  set D : ℝ × ℝ → ℝ := fun z => fderiv ℝ f z (1, 0)
  have hD : DifferentiableAt ℝ D (p, p) :=
    ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have heq : ∀ᶠ z in 𝓝 (p, p), deriv (fun s => G.payoff s z.2 z.2 0) z.1 = D z := by
    refine (h.eventually (by simp)).mono fun z hz => ?_
    exact (HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s => (s, z.2)) z.1
      (hz.differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have hcomp {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hg : HasDerivAt g v p) (hp : g p = (p, p)) :
      HasDerivAt (fun r => deriv (fun s => G.payoff s (g r).2 (g r).2 0) (g r).1)
        (fderiv ℝ D (p, p) v) p := by
    have h₁ : HasDerivAt (fun r => D (g r)) (fderiv ℝ D (p, p) v) p :=
      HasFDerivAt.comp_hasDerivAt (l := D) (f := g) p (by rw [hp]; exact hD.hasFDerivAt) hg
    refine h₁.congr_of_eventuallyEq ?_
    exact hg.continuousAt.tendsto.eventually (by rw [hp]; exact heq)
  have h₁ : HasDerivAt G.invasionSlope (fderiv ℝ D (p, p) (1, 1)) p :=
    hcomp ((hasDerivAt_id p).prodMk (hasDerivAt_id p)) rfl
  have h₂ := (hcomp ((hasDerivAt_id p).prodMk (hasDerivAt_const p p)) rfl).deriv
  have h₃ := (hcomp ((hasDerivAt_const p p).prodMk (hasDerivAt_id p)) rfl).deriv
  simp only [id] at h₂ h₃
  rw [h₁.deriv, h₂, h₃, ← map_add]
  exact ⟨h₁.differentiableAt, by simp⟩

/-- **The derivative of the slope.** It is the sum of the second derivative in the mutant and the
mixed derivative in the mutant and the population. -/
theorem deriv_invasionSlope
    (h : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => G.payoff z.1 z.2 z.2 0) (p, p)) :
    deriv G.invasionSlope p = deriv (fun q => deriv (fun s => G.payoff s p p 0) q) p +
      deriv (fun r => deriv (fun s => G.payoff s r r 0) p) p :=
  (deriv_invasionSlope_aux h).2

private theorem isContinuouslyStable_of_hasDerivAt {d : ℝ} (hp : p ∈ interior G.strategies)
    (hdiff : ∀ᶠ r in 𝓝 p, DifferentiableAt ℝ (fun q => G.payoff q r r 0) r)
    (h₀ : G.invasionSlope p = 0) (hd : HasDerivAt G.invasionSlope d p) (hneg : d < 0) :
    G.IsContinuouslyStable p := by
  refine ⟨hp, ?_⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).eventually_lt_const hneg
  filter_upwards [hslope, hdiff.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r hr hr' hrp
  have hrp' : r - p ≠ 0 := sub_ne_zero.2 hrp
  rw [slope_def_field, h₀, sub_zero] at hr
  have h₁ : 0 < G.invasionSlope r * (p - r) := by
    have h₂ : G.invasionSlope r * (p - r) = -(G.invasionSlope r / (r - p)) * (r - p) ^ 2 := by
      field_simp
      ring
    rw [h₂]
    have := neg_pos.2 hr
    positivity
  have hne : G.invasionSlope r ≠ 0 := left_ne_zero_of_mul h₁.ne'
  filter_upwards [eventually_lt_iff hr'.hasDerivAt hne] with q hq
  rw [hq]
  change 0 < (q - r) * G.invasionSlope r ↔ _
  constructor <;> intro h
  · refine pos_of_mul_pos_left (b := G.invasionSlope r ^ 2) ?_ (sq_nonneg _)
    nlinarith [mul_pos h h₁]
  · refine pos_of_mul_pos_left (b := (p - r) ^ 2) ?_ (sq_nonneg _)
    nlinarith [mul_pos h h₁]

/-- **A condition that is enough.** If the slope is zero at `p` and its derivative there is
negative, then `p` is continuously stable.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), page 947, mention
the weak inequality as a necessary condition. The strict one is enough. -/
theorem isContinuouslyStable_of_deriv_neg (hp : p ∈ interior G.strategies)
    (h : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => G.payoff z.1 z.2 z.2 0) (p, p))
    (h₀ : G.invasionSlope p = 0) (hneg : deriv G.invasionSlope p < 0) :
    G.IsContinuouslyStable p := by
  obtain ⟨c, hc, δ, hδ, hbox⟩ := exists_box (rare_const h) hneg
  obtain ⟨-, d, hd, hderiv⟩ := hbox 0 (by simpa using hδ) p (by simpa using hδ)
  refine isContinuouslyStable_of_hasDerivAt hp ?_ h₀ hderiv (by linarith)
  filter_upwards [Metric.ball_mem_nhds p hδ] with r hr
  exact (hasDerivAt_rare ((hbox 0 (by simpa using hδ) r
    (by rwa [Metric.mem_ball, Real.dist_eq] at hr)).1.differentiableAt (by simp))).differentiableAt

/-- **A necessary condition.** At a continuously stable strategy, the slope is zero, and its
derivative is not positive.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), page 947. -/
theorem IsContinuouslyStable.deriv_invasionSlope_nonpos (hs : G.IsContinuouslyStable p)
    (h : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => G.payoff z.1 z.2 z.2 0) (p, p)) :
    G.invasionSlope p = 0 ∧ deriv G.invasionSlope p ≤ 0 := by
  have hd := (deriv_invasionSlope_aux h).1.hasDerivAt
  have hdiff : ∀ᶠ r in 𝓝 p, DifferentiableAt ℝ (fun q => G.payoff q r r 0) r := by
    have h₁ : Continuous fun r : ℝ => (r, r) := by fun_prop
    filter_upwards [(h₁.tendsto p).eventually (h.eventually (by simp))] with r hr
    exact DifferentiableAt.comp r (g := fun z : ℝ × ℝ => G.payoff z.1 z.2 z.2 0)
      (f := fun q => (q, r)) (hr.differentiableAt (by simp)) (by fun_prop)
  have hsign : ∀ᶠ r in 𝓝[≠] p, 0 ≤ G.invasionSlope r * (p - r) := by
    filter_upwards [hs.2, hdiff.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with r hr hr' hrp
    by_cases h₀ : G.invasionSlope r = 0
    · rw [h₀, zero_mul]
    have hright : 𝓝[>] r ≤ 𝓝[≠] r := nhdsWithin_mono r fun q hq => ne_of_gt hq
    obtain ⟨q, hq, hq', hqr⟩ := ((hr.filter_mono hright).and
      (((eventually_lt_iff hr'.hasDerivAt h₀).filter_mono hright).and self_mem_nhdsWithin)).exists
    have hqr' : 0 < q - r := sub_pos.2 hqr
    rw [hq, mul_pos_iff_of_pos_left hqr', mul_pos_iff_of_pos_left hqr'] at hq'
    change 0 < p - r ↔ 0 < G.invasionSlope r at hq'
    rcases lt_or_ge 0 (p - r) with h₁ | h₁
    · exact (mul_pos (hq'.1 h₁) h₁).le
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 fun h₂ => (hq'.2 h₂).not_ge h₁) h₁
  have h₀ : G.invasionSlope p = 0 := by
    refine le_antisymm ?_ ?_
    · refine le_of_tendsto (hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi p))) ?_
      filter_upwards [hsign.filter_mono (nhdsWithin_mono p fun q hq => ne_of_gt hq),
        self_mem_nhdsWithin] with r hr hrp
      have := sub_neg.2 (mem_Ioi.1 hrp)
      exact nonpos_of_mul_nonneg_left hr this
    · refine ge_of_tendsto (hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio p))) ?_
      filter_upwards [hsign.filter_mono (nhdsWithin_mono p fun q hq => ne_of_lt hq),
        self_mem_nhdsWithin] with r hr hrp
      exact nonneg_of_mul_nonneg_left hr (sub_pos.2 hrp)
  refine ⟨h₀, le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd) ?_⟩
  filter_upwards [hsign, self_mem_nhdsWithin] with r hr hrp
  have hrp' : r - p ≠ 0 := sub_ne_zero.2 hrp
  have h₁ : G.invasionSlope r / (r - p) = -(G.invasionSlope r * (p - r)) / (r - p) ^ 2 := by
    field_simp
    ring
  rw [slope_def_field, h₀, sub_zero, h₁]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- Let the slope fall at least at the rate `c` between `l` and `u`, and let it be zero at `p`. Then
an adaptive path from this interval converges to `p` with the rate `c`. -/
private theorem IsAdaptivePath.abs_sub_le {x : ℝ → ℝ} (hx : G.IsAdaptivePath x) {l u c : ℝ}
    (hl : l < p) (hu : p < u) (hc : 0 < c)
    (hslope : ∀ r ∈ Icc l u, (r - p) * G.invasionSlope r ≤ -c * (r - p) ^ 2)
    (h₀ : x 0 ∈ Icc l u) {t : ℝ} (ht : 0 ≤ t) :
    |x t - p| ≤ |x 0 - p| * Real.exp (-c * t) := by
  have hcont : ContinuousOn x (Ici 0) := fun s hs => (hx s hs).continuousWithinAt
  have hright {s : ℝ} (hs : 0 ≤ s) : HasDerivWithinAt x (G.invasionSlope (x s)) (Ici s) s :=
    (hx s hs).mono (Ici_subset_Ici.2 hs)
  have hupper {s : ℝ} (hs : 0 ≤ s) : x s ≤ u := by
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := s) (B := fun _ => u)
      (B' := fun _ => 0) (hcont.mono Icc_subset_Ici_self) (fun y hy => hright hy.1) h₀.2
      (fun y => hasDerivAt_const y u) (fun y hy hyu => ?_) (right_mem_Icc.2 hs)
    have h₁ := hslope u (right_mem_Icc.2 (hl.trans hu).le)
    rw [hyu]
    have h₂ : 0 < c * (u - p) ^ 2 := by have := sub_pos.2 hu; positivity
    exact neg_of_mul_neg_left (by linarith) (sub_pos.2 hu).le
  have hlower {s : ℝ} (hs : 0 ≤ s) : l ≤ x s := by
    have h₃ : -x s ≤ -l := by
      refine image_le_of_deriv_right_lt_deriv_boundary (f := fun y => -x y) (a := 0) (b := s)
        (B := fun _ => -l) (B' := fun _ => 0) (hcont.mono Icc_subset_Ici_self).neg
        (fun y hy => (hright hy.1).neg) (neg_le_neg h₀.1)
        (fun y => hasDerivAt_const y (-l)) (fun y hy hyl => ?_) (right_mem_Icc.2 hs)
      have h₁ := hslope l (left_mem_Icc.2 (hl.trans hu).le)
      rw [neg_inj.1 hyl]
      have h₂ : 0 < c * (l - p) ^ 2 := by
        have := sub_ne_zero.2 hl.ne
        positivity
      nlinarith [sub_pos.2 hl]
    linarith
  have hanti : AntitoneOn (fun s => (x s - p) ^ 2 * Real.exp (2 * c * s)) (Ici 0) := by
    have hderiv {s : ℝ} (hs : 0 ≤ s) : HasDerivWithinAt
        (fun s => (x s - p) ^ 2 * Real.exp (2 * c * s))
        (2 * (x s - p) * G.invasionSlope (x s) * Real.exp (2 * c * s) +
          (x s - p) ^ 2 * (Real.exp (2 * c * s) * (2 * c))) (Ici 0) s := by
      have h₁ := ((hx s hs).sub_const p).pow 2
      have h₂ : HasDerivAt (fun s => Real.exp (2 * c * s)) (Real.exp (2 * c * s) * (2 * c)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * c)).exp
      convert h₁.mul h₂.hasDerivWithinAt using 1
      simp
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (hderiv hs).continuousWithinAt)
      (fun s hs => (hderiv (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have hs' : 0 ≤ s := interior_subset hs
    have h₁ := hslope (x s) ⟨hlower hs', hupper hs'⟩
    nlinarith [Real.exp_pos (2 * c * s)]
  have h₁ : (x t - p) ^ 2 * Real.exp (2 * c * t) ≤ (x 0 - p) ^ 2 := by
    simpa using hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2 |> fun h => h
  rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
  have h₂ : Real.exp (2 * c * t) * Real.exp ((2 : ℕ) * (-c * t)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  calc (x t - p) ^ 2
      = (x t - p) ^ 2 * Real.exp (2 * c * t) * Real.exp ((2 : ℕ) * (-c * t)) := by
        rw [mul_assoc, h₂, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

private theorem mul_invasionSlope_le {c l u : ℝ} (h₀ : G.invasionSlope p = 0) (hp : p ∈ Icc l u)
    (h : ∀ r ∈ Icc l u, ∃ d < -c, HasDerivAt G.invasionSlope d r) :
    ∀ r ∈ Icc l u, (r - p) * G.invasionSlope r ≤ -c * (r - p) ^ 2 := by
  have hanti : AntitoneOn (fun r => G.invasionSlope r + c * r) (Icc l u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc l u) (fun r hr => ?_) (fun r hr => ?_)
      fun r hr => ?_
    · obtain ⟨d, -, hd⟩ := h r hr
      exact (hd.continuousAt.add (by fun_prop)).continuousWithinAt
    · obtain ⟨d, -, hd⟩ := h r (interior_subset hr)
      exact (hd.differentiableAt.add (by fun_prop)).differentiableWithinAt
    · obtain ⟨d, hdc, hd⟩ := h r (interior_subset hr)
      have h₁ : HasDerivAt (fun r => G.invasionSlope r + c * r) (d + c * 1) r :=
        hd.add (HasDerivAt.const_mul c (hasDerivAt_id r))
      rw [h₁.deriv]
      linarith
  intro r hr
  rcases le_total r p with hrp | hrp
  · have h₁ := hanti hr hp hrp
    simp only [h₀] at h₁
    nlinarith
  · have h₁ := hanti hp hr hrp
    simp only [h₀] at h₁
    nlinarith

/-- **Small mutations lead to `p`.** Let the slope be zero at `p`, with a negative derivative. Then
each adaptive path that starts close to `p` converges to `p` exponentially fast. -/
theorem exists_forall_abs_sub_le
    (h : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => G.payoff z.1 z.2 z.2 0) (p, p))
    (h₀ : G.invasionSlope p = 0) (hneg : deriv G.invasionSlope p < 0) :
    ∃ c > 0, ∃ δ > 0, ∀ x, G.IsAdaptivePath x → |x 0 - p| ≤ δ → ∀ t ≥ 0,
      |x t - p| ≤ |x 0 - p| * Real.exp (-c * t) := by
  obtain ⟨c, hc, δ, hδ, hbox⟩ := exists_box (rare_const h) hneg
  refine ⟨c, hc, δ / 2, half_pos hδ, fun x hx hx₀ t ht => ?_⟩
  have h₁ := abs_le.1 hx₀
  refine hx.abs_sub_le (l := p - δ / 2) (u := p + δ / 2) (by linarith) (by linarith) hc
    (mul_invasionSlope_le h₀ ⟨by linarith, by linarith⟩ fun r hr => ?_)
    ⟨by linarith, by linarith⟩ ht
  exact (hbox 0 (by simpa using hδ) r
    (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)).2

/-- **The population follows small changes of the payoffs.** Let the payoffs depend on a parameter
`θ`. For `θ₀`, let the slope be zero at `p`, with a negative derivative. Then for each parameter
close to `θ₀`, there is a continuously stable strategy `p'` close to `p`. Each adaptive path that
starts close to `p` converges to `p'`. The rate and the allowed distance of the start do not depend
on the parameter. -/
theorem exists_track {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {F : Θ → FieldGame ℝ}
    {θ₀ : Θ} (hS : ∀ᶠ z : Θ × ℝ in 𝓝 (θ₀, p), z.2 ∈ (F z.1).strategies)
    (h : ContDiffAt ℝ 2 (fun z : Θ × ℝ × ℝ => (F z.1).payoff z.2.1 z.2.2 z.2.2 0) (θ₀, p, p))
    (h₀ : (F θ₀).invasionSlope p = 0) (hneg : deriv (F θ₀).invasionSlope p < 0) :
    ∃ c > 0, ∃ δ > 0, ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∃ p', |p' - p| < ε ∧
      (F θ).IsContinuouslyStable p' ∧ ∀ x, (F θ).IsAdaptivePath x → |x 0 - p| ≤ δ → ∀ t ≥ 0,
        |x t - p'| ≤ |x 0 - p'| * Real.exp (-c * t) := by
  obtain ⟨c, hc, δ, hδ, hbox⟩ := exists_box (F := F) h hneg
  obtain ⟨δS, hδS, hS⟩ := Metric.eventually_nhds_iff.1 hS
  have hbox₀ := hbox θ₀ (by simpa using hδ)
  refine ⟨c, hc, δ / 2, half_pos hδ, fun ε hε => ?_⟩
  set η := min (min ε δS) (δ / 2) / 2
  have hmin : 0 < min (min ε δS) (δ / 2) := lt_min (lt_min hε hδS) (half_pos hδ)
  have hη : 0 < η := half_pos hmin
  have hηlt : η < min (min ε δS) (δ / 2) := half_lt_self hmin
  have hηε : η < ε := hηlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hηS : η < δS := hηlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hηδ : η < δ / 2 := hηlt.trans_le (min_le_right _ _)
  have hsign := mul_invasionSlope_le (l := p - η) (u := p + η) h₀ ⟨by linarith, by linarith⟩
    fun r hr => (hbox₀ r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)).2
  have hsq : 0 < c * η ^ 2 := by positivity
  have hleft : 0 < (F θ₀).invasionSlope (p - η) := by
    have h₁ := hsign (p - η) ⟨le_rfl, by linarith⟩
    rw [sub_sub_cancel_left] at h₁
    exact pos_of_mul_pos_right (a := η) (by linarith) hη.le
  have hright : (F θ₀).invasionSlope (p + η) < 0 := by
    have h₁ := hsign (p + η) ⟨by linarith, le_rfl⟩
    rw [add_sub_cancel_left] at h₁
    exact neg_of_mul_neg_right (a := η) (by linarith) hη.le
  filter_upwards [Metric.ball_mem_nhds θ₀ hδ, Metric.ball_mem_nhds θ₀ hδS,
    (continuousAt_invasionSlope (hbox₀ (p - η)
      (abs_lt.2 ⟨by linarith, by linarith⟩)).1).eventually_const_lt hleft,
    (continuousAt_invasionSlope (hbox₀ (p + η)
      (abs_lt.2 ⟨by linarith, by linarith⟩)).1).eventually_lt_const hright]
    with θ hθ hθS hθl hθr
  have hboxθ := hbox θ hθ
  obtain ⟨p', hp', hzero⟩ : (0 : ℝ) ∈ (F θ).invasionSlope '' Icc (p - η) (p + η) := by
    refine intermediate_value_Icc' (by linarith) (fun r hr => ?_) ⟨hθr.le, hθl.le⟩
    obtain ⟨d, -, hd⟩ := (hboxθ r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)).2
    exact hd.continuousAt.continuousWithinAt
  have hpp : |p' - p| ≤ η := abs_le.2 ⟨by linarith [hp'.1], by linarith [hp'.2]⟩
  obtain ⟨hsmooth, d, hd, hderiv⟩ := hboxθ p' (by linarith)
  refine ⟨p', hpp.trans_lt hηε, ?_, fun x hx hx₀ t ht => ?_⟩
  · refine isContinuouslyStable_of_deriv_neg ?_ ?_ hzero (by rw [hderiv.deriv]; linarith)
    · refine mem_interior_iff_mem_nhds.2 (mem_of_superset
        (Metric.isOpen_ball.mem_nhds (show p' ∈ Metric.ball p δS by
          rw [Metric.mem_ball, Real.dist_eq]; linarith)) fun r hr => ?_)
      refine @hS (θ, r) ?_
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hθS, hr⟩
    · exact ContDiffAt.comp (p', p') (g := rare F) (f := fun z : ℝ × ℝ => (θ, z.1, z.2)) hsmooth
        (ContDiff.contDiffAt (by fun_prop))
  · have h₁ := abs_le.1 hx₀
    refine hx.abs_sub_le (l := p - δ / 2) (u := p + δ / 2) (by linarith [hp'.1])
      (by linarith [hp'.2]) hc (mul_invasionSlope_le hzero
        ⟨by linarith [hp'.1], by linarith [hp'.2]⟩ fun r hr => ?_) ⟨by linarith, by linarith⟩ ht
    exact (hboxθ r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)).2

end

end GameTheoryLib.FieldGame
