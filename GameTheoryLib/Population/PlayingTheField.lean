module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Playing the field

In many conflicts, an agent does not meet one opponent but competes with the whole population. A
strategy can be a number or a vector, for example the time for a task. In a population where most
agents use `p`, the share `ε` of mutants uses `q`. A *field game* gives the payoff of each strategy
in this population. The payoff can depend on `p`, `q` and `ε` in any way.

A strategy has a *uniform invasion barrier* if mutants with a small share always earn less, and the
bound on the share is the same for all mutants. A strict equilibrium does not always have one. The
main result gives a condition that is easy to check
(`IsStrictEquilibrium.hasUniformInvasionBarrier`): move from `p` in the direction of any other
strategy. Then the payoff in the population `p` has a negative first derivative, or a negative
second derivative.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §4.
-/

namespace GameTheoryLib

public section

open Filter Set
open scoped Topology

/-- A conflict in which each agent competes with the whole population.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Definition 2. There,
the set is a compact convex subset of a Euclidean space, and the payoff does not depend on `q` for
`ε = 0`. -/
structure FieldGame (V : Type*) where
  /-- The strategies that agents can use. -/
  strategies : Set V
  /-- The number `payoff r p q ε` is the payoff of the strategy `r` if the share `1 - ε` of the
  population uses `p` and the share `ε` uses `q`. -/
  payoff : V → V → V → ℝ → ℝ

namespace FieldGame

variable {V : Type*} {G : FieldGame V} {p q : V}

/-- If the whole population uses `p`, then all other strategies earn less than `p`. -/
@[expose] def IsStrictEquilibrium (G : FieldGame V) (p : V) : Prop :=
  p ∈ G.strategies ∧ ∀ q ∈ G.strategies, q ≠ p → G.payoff q p p 0 < G.payoff p p p 0

/-- No strategy earns more than `p` if the whole population uses `p`. If another strategy `q` earns
the same, then mutants with this strategy earn less than `p` if their share is small enough.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Definition 3. -/
@[expose] def IsEvolutionarilyStable (G : FieldGame V) (p : V) : Prop :=
  p ∈ G.strategies ∧ (∀ q ∈ G.strategies, G.payoff q p p 0 ≤ G.payoff p p p 0) ∧
    ∀ q ∈ G.strategies, q ≠ p → G.payoff q p p 0 = G.payoff p p p 0 →
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, G.payoff q p q ε < G.payoff p p q ε

/-- All mutants earn less than `p` if their share is below a bound that is the same for all of them.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Definition 4. -/
@[expose] def HasUniformInvasionBarrier (G : FieldGame V) (p : V) : Prop :=
  ∃ ε₀ > 0, ∀ q ∈ G.strategies, q ≠ p → ∀ ε ∈ Ioo 0 ε₀, G.payoff q p q ε < G.payoff p p q ε

/-- Strict equilibria are evolutionarily stable. -/
theorem IsStrictEquilibrium.isEvolutionarilyStable (h : G.IsStrictEquilibrium p) :
    G.IsEvolutionarilyStable p := by
  refine ⟨h.1, fun q hq => ?_, fun q hq hqp heq => absurd heq (h.2 q hq hqp).ne⟩
  by_cases hqp : q = p
  · rw [hqp]
  · exact (h.2 q hq hqp).le

/-- Let the payoffs be continuous in the share of the mutants, and suppose that the strategy of
mutants does not matter if there are none. Then a strategy with a uniform invasion barrier is
evolutionarily stable. -/
theorem HasUniformInvasionBarrier.isEvolutionarilyStable (h : G.HasUniformInvasionBarrier p)
    (hp : p ∈ G.strategies) (hzero : ∀ r q, G.payoff r p q 0 = G.payoff r p p 0)
    (hcont : ∀ r q, ContinuousWithinAt (G.payoff r p q) (Ioi 0) 0) :
    G.IsEvolutionarilyStable p := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨hp, fun q hq => ?_, fun q hq hqp _ => ⟨ε₀, hε₀, h q hq hqp⟩⟩
  by_cases hqp : q = p
  · rw [hqp]
  · rw [← hzero q q, ← hzero p q]
    exact le_of_tendsto_of_tendsto (hcont q q) (hcont p q)
      (mem_of_superset (Ioo_mem_nhdsGT hε₀) fun ε hε => (h q hq hqp ε hε).le)

section Smooth

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem fderiv_apply_one {f : ℝ × W → ℝ} {t : ℝ} {w : W}
    (hf : DifferentiableAt ℝ f (t, w)) :
    HasDerivAt (fun s => f (s, w)) (fderiv ℝ f (t, w) (1, 0)) t :=
  HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s => (s, w)) t hf.hasFDerivAt
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))

private theorem lt_of_fderiv_pos {f : ℝ × W → ℝ} {t : ℝ} {w : W} (ht : 0 < t)
    (hf : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ f (s, w))
    (hpos : ∀ s ∈ Ioo 0 t, 0 < fderiv ℝ f (s, w) (1, 0)) : f (0, w) < f (t, w) := by
  refine strictMonoOn_of_deriv_pos (f := fun s => f (s, w)) (convex_Icc 0 t)
    (fun s hs => (fderiv_apply_one (hf s hs)).continuousAt.continuousWithinAt) (fun s hs => ?_)
    (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht
  rw [interior_Icc] at hs
  rw [(fderiv_apply_one (hf s (Ioo_subset_Icc_self hs))).deriv]
  exact hpos s hs

/-- Let `f` be zero for `t = 0`. If the derivative in `t` is positive at one point, or if it is not
negative for `t = 0` and the second derivative is positive at this point, then `f` is positive for
small `t > 0`. -/
private theorem eventually_pos {f : ℝ × W → ℝ} {w₀ : W} {S : Set W}
    (hf : ContDiffAt ℝ 2 f (0, w₀)) (h₀ : ∀ w, f (0, w) = 0)
    (h : 0 < fderiv ℝ f (0, w₀) (1, 0) ∨
      (∀ᶠ w in 𝓝 w₀, w ∈ S → 0 ≤ fderiv ℝ f (0, w) (1, 0)) ∧
        0 < fderiv ℝ (fun z => fderiv ℝ f z (1, 0)) (0, w₀) (1, 0)) :
    ∀ᶠ z : ℝ × W in 𝓝 (0, w₀), 0 < z.1 → z.2 ∈ S → 0 < f z := by
  have hD : ContDiffAt ℝ 1 (fun z => fderiv ℝ f z (1, 0)) (0, w₀) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hfd : ∀ᶠ z in 𝓝 ((0 : ℝ), w₀), DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have hbox {P : ℝ × W → Prop} (hP : ∀ᶠ z in 𝓝 ((0 : ℝ), w₀), P z) :
      ∀ᶠ z : ℝ × W in 𝓝 (0, w₀), ∀ s ∈ Icc 0 z.1, P (s, z.2) := by
    obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 hP
    refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun z hz s hs => hP ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hz ⊢
    refine ⟨lt_of_le_of_lt ?_ hz.1, hz.2⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans (le_abs_self _)
  rcases h with h | ⟨h₁, h₂⟩
  · filter_upwards [hbox hfd, hbox (hD.continuousAt.eventually_const_lt h)] with z hz hz' ht _
    rw [← h₀ z.2]
    exact lt_of_fderiv_pos ht hz fun s hs => hz' s (Ioo_subset_Icc_self hs)
  · have hDd : ∀ᶠ z in 𝓝 ((0 : ℝ), w₀), DifferentiableAt ℝ (fun z => fderiv ℝ f z (1, 0)) z :=
      (hD.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    have hDD : ContinuousAt (fun z => fderiv ℝ (fun z => fderiv ℝ f z (1, 0)) z (1, 0))
        ((0 : ℝ), w₀) :=
      ((hD.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    filter_upwards [hbox hfd, hbox hDd, hbox (hDD.eventually_const_lt h₂),
      (continuous_snd.tendsto ((0 : ℝ), w₀)).eventually h₁] with z hz hz₁ hz₂ hz₃ ht hS
    rw [← h₀ z.2]
    refine lt_of_fderiv_pos ht hz fun s hs => (hz₃ hS).trans_lt ?_
    exact lt_of_fderiv_pos (f := fun z => fderiv ℝ f z (1, 0)) hs.1
      (fun r hr => hz₁ r ⟨hr.1, hr.2.trans hs.2.le⟩)
      fun r hr => hz₂ r ⟨hr.1.le, hr.2.le.trans hs.2.le⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A strict equilibrium with a uniform invasion barrier.** Let `p` be a strict equilibrium, and
suppose that the following holds.

* The set `R` is compact, and each strategy is on a line between `p` and a point of `R`. For
  example, `R` is the border of the set of strategies.
* If there are no mutants, then their strategy does not matter. If the mutants also use `p`, then
  their share does not matter.
* The payoffs are twice continuously differentiable at the points without mutants.
* Let the whole population use `p`. If an agent moves from `p` in the direction of a point of `R`,
  then the first or the second derivative of the payoff is negative.

Then `p` has a uniform invasion barrier.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 8. There,
the payoffs are only smooth on the lines from `p`. The second condition for mutants who use `p` is
missing there, see `GameTheoryLib.Examples.Population.ShareMatters`. -/
theorem IsStrictEquilibrium.hasUniformInvasionBarrier (hp : G.IsStrictEquilibrium p)
    (hconv : Convex ℝ G.strategies) {R : Set V} (hR : IsCompact R) (hRs : R ⊆ G.strategies)
    (hpR : p ∉ R)
    (hline : ∀ q ∈ G.strategies, ∃ r ∈ R, ∃ t ∈ Icc (0 : ℝ) 1, q = p + t • (r - p))
    (hzero : ∀ r q, G.payoff r p q 0 = G.payoff r p p 0)
    (hsame : ∀ r ε, G.payoff r p p ε = G.payoff r p p 0)
    (hsmooth : ∀ r ∈ G.strategies, ∀ q ∈ G.strategies,
      ContDiffAt ℝ 2 (fun z : V × V × ℝ => G.payoff z.1 p z.2.1 z.2.2) (r, q, 0))
    (hderiv : ∀ r ∈ R, deriv (fun t : ℝ => G.payoff (p + t • (r - p)) p p 0) 0 < 0 ∨
      deriv (deriv fun t : ℝ => G.payoff (p + t • (r - p)) p p 0) 0 < 0) :
    G.HasUniformInvasionBarrier p := by
  let E : V × V × ℝ → ℝ := fun z => G.payoff z.1 p z.2.1 z.2.2
  -- The advantage of `p` over mutants with the share `ε` who move from `p` to `r` by the part `t`.
  let c : ℝ × V × ℝ → V := fun z => p + z.1 • (z.2.1 - p)
  let f : ℝ × V × ℝ → ℝ := fun z => E (p, c z, z.2.2) - E (c z, c z, z.2.2)
  have hc : ContDiff ℝ 2 c := by fun_prop
  have hmem {r : V} (hr : r ∈ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      p + t • (r - p) ∈ G.strategies := by
    have := hconv hp.1 (hRs hr) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    convert this using 1
    module
  have hf {r : V} (hr : r ∈ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 2 f (t, r, 0) := by
    have h₁ : ContDiffAt ℝ 2 E (p, c (t, r, 0), 0) := hsmooth p hp.1 _ (hmem hr ht)
    have h₂ : ContDiffAt ℝ 2 E (c (t, r, 0), c (t, r, 0), 0) :=
      hsmooth _ (hmem hr ht) _ (hmem hr ht)
    refine ContDiffAt.sub ?_ ?_
    · exact h₁.comp (t, r, (0 : ℝ)) (f := fun z : ℝ × V × ℝ => (p, c z, z.2.2)) (by fun_prop)
    · exact h₂.comp (t, r, (0 : ℝ)) (f := fun z : ℝ × V × ℝ => (c z, c z, z.2.2)) (by fun_prop)
  have hf₀ (r : V) (t : ℝ) :
      f (t, r, 0) = G.payoff p p p 0 - G.payoff (p + t • (r - p)) p p 0 := by
    change G.payoff p p _ 0 - G.payoff _ p _ 0 = _
    rw [hzero p, hzero (c _)]
  -- For `t = 0`, the derivative of `f` does not depend on the share of the mutants.
  have hslope {r : V} {ε : ℝ} (hE : DifferentiableAt ℝ E (p, p, ε)) :
      fderiv ℝ f (0, r, ε) (1, 0) =
        -deriv (fun t : ℝ => G.payoff (p + t • (r - p)) p p 0) 0 := by
    have hq : HasDerivAt (fun t : ℝ => p + t • (r - p)) (r - p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r - p)).const_add p
    have hE' {g : ℝ → V × V × ℝ} {g' : V × V × ℝ} (hg : HasDerivAt g g' 0)
        (hg₀ : g 0 = (p, p, ε)) :
        HasDerivAt (fun t => E (g t)) (fderiv ℝ E (p, p, ε) g') 0 :=
      HasFDerivAt.comp_hasDerivAt (l := E) (0 : ℝ) (hg₀ ▸ hE.hasFDerivAt) hg
    have h₁ := hE' ((hasDerivAt_const (0 : ℝ) p).prodMk (hq.prodMk (hasDerivAt_const 0 ε)))
      (by simp)
    have h₂ := hE' (hq.prodMk (hq.prodMk (hasDerivAt_const 0 ε))) (by simp)
    have h₃ := hE' (hq.prodMk ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_const 0 ε)))
      (by simp)
    have h₄ : (fun t : ℝ => G.payoff (p + t • (r - p)) p p 0) =
        fun t => E (p + t • (r - p), p, ε) := funext fun t => (hsame _ ε).symm
    have hfd : DifferentiableAt ℝ f (0, r, ε) := by
      have hc₀ : c (0, r, ε) = p := by simp [c]
      refine DifferentiableAt.sub ?_ ?_
      · refine DifferentiableAt.comp (g := E) (0, r, ε) (f := fun z : ℝ × V × ℝ => (p, c z, z.2.2))
          (by rwa [hc₀]) ?_
        exact (differentiableAt_const p).prodMk ((hc.differentiable (by simp) _).prodMk
          (by fun_prop))
      · refine DifferentiableAt.comp (g := E) (0, r, ε)
          (f := fun z : ℝ × V × ℝ => (c z, c z, z.2.2)) (by rwa [hc₀]) ?_
        exact (hc.differentiable (by simp) _).prodMk ((hc.differentiable (by simp) _).prodMk
          (by fun_prop))
    rw [h₄, h₃.deriv, (fderiv_apply_one hfd).unique (h₁.sub h₂), ← map_sub, ← map_neg]
    exact congrArg _ (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  -- The slope is not negative, because `p` is an equilibrium.
  have hslope₀ {r : V} (hr : r ∈ R) :
      deriv (fun t : ℝ => G.payoff (p + t • (r - p)) p p 0) 0 ≤ 0 := by
    by_contra! h
    have h₁ := (hasDerivAt_deriv_iff.2 (differentiableAt_of_deriv_ne_zero h.ne')).hasDerivWithinAt
      (s := Ioi 0)
    have h₂ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 h₁
    obtain ⟨t, ht, ht₀, ht₁⟩ := ((h₂.eventually_const_lt h).and (Ioo_mem_nhdsGT one_pos)).exists
    rw [slope_def_field, sub_zero, zero_smul, add_zero, div_pos_iff_of_pos_right ht₀] at ht
    by_cases hq : p + t • (r - p) = p
    · rw [hq] at ht
      exact absurd ht (by simp)
    · linarith [hp.2 _ (hmem hr ⟨ht₀.le, ht₁.le⟩) hq]
  -- Close to each point without mutants, the advantage is positive.
  have hlocal : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ R, ∀ᶠ z : ℝ × V × ℝ in 𝓝 (x.1, x.2, 0),
      0 < z.1 → z.2 ∈ R ×ˢ univ → 0 < f z := by
    rintro ⟨t, r⟩ ⟨ht, hr⟩
    rcases ht.1.eq_or_lt with rfl | ht₀
    · refine eventually_pos (hf hr ht) (fun w => by simp [f, c]) ?_
      have hE : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ E (p, p, ε) := by
        have h₁ := ((hsmooth p hp.1 p hp.1).eventually (by simp)).mono fun z hz =>
          hz.differentiableAt (n := 2) (by simp)
        exact (Continuous.tendsto (f := fun ε : ℝ => (p, p, ε)) (by fun_prop) 0).eventually h₁
      rcases hderiv r hr with h | h
      · left
        rw [hslope hE.self_of_nhds]
        exact neg_pos.2 h
      · right
        constructor
        · filter_upwards [(continuous_snd.tendsto (r, (0 : ℝ))).eventually hE] with w hw hwS
          rw [hslope hw]
          exact neg_nonneg.2 (hslope₀ hwS.1)
        · have hfd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (t, r, 0) := by
            have h₁ := ((hf hr ht).eventually (by simp)).mono fun z hz =>
              hz.differentiableAt (n := 2) (by simp)
            exact (Continuous.tendsto (f := fun t : ℝ => (t, r, (0 : ℝ))) (by fun_prop)
              0).eventually h₁
          have hD : DifferentiableAt ℝ (fun z => fderiv ℝ f z (1, 0)) (0, r, 0) :=
            (((hf hr ht).fderiv_right (m := 1) (by norm_num)).clm_apply
              contDiffAt_const).differentiableAt (by simp)
          have h₁ : (fun t => fderiv ℝ f (t, r, 0) (1, 0)) =ᶠ[𝓝 0]
              fun t => -deriv (fun t : ℝ => G.payoff (p + t • (r - p)) p p 0) t := by
            filter_upwards [hfd] with t ht
            rw [← (fderiv_apply_one ht).deriv]
            simp only [hf₀]
            exact deriv_const_sub _
          rw [← (fderiv_apply_one hD).deriv, h₁.deriv_eq, deriv.fun_neg]
          exact neg_pos.2 h
    · have hq : p + t • (r - p) ≠ p := by
        rw [Ne, add_eq_left, smul_eq_zero, not_or, sub_eq_zero]
        exact ⟨ht₀.ne', fun h => hpR (h ▸ hr)⟩
      have hpos : 0 < f (t, r, 0) := by
        rw [hf₀]
        exact sub_pos.2 (hp.2 _ (hmem hr ht) hq)
      exact ((hf hr ht).continuousAt.eventually_const_lt hpos).mono fun _ h _ _ => h
  -- By compactness, the bound on the share does not depend on the mutants.
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ R, 0 < x.1 → x.2 ∈ R →
      0 < f (x.1, x.2, ε) := by
    refine (isCompact_Icc.prod hR).eventually_forall_of_forall_eventually fun x hx => ?_
    have h₁ : Tendsto (fun y : ℝ × ℝ × V => (y.2.1, y.2.2, y.1)) (𝓝 (0, x))
        (𝓝 (x.1, x.2, 0)) := Continuous.tendsto (by fun_prop) (0, x)
    exact (h₁.eventually (hlocal x hx)).mono fun y hy h h' => hy h ⟨h', mem_univ _⟩
  obtain ⟨ε₀, hε₀, h⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨ε₀, hε₀, fun q hq hqp ε hε => ?_⟩
  obtain ⟨r, hr, t, ht, rfl⟩ := hline q hq
  have ht₀ : 0 < t := ht.1.lt_of_ne fun h => hqp (by rw [← h, zero_smul, add_zero])
  refine sub_pos.1 (h (y := ε) ?_ (t, r) ⟨ht, hr⟩ ht₀ hr)
  rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
  exact hε.2

end Smooth

end FieldGame

end

end GameTheoryLib
