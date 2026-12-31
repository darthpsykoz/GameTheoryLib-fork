module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Averages of translations of an analytic function

If `φ` is analytic, then the average of the translations `x ↦ φ (x - y)` over the points `y` of a
compact set is analytic too.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-- The average over the points close to `y₀`. -/
private theorem exists_nhds_analyticAt {φ : ℝ → ℝ} {x₀ y₀ : ℝ} (hφ : AnalyticAt ℝ φ (x₀ - y₀))
    (ν : Measure ℝ) [IsFiniteMeasure ν] : ∃ s ∈ 𝓝 y₀, MeasurableSet s ∧
      ∀ t ⊆ s, MeasurableSet t → AnalyticAt ℝ (fun x => ∫ y in t, φ (x - y) ∂ν) x₀ := by
  obtain ⟨p, r, hp⟩ := hφ
  obtain ⟨ρ, hρ₀, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ₀ : 0 < ρ := by exact_mod_cast hρ₀
  let K := closedBall y₀ ((ρ : ℝ) / 2)
  have hne : Nonempty K := ⟨⟨y₀, mem_closedBall_self (by positivity)⟩⟩
  have hcK : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨K, closedBall_mem_nhds _ (by positivity), measurableSet_closedBall, fun t ht htm => ?_⟩
  -- Use the power series in the algebra of continuous functions on `K`.
  let q := FormalMultilinearSeries.ofScalars C(K, ℝ) p.coeff
  have hq : r ≤ q.radius := by
    refine hp.r_le.trans (ENNReal.le_of_forall_nnreal_lt fun ρ' hρ' => ?_)
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hρ'
    refine q.le_radius_of_bound C fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, ← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    exact hC n
  have hΨ := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hq)
  let e (x : ℝ) : C(K, ℝ) := (x - x₀) • 1 + ⟨fun y => y₀ - y, by fun_prop⟩
  have he₀ : ‖e x₀‖ ≤ ρ / 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
    have := y.2
    rw [mem_closedBall, dist_comm, Real.dist_eq] at this
    simpa [e] using this
  have he : AnalyticAt ℝ e x₀ :=
    ((analyticAt_id.sub analyticAt_const).smul analyticAt_const).add analyticAt_const
  let m : Measure K := (ν.restrict t).comap Subtype.val
  have : IsFiniteMeasure m := ⟨by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply]
    exact measure_lt_top _ _⟩
  let L : C(K, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y ∂m
      map_add' := fun f g => integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_const_mul c _ } (m.real univ) fun f => by
        rw [mul_comm]
        exact norm_integral_le_of_norm_le_const (.of_forall fun y => f.norm_coe_le_norm y)
  have hball {F : Type} [NormedAddCommGroup F] {f : F} (hf : ‖f‖ < ρ) : f ∈ eball (0 : F) r := by
    rw [mem_eball_zero_iff]
    refine lt_trans ?_ hρ
    rw [eNorm_eq_nnNorm]
    exact_mod_cast hf
  have hmem : e x₀ ∈ eball (0 : C(K, ℝ)) q.radius :=
    eball_subset_eball hq (hball (he₀.trans_lt (half_lt_self (by exact_mod_cast hρ₀))))
  have hA : AnalyticAt ℝ (fun x => L (q.sum (e x))) x₀ :=
    (L.analyticAt _).comp ((hΨ.analyticAt_of_mem hmem).comp he)
  refine hA.congr ?_
  filter_upwards [Metric.ball_mem_nhds x₀ (half_pos (NNReal.coe_pos.2 hρ₀))] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  -- On `K`, the sum of the power series is the translation of `φ`.
  have hsum (y : K) : q.sum (e x) y = φ (x - y) := by
    have hy : |y₀ - (y : ℝ)| ≤ ρ / 2 := by
      have := y.2
      rwa [mem_closedBall, dist_comm, Real.dist_eq] at this
    have hn : ‖e x‖ < ρ := by
      have h₁ : e x = (x - x₀) • 1 + e x₀ := by simp [e]
      rw [h₁]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
      linarith
    have h₁ := (hΨ.hasSum (eball_subset_eball hq (hball hn))).map
      (ContinuousMap.evalCLM ℝ y) (ContinuousMap.evalCLM ℝ y).continuous
    have h₂ := hp.hasSum (y := e x y) (hball (((e x).norm_coe_le_norm y).trans_lt hn))
    rw [zero_add] at h₁
    have h₃ : x₀ - y₀ + e x y = x - y := by
      simp [e]
      ring
    rw [h₃] at h₂
    refine h₁.unique (h₂.congr_fun fun n => ?_)
    simp [q, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]
  change ∫ y, q.sum (e x) y ∂m = _
  simp only [hsum]
  rw [integral_subtype_comap measurableSet_closedBall fun y => φ (x - y),
    Measure.restrict_restrict measurableSet_closedBall, inter_eq_right.2 ht]

/-- **Averages are analytic.** Let `φ` be analytic, and let `K` be a compact set. Then the integral
of `φ (x - y)` over the points `y` of `K` is analytic in `x`. -/
theorem analyticOnNhd_setIntegral_comp_sub {φ : ℝ → ℝ} (hφ : AnalyticOnNhd ℝ φ univ) {K : Set ℝ}
    (hK : IsCompact K) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    AnalyticOnNhd ℝ (fun x => ∫ y in K, φ (x - y) ∂ν) univ := by
  intro x₀ _
  have hint (x : ℝ) {t : Set ℝ} (ht : t ⊆ K) : IntegrableOn (fun y => φ (x - y)) t ν :=
    ((hφ.continuousOn.comp (by fun_prop) fun _ _ => mem_univ _).integrableOn_compact hK).mono_set ht
  obtain ⟨s, hs, hsm, h⟩ : ∃ s, K ⊆ s ∧ MeasurableSet s ∧ ∀ t ⊆ s, t ⊆ K → MeasurableSet t →
      AnalyticAt ℝ (fun x => ∫ y in t, φ (x - y) ∂ν) x₀ := by
    refine hK.induction_on (p := fun S => ∃ s, S ⊆ s ∧ MeasurableSet s ∧ ∀ t ⊆ s, t ⊆ K →
      MeasurableSet t → AnalyticAt ℝ (fun x => ∫ y in t, φ (x - y) ∂ν) x₀) ?_ ?_ ?_ ?_
    · refine ⟨∅, Subset.rfl, .empty, fun t ht _ _ => ?_⟩
      simp [subset_empty_iff.1 ht, analyticAt_const]
    · rintro S T hST ⟨s, hs, h⟩
      exact ⟨s, hST.trans hs, h⟩
    · rintro S T ⟨s, hs, hsm, h⟩ ⟨s', hs', hsm', h'⟩
      refine ⟨s ∪ s', union_subset_union hs hs', hsm.union hsm', fun t ht htK htm => ?_⟩
      have := (h (t ∩ s) inter_subset_right (inter_subset_left.trans htK) (htm.inter hsm)).add
        (h' (t \ s) (fun y hy => (ht hy.1).resolve_left hy.2) (sdiff_subset.trans htK)
          (htm.diff hsm))
      refine this.congr (.of_forall fun x => ?_)
      exact integral_inter_add_sdiff hsm (hint x htK)
    · intro y _
      obtain ⟨s, hs, hsm, h⟩ := exists_nhds_analyticAt (hφ (x₀ - y) (mem_univ _)) ν
      exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, s, Subset.rfl, hsm, fun t ht _ => h t ht⟩
  exact h K hs Subset.rfl hK.measurableSet

end

end GameTheoryLib.MathlibExtras
