module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower bounds for integrals under convergence in distribution

If probability measures converge in distribution, then the integrals of a function `g` that is not
continuous do not need to converge. But let `f x` be at most `g y` for all `y` near `x`. Then in the
limit, the integral of `g` is at least the integral of `f` for the limit measure
(`eventually_le_integral`). This also holds up to a small error if there is a small set of
exceptions (`eventually_le_integral_of_measure_le`).
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter MeasureTheory Topology

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {f g : X → ℝ}

/-- Let `f x ≤ g y` for all `y` near `x`. Then the integral of `g` for a measure near `μ` is almost
as large as the integral of `f` for `μ`. -/
theorem eventually_le_integral (hf : Measurable f) (hg : Measurable g) {M : ℝ}
    (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ x, |g x| ≤ M) (hfg : ∀ x, ∀ᶠ y in 𝓝 x, f x ≤ g y)
    (μ : ProbabilityMeasure X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν : ProbabilityMeasure X in 𝓝 μ,
      ∫ x, f x ∂(μ : Measure X) - ε ≤ ∫ x, g x ∂(ν : Measure X) := by
  have hf₀ (x : X) : 0 ≤ f x + M := by linarith [(abs_le.1 (hfM x)).1]
  have hg₀ (x : X) : 0 ≤ g x + M := by linarith [(abs_le.1 (hgM x)).1]
  have : (𝓝 μ).IsCountablyGenerated := inferInstance
  have hlim : ∫⁻ x, ENNReal.ofReal (f x + M) ∂(μ : Measure X) ≤
      liminf (fun ν : ProbabilityMeasure X => ∫⁻ x, ENNReal.ofReal (g x + M) ∂(ν : Measure X))
        (𝓝 μ) := by
    simp only [lintegral_eq_lintegral_meas_lt _ (.of_forall hf₀) (hf.add_const M).aemeasurable,
      lintegral_eq_lintegral_meas_lt _ (.of_forall hg₀) (hg.add_const M).aemeasurable]
    refine le_trans (lintegral_mono fun t => ?_) (lintegral_liminf_le' fun ν => ?_)
    · have h₁ : {x | t < f x + M} ⊆ interior {x | t < g x + M} := fun x hx =>
        mem_interior_iff_mem_nhds.2 ((hfg x).mono fun y hy =>
          lt_of_lt_of_le hx (add_le_add_left hy M))
      refine (measure_mono h₁).trans (le_trans
        (ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id isOpen_interior) ?_)
      exact liminf_le_liminf (.of_forall fun ν => measure_mono interior_subset)
    · exact (Antitone.measurable fun s t hst => measure_mono fun x hx =>
        lt_of_le_of_lt hst hx).aemeasurable
  -- Write the integrals as real numbers.
  have hfi : Integrable f (μ : Measure X) :=
    .of_bound hf.aestronglyMeasurable M (.of_forall hfM)
  have hgi (ν : ProbabilityMeasure X) : Integrable g (ν : Measure X) :=
    .of_bound hg.aestronglyMeasurable M (.of_forall hgM)
  have h₁ : ∫⁻ x, ENNReal.ofReal (f x + M) ∂(μ : Measure X) =
      ENNReal.ofReal (∫ x, f x ∂(μ : Measure X) + M) := by
    refine (ofReal_integral_eq_lintegral_ofReal (f := fun x => f x + M)
      (hfi.add (integrable_const M)) (.of_forall hf₀)).symm.trans (congrArg _ ?_)
    rw [integral_add hfi (integrable_const M)]
    simp
  have h₂ (ν : ProbabilityMeasure X) : ∫⁻ x, ENNReal.ofReal (g x + M) ∂(ν : Measure X) =
      ENNReal.ofReal (∫ x, g x ∂(ν : Measure X) + M) := by
    refine (ofReal_integral_eq_lintegral_ofReal (f := fun x => g x + M)
      ((hgi ν).add (integrable_const M)) (.of_forall hg₀)).symm.trans (congrArg _ ?_)
    rw [integral_add (hgi ν) (integrable_const M)]
    simp
  have h₃ (ν : ProbabilityMeasure X) : 0 ≤ ∫ x, g x ∂(ν : Measure X) + M := by
    have : 0 ≤ ∫ x, (g x + M) ∂(ν : Measure X) := integral_nonneg fun x => hg₀ x
    rw [integral_add (hgi ν) (integrable_const M)] at this
    simpa using this
  simp only [h₁, h₂] at hlim
  rcases le_or_gt (∫ x, f x ∂(μ : Measure X) + M) 0 with h | h
  · exact .of_forall fun ν => by linarith [h₃ ν]
  · have hlt : ENNReal.ofReal (∫ x, f x ∂(μ : Measure X) + M - ε) <
        ENNReal.ofReal (∫ x, f x ∂(μ : Measure X) + M) :=
      (ENNReal.ofReal_lt_ofReal_iff h).2 (by linarith)
    refine (eventually_lt_of_lt_liminf (hlt.trans_le hlim)).mono fun ν hν => ?_
    by_contra hlt
    exact absurd (ENNReal.ofReal_le_ofReal (by linarith)) (not_le.2 hν)

/-- Let `f x ≤ g y` for all `y` near `x`, except for a set of points `x` with a measure of at most
`δ`. Then the integral of `g` for a measure near `μ` is almost as large as the integral of `f` for
`μ`, up to the possible loss on the exceptions. -/
theorem eventually_le_integral_of_measure_le (hf : Measurable f) (hg : Measurable g) {M δ : ℝ}
    (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ x, |g x| ≤ M) (μ : ProbabilityMeasure X)
    (hfg : (μ : Measure X).real {x | ¬ ∀ᶠ y in 𝓝 x, f x ≤ g y} ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν : ProbabilityMeasure X in 𝓝 μ,
      ∫ x, f x ∂(μ : Measure X) - 2 * M * δ - ε ≤ ∫ x, g x ∂(ν : Measure X) := by
  classical
  set B := toMeasurable (μ : Measure X) {x | ¬ ∀ᶠ y in 𝓝 x, f x ≤ g y} with hBdef
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBδ : (μ : Measure X).real B ≤ δ := by
    rwa [measureReal_def, measure_toMeasurable, ← measureReal_def]
  have hfi : Integrable f (μ : Measure X) :=
    .of_bound hf.aestronglyMeasurable M (.of_forall hfM)
  -- Replace `f` by `-M` on the exceptions.
  have hf' : Measurable (B.piecewise (fun _ => -M) f) := measurable_const.piecewise hB hf
  have hM' (x : X) : |B.piecewise (fun _ => -M) f x| ≤ M := by
    have hM : 0 ≤ M := (abs_nonneg _).trans (hfM x)
    by_cases hx : x ∈ B
    · rw [Set.piecewise_eq_of_mem _ _ _ hx, abs_neg, abs_of_nonneg hM]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      exact hfM x
  refine (eventually_le_integral hf' hg hM' hgM (fun x => ?_) μ hε).mono fun ν hν => ?_
  · by_cases hx : x ∈ B
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact .of_forall fun y => (abs_le.1 (hgM y)).1
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      exact not_not.1 fun h => hx (subset_toMeasurable _ _ h)
  · refine le_trans (sub_le_sub_right ?_ ε) hν
    obtain ⟨x₀⟩ : Nonempty X := (μ : Measure X).nonempty_of_neZero
    have hM : 0 ≤ M := (abs_nonneg _).trans (hfM x₀)
    have h₁ : ∫ x, (f x - B.indicator (fun _ => 2 * M) x) ∂(μ : Measure X) ≤
        ∫ x, B.piecewise (fun _ => -M) f x ∂(μ : Measure X) := by
      refine integral_mono (hfi.sub ((integrable_const _).indicator hB))
        (.of_bound hf'.aestronglyMeasurable M (.of_forall hM')) fun x => ?_
      by_cases hx : x ∈ B
      · simp only [Set.piecewise_eq_of_mem _ _ _ hx, Set.indicator_of_mem hx]
        linarith [(abs_le.1 (hfM x)).2]
      · simp [Set.piecewise_eq_of_notMem _ _ _ hx, Set.indicator_of_notMem hx]
    rw [integral_sub hfi ((integrable_const _).indicator hB), integral_indicator_const _ hB,
      smul_eq_mul] at h₁
    have := mul_le_mul_of_nonneg_right hBδ (show 0 ≤ 2 * M by linarith)
    linarith

end

end GameTheoryLib.MathlibExtras
