module

public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Why linear predictions are safe

A statistician sees `x` and predicts a number `y`. The loss is the squared error. The joint law of
`x` and `y` is not known. Only some moments are known: the mean of `y ^ 2`, of `φ i x * y` and of
`φ i x * φ j x`, for finitely many functions `φ i` of `x`. For example, if the functions are
`1, x, …, x ^ n`, then these are the usual moments for a polynomial regression.

Nature chooses a law with the given moments. The best combination of the functions `φ i` has the
same loss for all these laws. Against one of these laws, no other prediction is better. So the
regression is a minimax strategy, and nature has a best strategy without randomization
(`exists_minimax_regression`).
-/

namespace GameTheoryLib

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {𝓧 ι : Type*} [MeasurableSpace 𝓧]

/-- The law `ν'` of `x` and `y` has the same moments as `ν`, for the functions `φ i` of `x` and for
`y`. All these functions are square integrable. -/
structure SameMoments (φ : ι → 𝓧 → ℝ) (ν ν' : Measure (𝓧 × ℝ)) : Prop where
  /-- The functions of `x` are square integrable. -/
  memLp_fst : ∀ i, MemLp (fun z : 𝓧 × ℝ => φ i z.1) 2 ν'
  /-- The number `y` is square integrable. -/
  memLp_snd : MemLp (fun z : 𝓧 × ℝ => z.2) 2 ν'
  /-- The products of two functions of `x` have the same means. -/
  mul : ∀ i j, ∫ z, φ i z.1 * φ j z.1 ∂ν' = ∫ z, φ i z.1 * φ j z.1 ∂ν
  /-- The products with `y` have the same means. -/
  mul_snd : ∀ i, ∫ z, φ i z.1 * z.2 ∂ν' = ∫ z, φ i z.1 * z.2 ∂ν
  /-- The squares of `y` have the same mean. -/
  sq_snd : ∫ z, z.2 ^ 2 ∂ν' = ∫ z, z.2 ^ 2 ∂ν

variable [Fintype ι] {φ : ι → 𝓧 → ℝ} {ν ν' : Measure (𝓧 × ℝ)}

/-- The expected loss of a linear prediction depends only on the moments. -/
theorem SameMoments.integral_sq_eq (h : SameMoments φ ν ν') (h₀ : SameMoments φ ν ν) (c : ι → ℝ) :
    ∫ z, (∑ i, c i * φ i z.1 - z.2) ^ 2 ∂ν' = ∫ z, (∑ i, c i * φ i z.1 - z.2) ^ 2 ∂ν := by
  have key (μ : Measure (𝓧 × ℝ)) (hμ : SameMoments φ ν μ) :
      ∫ z, (∑ i, c i * φ i z.1 - z.2) ^ 2 ∂μ =
        ∑ i, ∑ j, c i * c j * ∫ z, φ i z.1 * φ j z.1 ∂μ -
          2 * ∑ i, c i * ∫ z, φ i z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
    have h₁ (i j : ι) : Integrable (fun z : 𝓧 × ℝ => c i * c j * (φ i z.1 * φ j z.1)) μ :=
      ((hμ.memLp_fst i).integrable_mul (hμ.memLp_fst j)).const_mul _
    have h₂ (i : ι) : Integrable (fun z : 𝓧 × ℝ => c i * (φ i z.1 * z.2)) μ :=
      ((hμ.memLp_fst i).integrable_mul hμ.memLp_snd).const_mul _
    have h₃ : Integrable (fun z : 𝓧 × ℝ => z.2 ^ 2) μ := hμ.memLp_snd.integrable_sq
    have h₄ : Integrable (fun z : 𝓧 × ℝ => ∑ i, ∑ j, c i * c j * (φ i z.1 * φ j z.1)) μ :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h₁ i j
    have h₅ : Integrable (fun z : 𝓧 × ℝ => 2 * ∑ i, c i * (φ i z.1 * z.2)) μ :=
      (integrable_finsetSum _ fun i _ => h₂ i).const_mul 2
    have h₆ : Integrable (fun z : 𝓧 × ℝ => ∑ i, ∑ j, c i * c j * (φ i z.1 * φ j z.1) -
      2 * ∑ i, c i * (φ i z.1 * z.2)) μ := h₄.sub h₅
    calc _ = ∫ z, (∑ i, ∑ j, c i * c j * (φ i z.1 * φ j z.1) -
          2 * ∑ i, c i * (φ i z.1 * z.2) + z.2 ^ 2) ∂μ := by
          refine integral_congr_ae (.of_forall fun z => ?_)
          have e₁ : ∑ i, ∑ j, c i * c j * (φ i z.1 * φ j z.1) = (∑ i, c i * φ i z.1) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          have e₂ : ∑ i, c i * (φ i z.1 * z.2) = (∑ i, c i * φ i z.1) * z.2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          dsimp only
          rw [e₁, e₂]
          ring
      _ = _ := by
          rw [integral_add h₆ h₃, integral_sub h₄ h₅, integral_const_mul,
            integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h₁ i j,
            integral_finsetSum _ fun i _ => h₂ i]
          simp only [integral_finsetSum _ fun j _ => h₁ _ j, integral_const_mul]
  rw [key ν' h, key ν h₀]
  simp only [h.mul, h.mul_snd, h.sq_snd]

/-- The normal equations: the error of the best linear prediction is orthogonal to all `φ i`. -/
theorem exists_normal_equations (h : SameMoments φ ν ν) :
    ∃ c : ι → ℝ, ∀ i, ∫ z, φ i z.1 * (∑ j, c j * φ j z.1 - z.2) ∂ν = 0 := by
  let e (i : ι) : Lp ℝ 2 ν := (h.memLp_fst i).toLp _
  let y : Lp ℝ 2 ν := h.memLp_snd.toLp _
  let K := Submodule.span ℝ (Set.range e)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (K.starProjection_apply_mem y)
  refine ⟨c, fun i => ?_⟩
  have horth : ⟪e i, ∑ j, c j • e j - y⟫ = 0 := by
    rw [hc, ← neg_sub, inner_neg_right, neg_eq_zero]
    exact K.sub_starProjection_mem_orthogonal y _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinner {f g : 𝓧 × ℝ → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
      ⟪hf.toLp f, hg.toLp g⟫ = ∫ z, f z * g z ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hz'
    rw [hz, hz']
    exact mul_comm _ _
  rw [inner_sub_right, inner_sum] at horth
  simp only [inner_smul_right, e, y, hinner] at horth
  have h₁ (j : ι) : Integrable (fun z : 𝓧 × ℝ => c j * (φ i z.1 * φ j z.1)) ν :=
    ((h.memLp_fst i).integrable_mul (h.memLp_fst j)).const_mul _
  have h₂ : Integrable (fun z : 𝓧 × ℝ => φ i z.1 * z.2) ν :=
    (h.memLp_fst i).integrable_mul h.memLp_snd
  calc _ = ∫ z, (∑ j, c j * (φ i z.1 * φ j z.1) - φ i z.1 * z.2) ∂ν := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        dsimp only
        rw [mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by
        rw [integral_sub (integrable_finsetSum _ fun j _ => h₁ j) h₂,
          integral_finsetSum _ fun j _ => h₁ j]
        simpa only [integral_const_mul] using horth

/-- **Linear regression is a minimax prediction.** Let a law `ν` of `x` and `y` be given, with
square integrable functions. There is a linear prediction with an expected loss `r` that is the same
for all laws with the same moments. And there is a law with the same moments against which each
other prediction has at least the expected loss `r`.

Reference: Schwarz, *Game Theory and Statistics* (1994), appendix. There, nature chooses a normal
distribution. -/
theorem exists_minimax_regression [IsProbabilityMeasure ν] (hφ : ∀ i, Measurable (φ i))
    (h : SameMoments φ ν ν) :
    ∃ (c : ι → ℝ) (r : ℝ),
      (∀ ν', SameMoments φ ν ν' → ∫ z, (∑ i, c i * φ i z.1 - z.2) ^ 2 ∂ν' = r) ∧
      ∃ ν₀, IsProbabilityMeasure ν₀ ∧ SameMoments φ ν ν₀ ∧ ∀ f : 𝓧 → ℝ, Measurable f →
        ENNReal.ofReal r ≤ ∫⁻ z, ENNReal.ofReal ((f z.1 - z.2) ^ 2) ∂ν₀ := by
  obtain ⟨c, hc⟩ := exists_normal_equations h
  let L (x : 𝓧) : ℝ := ∑ i, c i * φ i x
  have hL : Measurable L := Finset.measurable_fun_sum _ fun i _ => (hφ i).const_mul (c i)
  have hL₂ : MemLp (fun z : 𝓧 × ℝ => L z.1) 2 ν :=
    memLp_finsetSum _ fun j _ => (h.memLp_fst j).const_mul (c j)
  let r := ∫ z, (L z.1 - z.2) ^ 2 ∂ν
  have hr : 0 ≤ r := integral_nonneg fun z => sq_nonneg _
  let s := √r
  have hs : s ^ 2 = r := Real.sq_sqrt hr
  -- Nature adds or subtracts `s`, each with probability one half.
  let T (b : ℝ) (z : 𝓧 × ℝ) : 𝓧 × ℝ := (z.1, L z.1 + b * s)
  have hT (b : ℝ) : Measurable (T b) := by fun_prop
  let ν₀ := (2⁻¹ : ℝ≥0∞) • (ν.map (T 1) + ν.map (T (-1)))
  have hint {g : 𝓧 × ℝ → ℝ} (hg : Measurable g) (h₁ : Integrable (fun z => g (T 1 z)) ν)
      (h₂ : Integrable (fun z => g (T (-1) z)) ν) :
      ∫ z, g z ∂ν₀ = 2⁻¹ * (∫ z, (g (T 1 z) + g (T (-1) z)) ∂ν) := by
    rw [integral_smul_measure, integral_add_measure
      ((integrable_map_measure hg.aestronglyMeasurable (hT 1).aemeasurable).2 h₁)
      ((integrable_map_measure hg.aestronglyMeasurable (hT (-1)).aemeasurable).2 h₂),
      integral_map (hT 1).aemeasurable hg.aestronglyMeasurable,
      integral_map (hT (-1)).aemeasurable hg.aestronglyMeasurable, ← integral_add h₁ h₂]
    simp
  have hmem {g : 𝓧 × ℝ → ℝ} (hg : Measurable g) (h₁ : ∀ b, MemLp (fun z => g (T b z)) 2 ν) :
      MemLp g 2 ν₀ := by
    refine MemLp.smul_measure (MemLp.add_measure ?_ ?_) (by simp)
    · exact (memLp_map_measure_iff hg.aestronglyMeasurable (hT 1).aemeasurable).2 (h₁ 1)
    · exact (memLp_map_measure_iff hg.aestronglyMeasurable (hT (-1)).aemeasurable).2 (h₁ (-1))
  have hLb (b : ℝ) : MemLp (fun z : 𝓧 × ℝ => L z.1 + b * s) 2 ν := hL₂.add (memLp_const _)
  have hφL (i : ι) (b : ℝ) : Integrable (fun z : 𝓧 × ℝ => φ i z.1 * (L z.1 + b * s)) ν :=
    (h.memLp_fst i).integrable_mul (hLb b)
  have hφy (i : ι) : Integrable (fun z : 𝓧 × ℝ => φ i z.1 * z.2) ν :=
    (h.memLp_fst i).integrable_mul h.memLp_snd
  have hφL' (i : ι) : Integrable (fun z : 𝓧 × ℝ => φ i z.1 * L z.1) ν :=
    (h.memLp_fst i).integrable_mul hL₂
  have hnormal (i : ι) : ∫ z, φ i z.1 * L z.1 ∂ν = ∫ z, φ i z.1 * z.2 ∂ν := by
    rw [← sub_eq_zero, ← integral_sub (hφL' i) (hφy i), ← hc i]
    exact integral_congr_ae (.of_forall fun z => by simp only [L]; ring)
  have hsame : SameMoments φ ν ν₀ := by
    refine ⟨fun i => hmem ((hφ i).comp measurable_fst) fun b => h.memLp_fst i,
      hmem measurable_snd hLb, fun i j => ?_, fun i => ?_, ?_⟩
    · have h₁ : Integrable (fun z : 𝓧 × ℝ => φ i z.1 * φ j z.1) ν :=
        (h.memLp_fst i).integrable_mul (h.memLp_fst j)
      rw [hint (g := fun z => φ i z.1 * φ j z.1) (by fun_prop) h₁ h₁, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => by simp only [T]; ring)
    · rw [hint (g := fun z => φ i z.1 * z.2) (by fun_prop) (hφL i 1) (hφL i (-1)), ← hnormal,
        ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => by simp only [T]; ring)
    · have hLy : Integrable (fun z : 𝓧 × ℝ => L z.1 * (L z.1 - z.2)) ν :=
        hL₂.integrable_mul (hL₂.sub h.memLp_snd)
      have h₁ : ∫ z, L z.1 * (L z.1 - z.2) ∂ν = 0 := by
        have h₂ (i : ι) : Integrable (fun z : 𝓧 × ℝ => c i * (φ i z.1 * (L z.1 - z.2))) ν :=
          ((h.memLp_fst i).integrable_mul (hL₂.sub h.memLp_snd)).const_mul _
        calc _ = ∫ z, ∑ i, c i * (φ i z.1 * (L z.1 - z.2)) ∂ν := by
              refine integral_congr_ae (.of_forall fun z => ?_)
              dsimp only
              rw [show L z.1 * (L z.1 - z.2) = (∑ i, c i * φ i z.1) * (L z.1 - z.2) from rfl,
                Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by
              rw [integral_finsetSum _ fun i _ => h₂ i]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [integral_const_mul, hc i, mul_zero]
      have hLL : Integrable (fun z : 𝓧 × ℝ => L z.1 ^ 2) ν := hL₂.integrable_sq
      have hres : Integrable (fun z : 𝓧 × ℝ => (L z.1 - z.2) ^ 2) ν :=
        (hL₂.sub h.memLp_snd).integrable_sq
      have h₃ : ∫ z, z.2 ^ 2 ∂ν = ∫ z, L z.1 ^ 2 ∂ν + r := by
        calc _ = ∫ z, (L z.1 ^ 2 + (L z.1 - z.2) ^ 2 - 2 * (L z.1 * (L z.1 - z.2))) ∂ν :=
              integral_congr_ae (.of_forall fun z => by ring)
          _ = _ := by
              rw [integral_sub (f := fun z : 𝓧 × ℝ => L z.1 ^ 2 + (L z.1 - z.2) ^ 2)
                (hLL.add hres) (hLy.const_mul 2), integral_add hLL hres, integral_const_mul, h₁,
                mul_zero, sub_zero]
      rw [hint (g := fun z => z.2 ^ 2) (by fun_prop) (hLb 1).integrable_sq (hLb (-1)).integrable_sq,
        h₃, ← integral_const_mul]
      calc _ = ∫ z, (L z.1 ^ 2 + r) ∂ν := by
            refine integral_congr_ae (.of_forall fun z => ?_)
            simp only [T]
            rw [← hs]
            ring
        _ = _ := by
            rw [integral_add hLL (integrable_const _), integral_const, probReal_univ, one_smul]
  refine ⟨c, r, fun ν' h' => h'.integral_sq_eq h c, ν₀, ⟨?_⟩, hsame, fun f hf => ?_⟩
  · simp only [ν₀, smul_apply, add_apply, Measure.map_apply (hT _) .univ, Set.preimage_univ,
      measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · have hg : Measurable fun z : 𝓧 × ℝ => ENNReal.ofReal ((f z.1 - z.2) ^ 2) := by fun_prop
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_map hg (hT 1),
      lintegral_map hg (hT (-1)), ← lintegral_add_left (f := fun z =>
        ENNReal.ofReal ((f (T 1 z).1 - (T 1 z).2) ^ 2)) (hg.comp (hT 1)), smul_eq_mul]
    calc ENNReal.ofReal r = 2⁻¹ * ∫⁻ _, ENNReal.ofReal (2 * r) ∂ν := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul two_pos.le, ← mul_assoc,
            ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ _ := by
          gcongr with z
          rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [T]
          rw [← hs]
          linarith [sq_nonneg (f z.1 - L z.1)]

end

end GameTheoryLib
