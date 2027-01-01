module

public import GameTheoryLib.Information.Statistics.MinimaxRules
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How to estimate a probability

An experiment succeeds with an unknown probability `p`. It is repeated `n` times with `k` successes.
The statistician estimates `p`, and the loss is the squared error. The share `k / n` is a natural
estimate, and its risk is `p (1 - p) / n`. This is large for `p = 1 / 2`.

The estimate `(k + √n / 2) / (n + √n)` adds `√n` artificial experiments, and half of them are
successes. Its risk is `1 / (4 (√n + 1) ^ 2)` for all `p`, and no other rule has a smaller risk for
all `p`, even if it is random (`minimaxRisk_binomial`). The best prior of nature is a beta
distribution (`isBayesEstimator_shrinkage`).
-/

namespace GameTheoryLib.ProportionEstimate

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

/-- The number of successes in `n` independent experiments, as a kernel in the probability `p`. -/
noncomputable def successes (n : ℕ) : Kernel I ℕ where
  toFun p := Bin(n, p)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp only [binomial_eq_sum_dirac, sum_apply, smul_apply]
    fun_prop

instance (n : ℕ) : IsMarkovKernel (successes n) :=
  ⟨fun p => inferInstanceAs (IsProbabilityMeasure Bin(n, p))⟩

/-- The loss is the squared error. -/
@[expose]
noncomputable def squaredError (p : I) (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((y - p) ^ 2)

/-- The estimate after `k` successes, as if there were `√n` more experiments with an equal number of
successes and failures. -/
@[expose]
noncomputable def shrinkage (n k : ℕ) : ℝ := (k + √n / 2) / (n + √n)

/-- The prior of nature: the beta distribution with both parameters `√n / 2`. -/
noncomputable def prior (n : ℕ) : Measure I :=
  (betaMeasure (√n / 2) (√n / 2)).map (projIcc 0 1 zero_le_one)

private noncomputable def weight (n k : ℕ) (p : I) : ℝ :=
  n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k)

private theorem weight_nonneg (n k : ℕ) (p : I) : 0 ≤ weight n k p := binomial_nonneg

private theorem continuous_weight (n k : ℕ) : Continuous (weight n k) := by
  unfold weight
  fun_prop

/-- The risk of a rule without randomization. -/
theorem risk_deterministic (n : ℕ) (f : ℕ → ℝ) (p : I) :
    ∫⁻ y, squaredError p y ∂((Kernel.deterministic f .of_discrete ∘ₖ successes n) p) =
      ENNReal.ofReal (∑ k ∈ Finset.Iic n, n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k) *
        (f k - p) ^ 2) := by
  have hm : Measurable (squaredError p) := by
    unfold squaredError
    fun_prop
  rw [Kernel.lintegral_comp _ _ _ hm]
  simp only [Kernel.lintegral_deterministic' _ hm]
  change ∫⁻ k, squaredError p (f k) ∂Bin(n, p) = _
  rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg
    (f := fun k => n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k) * (f k - p) ^ 2)
    fun k _ => mul_nonneg (weight_nonneg n k p) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, squaredError]
  exact (ENNReal.ofReal_mul (weight_nonneg n k p)).symm

/-- The expected squared error of a linear estimate `c k + d`. -/
theorem sum_linear (n : ℕ) (p : I) (c d : ℝ) :
    ∑ k ∈ Finset.Iic n, n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k) * (c * k + d - p) ^ 2 =
      c ^ 2 * (n * p * (1 - p)) + (c * (n * p) + d - p) ^ 2 := by
  have hw (k : ℕ) : (bernsteinPolynomial ℝ n k).eval (p : ℝ) =
      n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
    simp [bernsteinPolynomial]
  have h₀ := congrArg (Polynomial.eval (p : ℝ)) (bernsteinPolynomial.sum ℝ n)
  have h₁ := congrArg (Polynomial.eval (p : ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
  have h₂ := congrArg (Polynomial.eval (p : ℝ)) (bernsteinPolynomial.variance ℝ n)
  simp only [Polynomial.eval_finsetSum, hw, Polynomial.eval_one, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub]
    at h₀ h₁ h₂
  rw [← Nat.range_succ_eq_Iic]
  calc _ = ∑ k ∈ Finset.range (n + 1), (c ^ 2 * ((n * p - k) ^ 2 *
        (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k))) +
        2 * c * (c * (n * p) + d - p) * (k * (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k))) +
        ((c * (n * p) + d - p) ^ 2 - 2 * c * (c * (n * p) + d - p) * (n * p)) *
          (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k))) :=
        Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, h₀, h₁, h₂]
      ring

/-- The share of successes has the risk `p (1 - p) / n`. -/
theorem risk_share {n : ℕ} (hn : n ≠ 0) (p : I) :
    ∫⁻ y, squaredError p y ∂((Kernel.deterministic (fun k : ℕ => (k / n : ℝ)) .of_discrete ∘ₖ
      successes n) p) = ENNReal.ofReal (p * (1 - p) / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [risk_deterministic]
  congr 1
  calc _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [show (k / n : ℝ) - p = 1 / n * k + 0 - p by ring]
    _ = _ := sum_linear n p (1 / n) 0
    _ = _ := by
      field_simp
      ring

/-- **The same risk for all parameters.** The estimate with `√n` more experiments has the risk
`1 / (4 (√n + 1) ^ 2)`.

Reference: Schwarz, *Game Theory and Statistics* (1994), appendix. -/
theorem risk_shrinkage {n : ℕ} (hn : n ≠ 0) (p : I) :
    ∫⁻ y, squaredError p y ∂((Kernel.deterministic (shrinkage n) .of_discrete ∘ₖ successes n) p) =
      ENNReal.ofReal (1 / (4 * (√n + 1) ^ 2)) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  have hq : (n : ℝ) = √n ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  rw [risk_deterministic]
  congr 1
  calc _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [show shrinkage n k - p = 1 / (n + √n) * k + √n / 2 / (n + √n) - p by
          unfold shrinkage; ring]
    _ = _ := sum_linear n p (1 / (n + √n)) (√n / 2 / (n + √n))
    _ = _ := by
      generalize √(n : ℝ) = s at hs hq
      rw [hq]
      field_simp
      ring

/-! ### The prior -/

private theorem integrableOn_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun x : ℝ => x ^ (u - 1) * (1 - x) ^ (v - 1)) (Ioo 0 1) := by
  have h : Integrable (betaPDFReal u v) := by
    refine ⟨(measurable_betaPDFReal u v).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => ?_)]
    · exact (lintegral_betaPDF_eq_one hu hv).trans_lt ENNReal.one_lt_top
    · by_cases hx : 0 < x ∧ x < 1
      · exact (betaPDFReal_pos hx.1 hx.2 hu hv).le
      · rw [betaPDFReal, ite_eq_right hx]
        rfl
  refine (IntegrableOn.congr_fun (h.integrableOn.const_mul (beta u v)) (fun x hx => ?_)
    measurableSet_Ioo)
  have := (beta_pos hu hv).ne'
  change beta u v * betaPDFReal u v x = _
  rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩]
  field_simp

/-- The mean of a beta distribution, in the form that we need. -/
private theorem integral_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (u - 1) * (1 - x) ^ (v - 1) * (u - (u + v) * x) = 0 := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (u - 1) * (1 - x) ^ (v - 1) * (u - (u + v) * x))
      (Ioo 0 1) := by
    refine (integrableOn_beta hu hv).mul_bdd (c := |u| + |u + v|) (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun x : ℝ => x ^ u * (1 - x) ^ v)]
  · simp [Real.zero_rpow hu.ne', Real.zero_rpow hv.ne']
  · refine ContinuousOn.mul (fun x _ => ?_) fun x _ => ?_
    · exact (Real.continuousAt_rpow_const _ _ (.inr hu.le)).continuousWithinAt
    · exact ((Real.continuousAt_rpow_const _ _ (.inr hv.le)).comp
        (f := fun x : ℝ => 1 - x) (by fun_prop)).continuousWithinAt
  · intro x hx
    have h₁ := Real.hasDerivAt_rpow_const (x := x) (p := u) (.inl hx.1.ne')
    have h₂ := ((hasDerivAt_id x).const_sub 1).rpow_const (p := v) (.inl (by
      simpa using (sub_pos.2 hx.2).ne'))
    refine (h₁.mul h₂).congr_deriv ?_
    have h₃ : x ^ u = x ^ (u - 1) * x := by
      rw [← Real.rpow_add_one hx.1.ne', sub_add_cancel]
    have h₄ : (1 - x) ^ v = (1 - x) ^ (v - 1) * (1 - x) := by
      rw [← Real.rpow_add_one (sub_pos.2 hx.2).ne', sub_add_cancel]
    simp only [id_eq]
    rw [h₃, h₄]
    ring
  · rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]

private theorem isProbabilityMeasure_prior {n : ℕ} (hn : n ≠ 0) :
    IsProbabilityMeasure (prior n) := by
  have hs : 0 < √(n : ℝ) / 2 :=
    half_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)))
  have := isProbabilityMeasureBeta hs hs
  exact (Measure.isProbabilityMeasure_map_iff continuous_projIcc.aemeasurable).2 this

/-- The shrinkage estimate is the conditional mean of `p`. -/
private theorem integral_prior {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) :
    ∫ p : I, weight n k p * (shrinkage n k - p) ∂prior n = 0 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  have hcont : Continuous fun p : I => weight n k p * (shrinkage n k - p) :=
    (continuous_weight n k).mul (by fun_prop)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [prior, integral_map continuous_projIcc.aemeasurable hcont.aestronglyMeasurable, betaMeasure,
    integral_withDensity_eq_integral_toReal_smul (by unfold betaPDF; fun_prop)
      (.of_forall fun x => by unfold betaPDF; exact ENNReal.ofReal_lt_top)]
  have hzero (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) :
      (betaPDF (√n / 2) (√n / 2) x).toReal • (weight n k (projIcc 0 1 zero_le_one x) *
        (shrinkage n k - (projIcc 0 1 zero_le_one x : I))) = 0 := by
    rw [betaPDF_eq, ite_eq_right (show ¬(0 < x ∧ x < 1) from hx)]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have key := integral_beta (u := k + √n / 2) (v := (n - k : ℕ) + √n / 2)
    (by positivity) (by positivity)
  have hc := congrArg (fun z => 1 / beta (√n / 2) (√n / 2) * n.choose k / (n + √n) * z) key
  rw [mul_zero, ← integral_const_mul] at hc
  refine (setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_).trans hc
  have hx' : projIcc 0 1 zero_le_one x = ⟨x, hx.1.le, hx.2.le⟩ :=
    projIcc_of_mem _ ⟨hx.1.le, hx.2.le⟩
  have h₁ : 0 < 1 - x := sub_pos.2 hx.2
  have hB := (beta_pos (half_pos hs) (half_pos hs)).ne'
  have hpos : 0 ≤ 1 / beta (√(n : ℝ) / 2) (√n / 2) * x ^ (√(n : ℝ) / 2 - 1) *
      (1 - x) ^ (√(n : ℝ) / 2 - 1) :=
    mul_nonneg (mul_nonneg (one_div_nonneg.2 (beta_pos (half_pos hs) (half_pos hs)).le)
      (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg h₁.le _)
  have e₁ : x ^ ((k : ℝ) + √n / 2 - 1) = x ^ k * x ^ (√(n : ℝ) / 2 - 1) := by
    rw [add_sub_assoc, Real.rpow_add hx.1, Real.rpow_natCast]
  have e₂ : (1 - x) ^ (((n - k : ℕ) : ℝ) + √n / 2 - 1) =
      (1 - x) ^ (n - k) * (1 - x) ^ (√(n : ℝ) / 2 - 1) := by
    rw [add_sub_assoc, Real.rpow_add h₁, Real.rpow_natCast]
  rw [hx', betaPDF_of_pos_lt_one hx.1 hx.2, ENNReal.toReal_ofReal hpos, e₁, e₂, smul_eq_mul, weight,
    shrinkage, Nat.cast_sub hk]
  field_simp
  ring

/-- The mean has the smallest expected squared error. -/
private theorem lintegral_sq_le {m : Measure I} [IsFiniteMeasure m] {c : ℝ}
    (hc : ∫ p : I, (c - p) ∂m = 0) (y : ℝ) :
    ∫⁻ p, squaredError p c ∂m ≤ ∫⁻ p, squaredError p y ∂m := by
  have hi (y : ℝ) : Integrable (fun p : I => (y - p) ^ 2) m :=
    (by fun_prop : Continuous fun p : I => (y - p : ℝ) ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun p : I => (c - p : ℝ)) m :=
    (by fun_prop : Continuous fun p : I => (c - p : ℝ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [squaredError]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi c) (.of_forall fun p => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (hi y) (.of_forall fun p => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ∫ p : I, (y - p) ^ 2 ∂m =
      ∫ p : I, ((c - p) ^ 2 + (2 * (y - c)) * (c - p) + (y - c) ^ 2) ∂m :=
    integral_congr_ae (.of_forall fun p => by ring)
  have hi₁ : Integrable (fun p : I => (c - p : ℝ) ^ 2 + 2 * (y - c) * (c - p)) m :=
    (hi c).add (hi'.const_mul _)
  rw [h, integral_add hi₁ (integrable_const _), integral_add (hi c) (hi'.const_mul _),
    integral_const_mul, hc, mul_zero, add_zero,
    integral_const, smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- **The best rule against the beta prior** is the estimate with `√n` more experiments. Rules with
randomization are also allowed.

Reference: Schwarz, *Game Theory and Statistics* (1994), appendix. -/
theorem isBayesEstimator_shrinkage {n : ℕ} (hn : n ≠ 0) :
    IsBayesEstimator squaredError (successes n)
      (Kernel.deterministic (shrinkage n) .of_discrete) (prior n) := by
  have := isProbabilityMeasure_prior hn
  have hm : Measurable (Function.uncurry squaredError) := by
    unfold squaredError Function.uncurry
    fun_prop
  -- The average risk, for each number of successes.
  have havg (κ : Kernel ℕ ℝ) [IsMarkovKernel κ] : avgRisk squaredError (successes n) κ (prior n) =
      ∑ k ∈ Finset.Iic n, ∫⁻ y, ∫⁻ p, squaredError p y
        ∂(prior n).withDensity (fun p => ENNReal.ofReal (weight n k p)) ∂κ k := by
    have h₁ (p : I) : ∫⁻ y, squaredError p y ∂((κ ∘ₖ successes n) p) =
        ∑ k ∈ Finset.Iic n, ENNReal.ofReal (weight n k p) * ∫⁻ y, squaredError p y ∂κ k := by
      rw [Kernel.lintegral_comp _ _ _ (by fun_prop)]
      change ∫⁻ k, _ ∂Bin(n, p) = _
      rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, weight]
    have hw (k : ℕ) : Measurable fun p : I => ENNReal.ofReal (weight n k p) :=
      (continuous_weight n k).measurable.ennreal_ofReal
    have hl (k : ℕ) : Measurable fun p : I => ∫⁻ y, squaredError p y ∂κ k :=
      hm.lintegral_prod_right'
    rw [avgRisk]
    simp only [h₁]
    rw [lintegral_finsetSum (f := fun k p =>
      ENNReal.ofReal (weight n k p) * ∫⁻ y, squaredError p y ∂κ k) _ fun k _ => (hw k).mul (hl k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_lintegral_swap (f := fun y p => squaredError p y)
      (hm.comp measurable_swap).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ (hw k) (hl k)]
    rfl
  refine le_antisymm (le_iInf₂ fun κ hκ => ?_) (bayesRisk_le_avgRisk _ _ _ _)
  rw [havg, havg]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk : k ≤ n := Finset.mem_Iic.1 hk
  have hw : Measurable fun p : I => ENNReal.ofReal (weight n k p) :=
    (continuous_weight n k).measurable.ennreal_ofReal
  have hfin : IsFiniteMeasure ((prior n).withDensity fun p => ENNReal.ofReal (weight n k p)) := by
    refine isFiniteMeasure_withDensity_ofReal (Integrable.hasFiniteIntegral ?_)
    exact (continuous_weight n k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ p : I, (shrinkage n k - p)
      ∂(prior n).withDensity (fun p => ENNReal.ofReal (weight n k p)) = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul hw
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_prior hn hk]
    refine integral_congr_ae (.of_forall fun p => ?_)
    change (ENNReal.ofReal (weight n k p)).toReal • _ = _
    rw [ENNReal.toReal_ofReal (weight_nonneg n k p), smul_eq_mul]
  have hg : Measurable fun y => ∫⁻ p, squaredError p y
      ∂(prior n).withDensity (fun p => ENNReal.ofReal (weight n k p)) :=
    (hm.comp measurable_swap).lintegral_prod_right'
  rw [Kernel.lintegral_deterministic' _ hg]
  calc _ = ∫⁻ _, _ ∂κ k := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono fun y => lintegral_sq_le hmean y

/-- **The minimax estimate of a probability.** For `n` experiments and the squared error, the
minimax risk is `1 / (4 (√n + 1) ^ 2)`.

Reference: Schwarz, *Game Theory and Statistics* (1994), appendix. -/
theorem minimaxRisk_binomial {n : ℕ} (hn : n ≠ 0) :
    minimaxRisk squaredError (successes n) = ENNReal.ofReal (1 / (4 * (√n + 1) ^ 2)) :=
  have := isProbabilityMeasure_prior hn
  minimaxRisk_eq_of_equalizer (risk_shrinkage hn) (isBayesEstimator_shrinkage hn)

end

end GameTheoryLib.ProportionEstimate
