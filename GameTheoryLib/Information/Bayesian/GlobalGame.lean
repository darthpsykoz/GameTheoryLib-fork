module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

import GameTheoryLib.MathlibExtras.Atomless
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith

/-!
# A little noise selects one equilibrium

Two players can invest or not. An investment costs `x`, and it pays `κ` if both players invest. If
`0 < x < κ`, then both pairs of equal actions are strict equilibria, and it is not clear what the
players do.

Now each player only sees the cost with a small error. The errors are independent, have the same
law without atoms, and have the mean zero. Nobody knows more about the cost: all costs are equally
likely. Then each player invests if the cost that they see is below `κ / 2`, and does not invest if
it is above. This is the risk-dominant equilibrium for this cost. It does not matter how small the
errors are.
-/

namespace GameTheoryLib

public section

open MeasureTheory Set Filter Topology

/-- What a player expects to gain from the investment, if they see the cost `y`. The own error is
`z.1`, so the true cost is `y - z.1`. The other player has the error `z.2` and sees
`y - z.1 + z.2`. They invest with the probability `σ` of this number. Both errors have the law `μ`.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2, pp. 1579. -/
@[expose] noncomputable def investmentGain (μ : Measure ℝ) (κ : ℝ) (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z, (κ * σ (y - z.1 + z.2) - (y - z.1)) ∂(μ.prod μ)

/-- The set `A i y` has the actions that player `i` can choose if they see `y`. The action `true`
is to invest. These sets are **justified** if each action in them is best for some belief about the
other player. In the belief, the other player only uses actions in their own sets. The belief can
depend on the action.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2. -/
@[expose] def IsJustified (μ : Measure ℝ) (κ : ℝ) (A : Bool → ℝ → Set Bool) : Prop :=
  ∀ i y, ∀ a ∈ A i y, ∃ σ : ℝ → ℝ, Measurable σ ∧ (∀ t, σ t ∈ Icc 0 1) ∧
    (∀ t, σ t ≠ 0 → true ∈ A (!i) t) ∧ (∀ t, σ t ≠ 1 → false ∈ A (!i) t) ∧
    if a then 0 ≤ investmentGain μ κ σ y else investmentGain μ κ σ y ≤ 0

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : ℝ} {σ : ℝ → ℝ} {y : ℝ}

private theorem integrable_comp (hσ : Measurable σ) (h : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    Integrable (fun z : ℝ × ℝ => σ (y - z.1 + z.2)) (μ.prod μ) := by
  refine Integrable.of_bound (C := 1)
    (hσ.comp (by fun_prop : Measurable fun z : ℝ × ℝ => y - z.1 + z.2)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h _).1]
  exact (h _).2

/-- The expected gain: the payoff `κ` times the probability that the other player invests, minus
the cost that the player sees. -/
theorem investmentGain_eq (hμ : Integrable id μ) (h0 : ∫ x, x ∂μ = 0) (hσ : Measurable σ)
    (h : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (κ y : ℝ) :
    investmentGain μ κ σ y = κ * ∫ z, σ (y - z.1 + z.2) ∂(μ.prod μ) - y := by
  have h₁ : Integrable (fun z : ℝ × ℝ => z.1) (μ.prod μ) := hμ.comp_fst μ
  have h₂ : ∫ z : ℝ × ℝ, z.1 ∂(μ.prod μ) = 0 := by
    rw [integral_fun_fst fun x : ℝ => x]
    simp [h0]
  have h₃ : ∫ z : ℝ × ℝ, (y - z.1) ∂(μ.prod μ) = y := by
    rw [integral_sub (integrable_const y) h₁, h₂]
    simp
  have h₄ : Integrable (fun z : ℝ × ℝ => y - z.1) (μ.prod μ) := (integrable_const y).sub h₁
  rw [investmentGain, integral_sub ((integrable_comp hσ h y).const_mul κ) h₄, integral_const_mul,
    h₃]

/-- The difference of the two errors. -/
private noncomputable def diffLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map fun z => z.2 - z.1

omit [IsProbabilityMeasure μ] in
private theorem diffLaw_real (s : Set ℝ) (hs : MeasurableSet s) :
    (diffLaw μ).real s = (μ.prod μ).real {z | z.2 - z.1 ∈ s} :=
  map_measureReal_apply (by fun_prop) hs

private instance : IsProbabilityMeasure (diffLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private instance [NullSingletonClass μ] : NullSingletonClass (diffLaw μ) where
  measure_singleton d := by
    rw [diffLaw, Measure.map_apply (by fun_prop) (measurableSet_singleton d),
      Measure.prod_apply (by measurability)]
    have (x : ℝ) : Prod.mk x ⁻¹' ((fun z : ℝ × ℝ => z.2 - z.1) ⁻¹' {d}) = {d + x} := by
      ext z
      simp [sub_eq_iff_eq_add]
    simp [this]

/-- The other player sees a smaller number with the probability one half. -/
private theorem diffLaw_Iio_zero [NullSingletonClass μ] : (diffLaw μ).real (Iio 0) = 1 / 2 := by
  have h₁ : (diffLaw μ).real (Iio 0) = (diffLaw μ).real (Ioi 0) := by
    rw [diffLaw_real _ measurableSet_Iio, diffLaw_real _ measurableSet_Ioi]
    conv_lhs => rw [← Measure.prod_swap (μ := μ) (ν := μ)]
    have hs : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 ∈ Iio (0 : ℝ)} :=
      (by fun_prop : Measurable fun z : ℝ × ℝ => z.2 - z.1) measurableSet_Iio
    rw [map_measureReal_apply measurable_swap hs]
    congr 1
    ext z
    simp
  have h₂ : (diffLaw μ).real (Iic 0) = (diffLaw μ).real (Iio 0) :=
    measureReal_congr Iio_ae_eq_Iic.symm
  have h₃ := probReal_add_probReal_compl (μ := diffLaw μ) (measurableSet_Iic (a := (0 : ℝ)))
  rw [compl_Iic, h₂, ← h₁] at h₃
  linarith

/-- The probability changes only a little if the player sees a slightly different number. -/
private theorem tendsto_diffLaw [NullSingletonClass μ] :
    Tendsto (fun d => (diffLaw μ).real (Iio d)) (𝓝 0) (𝓝 (1 / 2)) := by
  have h := (MathlibExtras.continuous_measureReal_Iic (μ := diffLaw μ) fun x => by
    simp [measureReal_def]).tendsto 0
  have h' (d : ℝ) : (diffLaw μ).real (Iic d) = (diffLaw μ).real (Iio d) :=
    measureReal_congr Iio_ae_eq_Iic.symm
  simpa only [h', diffLaw_Iio_zero] using h

/-- If the other player invests for all numbers below `c`, this is a lower bound. -/
private theorem diffLaw_le_integral (hσ : Measurable σ) (h : ∀ t, σ t ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hc : ∀ t < c, σ t = 1) (y : ℝ) :
    (diffLaw μ).real (Iio (c - y)) ≤ ∫ z, σ (y - z.1 + z.2) ∂(μ.prod μ) := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 ∈ Iio (c - y)} :=
    (by fun_prop : Measurable fun z : ℝ × ℝ => z.2 - z.1) measurableSet_Iio
  rw [diffLaw_real _ measurableSet_Iio, ← integral_indicator_one hs]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hs) (integrable_comp hσ h y)
    fun z => ?_
  by_cases hz : z.2 - z.1 ∈ Iio (c - y)
  · have : y - z.1 + z.2 < c := by linarith [mem_Iio.1 hz]
    rw [indicator_of_mem (show z ∈ {z : ℝ × ℝ | z.2 - z.1 ∈ Iio (c - y)} from hz), hc _ this]
    exact le_rfl
  · rw [indicator_of_notMem (show z ∉ {z : ℝ × ℝ | z.2 - z.1 ∈ Iio (c - y)} from hz)]
    exact (h _).1

/-- If the other player never invests for numbers above `c`, this is an upper bound. -/
private theorem integral_le_diffLaw [NullSingletonClass μ] (hσ : Measurable σ)
    (h : ∀ t, σ t ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : ∀ t, c < t → σ t = 0) (y : ℝ) :
    ∫ z, σ (y - z.1 + z.2) ∂(μ.prod μ) ≤ (diffLaw μ).real (Iio (c - y)) := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 ∈ Iic (c - y)} :=
    (by fun_prop : Measurable fun z : ℝ × ℝ => z.2 - z.1) measurableSet_Iic
  rw [measureReal_congr (μ := diffLaw μ) Iio_ae_eq_Iic, diffLaw_real _ measurableSet_Iic,
    ← integral_indicator_one hs]
  refine integral_mono (integrable_comp hσ h y) ((integrable_const (1 : ℝ)).indicator hs)
    fun z => ?_
  by_cases hz : z.2 - z.1 ∈ Iic (c - y)
  · rw [indicator_of_mem (show z ∈ {z : ℝ × ℝ | z.2 - z.1 ∈ Iic (c - y)} from hz)]
    exact (h _).2
  · have : c < y - z.1 + z.2 := by linarith [not_le.1 hz]
    rw [indicator_of_notMem (show z ∉ {z : ℝ × ℝ | z.2 - z.1 ∈ Iic (c - y)} from hz), hc _ this]

private theorem integral_mem (hσ : Measurable σ) (h : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    ∫ z, σ (y - z.1 + z.2) ∂(μ.prod μ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun z => (h _).1, ?_⟩
  simpa using integral_mono (integrable_comp (μ := μ) hσ h y) (integrable_const 1)
    fun z => (h _).2

variable [NullSingletonClass μ] {A : Bool → ℝ → Set Bool} {i : Bool}

/-- **A player who sees a low cost invests.** With justified sets of actions, not to invest is
possible only for numbers from `κ / 2` on.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2, p. 1579. -/
theorem IsJustified.false_notMem (hA : IsJustified μ κ A) (hμ : Integrable id μ)
    (h0 : ∫ x, x ∂μ = 0) (hκ : 0 < κ) (hy : y < κ / 2) : false ∉ A i y := by
  intro hmem
  set S : Set ℝ := {s | ∃ j, false ∈ A j s}
  have hS : BddBelow S := by
    refine ⟨0, fun s ⟨j, hj⟩ => ?_⟩
    obtain ⟨σ, hσ, h, -, -, hg⟩ := hA j s false hj
    rw [investmentGain_eq hμ h0 hσ h] at hg
    have := mul_nonneg hκ.le (integral_mem (μ := μ) hσ h s).1
    simp only [Bool.false_eq_true, ite_false] at hg
    linarith
  have hc : sInf S ≤ y := csInf_le hS ⟨i, hmem⟩
  -- Close to the lowest such number, the other player invests with probability almost one half.
  have hlim : Tendsto (fun d => κ * (diffLaw μ).real (Iio d) - (sInf S - d)) (𝓝 0)
      (𝓝 (κ * (1 / 2) - (sInf S - 0))) :=
    (tendsto_diffLaw.const_mul κ).sub (tendsto_const_nhds.sub tendsto_id)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (lt_mem_nhds (show (0 : ℝ) < κ * (1 / 2) - (sInf S - 0) by linarith)))
  obtain ⟨s, ⟨j, hj⟩, hs⟩ := exists_lt_of_csInf_lt (s := S) ⟨y, i, hmem⟩
    (lt_add_of_pos_right (sInf S) hε)
  have hs' : sInf S ≤ s := csInf_le hS ⟨j, hj⟩
  obtain ⟨σ, hσ, h, -, h₁, hg⟩ := hA j s false hj
  simp only [Bool.false_eq_true, ite_false] at hg
  rw [investmentGain_eq hμ h0 hσ h] at hg
  have hq := diffLaw_le_integral (μ := μ) hσ h (c := sInf S) (fun t ht => by
    by_contra h'
    exact (csInf_le hS ⟨!j, h₁ t h'⟩).not_gt ht) s
  have hpos := @hball (sInf S - s) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith)
  have := mul_le_mul_of_nonneg_left hq hκ.le
  linarith

/-- **A player who sees a high cost does not invest.** With justified sets of actions, to invest is
possible only for numbers up to `κ / 2`.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2, p. 1579. -/
theorem IsJustified.true_notMem (hA : IsJustified μ κ A) (hμ : Integrable id μ)
    (h0 : ∫ x, x ∂μ = 0) (hκ : 0 < κ) (hy : κ / 2 < y) : true ∉ A i y := by
  intro hmem
  set S : Set ℝ := {s | ∃ j, true ∈ A j s}
  have hS : BddAbove S := by
    refine ⟨κ, fun s ⟨j, hj⟩ => ?_⟩
    obtain ⟨σ, hσ, h, -, -, hg⟩ := hA j s true hj
    rw [investmentGain_eq hμ h0 hσ h] at hg
    have := mul_le_mul_of_nonneg_left (integral_mem (μ := μ) hσ h s).2 hκ.le
    simp only [ite_true] at hg
    linarith
  have hc : y ≤ sSup S := le_csSup hS ⟨i, hmem⟩
  have hlim : Tendsto (fun d => κ * (diffLaw μ).real (Iio d) - (sSup S - d)) (𝓝 0)
      (𝓝 (κ * (1 / 2) - (sSup S - 0))) :=
    (tendsto_diffLaw.const_mul κ).sub (tendsto_const_nhds.sub tendsto_id)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (gt_mem_nhds (show κ * (1 / 2) - (sSup S - 0) < (0 : ℝ) by linarith)))
  obtain ⟨s, ⟨j, hj⟩, hs⟩ := exists_lt_of_lt_csSup (s := S) ⟨y, i, hmem⟩ (sub_lt_self (sSup S) hε)
  have hs' : s ≤ sSup S := le_csSup hS ⟨j, hj⟩
  obtain ⟨σ, hσ, h, h₁, -, hg⟩ := hA j s true hj
  simp only [ite_true] at hg
  rw [investmentGain_eq hμ h0 hσ h] at hg
  have hq := integral_le_diffLaw (μ := μ) hσ h (c := sSup S) (fun t ht => by
    by_contra h'
    exact (le_csSup hS ⟨!j, h₁ t h'⟩).not_gt ht) s
  have hneg := @hball (sSup S - s) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith)
  have := mul_le_mul_of_nonneg_left hq hκ.le
  linarith

/-- An equilibrium of the game with noise: player `i` invests with the probability `s i y` if they
see `y`, and each action that they use is best against the other player. -/
@[expose] def IsNoisyEquilibrium (μ : Measure ℝ) (κ : ℝ) (s : Bool → ℝ → ℝ) : Prop :=
  ∀ i, Measurable (s i) ∧ ∀ y, s i y ∈ Icc 0 1 ∧
    (s i y ≠ 0 → 0 ≤ investmentGain μ κ (s (!i)) y) ∧
    (s i y ≠ 1 → investmentGain μ κ (s (!i)) y ≤ 0)

/-- **Each equilibrium selects the risk-dominant action.** A player who sees a number below `κ / 2`
invests, and a player who sees a number above `κ / 2` does not.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2, p. 1579. -/
theorem IsNoisyEquilibrium.eq_one_and_eq_zero {s : Bool → ℝ → ℝ} (hs : IsNoisyEquilibrium μ κ s)
    (hμ : Integrable id μ) (h0 : ∫ x, x ∂μ = 0) (hκ : 0 < κ) (i : Bool) :
    (∀ y < κ / 2, s i y = 1) ∧ ∀ y, κ / 2 < y → s i y = 0 := by
  have hA : IsJustified μ κ fun i y => {a | if a then s i y ≠ 0 else s i y ≠ 1} := by
    intro i y a ha
    refine ⟨s (!i), (hs _).1, fun t => ((hs _).2 t).1, fun t h => by simpa using h,
      fun t h => by simpa using h, ?_⟩
    cases a
    · simpa using ((hs i).2 y).2.2 (by simpa using ha)
    · simpa using ((hs i).2 y).2.1 (by simpa using ha)
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · simpa using hA.false_notMem (i := i) hμ h0 hκ hy
  · simpa using hA.true_notMem (i := i) hμ h0 hκ hy

/-- To invest exactly for the numbers below `κ / 2` is an equilibrium.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2, p. 1579. -/
theorem isNoisyEquilibrium_cutoff (hμ : Integrable id μ) (h0 : ∫ x, x ∂μ = 0) (hκ : 0 < κ) :
    IsNoisyEquilibrium μ κ fun _ => (Iio (κ / 2)).indicator 1 := by
  have hm : Measurable ((Iio (κ / 2)).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iio
  have h (t : ℝ) : (Iio (κ / 2)).indicator (1 : ℝ → ℝ) t ∈ Icc (0 : ℝ) 1 := by
    by_cases ht : t ∈ Iio (κ / 2) <;> simp [indicator, ht]
  refine fun i => ⟨hm, fun y => ⟨h y, fun hy => ?_, fun hy => ?_⟩⟩
  · rw [investmentGain_eq hμ h0 hm h]
    have hy : y < κ / 2 := by
      by_contra h'
      exact hy (by simp [indicator, h'])
    have h₁ := diffLaw_le_integral (μ := μ) hm h (c := κ / 2) (fun t ht => by simp [ht]) y
    have h₂ : (diffLaw μ).real (Iio 0) ≤ (diffLaw μ).real (Iio (κ / 2 - y)) :=
      measureReal_mono (Iio_subset_Iio (by linarith))
    rw [diffLaw_Iio_zero] at h₂
    have := mul_le_mul_of_nonneg_left (h₂.trans h₁) hκ.le
    linarith
  · rw [investmentGain_eq hμ h0 hm h]
    have hy : κ / 2 ≤ y := by
      by_contra! h'
      exact hy (by simp [h'])
    have h₁ := integral_le_diffLaw (μ := μ) hm h (c := κ / 2)
      (fun t ht => by simp [ht.le]) y
    have h₂ : (diffLaw μ).real (Iio (κ / 2 - y)) ≤ (diffLaw μ).real (Iio 0) :=
      measureReal_mono (Iio_subset_Iio (by linarith))
    rw [diffLaw_Iio_zero] at h₂
    have := mul_le_mul_of_nonneg_left (h₁.trans h₂) hκ.le
    linarith

end

end GameTheoryLib
