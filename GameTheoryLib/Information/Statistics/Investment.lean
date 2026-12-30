module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib

import GameTheoryLib.MathlibExtras.Mixture
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repeated investment

An investor splits the wealth between finitely many assets. A random state then decides by which
factor each asset grows. If the same split is used again and again, the wealth grows at an
exponential rate. The rate is the logarithm of the geometric mean of the growth in one period.

The geometric mean is defined for every split, also for one that can lose everything. A split is
optimal for the long run if its geometric mean is as large as possible. By the conditions of Kuhn
and Tucker, this holds exactly when no other split does better on average, relative to the optimal
one, in a single period.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Real Filter Topology

variable {Ω J : Type*}

/-- The wealth after one period, if the initial wealth is one and is split according to `b`.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 16.1. -/
@[expose]
noncomputable def wealth (X : Ω → J → ℝ) (b : StdSimplex ℝ J) (ω : Ω) : ℝ := b.iConvexComb (X ω)

theorem wealth_nonneg {X : Ω → J → ℝ} (hX : ∀ ω j, 0 ≤ X ω j) (b : StdSimplex ℝ J) (ω : Ω) :
    0 ≤ wealth X b ω := by
  rw [wealth, ← iConvexComb_const b (0 : ℝ)]
  exact iConvexComb_mono fun j _ => hX ω j

variable [Fintype Ω]

/-- The geometric mean of the wealth after one period.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (16.1). The
growth rate in the book is the logarithm of this number. -/
@[expose]
noncomputable def growthFactor (p : StdSimplex ℝ Ω) (X : Ω → J → ℝ) (b : StdSimplex ℝ J) : ℝ :=
  ∏ ω, wealth X b ω ^ p.weights ω

/-- A split is optimal for the long run if it maximizes the geometric mean.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (16.2). -/
@[expose]
def IsLogOptimal (p : StdSimplex ℝ Ω) (X : Ω → J → ℝ) (b : StdSimplex ℝ J) : Prop :=
  ∀ b', growthFactor p X b' ≤ growthFactor p X b

variable {p : StdSimplex ℝ Ω} {X : Ω → J → ℝ} {b : StdSimplex ℝ J}

/-- If the split never loses everything, the logarithm of the geometric mean is the average of the
logarithm of the wealth.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (16.1). -/
theorem log_growthFactor (hb : ∀ ω, 0 < p.weights ω → 0 < wealth X b ω) :
    log (growthFactor p X b) = ∑ ω, p.weights ω * log (wealth X b ω) := by
  have h (ω : Ω) : 0 < wealth X b ω ^ p.weights ω := by
    rcases (p.weights_nonneg ω).eq_or_lt with hω | hω
    · rw [← hω, rpow_zero]
      exact one_pos
    · exact rpow_pos_of_pos (hb ω hω) _
  rw [growthFactor, log_prod fun ω _ => (h ω).ne']
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (p.weights_nonneg ω).eq_or_lt with hω | hω
  · rw [← hω, rpow_zero, log_one, zero_mul]
  · exact log_rpow (hb ω hω) _

theorem growthFactor_pos_iff (hX : ∀ ω j, 0 ≤ X ω j) :
    0 < growthFactor p X b ↔ ∀ ω, 0 < p.weights ω → 0 < wealth X b ω := by
  constructor
  · intro h ω hω
    refine (wealth_nonneg hX b ω).lt_of_ne fun h₀ => h.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_univ ω) (by rw [← h₀, zero_rpow hω.ne'])
  · intro h
    refine Finset.prod_pos fun ω _ => ?_
    rcases (p.weights_nonneg ω).eq_or_lt with hω | hω
    · rw [← hω, rpow_zero]
      exact one_pos
    · exact rpow_pos_of_pos (h ω hω) _

/-- **Conditions of Kuhn and Tucker.** A split that never loses everything is optimal for the long
run iff no other split has more wealth on average, measured in units of the wealth of this split.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorems 16.2.1 and
16.2.2. -/
theorem isLogOptimal_iff (hX : ∀ ω j, 0 ≤ X ω j)
    (hb : ∀ ω, 0 < p.weights ω → 0 < wealth X b ω) :
    IsLogOptimal p X b ↔ ∀ b', ∑ ω, p.weights ω * (wealth X b' ω / wealth X b ω) ≤ 1 := by
  constructor
  · intro h b'
    let R (ω : Ω) : ℝ := wealth X b' ω / wealth X b ω
    have hR (ω : Ω) : 0 ≤ R ω := div_nonneg (wealth_nonneg hX b' ω) (wealth_nonneg hX b ω)
    have hD (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) (ω : Ω) : 0 < 1 + t * (R ω - 1) := by
      linarith [mul_nonneg h₀.le (hR ω)]
    -- Move a small part of the wealth to the other split.
    have hstep (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) :
        ∑ ω, p.weights ω * ((R ω - 1) / (1 + t * (R ω - 1))) ≤ 0 := by
      have hw (ω : Ω) (hω : 0 < p.weights ω) :
          wealth X (mix b b' t) ω = wealth X b ω * (1 + t * (R ω - 1)) := by
        rw [wealth, iConvexComb_mix _ _ ⟨h₀.le, h₁.le⟩]
        change (1 - t) * wealth X b ω + t * wealth X b' ω = _
        have := (hb ω hω).ne'
        simp only [R]
        field_simp
        ring
      have hpos (ω : Ω) (hω : 0 < p.weights ω) : 0 < wealth X (mix b b' t) ω := by
        rw [hw ω hω]
        exact mul_pos (hb ω hω) (hD t h₀ h₁ ω)
      have h₂ := log_le_log ((growthFactor_pos_iff hX).mpr hpos) (h (mix b b' t))
      rw [log_growthFactor hpos, log_growthFactor hb, ← sub_nonpos, ← Finset.sum_sub_distrib] at h₂
      refine nonpos_of_mul_nonpos_right (a := t) (le_trans ?_ h₂) h₀
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      rcases (p.weights_nonneg ω).eq_or_lt with hω | hω
      · simp [← hω]
      · rw [hw ω hω, log_mul (hb ω hω).ne' (hD t h₀ h₁ ω).ne', ← mul_sub, add_sub_cancel_left,
          mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ hω.le
        have h₃ := one_sub_inv_le_log_of_pos (hD t h₀ h₁ ω)
        refine le_of_eq_of_le ?_ h₃
        have := (hD t h₀ h₁ ω).ne'
        field_simp
        ring
    have hlim : Tendsto (fun t : ℝ => ∑ ω, p.weights ω * ((R ω - 1) / (1 + t * (R ω - 1))))
        (𝓝[>] 0) (𝓝 (∑ ω, p.weights ω * (R ω - 1))) := by
      refine tendsto_finsetSum _ fun ω _ => Tendsto.const_mul _ ?_
      have : ContinuousAt (fun t : ℝ => (R ω - 1) / (1 + t * (R ω - 1))) 0 :=
        continuousAt_const.div (by fun_prop) (by norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have h₄ := le_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with t h h'
      exact hstep t h h')
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, StdSimplex.total_of_fintype] at h₄
    exact sub_nonpos.mp h₄
  · intro h b'
    have h₁ : growthFactor p X b' =
        growthFactor p X b * ∏ ω, (wealth X b' ω / wealth X b ω) ^ p.weights ω := by
      rw [growthFactor, growthFactor, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ => ?_
      rcases (p.weights_nonneg ω).eq_or_lt with hω | hω
      · simp [← hω]
      · rw [← mul_rpow (hb ω hω).le (div_nonneg (wealth_nonneg hX b' ω) (hb ω hω).le),
          mul_div_cancel₀ _ (hb ω hω).ne']
    rw [h₁]
    refine mul_le_of_le_one_right ((growthFactor_pos_iff hX).mpr hb).le ((?_ : _ ≤ _).trans (h b'))
    exact geom_mean_le_arith_mean_weighted _ _ _ (fun ω _ => p.weights_nonneg ω)
      (StdSimplex.total_of_fintype p)
      fun ω _ => div_nonneg (wealth_nonneg hX b' ω) (wealth_nonneg hX b ω)

/-- Suppose that in each possible state some asset keeps a positive value. Then an optimal split
exists, and it never loses everything. -/
theorem exists_isLogOptimal [Finite J] [Nonempty J] (hX : ∀ ω j, 0 ≤ X ω j)
    (h : ∀ ω, 0 < p.weights ω → ∃ j, 0 < X ω j) :
    ∃ b, IsLogOptimal p X b ∧ ∀ ω, 0 < p.weights ω → 0 < wealth X b ω := by
  let := Fintype.ofFinite J
  have hc : Continuous (growthFactor p X) := by
    refine continuous_finsetProd _ fun ω _ => Continuous.rpow_const ?_ fun _ =>
      .inr (p.weights_nonneg ω)
    simp only [funext fun b => iConvexComb_eq_univ_sum b (X ω), wealth]
    exact continuous_finsetSum _ fun j _ =>
      (StdSimplex.continuous_weights_apply ℝ j).mul continuous_const
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hb' : IsLogOptimal p X b := fun b' => hb (Set.mem_univ b')
  refine ⟨b, hb', (growthFactor_pos_iff hX).mp (lt_of_lt_of_le ?_ (hb' .barycenter))⟩
  refine (growthFactor_pos_iff hX).mpr fun ω hω => ?_
  obtain ⟨j, hj⟩ := h ω hω
  rw [wealth, iConvexComb_eq_univ_sum]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (StdSimplex.weights_nonneg i) (hX ω i))
    ⟨j, Finset.mem_univ j, mul_pos ?_ hj⟩
  rw [StdSimplex.weights_barycenter_apply]
  positivity

section LongRun

open MeasureTheory ProbabilityTheory

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- **Growth in the long run.** If the states are independent and have the same distribution, the
wealth grows almost surely at the rate given by the geometric mean.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 16.1.1. -/
theorem tendsto_log_prod_wealth_div (hb : ∀ ω, 0 < p.weights ω → 0 < wealth X b ω)
    {Z : ℕ → S → Ω} (hZ : ∀ i, Measurable (Z i)) (hind : Pairwise fun i j => Z i ⟂ᵢ[P] Z j)
    (hlaw : ∀ i ω, P.real (Z i ⁻¹' {ω}) = p.weights ω) :
    ∀ᵐ s ∂P, Tendsto (fun n : ℕ => log (∏ i ∈ Finset.range n, wealth X b (Z i s)) / n) atTop
      (𝓝 (log (growthFactor p X b))) := by
  let f (ω : Ω) : ℝ := log (wealth X b ω)
  have hf : Measurable f := measurable_of_finite f
  have hmap (i : ℕ) (ω : Ω) : (P.map (Z i)).real {ω} = p.weights ω := by
    rw [map_measureReal_apply (hZ i) (measurableSet_singleton ω), hlaw]
  have hid (i : ℕ) : IdentDistrib (Z i) (Z 0) P P := by
    refine ⟨(hZ i).aemeasurable, (hZ 0).aemeasurable, ?_⟩
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) (hZ i).aemeasurable).mpr ‹_›
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) (hZ 0).aemeasurable).mpr ‹_›
    exact Measure.ext_of_singleton fun ω =>
      (measureReal_eq_measureReal_iff).mp ((hmap i ω).trans (hmap 0 ω).symm)
  have hprob := (Measure.isProbabilityMeasure_map_iff (μ := P) (hZ 0).aemeasurable).mpr ‹_›
  have hint : Integrable (fun s => f (Z 0 s)) P :=
    (Integrable.of_finite (μ := P.map (Z 0)) (f := f)).comp_measurable (hZ 0)
  have hlln := strong_law_ae_real (fun i s => f (Z i s)) hint
    (fun i j hij => (hind hij).comp hf hf) fun i => (hid i).comp hf
  have hmean : ∫ s, f (Z 0 s) ∂P = log (growthFactor p X b) := by
    rw [← integral_map (hZ 0).aemeasurable hf.aestronglyMeasurable,
      integral_fintype .of_finite, log_growthFactor hb]
    simp only [hmap, smul_eq_mul, f]
  have hsupp : ∀ᵐ s ∂P, ∀ i, 0 < p.weights (Z i s) := by
    refine ae_all_iff.mpr fun i => ?_
    have h₁ : ∀ᵐ s ∂P, ∀ ω, p.weights ω = 0 → Z i s ≠ ω := by
      refine ae_all_iff.mpr fun ω => ?_
      by_cases hω : p.weights ω = 0
      · have h₂ := (hlaw i ω).trans hω
        rw [measureReal_eq_zero_iff] at h₂
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₂] with s hs _ h₃
        exact hs h₃
      · exact .of_forall fun _ h => absurd h hω
    filter_upwards [h₁] with s hs
    exact (p.weights_nonneg _).lt_of_ne fun h => hs _ h.symm rfl
  filter_upwards [hlln, hsupp] with s hs hs'
  rw [hmean] at hs
  refine hs.congr fun n => ?_
  rw [log_prod fun i _ => (hb _ (hs' i)).ne']

end LongRun

end

end GameTheoryLib
