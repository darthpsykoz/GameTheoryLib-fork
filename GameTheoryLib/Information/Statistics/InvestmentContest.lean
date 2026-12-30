module

public import GameTheoryLib.Information.Statistics.Investment
public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A contest between two investors

Two investors want to be ahead of each other after a single period. Each first exchanges the initial
wealth of one for a random stake with mean at most one, and then splits the stake between the
assets. The random stakes are independent of each other and of the market.

Although only one period counts, the split that is optimal for the long run is also optimal here. It
is used together with a stake that is uniform between zero and two. Then no opponent is ahead with
probability more than one half.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras MeasureTheory Set
open scoped ENNReal NNReal

/-- A random stake that is bought at a fair price: its mean is at most one.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 16.6. -/
@[expose]
def FairStake : Type := {μ : ProbabilityMeasure ℝ≥0 // ∫⁻ v, v ∂(μ : Measure ℝ≥0) ≤ 1}

/-- The uniform law on the interval from zero to two. -/
@[expose]
noncomputable def uniformMeasure : Measure ℝ≥0 :=
  ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (0 : ℝ) 2)).map Real.toNNReal

private theorem uniformMeasure_apply {s : Set ℝ≥0} (hs : MeasurableSet s) :
    uniformMeasure s = 2⁻¹ * volume (Real.toNNReal ⁻¹' s ∩ Icc (0 : ℝ) 2) := by
  rw [uniformMeasure, Measure.map_apply measurable_real_toNNReal hs, smul_apply,
    Measure.restrict_apply (measurable_real_toNNReal hs), smul_eq_mul]

/-- The uniform stake is at most `c` with probability at most `c / 2`. -/
theorem uniformMeasure_Iic_le (c : ℝ≥0) : uniformMeasure (Iic c) ≤ 2⁻¹ * c := by
  rw [uniformMeasure_apply measurableSet_Iic]
  refine mul_le_mul_right ?_ _
  calc volume (Real.toNNReal ⁻¹' Iic c ∩ Icc (0 : ℝ) 2) ≤ volume (Icc (0 : ℝ) c) := by
        refine measure_mono fun x hx => ⟨hx.2.1, ?_⟩
        exact Real.toNNReal_le_iff_le_coe.mp hx.1
    _ = c := by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

instance : IsProbabilityMeasure uniformMeasure := by
  constructor
  rw [uniformMeasure_apply MeasurableSet.univ, preimage_univ, univ_inter, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The mean of the uniform law between zero and two. -/
theorem lintegral_uniformMeasure : ∫⁻ v, v ∂uniformMeasure = 1 := by
  rw [uniformMeasure, lintegral_map measurable_coe_nnreal_ennreal measurable_real_toNNReal,
    lintegral_smul_measure, smul_eq_mul]
  change _ * ∫⁻ x in Icc (0 : ℝ) 2, ENNReal.ofReal x = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => x) (μ := volume.restrict (Icc 0 2))
      (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun _ h => h.1)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_two, integral_id]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The stake that is uniform between zero and two. -/
@[expose]
noncomputable def uniformStake : FairStake :=
  ⟨⟨uniformMeasure, inferInstance⟩, lintegral_uniformMeasure.le⟩

variable {Ω J : Type*} [Fintype Ω]

/-- The probability that the first investor has at least as much wealth as the second one. -/
@[expose]
noncomputable def aheadProbability (p : StdSimplex ℝ Ω) (X : Ω → J → ℝ)
    (b : StdSimplex ℝ J × FairStake) (b' : StdSimplex ℝ J × FairStake) : ℝ :=
  p.iConvexComb fun ω => ((b.2.1 : Measure ℝ≥0).prod (b'.2.1 : Measure ℝ≥0)).real
    {v | v.2 * wealth X b'.1 ω ≤ v.1 * wealth X b.1 ω}

private theorem measurableSet_ahead (c a : ℝ) :
    MeasurableSet {v : ℝ≥0 × ℝ≥0 | (v.2 : ℝ) * a ≤ v.1 * c} :=
  measurableSet_le (by fun_prop) (by fun_prop)

private theorem prod_uniformStake_le (μ : FairStake) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    ((μ.1 : Measure ℝ≥0).prod (uniformStake.1 : Measure ℝ≥0)).real
      {v | (v.2 : ℝ) * a ≤ v.1 * c} ≤ c / a / 2 := by
  let k : ℝ≥0 := ⟨c / a, div_nonneg hc ha.le⟩
  have h : ((μ.1 : Measure ℝ≥0).prod (uniformStake.1 : Measure ℝ≥0))
      {v | (v.2 : ℝ) * a ≤ v.1 * c} ≤ 2⁻¹ * k := by
    rw [Measure.prod_apply (measurableSet_ahead c a)]
    calc
      _ ≤ ∫⁻ v, 2⁻¹ * k * v ∂(μ.1 : Measure ℝ≥0) := by
        refine lintegral_mono fun v => ?_
        have hset : Prod.mk v ⁻¹' {v : ℝ≥0 × ℝ≥0 | (v.2 : ℝ) * a ≤ v.1 * c} = Iic (v * k) := by
          ext u
          change (u : ℝ) * a ≤ v * c ↔ (u : ℝ) ≤ v * (c / a)
          rw [← le_div_iff₀ ha, mul_div_assoc]
        rw [hset]
        refine (uniformMeasure_Iic_le _).trans_eq ?_
        rw [ENNReal.coe_mul, mul_comm (v : ℝ≥0∞), mul_assoc]
      _ = 2⁻¹ * k * ∫⁻ v, v ∂(μ.1 : Measure ℝ≥0) :=
        lintegral_const_mul _ measurable_coe_nnreal_ennreal
      _ ≤ 2⁻¹ * k := mul_le_of_le_one_right' μ.2
  refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal]
  change 2⁻¹ * (c / a) = _
  ring

variable (p : StdSimplex ℝ Ω) (X : Ω → J → ℝ)

omit [Fintype Ω] in
/-- One of the investors has at least as much as the other one. -/
theorem one_le_aheadProbability_add (b b' : StdSimplex ℝ J × FairStake) :
    1 ≤ aheadProbability p X b b' + aheadProbability p X b' b := by
  rw [aheadProbability, aheadProbability, ← iConvexComb_add, ← iConvexComb_const p (1 : ℝ)]
  refine iConvexComb_mono fun ω _ => ?_
  let μ : Measure ℝ≥0 := b.2.1
  let ν : Measure ℝ≥0 := b'.2.1
  have hswap : (ν.prod μ).real {v | (v.2 : ℝ) * wealth X b.1 ω ≤ v.1 * wealth X b'.1 ω} =
      (μ.prod ν).real {v | (v.1 : ℝ) * wealth X b.1 ω ≤ v.2 * wealth X b'.1 ω} := by
    rw [← Measure.prod_swap, map_measureReal_apply measurable_swap (measurableSet_ahead _ _)]
    rfl
  change 1 ≤ (μ.prod ν).real _ + (ν.prod μ).real _
  rw [hswap]
  refine le_trans ?_ (measureReal_union_le _ _)
  rw [← probReal_univ (μ := μ.prod ν)]
  exact measureReal_mono fun v _ => le_total (α := ℝ) _ _

variable {p X} {b : StdSimplex ℝ J}

/-- **Competitive optimality.** Nobody is ahead of the split that is optimal for the long run with
probability more than one half, if that split is used with the uniform stake.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 16.6.1. -/
theorem aheadProbability_uniformStake_le (hX : ∀ ω j, 0 ≤ X ω j)
    (hb : ∀ ω, 0 < p.weights ω → 0 < wealth X b ω) (hopt : IsLogOptimal p X b)
    (b' : StdSimplex ℝ J × FairStake) :
    aheadProbability p X b' (b, uniformStake) ≤ 1 / 2 := by
  have h := (isLogOptimal_iff hX hb).mp hopt b'.1
  rw [aheadProbability]
  calc
    _ ≤ p.iConvexComb fun ω => 2⁻¹ * (wealth X b'.1 ω / wealth X b ω) := by
      refine iConvexComb_mono fun ω hω => ?_
      refine (prod_uniformStake_le b'.2 (wealth_nonneg hX b'.1 ω) (hb ω ?_)).trans_eq ?_
      · exact (p.weights_nonneg ω).lt_of_ne' (Finsupp.mem_support_iff.mp hω)
      · ring
    _ ≤ 1 / 2 := by
      rw [iConvexComb_const_mul, iConvexComb_eq_univ_sum]
      linarith

/-- The zero-sum game between two investors. The cost is the probability that the second investor
has at least as much wealth as the first one. The first investor minimizes it. -/
@[expose]
noncomputable def investmentContest (p : StdSimplex ℝ Ω) (X : Ω → J → ℝ) :
    ZeroSumGame (StdSimplex ℝ J × FairStake) (StdSimplex ℝ J × FairStake) ℝ where
  cost u w := aheadProbability p X w u

/-- **The value of the contest is one half.** The split that is optimal for the long run and the
uniform stake are optimal for both investors.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 16.6. -/
theorem isSaddlePoint_investmentContest (hX : ∀ ω j, 0 ≤ X ω j)
    (hb : ∀ ω, 0 < p.weights ω → 0 < wealth X b ω) (hopt : IsLogOptimal p X b) :
    (investmentContest p X).IsSaddlePoint (b, uniformStake) (b, uniformStake) ∧
      (investmentContest p X).cost (b, uniformStake) (b, uniformStake) = 1 / 2 := by
  have h₁ := aheadProbability_uniformStake_le hX hb hopt
  have h₂ (b' : StdSimplex ℝ J × FairStake) :
      1 / 2 ≤ aheadProbability p X (b, uniformStake) b' := by
    linarith [h₁ b', one_le_aheadProbability_add p X (b, uniformStake) b']
  exact ⟨fun u w => (h₁ w).trans (h₂ u), le_antisymm (h₁ _) (h₂ _)⟩

omit [Fintype Ω] in
/-- If in each possible state some asset keeps a positive value, the contest has a saddle point. -/
theorem exists_isSaddlePoint_investmentContest [Finite Ω] [Finite J] [Nonempty J]
    (hX : ∀ ω j, 0 ≤ X ω j)
    (h : ∀ ω, 0 < p.weights ω → ∃ j, 0 < X ω j) :
    ∃ b, (investmentContest p X).IsSaddlePoint b b ∧ (investmentContest p X).cost b b = 1 / 2 :=
  let _ := Fintype.ofFinite Ω
  let ⟨b, hopt, hb⟩ := exists_isLogOptimal hX h
  ⟨(b, uniformStake), isSaddlePoint_investmentContest hX hb hopt⟩

end

end GameTheoryLib
