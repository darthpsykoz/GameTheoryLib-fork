module

public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.NormalForm.ZeroSum.MeasureExtension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How fast can a violation be found?

An inspectee breaks the rules at some time in the unit interval. The next inspection finds the
violation, and there is always an inspection at the end. The inspectee wants to maximize the time
until then, and the inspector wants to minimize it.

* **Hidden inspection**: the inspector can choose one more inspection time, and the inspectee does
  not see it. There is no solution without random choices. With random choices, the value is
  `exp (-1)`.
* **Visible inspections**: the inspector chooses `m` times, the last one at the end. The inspectee
  waits for one of the inspections and breaks the rules right after it. The value is `1 / m`, and
  equal distances are optimal.

So one hidden inspection is better for the inspector than one visible inspection.
-/

namespace GameTheoryLib.Timeliness

public section

open Convexity MeasureTheory Real Set

/-! ### One hidden inspection -/

/-- The game with one hidden inspection at the time `t`. The violation is at the time `s`. An
inspection at the same time does not find it.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), equation (4.9). -/
@[expose]
noncomputable def hiddenGame : ZeroSumGame unitInterval unitInterval ℝ where
  cost t s := if s < t then (t : ℝ) - s else 1 - s

/-- Without random choices, there is no solution. -/
theorem not_isSaddlePoint_hiddenGame (t s : unitInterval) : ¬ hiddenGame.IsSaddlePoint t s := by
  intro h
  -- The inspectee can wait at least `1 / 2`.
  have h₁ : 1 / 2 ≤ hiddenGame.cost t s := by
    have h₀ := h t 0
    have h₁ := h t t
    simp only [hiddenGame, lt_self_iff_false, ↓reduceIte] at h₀ h₁ ⊢
    rcases eq_or_ne t 0 with rfl | ht
    · rw [ite_eq_right (lt_irrefl _)] at h₀
      rw [Icc.coe_zero] at h₀ ⊢
      linarith
    · rw [ite_eq_left (unitInterval.pos_iff_ne_zero.2 ht), Icc.coe_zero] at h₀
      linarith
  -- The inspector can come a bit later than the violation.
  have hs : (s : ℝ) ≤ 1 / 2 := by
    have := h 1 s
    have h' : hiddenGame.cost 1 s ≤ 1 - s := by
      simp only [hiddenGame, Icc.coe_one]
      split_ifs <;> exact le_rfl
    linarith [(h t s).trans this, h t s]
  have hmem : (s : ℝ) + 1 / 4 ∈ unitInterval := ⟨by linarith [s.2.1], by linarith⟩
  have h₂ := h ⟨s + 1 / 4, hmem⟩ s
  have hlt : s < ⟨(s : ℝ) + 1 / 4, hmem⟩ := Subtype.coe_lt_coe.1 (by simp)
  have h₃ : hiddenGame.cost ⟨(s : ℝ) + 1 / 4, hmem⟩ s = 1 / 4 := by
    simp only [hiddenGame]
    rw [ite_eq_left hlt]
    ring
  linarith

/-- The inspection time for a uniformly random number `x`. -/
@[expose]
noncomputable def inspectionTime (x : unitInterval) : unitInterval :=
  ⟨1 - exp (-x), sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 x.2.1)),
    sub_le_self _ (exp_pos _).le⟩

/-- The time of the violation for a uniformly random number `x`. -/
@[expose]
noncomputable def violationTime (x : unitInterval) : unitInterval :=
  ⟨1 - exp (-1) / max (x : ℝ) (exp (-1)),
    sub_nonneg.2 ((div_le_one (lt_max_of_lt_right (exp_pos _))).2 (le_max_right _ _)),
    sub_le_self _ (by positivity)⟩

@[fun_prop]
private theorem measurable_inspectionTime : Measurable inspectionTime := by
  unfold inspectionTime
  fun_prop

@[fun_prop]
private theorem measurable_violationTime : Measurable violationTime := by
  unfold violationTime
  fun_prop

/-- The random time of the inspection. -/
@[expose]
noncomputable def inspection : ProbabilityMeasure unitInterval :=
  ProbabilityMeasure.map ⟨volume, inferInstance⟩ inspectionTime

/-- The random time of the violation. -/
@[expose]
noncomputable def violation : ProbabilityMeasure unitInterval :=
  ProbabilityMeasure.map ⟨volume, inferInstance⟩ violationTime

private theorem integral_inspection {f : unitInterval → ℝ} (hf : Measurable f) :
    ∫ t, f t ∂(inspection : Measure unitInterval) = ∫ x, f (inspectionTime x) :=
  integral_map measurable_inspectionTime.aemeasurable hf.aestronglyMeasurable

private theorem integral_violation {f : unitInterval → ℝ} (hf : Measurable f) :
    ∫ s, f s ∂(violation : Measure unitInterval) = ∫ x, f (violationTime x) :=
  integral_map measurable_violationTime.aemeasurable hf.aestronglyMeasurable

/-- The inspection takes place before `t` with the probability `-log (1 - t)`. This has the density
`1 / (1 - t)`, and there is no inspection between `1 - exp (-1)` and the end.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Theorem 4.3. -/
theorem inspection_Iic {t : unitInterval} (ht : (t : ℝ) ≤ 1 - exp (-1)) :
    (inspection : Measure unitInterval).real (Iic t) = -log (1 - t) := by
  have hpos : 0 < 1 - (t : ℝ) := by linarith [exp_pos (-1)]
  have hmem : -log (1 - t) ∈ unitInterval := by
    refine ⟨neg_nonneg.2 (log_nonpos hpos.le (by linarith [t.2.1])), ?_⟩
    rw [neg_le, le_log_iff_exp_le hpos]
    linarith
  have hset : inspectionTime ⁻¹' Iic t = Iic ⟨-log (1 - t), hmem⟩ := by
    ext x
    rw [mem_preimage, mem_Iic, mem_Iic, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe]
    change 1 - exp (-x) ≤ (t : ℝ) ↔ (x : ℝ) ≤ -log (1 - t)
    rw [le_neg, log_le_iff_le_exp hpos, sub_le_comm]
  rw [measureReal_def]
  change ((volume.map inspectionTime) (Iic t)).toReal = _
  rw [Measure.map_apply measurable_inspectionTime measurableSet_Iic, hset, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal hmem.1]

/-- The violation takes place before `s` with the probability `exp (-1) / (1 - s)`. So with the
probability `exp (-1)`, it takes place at the start. There is no violation after `1 - exp (-1)`.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Theorem 4.3. -/
theorem violation_Iic {s : unitInterval} (hs : (s : ℝ) ≤ 1 - exp (-1)) :
    (violation : Measure unitInterval).real (Iic s) = exp (-1) / (1 - s) := by
  have hexp := exp_pos (-1)
  have hpos : 0 < 1 - (s : ℝ) := by linarith
  have hmem : exp (-1) / (1 - s) ∈ unitInterval :=
    ⟨by positivity, (div_le_one hpos).2 (by linarith)⟩
  have hset : violationTime ⁻¹' Iic s = Iic ⟨exp (-1) / (1 - s), hmem⟩ := by
    ext x
    rw [mem_preimage, mem_Iic, mem_Iic, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe]
    change 1 - exp (-1) / max (x : ℝ) (exp (-1)) ≤ (s : ℝ) ↔ (x : ℝ) ≤ exp (-1) / (1 - s)
    rw [sub_le_comm, le_div_comm₀ hpos (lt_max_of_lt_right hexp), max_le_iff,
      and_iff_left ((le_div_iff₀ hpos).2 (mul_le_of_le_one_right hexp.le (by linarith [s.2.1])))]
  rw [measureReal_def]
  change ((volume.map violationTime) (Iic s)).toReal = _
  rw [Measure.map_apply measurable_violationTime measurableSet_Iic, hset, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal hmem.1]

private theorem cost_eq (t s : unitInterval) :
    hiddenGame.cost t s = 1 - s - if s < t then 1 - (t : ℝ) else 0 := by
  simp only [hiddenGame]
  split_ifs <;> ring

private theorem measurable_cost : Measurable (Function.uncurry hiddenGame.cost) := by
  have h : MeasurableSet {z : unitInterval × unitInterval | z.2 < z.1} :=
    measurableSet_lt measurable_snd measurable_fst
  exact .ite h (by fun_prop) (by fun_prop)

private theorem cost_mem (t s : unitInterval) : hiddenGame.cost t s ∈ Icc (0 : ℝ) 1 := by
  rw [hiddenGame]
  obtain ⟨hs₀, hs₁⟩ := s.2
  obtain ⟨ht₀, ht₁⟩ := t.2
  dsimp only
  split_ifs with h
  · exact ⟨sub_nonneg.2 (Subtype.coe_lt_coe.2 h).le, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private theorem abs_cost_le (t s : unitInterval) : |hiddenGame.cost t s| ≤ 1 := by
  rw [abs_of_nonneg (cost_mem t s).1]
  exact (cost_mem t s).2

private theorem integral_unitInterval (f : ℝ → ℝ) :
    ∫ x : unitInterval, f x = ∫ x in Ioc (0 : ℝ) 1, f x := by
  rw [← integral_Icc_eq_integral_Ioc]
  exact unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe f

/-- With the random inspection time, the inspectee cannot expect more than `exp (-1)`. -/
theorem integral_inspection_le (s : unitInterval) :
    ∫ t, hiddenGame.cost t s ∂(inspection : Measure unitInterval) ≤ exp (-1) := by
  rw [integral_inspection (f := fun t => hiddenGame.cost t s)
    (measurable_cost.comp (measurable_id.prodMk measurable_const))]
  have hint : Integrable fun x => hiddenGame.cost (inspectionTime x) s :=
    .of_bound (measurable_cost.comp
      (measurable_inspectionTime.prodMk measurable_const)).aestronglyMeasurable 1
      (.of_forall fun x => abs_cost_le _ _)
  rcases le_or_gt (1 - exp (-1)) s with hs | hs
  · refine (integral_mono hint (integrable_const (1 - (s : ℝ))) fun x => ?_).trans ?_
    · dsimp only
      rw [cost_eq]
      split_ifs <;> linarith [(inspectionTime x).2.2]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
  have hpos : 0 < 1 - (s : ℝ) := by linarith [exp_pos (-1)]
  have hc₀ : 0 ≤ -log (1 - s) := neg_nonneg.2 (log_nonpos hpos.le (by linarith [s.2.1]))
  have hc₁ : -log (1 - s) ≤ 1 := by
    rw [neg_le, le_log_iff_exp_le hpos]
    linarith
  have hcost (x : unitInterval) : hiddenGame.cost (inspectionTime x) s =
      1 - s - (Ioi (-log (1 - s))).indicator (fun y => exp (-y)) x := by
    have hiff : s < inspectionTime x ↔ (x : ℝ) ∈ Ioi (-log (1 - s)) := by
      rw [← Subtype.coe_lt_coe, mem_Ioi, neg_lt, lt_log_iff_exp_lt hpos]
      exact lt_sub_comm
    rw [cost_eq, indicator_apply]
    simp only [hiff]
    simp only [inspectionTime, sub_sub_cancel]
  simp_rw [hcost]
  rw [integral_unitInterval fun x => 1 - s - (Ioi (-log (1 - s))).indicator (fun y => exp (-y)) x,
    integral_sub (integrable_const _) ?_, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi,
    max_eq_right hc₀, ← intervalIntegral.integral_of_le hc₁]
  · rw [intervalIntegral.integral_comp_neg fun x => exp x, integral_exp, neg_neg, exp_log hpos]
    simp
  · exact (Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Ioi

private theorem integral_one_sub_violationTime :
    ∫ x, (1 - (violationTime x : ℝ)) = 2 * exp (-1) := by
  have hexp := exp_pos (-1)
  have hle : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have hcont : Continuous fun x : ℝ => exp (-1) / max x (exp (-1)) :=
    continuous_const.div (by fun_prop) fun x => (lt_max_of_lt_right hexp).ne'
  simp only [violationTime, sub_sub_cancel]
  rw [integral_unitInterval fun x => exp (-1) / max x (exp (-1)),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := exp (-1))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h₁ : ∫ x in (0 : ℝ)..exp (-1), exp (-1) / max x (exp (-1)) = ∫ x in (0 : ℝ)..exp (-1), 1 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hexp.le] at hx
      rw [max_eq_right hx.2, div_self hexp.ne']
  have h₂ : ∫ x in exp (-1)..1, exp (-1) / max x (exp (-1)) = ∫ x in exp (-1)..1, exp (-1) * x⁻¹ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hle] at hx
      rw [max_eq_left hx.1, div_eq_mul_inv]
  rw [h₁, h₂, intervalIntegral.integral_const_mul, integral_inv_of_pos hexp one_pos]
  simp only [intervalIntegral.integral_const, one_div, log_inv, log_exp, smul_eq_mul]
  ring

/-- With the random time of the violation, the inspectee expects at least `exp (-1)`. -/
theorem le_integral_violation (t : unitInterval) :
    exp (-1) ≤ ∫ s, hiddenGame.cost t s ∂(violation : Measure unitInterval) := by
  have hexp := exp_pos (-1)
  have hset : MeasurableSet {x | violationTime x < t} := measurable_violationTime measurableSet_Iio
  have h₁ : (1 - (t : ℝ)) * volume.real {x | violationTime x < t} ≤ exp (-1) := by
    rcases le_or_gt (1 - (t : ℝ)) (exp (-1)) with ht | ht
    · exact (mul_le_of_le_one_right (by linarith [t.2.2]) measureReal_le_one).trans ht
    have hpos := hexp.trans ht
    have hmem : exp (-1) / (1 - t) ∈ unitInterval := ⟨by positivity, (div_le_one hpos).2 ht.le⟩
    have hsub : {x | violationTime x < t} ⊆ Iio ⟨exp (-1) / (1 - t), hmem⟩ := by
      intro x hx
      have hx' : 1 - exp (-1) / max (x : ℝ) (exp (-1)) < t := hx
      rw [sub_lt_comm, lt_div_comm₀ hpos (lt_max_of_lt_right hexp)] at hx'
      exact Subtype.coe_lt_coe.1 ((le_max_left _ _).trans_lt hx')
    have := measureReal_mono (μ := volume) hsub
    rw [measureReal_def (s := Iio _), unitInterval.volume_Iio, ENNReal.toReal_ofReal hmem.1,
      le_div_iff₀ hpos] at this
    linarith
  rw [integral_violation (f := hiddenGame.cost t)
    (measurable_cost.comp (measurable_const.prodMk measurable_id))]
  simp_rw [cost_eq]
  have h₂ (x : unitInterval) : (if violationTime x < t then 1 - (t : ℝ) else 0) =
      {x | violationTime x < t}.indicator (fun _ => 1 - (t : ℝ)) x := rfl
  simp_rw [h₂]
  rw [integral_sub ?_ ((integrable_const _).indicator hset), integral_one_sub_violationTime,
    integral_indicator_const _ hset, smul_eq_mul]
  · linarith
  · exact .of_bound (by fun_prop) 1 (.of_forall fun x => by
      rw [norm_eq_abs, abs_of_nonneg (by linarith [(violationTime x).2.2])]
      linarith [(violationTime x).2.1])

/-- **One hidden inspection.** The two random times are optimal, and the violation is found after
the time `exp (-1)` on average.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Theorem 4.3. -/
theorem isSaddlePoint_hiddenGame :
    hiddenGame.measureExtension.IsSaddlePoint inspection violation ∧
      hiddenGame.measureExtension.cost inspection violation = exp (-1) :=
  (ZeroSumGame.isSaddlePoint_measureExtension_iff measurable_cost abs_cost_le).2
    ⟨integral_inspection_le, le_integral_violation⟩

/-! ### Visible inspections -/

/-- The times of `m` inspections in the unit interval, starting with time zero. The last inspection
is at the end. -/
structure Schedule (m : ℕ) where
  /-- The start and the inspection times. -/
  time : Fin (m + 1) → ℝ
  /-- The times are in order. -/
  monotone : Monotone time
  /-- The interval starts at zero. -/
  time_zero : time 0 = 0
  /-- The last inspection is at the end. -/
  time_last : time (Fin.last m) = 1

/-- The game with `m` visible inspections. The inspectee chooses at random after which inspection
to break the rules, where zero is the start. The next inspection finds the violation.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), §4.2. -/
@[expose]
noncomputable def visibleGame (m : ℕ) : ZeroSumGame (Schedule m) (MixedStrategy (Fin m)) ℝ where
  cost t q := q.iConvexComb fun k => t.time k.succ - t.time k.castSucc

variable {m : ℕ} [NeZero m]

/-- Inspections at equal distances. -/
@[expose]
noncomputable def equalDistances (m : ℕ) [NeZero m] : Schedule m where
  time k := k / m
  monotone _ _ h := div_le_div_of_nonneg_right (Nat.cast_le.2 h) (Nat.cast_nonneg m)
  time_zero := by simp
  time_last := by simp [NeZero.ne m]

omit [NeZero m] in
private theorem sum_distances (t : Schedule m) :
    ∑ k : Fin m, (t.time k.succ - t.time k.castSucc) = 1 := by
  have h := (Fin.sum_univ_succ t.time).symm.trans (Fin.sum_univ_castSucc t.time)
  rw [t.time_zero, t.time_last] at h
  rw [Finset.sum_sub_distrib]
  linarith

/-- **Visible inspections.** Equal distances are optimal for the inspector. It is optimal for the
inspectee to choose each inspection with the same probability. The value is `1 / m`.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), §4.2. -/
theorem isSaddlePoint_visibleGame :
    (visibleGame m).IsSaddlePoint (equalDistances m) .barycenter ∧
      (visibleGame m).cost (equalDistances m) .barycenter = 1 / m := by
  have h₁ (q : MixedStrategy (Fin m)) : (visibleGame m).cost (equalDistances m) q = 1 / m := by
    have (k : Fin m) : (equalDistances m).time k.succ - (equalDistances m).time k.castSucc =
        1 / m := by
      simp only [equalDistances, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    simp only [visibleGame, this]
    exact iConvexComb_const _ _
  have h₂ (t : Schedule m) : (visibleGame m).cost t .barycenter = 1 / m := by
    simp only [visibleGame]
    rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
    simp only [StdSimplex.weights_barycenter_apply, smul_eq_mul, Fintype.card_fin]
    rw [← Finset.mul_sum, sum_distances, mul_one, one_div]
  exact ⟨fun t q => (h₁ q).trans_le (h₂ t).ge, h₁ _⟩

/-- One hidden inspection is better for the inspector than one visible inspection. -/
theorem hidden_lt_visible : hiddenGame.measureExtension.cost inspection violation <
    (visibleGame 2).cost (equalDistances 2) .barycenter := by
  rw [isSaddlePoint_hiddenGame.2, isSaddlePoint_visibleGame.2]
  exact_mod_cast exp_neg_one_lt_half

end

end GameTheoryLib.Timeliness
