module

public import GameTheoryLib.Coalitional.ContinuumEconomy
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import GameTheoryLib.MathlibExtras.DivisibleMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A continuum of traders of two kinds

In the example `EdgeworthBox`, two traders own the bundles `(3, 1)` and `(1, 3)`. They have several
stable allocations, and for some of them there are no market prices.

Now each point of the interval `[0, 1]` is a trader. One half of them owns `(3, 1)`, and the other
half owns `(1, 3)`. By Aumann's theorem, a stable allocation has market prices. We calculate the
demand for all prices. Only equal prices clear the market. So exactly one allocation is stable, up
to a set of traders of measure zero: everybody gets `(2, 2)` (`isStableOn_iff`).

The example is our own.
-/

namespace GameTheoryLib.Examples.ManyTraders

public section

open MeasureTheory PreferenceEconomy

/-- The traders are the points of the interval `[0, 1]`. -/
@[expose] noncomputable def traders : Measure ℝ := volume.restrict (Set.Icc 0 1)

open Classical in
/-- Traders up to `1 / 2` own three units of the first good and one unit of the second one, and the
others own one and three. All have the utility `√x + √y`. -/
@[expose] noncomputable def economy : PreferenceEconomy ℝ (Fin 2) where
  endowment t := if t ≤ 1 / 2 then ![3, 1] else ![1, 3]
  endowment_nonneg t := by
    intro l
    split_ifs <;> fin_cases l <;> simp
  Prefers _ x y := √(y 0) + √(y 1) < √(x 0) + √(x 1)

instance : IsFiniteMeasure traders := by
  unfold traders
  infer_instance

private theorem noAtoms : NoAtoms traders := by
  have : NullSingletonClass traders := by
    unfold traders
    infer_instance
  exact MathlibExtras.noAtoms_of_standardBorelSpace

private theorem split_eq {V : Type*} [AddCommGroup V] (a b : V) :
    (fun t : ℝ => if t ≤ 1 / 2 then a else b) =
      fun t => b + (Set.Iic (1 / 2 : ℝ)).indicator (fun _ => a - b) t := by
  ext t
  by_cases ht : t ≤ 1 / 2
  · rw [ite_eq_left ht, Set.indicator_of_mem (Set.mem_Iic.2 ht), add_sub_cancel]
  · rw [ite_eq_right ht, Set.indicator_of_notMem (mt Set.mem_Iic.1 ht), add_zero]

private theorem integrable_split {V : Type*} [NormedAddCommGroup V] (a b : V) :
    Integrable (fun t : ℝ => if t ≤ 1 / 2 then a else b) traders := by
  rw [split_eq]
  exact (integrable_const _).add ((integrable_const _).indicator measurableSet_Iic)

/-- One half of the traders gets `a`, and the other half gets `b`. -/
private theorem integral_split (a b : ℝ) :
    ∫ t, (if t ≤ 1 / 2 then a else b) ∂traders = (a + b) / 2 := by
  have h₁ : traders.real Set.univ = 1 := by simp [traders, measureReal_def]
  have h₂ : traders.real (Set.Iic (1 / 2)) = 1 / 2 := by
    have : Set.Iic (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 2) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h, h', -⟩
        exact ⟨h', h⟩
      · rintro ⟨h, h'⟩
        exact ⟨h', h, h'.trans (by norm_num)⟩
    rw [traders, measureReal_def, Measure.restrict_apply measurableSet_Iic, this, Real.volume_Icc]
    norm_num
  rw [split_eq, integral_add (integrable_const _)
    ((integrable_const _).indicator measurableSet_Iic), integral_const,
    integral_indicator measurableSet_Iic, setIntegral_const, h₁, h₂]
  simp only [smul_eq_mul]
  ring

private theorem integrable_endowment : Integrable economy.endowment traders := integrable_split _ _

private theorem integral_apply {g : ℝ → Fin 2 → ℝ} (hg : Integrable g traders) (l : Fin 2) :
    (∫ t, g t ∂traders) l = ∫ t, g t l ∂traders :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) l).integral_comp_comm hg).symm

/-- There are two units of each good. -/
private theorem integral_endowment (l : Fin 2) : (∫ t, economy.endowment t ∂traders) l = 2 := by
  rw [integral_apply integrable_endowment]
  have h (t : ℝ) : economy.endowment t l =
      if t ≤ 1 / 2 then (![3, 1] : Fin 2 → ℝ) l else (![1, 3] : Fin 2 → ℝ) l := by
    simp only [economy]
    split_ifs <;> rfl
  simp only [h]
  rw [integral_split]
  fin_cases l <;> norm_num

private theorem isRegular : economy.IsRegular where
  prefers_of_lt _ x y hy hxy := by
    obtain ⟨hle, l, hl⟩ := Pi.lt_def.1 hxy
    fin_cases l
    · exact add_lt_add_of_lt_of_le (Real.sqrt_lt_sqrt (hy 0) hl) (Real.sqrt_le_sqrt (hle 1))
    · exact add_lt_add_of_le_of_lt (Real.sqrt_le_sqrt (hle 0)) (Real.sqrt_lt_sqrt (hy 1) hl)
  irrefl _ x := lt_irrefl _
  exists_smul _ x y hx hy hxy := by
    have h : Filter.Tendsto (fun c : ℝ => √((c • x) 0) + √((c • x) 1)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (√(x 0) + √(x 1))) := by
      have h₁ : Continuous fun c : ℝ => √((c • x) 0) + √((c • x) 1) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        fun_prop
      have h₂ := h₁.tendsto 1
      rw [one_smul] at h₂
      exact h₂.mono_left nhdsWithin_le_nhds
    obtain ⟨c, hc, hc₀, hc₁⟩ := ((h.eventually_const_lt hxy).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    exact ⟨c, hc₀.le, hc₁, hc⟩

private theorem hasMeasurablePreferences : economy.HasMeasurablePreferences traders := by
  refine hasMeasurablePreferences_of_measurable (u := fun _ x => √(x 0) + √(x 1)) ?_
    fun _ _ _ => Iff.rfl
  fun_prop

/-- **Demand.** A trader with the wealth `m > 0` and the utility `√x + √y` spends all of it. The
amounts of the goods are the ones for which `p √x = q √y`. -/
private theorem demand {p q m x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hpay : p * x + q * y ≤ m)
    (hbest : ∀ x' y', 0 ≤ x' → 0 ≤ y' → √x + √y < √x' + √y' → m < p * x' + q * y') :
    x = m * q / (p * (p + q)) ∧ y = m * p / (q * (p + q)) := by
  -- The best bundle is not better than the own one.
  have h₁ : √(m * q / (p * (p + q))) + √(m * p / (q * (p + q))) ≤ √x + √y := by
    by_contra! hlt
    have := hbest _ _ (by positivity) (by positivity) hlt
    have h₂ : p * (m * q / (p * (p + q))) + q * (m * p / (q * (p + q))) = m := by
      field_simp
      ring
    linarith
  have hs₁ : √(m * q / (p * (p + q))) = q * √(m / (p * q * (p + q))) := by
    rw [show m * q / (p * (p + q)) = q ^ 2 * (m / (p * q * (p + q))) by field_simp,
      Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]
  have hs₂ : √(m * p / (q * (p + q))) = p * √(m / (p * q * (p + q))) := by
    rw [show m * p / (q * (p + q)) = p ^ 2 * (m / (p * q * (p + q))) by field_simp,
      Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
  set s := √(m / (p * q * (p + q))) with hs
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : s ^ 2 * (p * q * (p + q)) = m := by
    rw [hs, Real.sq_sqrt (by positivity)]
    field_simp
  have hxs := Real.sq_sqrt hx
  have hys := Real.sq_sqrt hy
  have ha := Real.sqrt_nonneg x
  have hb := Real.sqrt_nonneg y
  rw [hs₁, hs₂] at h₁
  set a := √x
  set b := √y
  -- Both amounts are forced by a sum of squares.
  have h₂ : p * (a - q * s) ^ 2 + q * (b - p * s) ^ 2 ≤ 0 := by
    have h₃ : p * a ^ 2 + q * b ^ 2 ≤ s ^ 2 * (p * q * (p + q)) := by rw [hs', hxs, hys]; exact hpay
    have h₄ : 2 * p * q * s * (q * s + p * s) ≤ 2 * p * q * s * (a + b) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    nlinarith
  have h₅ : a = q * s := by
    have : p * (a - q * s) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a - q * s), sq_nonneg (b - p * s),
        mul_nonneg hp.le (sq_nonneg (a - q * s)), mul_nonneg hq.le (sq_nonneg (b - p * s))]
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      ((mul_eq_zero.1 this).resolve_left hp.ne'))
  have h₆ : b = p * s := by
    have : q * (b - p * s) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a - q * s), sq_nonneg (b - p * s),
        mul_nonneg hp.le (sq_nonneg (a - q * s)), mul_nonneg hq.le (sq_nonneg (b - p * s))]
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      ((mul_eq_zero.1 this).resolve_left hq.ne'))
  rw [← hxs, ← hys, h₅, h₆, ← hs']
  constructor <;> field_simp

/-- **Exactly one stable allocation.** An allocation is stable if and only if almost all traders get
two units of each good. -/
theorem isStableOn_iff {f : ℝ → Fin 2 → ℝ} : economy.IsStableOn traders f ↔
    economy.IsAllocationOn traders f ∧ ∀ᵐ t ∂traders, f t = ![2, 2] := by
  constructor
  · intro hf
    have := noAtoms
    obtain ⟨p, hp, hcomp⟩ := (isStableOn_iff_exists_isCompetitiveOn isRegular
      (fun _ _ _ _ h₁ h₂ => lt_trans h₂ h₁) hasMeasurablePreferences integrable_endowment
      fun l => by rw [integral_endowment]; norm_num).1 hf
    have hp₀ := hp 0
    have hp₁ := hp 1
    -- The wealth and the demand of the two kinds of traders.
    have hdemand : ∀ᵐ t ∂traders,
        f t 0 = (if t ≤ 1 / 2 then 3 * p 0 + p 1 else p 0 + 3 * p 1) * p 1 /
          (p 0 * (p 0 + p 1)) ∧
        f t 1 = (if t ≤ 1 / 2 then 3 * p 0 + p 1 else p 0 + 3 * p 1) * p 0 /
          (p 1 * (p 0 + p 1)) := by
      filter_upwards [hcomp.2] with t ht
      have hm : p ⬝ᵥ economy.endowment t =
          if t ≤ 1 / 2 then 3 * p 0 + p 1 else p 0 + 3 * p 1 := by
        simp only [economy, dotProduct, Fin.sum_univ_two]
        split_ifs <;> simp <;> ring
      rw [← hm]
      refine demand hp₀ hp₁ ?_ (hf.1.1 t 0) (hf.1.1 t 1) ?_ fun x' y' hx hy hlt => ?_
      · rw [hm]
        split_ifs <;> positivity
      · simpa [dotProduct, Fin.sum_univ_two] using ht.1
      · have := ht.2 ![x', y'] (by intro l; fin_cases l <;> assumption) hlt
        simpa [dotProduct, Fin.sum_univ_two] using this
    -- The market is only cleared if the prices are equal.
    have hclear : (2 : ℝ) = 2 * p 1 / p 0 := by
      have h₁ := congrFun hf.1.2.2 0
      rw [integral_endowment, integral_apply hf.1.2.1] at h₁
      have h₂ : ∫ t, f t 0 ∂traders = ∫ t, (if t ≤ 1 / 2 then
          (3 * p 0 + p 1) * p 1 / (p 0 * (p 0 + p 1))
          else (p 0 + 3 * p 1) * p 1 / (p 0 * (p 0 + p 1))) ∂traders := by
        refine integral_congr_ae ?_
        filter_upwards [hdemand] with t ht
        rw [ht.1]
        split_ifs <;> rfl
      refine h₁.symm.trans ?_
      rw [h₂, integral_split]
      field_simp
      ring
    have hpp : p 0 = p 1 := by
      field_simp at hclear
      linarith
    refine ⟨hf.1, ?_⟩
    filter_upwards [hdemand] with t ht
    rw [hpp] at ht
    have hm : (if t ≤ 1 / 2 then 3 * p 1 + p 1 else p 1 + 3 * p 1) = 4 * p 1 := by
      split_ifs <;> ring
    rw [hm] at ht
    ext l
    fin_cases l
    · refine ht.1.trans ?_
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      norm_num
    · refine ht.2.trans ?_
      simp only [Fin.mk_one, Matrix.cons_val_one]
      field_simp
      norm_num
  · rintro ⟨hf, hae⟩
    refine IsCompetitiveOn.isStableOn (p := 1) integrable_endowment ⟨hf, ?_⟩
    filter_upwards [hae] with t ht
    have hm : (1 : Fin 2 → ℝ) ⬝ᵥ economy.endowment t = 4 := by
      simp only [economy, dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul]
      split_ifs <;> norm_num
    rw [hm, ht]
    refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], fun x hx hbetter => ?_⟩
    have h₁ : √2 + √2 < √(x 0) + √(x 1) := hbetter
    have h₂ := Real.sq_sqrt (hx 0)
    have h₃ := Real.sq_sqrt (hx 1)
    have h₄ := Real.sq_sqrt (zero_le_two (α := ℝ))
    have h₅ := Real.sqrt_nonneg (2 : ℝ)
    simp only [dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul]
    nlinarith [sq_nonneg (√(x 0) - √(x 1))]

/-- The equal allocation is stable. -/
theorem isStableOn_equal : economy.IsStableOn traders fun _ => ![2, 2] := by
  refine isStableOn_iff.2 ⟨⟨fun _ l => by fin_cases l <;> simp, integrable_const _, ?_⟩,
    .of_forall fun _ => rfl⟩
  ext l
  rw [integral_endowment, integral_apply (integrable_const _), integral_const]
  have : traders.real Set.univ = 1 := by simp [traders, measureReal_def]
  rw [this]
  fin_cases l <;> simp

end

end GameTheoryLib.Examples.ManyTraders
