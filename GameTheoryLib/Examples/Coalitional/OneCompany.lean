module

public import GameTheoryLib.Coalitional.MixedMarket

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One company and many workers

There are two goods. Each of the many small traders has `4` units of the first good, and one large
trader has all `4` units of the second good. All traders have the utility `√a + √b` for the bundle
`(a, b)`. The weight of all small traders together is one, like the weight of the large trader.

Suppose that each small trader gets `(1, 1)` and the large trader gets `(3, 3)`. This is stable
(`isStable`), but it is not a competitive equilibrium for any prices (`not_isCompetitive`). With the
efficiency prices `(1, 1)`, the small traders give goods of the value `4` and get goods of the value
`2` (`isEfficiencyPrice`, `value_lt`). So they are exploited.

Reference: Gabszewicz and Shitovitz, *The Core in Imperfectly Competitive Economies*, in *Handbook
of Game Theory* 1 (1992), ch. 15, §3.2.
-/

namespace GameTheoryLib.Examples.OneCompany

public section

open MeasureTheory

/-- The utility of a bundle. -/
@[expose]
noncomputable def utility (x : Fin 2 → ℝ) : ℝ := √(x 0) + √(x 1)

/-- The market with many small traders and one large trader. -/
@[expose]
noncomputable def market (T : Type*) : MixedMarket T Unit (Fin 2) where
  small := { endowment := fun _ => ![4, 0]
             endowment_nonneg := fun _ l => by fin_cases l <;> simp
             Prefers := fun _ x y => utility y < utility x }
  large := { endowment := fun _ => ![0, 4]
             endowment_nonneg := fun _ l => by fin_cases l <;> simp
             Prefers := fun _ x y => utility y < utility x }
  weight _ := 1
  weight_pos _ := zero_lt_one

/-- The sum of the goods of a bundle with a large utility is large. -/
theorem sum_gt {x : Fin 2 → ℝ} (hx : 0 ≤ x) {c : ℝ} (hc : 0 ≤ c)
    (h : utility ![c, c] < utility x) : 2 * c < x 0 + x 1 := by
  have h₀ := Real.sq_sqrt (hx 0)
  have h₁ := Real.sq_sqrt (hx 1)
  have h₂ := Real.sq_sqrt hc
  have h₃ := Real.sqrt_nonneg c
  simp only [utility, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith [sq_nonneg (√(x 0) - √(x 1)), Pi.zero_apply (M := fun _ : Fin 2 => ℝ) 0]

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]

/-- All goods are shared. -/
theorem isAllocation : (market T).IsAllocation μ (fun _ => ![1, 1]) fun _ => ![3, 3] := by
  refine ⟨fun _ l => by fin_cases l <;> simp, fun _ l => by fin_cases l <;> simp,
    integrable_const _, ?_⟩
  ext l
  fin_cases l <;> norm_num [market]

/-- **The allocation is stable.** -/
theorem isStable : (market T).IsStable μ (fun _ => ![1, 1]) fun _ => ![3, 3] := by
  refine ⟨isAllocation, fun S K hS hpos g z hg₀ hz₀ hg hsum hbetter => ?_⟩
  have h₀ := congrFun hsum 0
  have h₁ := congrFun hsum 1
  have hgl (l : Fin 2) : Integrable (fun t => g t l) (μ.restrict S) := hg.eval l
  simp only [market, one_smul, Pi.add_apply, Finset.sum_apply, eval_integral hgl,
    setIntegral_const, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_add, Finset.sum_const, nsmul_eq_mul] at h₀ h₁
  have hsmall : ∀ᵐ t ∂μ.restrict S, utility ![1, 1] < utility (g t) := hbetter.1
  rcases K.eq_empty_or_nonempty with rfl | hK
  · -- The small traders alone have nothing of the second good.
    have hSpos : 0 < μ S := hpos.resolve_right Finset.not_nonempty_empty
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero,
      Pi.zero_apply] at h₀ h₁
    have h₂ := (integral_eq_zero_iff_of_nonneg (fun t => hg₀ t 1) (hgl 1)).1 h₁
    have h₃ : ∀ᵐ t ∂μ.restrict S, 0 < g t 0 - 4 := by
      filter_upwards [hsmall, h₂] with t ht ht'
      simp only [utility, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one] at ht
      rw [show g t 1 = 0 from ht', Real.sqrt_zero, add_zero] at ht
      have := (Real.lt_sqrt (by norm_num)).1 ht
      linarith
    have h₄ : ∫ t in S, (g t 0 - 4) ∂μ = 0 := by
      rw [integral_sub (hgl 0) (integrable_const _), h₀, setIntegral_const, smul_eq_mul, sub_self]
    rw [integral_eq_zero_iff_of_nonneg_ae (h₃.mono fun _ h => h.le)
      ((hgl 0).sub (integrable_const _))] at h₄
    have h₅ : ∀ᵐ _t ∂μ.restrict S, False := by
      filter_upwards [h₃, h₄] with t ht ht'
      exact ht.ne' ht'
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h₅
    exact hSpos.ne' h₅
  · -- With the large trader, the coalition needs more goods than it has.
    obtain rfl : K = {()} := by
      obtain ⟨a, ha⟩ := hK
      ext b
      simpa using ha
    have h₂ : 2 * 3 < z () 0 + z () 1 :=
      sum_gt (hz₀ ()) (by norm_num) (hbetter.2 () (Finset.mem_singleton_self _))
    have h₃ : ∫ _t in S, (2 * 1 : ℝ) ∂μ ≤ ∫ t in S, (g t 0 + g t 1) ∂μ :=
      integral_mono_ae (integrable_const _) ((hgl 0).add (hgl 1))
        (hsmall.mono fun t ht => (sum_gt (hg₀ t) zero_le_one ht).le)
    rw [integral_add (hgl 0) (hgl 1), setIntegral_const, smul_eq_mul] at h₃
    have h₄ : μ.real S ≤ 1 := measureReal_le_one
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
    linarith

omit [IsProbabilityMeasure μ] in
/-- The efficiency prices are `(1, 1)`. -/
theorem isEfficiencyPrice :
    (market T).IsEfficiencyPrice μ ![1, 1] (fun _ => ![1, 1]) fun _ => ![3, 3] := by
  refine ⟨.of_forall fun t x hx h => ?_, fun j x hx h => ?_⟩
  · have := sum_gt hx zero_le_one h
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · have := sum_gt hx (by norm_num) h
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

omit [MeasurableSpace T] in
/-- Each small trader gets less value than the own goods have. -/
theorem value_lt (t : T) :
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] < ![1, 1] ⬝ᵥ (market T).small.endowment t := by
  norm_num [market, dotProduct, Fin.sum_univ_two]

/-- **The allocation is not a competitive equilibrium.** -/
theorem not_isCompetitive (p : Fin 2 → ℝ) :
    ¬ (market T).IsCompetitive μ p (fun _ => ![1, 1]) fun _ => ![3, 3] := by
  rintro ⟨-, hs, hl⟩
  obtain ⟨t, ht, -⟩ := hs.exists
  obtain ⟨h₁, h₂⟩ := hl ()
  have h₃ := h₂ ![9, 1] (fun l => by fin_cases l <;> simp) (by
    change utility ![3, 3] < utility ![9, 1]
    have h₄ : √(3 : ℝ) < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    have h₅ : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [utility, Matrix.cons_val_zero, Matrix.cons_val_one, h₅, Real.sqrt_one]
    linarith)
  simp only [market, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    at ht h₁ h₃
  linarith

end

end GameTheoryLib.Examples.OneCompany
