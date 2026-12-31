module

public import GameTheoryLib.NormalForm.ZeroSum.AnalyticCost
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A sensor and an intruder

An intruder crosses a border at a place `u` between `-a` and `a`. A sensor is at a place `w` between
the same points. The sensor notices the intruder with the probability `exp (-(u - w) ^ 2)`.

For each length of the border, all optimal random choices of both players use finitely many places.
If the border is short, with `2 * a ^ 2 ≤ 1`, then the sensor is best in the middle, and the
intruder uses both ends with the same probability.
-/

namespace GameTheoryLib.Examples.SensorAndIntruder

public section

open Filter MeasureTheory Set ZeroSumGame
open scoped Topology

/-- The probability to notice the intruder at the distance `x`. -/
@[expose]
noncomputable def bell (x : ℝ) : ℝ := Real.exp (-x ^ 2)

/-- The intruder chooses `u`, and the sensor is at `w`. The cost is the probability to be
noticed. -/
@[expose]
noncomputable def game (a : ℝ) : ZeroSumGame (Icc (-a) a) (Icc (-a) a) ℝ :=
  difference bell (Icc (-a) a) (Icc (-a) a)

/-- For each length of the border, there are optimal random choices, and they all use finitely many
places. -/
theorem exists_finset {a : ℝ} (ha : 0 ≤ a) :
    (∃ μ ν, (game a).measureExtension.IsSaddlePoint μ ν) ∧
      ∀ μ ν, (game a).measureExtension.IsSaddlePoint μ ν →
        (∃ s : Finset (Icc (-a) a), (μ : Measure (Icc (-a) a)) (↑s : Set _)ᶜ = 0) ∧
          ∃ s : Finset (Icc (-a) a), (ν : Measure (Icc (-a) a)) (↑s : Set _)ᶜ = 0 := by
  have hne : (Icc (-a) a).Nonempty := ⟨0, by constructor <;> linarith⟩
  have h := exists_isSaddlePoint_difference (φ := bell) (K := Icc (-a) a) (L := Icc (-a) a)
    (fun x _ => ((analyticAt_id.pow 2).neg).rexp) (fun x => Real.exp_pos _)
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)))
    isCompact_Icc isCompact_Icc hne hne
  exact ⟨h.1, fun μ ν hs => (h.2 μ ν hs).2⟩

/-- On a short border, both ends together are never noticed with more than the probability
`exp (-a ^ 2)`. -/
theorem bell_add_bell_le {a : ℝ} (ha : 2 * a ^ 2 ≤ 1) (w : ℝ) :
    1 / 2 * bell (a - w) + 1 / 2 * bell (-a - w) ≤ bell a := by
  have h₁ : 1 / 2 * bell (a - w) + 1 / 2 * bell (-a - w) =
      bell a * (Real.exp (-w ^ 2) * Real.cosh (2 * a * w)) := by
    rw [Real.cosh_eq, bell, bell, bell, show -(a - w) ^ 2 = -a ^ 2 + (-w ^ 2 + 2 * a * w) by ring,
      show -(-a - w) ^ 2 = -a ^ 2 + (-w ^ 2 + -(2 * a * w)) by ring]
    simp only [Real.exp_add]
    ring
  rw [h₁]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  calc Real.exp (-w ^ 2) * Real.cosh (2 * a * w)
      ≤ Real.exp (-w ^ 2) * Real.exp ((2 * a * w) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
    _ = Real.exp (-((1 - 2 * a ^ 2) * w ^ 2)) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sq_nonneg w)))

/-- **A short border.** Let `2 * a ^ 2 ≤ 1`. Then it is optimal for the sensor to be in the middle,
and for the intruder to use both ends with the same probability. The intruder is noticed with the
probability `exp (-a ^ 2)`. -/
theorem isSaddlePoint_short {a : ℝ} (ha₀ : 0 ≤ a) (ha : 2 * a ^ 2 ≤ 1)
    {μ ν : ProbabilityMeasure (Icc (-a) a)}
    (hμ : (μ : Measure (Icc (-a) a)) =
      (1 / 2 : ENNReal) • Measure.dirac ⟨a, by constructor <;> linarith⟩ +
        (1 / 2 : ENNReal) • Measure.dirac ⟨-a, by constructor <;> linarith⟩)
    (hν : (ν : Measure (Icc (-a) a)) = Measure.dirac ⟨0, by constructor <;> linarith⟩) :
    (game a).measureExtension.IsSaddlePoint μ ν ∧
      (game a).measureExtension.cost μ ν = Real.exp (-a ^ 2) := by
  have hc : Continuous bell := by unfold bell; fun_prop
  have hG : Continuous (Function.uncurry (game a).cost) := by
    simp only [Function.uncurry_def, game, difference]
    fun_prop
  refine (isSaddlePoint_measureExtension_iff (C := 1) hG.measurable fun u w => ?_).2
    ⟨fun w => ?_, fun u => ?_⟩
  · simp only [game, difference, bell]
    rw [Real.abs_exp]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  · have hw : Continuous fun u => (game a).cost u w :=
      hG.comp (by fun_prop : Continuous fun u => (u, w))
    have hi (x) : Integrable (fun u => (game a).cost u w) (Measure.dirac x) :=
      integrable_dirac' hw.stronglyMeasurable eNorm_lt_top
    rw [hμ, integral_add_measure ((hi _).smul_measure (by simp)) ((hi _).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    refine le_of_eq_of_le ?_ (bell_add_bell_le ha w)
    simp [game, difference]
  · rw [hν, integral_dirac]
    simp only [game, difference, bell, sub_zero]
    exact Real.exp_le_exp.2 (neg_le_neg (sq_le_sq' u.2.1 u.2.2))

/-- On a short border, the value of the game is `exp (-a ^ 2)`. -/
theorem exists_isSaddlePoint_short {a : ℝ} (ha₀ : 0 ≤ a) (ha : 2 * a ^ 2 ≤ 1) :
    ∃ μ ν, (game a).measureExtension.IsSaddlePoint μ ν ∧
      (game a).measureExtension.cost μ ν = Real.exp (-a ^ 2) := by
  have key (x y : Icc (-a) a) : ∃ μ : ProbabilityMeasure (Icc (-a) a), (μ : Measure (Icc (-a) a)) =
      (1 / 2 : ENNReal) • Measure.dirac x + (1 / 2 : ENNReal) • Measure.dirac y :=
    ⟨⟨_, ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩, rfl⟩
  obtain ⟨μ, hμ⟩ := key ⟨a, by constructor <;> linarith⟩ ⟨-a, by constructor <;> linarith⟩
  exact ⟨μ, ⟨.dirac ⟨0, by constructor <;> linarith⟩, inferInstance⟩,
    isSaddlePoint_short ha₀ ha hμ rfl⟩

end

end GameTheoryLib.Examples.SensorAndIntruder
