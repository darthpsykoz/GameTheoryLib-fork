module

public import GameTheoryLib.Dynamic.Differential.LQExistence

import GameTheoryLib.Dynamic.Differential.Trajectory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A tug of war

Two players push a point on a line for one unit of time. The first wants the point to end near the
origin, and the second wants it to end far away. Effort is costly, and it costs the second player
twice as much. At time `t` and position `x`, the value is `2 x² / (3 - t)`. From `x₀`, both players
push with constant strength, and the first pushes twice as hard.

The same game is linear-quadratic, with `γ² = 2` and the Riccati solution `2 / (3 - t)`.
-/

namespace GameTheoryLib.Examples.TugOfWar

public section

open Set DifferentialGame

/-- The velocity is the sum of the two efforts. -/
@[expose] noncomputable def game : DifferentialGame ℝ (ℝ × ℝ) ℝ where
  horizon := 1
  dynamics _ _ a := a.1 + a.2
  runningCost _ _ a := a.1 ^ 2 - 2 * a.2 ^ 2
  terminalCost x := x ^ 2

/-- The value of the game at each time and position. -/
@[expose] noncomputable def value (z : ℝ × ℝ) : ℝ := 2 * z.2 ^ 2 / (3 - z.1)

private theorem fderiv_value {t : ℝ} (ht : t < 1) (x v : ℝ) :
    DifferentiableAt ℝ value (t, x) ∧
      fderiv ℝ value (t, x) (1, v) = 2 * x ^ 2 / (3 - t) ^ 2 + 4 * x * v / (3 - t) := by
  have hne : 3 - t ≠ 0 := by linarith
  have h₁ : HasFDerivAt (fun z : ℝ × ℝ => 2 * z.2 ^ 2)
      ((4 * x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) := by
    refine ((hasFDerivAt_snd.pow 2).const_mul 2).congr_fderiv ?_
    ext
    · simp
    · simp
      ring
  have h₂ : HasFDerivAt (fun z : ℝ × ℝ => (3 - z.1)⁻¹)
      (((3 - t) ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, x) := by
    have h : HasDerivAt (fun r : ℝ => (3 - r)⁻¹) (((3 - t) ^ 2)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_sub 3).fun_inv hne
    exact h.comp_hasFDerivAt (t, x) (f := Prod.fst) hasFDerivAt_fst
  have h : HasFDerivAt value _ (t, x) := h₁.fun_mul h₂
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp
  field_simp

/-- The first player pushes against the position, and the second away from the origin. -/
theorem solvesIsaacs : game.SolvesIsaacs value (fun t x => -(2 * x / (3 - t)))
    (fun t x => x / (3 - t)) := by
  have hrate {t : ℝ} (ht : t ∈ Ioo 0 game.horizon) (x u w : ℝ) :
      game.costRate value t x (u, w) =
        (u + 2 * x / (3 - t)) ^ 2 - 2 * (w - x / (3 - t)) ^ 2 := by
    have hne : 3 - t ≠ 0 := by linarith [show t < 1 from ht.2]
    rw [costRate, (fderiv_value ht.2 x _).2]
    simp only [game]
    field_simp
    ring
  refine ⟨⟨?_, fun t ht x => (fderiv_value ht.2 x 0).1⟩, fun y => ?_, fun t ht x u w => ?_,
    fun t ht x => ?_⟩
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    linarith [show z.1 ≤ 1 from hz.1.2]
  · simp only [value, game]
    ring
  · change game.costRate value t x (_, w) ≤ game.costRate value t x (u, _)
    rw [hrate ht, hrate ht]
    simp only [neg_add_cancel, sub_self]
    nlinarith [sq_nonneg (u + 2 * x / (3 - t)), sq_nonneg (w - x / (3 - t))]
  · change game.costRate value t x (_, _) = 0
    rw [hrate ht]
    simp

/-- Both rules together have a play from each time and position. -/
theorem exists_isPlay {s : ℝ} (hs : s ∈ Icc 0 game.horizon) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, x s = x₀ ∧ game.IsPlay s x fun t => (-(2 * x t / (3 - t)), x t / (3 - t)) := by
  have hne {t : ℝ} (ht : t ≤ 1) : 3 - t ≠ 0 := by linarith
  refine DifferentialGame.exists_isPlay (K := 1)
    (p := fun t x => (-(2 * x / (3 - t)), x / (3 - t))) hs.2 (fun t ht => ?_) (fun x => ?_) ?_ x₀
  · have h : 2 ≤ 3 - t := by linarith [show t ≤ 1 from ht.2]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e : game.dynamics t x (-(2 * x / (3 - t)), x / (3 - t)) -
        game.dynamics t y (-(2 * y / (3 - t)), y / (3 - t)) = -((x - y) / (3 - t)) := by
      simp only [game]
      ring
    rw [Real.dist_eq, e, abs_neg, abs_div, abs_of_pos (by linarith : 0 < 3 - t), NNReal.coe_one,
      one_mul, Real.dist_eq]
    exact div_le_self (abs_nonneg _) (by linarith)
  · have h (t : ℝ) (ht : t ∈ Icc s game.horizon) := hne ht.2
    simp only [game]
    fun_prop (disch := assumption)
  · have h (z : ℝ × ℝ) (hz : z ∈ Icc s game.horizon ×ˢ univ) := hne hz.1.2
    simp only [game]
    fun_prop (disch := assumption)

/-- The two rules are a feedback saddle. -/
theorem isFeedbackSaddle : game.IsFeedbackSaddle (fun t x => -(2 * x / (3 - t)))
    fun t x => x / (3 - t) :=
  solvesIsaacs.isFeedbackSaddle fun _ => exists_isPlay

/-- From `x₀`, the point moves in a straight line, and two thirds of the distance remain. -/
theorem isPlay (x₀ : ℝ) : game.IsPlay 0 (fun t => x₀ * (3 - t) / 3)
    fun t => (-(2 * (x₀ * (3 - t) / 3) / (3 - t)), x₀ * (3 - t) / 3 / (3 - t)) := by
  have hne {t : ℝ} (ht : t ≤ 1) : 3 - t ≠ 0 := by linarith
  refine ⟨by fun_prop, fun t ht => ?_, ?_⟩
  · have h := (((hasDerivAt_id t).const_sub 3).const_mul x₀).div_const 3
    refine (h.congr_deriv ?_).hasDerivWithinAt
    have := hne (show t < 1 from ht.2).le
    simp only [game]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    simp only [game]
    have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hne ht.2
    fun_prop (disch := assumption)

/-- If both players play well, then the cost from `x₀` is two thirds of `x₀²`. -/
theorem cost_eq (x₀ : ℝ) : game.cost 0 (fun t => x₀ * (3 - t) / 3)
    (fun t => (-(2 * (x₀ * (3 - t) / 3) / (3 - t)), x₀ * (3 - t) / 3 / (3 - t))) =
      2 / 3 * x₀ ^ 2 := by
  refine (solvesIsaacs.cost_eq ⟨le_rfl, zero_le_one⟩ (isPlay x₀)).trans ?_
  simp only [value]
  ring

/-- No other actions of the second player give a higher cost against the rule of the first. -/
theorem cost_le {x w : ℝ → ℝ} (h : game.IsPlay 0 x fun t => (-(2 * x t / (3 - t)), w t)) :
    game.cost 0 x (fun t => (-(2 * x t / (3 - t)), w t)) ≤ 2 / 3 * x 0 ^ 2 := by
  refine (solvesIsaacs.cost_le ⟨le_rfl, zero_le_one⟩ h).trans_eq ?_
  simp only [value]
  ring

/-- The same game as a linear-quadratic game with one coordinate for each player. -/
@[expose] noncomputable def linearQuadratic : ZeroSumDifferentialLQGame Unit Unit Unit where
  horizon := 1
  A _ := 0
  B _ := 1
  D _ := 1
  Q _ := 0
  R _ := 1
  finalQ := 1

/-- All coefficients are constant. -/
theorem hasContinuousCoefficients : linearQuadratic.HasContinuousCoefficients := by
  constructor <;> exact continuousOn_const

/-- The Riccati equation is `p' = p² / 2` with `p 1 = 1`, and its solution is `2 / (3 - t)`. -/
theorem isRiccatiSolution : linearQuadratic.IsRiccatiSolution (Real.sqrt 2)
    fun t => (2 / (3 - t)) • (1 : Matrix Unit Unit ℝ) where
  continuousOn _ _ := by
    have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 3 - t ≠ 0 := by linarith [ht.2]
    simp only [linearQuadratic, Matrix.smul_apply, smul_eq_mul]
    fun_prop (disch := assumption)
  hasDerivAt t ht _ _ := by
    have hne : 3 - t ≠ 0 := by linarith [show t < 1 from ht.2]
    have h := (((hasDerivAt_id t).const_sub 3).fun_inv hne).const_mul 2
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, div_eq_mul_inv]
    refine h.congr_deriv ?_
    simp [linearQuadratic]
    field_simp
    ring
  final := by
    norm_num [linearQuadratic]
  isSymm _ _ := Matrix.isSymm_one.smul _

end

end GameTheoryLib.Examples.TugOfWar
