module

public import GameTheoryLib.Coalitional.SmallPlayers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Many transmitters, and many owners

**Transmitters.** Many transmitters send to one receiver. The whole power is `P`, and transmitter
`i` has the share `w i` of it. A group with the share `x` of the power can reach the rate
`log (1 + P * x)` together, if the others are silent. How much of the whole rate is due to one
transmitter? If all shares are small, then the Shapley value is about `w i * log (1 + P)`
(`shapleyValue_rate`). So the rate is shared in proportion to the powers.

**Owners.** The output of a firm is `x ^ 2 * y`, for the amount `x` of labor and the amount `y` of
land. Each of many owners has a little labor or land. By the diagonal formula, two thirds of the
output go to labor, and one third goes to land (`shapleyValue_output`).

Reference: Neyman, *Values of games with infinitely many players*, in: *Handbook of Game Theory* 3
(2002), ch. 56, §2, for the theorem. The examples are our own.
-/

namespace GameTheoryLib.Examples.ManyTransmitters

public section

open CoalitionalGame

/-! ### Transmitters -/

/-- The rate of a group with the share `x` of the power. -/
@[expose] noncomputable def rate (P x : ℝ) : ℝ := Real.log (1 + P * x)

theorem rate_zero (P : ℝ) : rate P 0 = 0 := by simp [rate]

/-- **The rate is shared in proportion to the powers**, if all transmitters are small. -/
theorem shapleyValue_rate {P : ℝ} (hP : 0 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {N : Type*} [Fintype N] [DecidableEq N] (w : N → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ i, w i ≤ δ) → ∀ i,
        |(resourceGame (ι := Unit) (fun x => rate P (x ())) (rate_zero P)
          fun i _ => w i).shapleyValue i - w i * Real.log (1 + P)| ≤ ε * w i := by
  have hpos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + P * x := by
    have := mul_nonneg hP hx.1
    linarith
  have h := exists_forall_abs_shapleyValue_sub_mul_le (f := rate P)
    (f' := fun x => P / (1 + P * x)) (rate_zero P) (fun x hx => ?_) ?_ hε
  · simpa [rate] using h
  · have h₁ : HasDerivAt (fun x => 1 + P * x) P x := by
      simpa using ((hasDerivAt_id x).const_mul P).const_add 1
    exact (h₁.log (hpos hx).ne').hasDerivWithinAt
  · exact continuousOn_const.div (by fun_prop) fun x hx => (hpos hx).ne'

/-! ### Owners of labor and land -/

/-- The output for `x 0` units of labor and `x 1` units of land. -/
@[expose] def output (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 * x 1

theorem output_zero : output 0 = 0 := by simp [output]

/-- The derivative of the output. -/
@[expose] noncomputable def outputDeriv (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (2 * x 0 * x 1) • ContinuousLinearMap.proj 0 + (x 0 ^ 2) • ContinuousLinearMap.proj 1

private theorem hasFDerivAt_output (x : Fin 2 → ℝ) : HasFDerivAt output (outputDeriv x) x := by
  have h₀ : HasFDerivAt (fun x : Fin 2 → ℝ => x 0)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have h₁ : HasFDerivAt (fun x : Fin 2 → ℝ => x 1)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  refine ((h₀.pow 2).mul h₁).congr_fderiv ?_
  ext v
  simp [outputDeriv]
  ring

private theorem continuous_outputDeriv : Continuous outputDeriv := by
  unfold outputDeriv
  fun_prop

/-- The diagonal formula gives two thirds of the output to labor and one third to land. -/
theorem diagonalValue_output (a : Fin 2 → ℝ) :
    diagonalValue outputDeriv a = 2 / 3 * a 0 + 1 / 3 * a 1 := by
  have h (t : ℝ) : outputDeriv (fun _ => t) a = (2 * a 0 + a 1) * t ^ 2 := by
    simp [outputDeriv]
    ring
  simp only [diagonalValue, h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- **Two thirds for labor, one third for land.** If all owners are small, then the Shapley value of
each owner is close to this. -/
theorem shapleyValue_output {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {N : Type*} [Fintype N] [DecidableEq N] (w : N → Fin 2 → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ i k, w i k ≤ δ) → ∀ i,
        |(resourceGame output output_zero w).shapleyValue i -
          (2 / 3 * w i 0 + 1 / 3 * w i 1)| ≤ ε * ‖w i‖ := by
  simpa only [diagonalValue_output] using exists_forall_abs_shapleyValue_sub_le output_zero
    (fun x _ => (hasFDerivAt_output x).hasFDerivWithinAt) continuous_outputDeriv.continuousOn hε

end

end GameTheoryLib.Examples.ManyTransmitters
