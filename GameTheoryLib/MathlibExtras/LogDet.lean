module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Matrix.Order

/-!
# The logarithm of the determinant

The rate of a link with several antennas is the logarithm of a determinant. On the positive definite
matrices, this function is strictly concave. Its slope at `A` in the direction `B` is the trace of
`A⁻¹ * B`.

The second part is an inequality for traces. Two sequences of positive definite matrices start from
the same matrix and only grow. Then the steps and the differences of the inverses have a nonnegative
product in the trace, and it is only zero if all steps are the same. This is what a receiver needs
that decodes its users one after the other.
-/

namespace GameTheoryLib.MathlibExtras

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The logarithm of the determinant. It is meant for positive definite matrices, whose determinants
are positive. -/
noncomputable def logDet (A : Matrix n n 𝕜) : ℝ := Real.log (re A.det)

omit [DecidableEq n] in
/-- The trace of a product of positive semidefinite matrices is not negative. -/
theorem re_trace_mul_nonneg {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ re (A * B).trace := by
  classical
  open scoped MatrixOrder in
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hy, star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
  exact (RCLike.nonneg_iff.mp (hB.mul_mul_conjTranspose_same y).trace_nonneg).1

/-- Inversion reverses the order of positive definite matrices. -/
theorem posSemidef_inv_sub_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef hAB
  have hAu := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hBu := (isUnit_iff_isUnit_det B).1 hB.isUnit
  have h₁ : A⁻¹ - B⁻¹ = (A⁻¹ - B⁻¹)ᴴ * A * (A⁻¹ - B⁻¹) + B⁻¹ᴴ * (B - A) * B⁻¹ := by
    rw [conjTranspose_sub, hA.inv.1.eq, hB.inv.1.eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul A hAu, nonsing_inv_mul B hBu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv A hAu, Matrix.mul_one]
    abel
  rw [h₁]
  exact (hA.posSemidef.conjTranspose_mul_mul_same _).add (hAB.conjTranspose_mul_mul_same _)

/-- The logarithm of the determinant is at most the trace minus the size, and equality only holds
for the identity. -/
theorem logDet_le_trace_sub_card {A : Matrix n n 𝕜} (hA : A.PosDef) :
    logDet A ≤ re A.trace - Fintype.card n ∧ (logDet A = re A.trace - Fintype.card n → A = 1) := by
  have hpos := hA.eigenvalues_pos
  have h₁ : logDet A = ∑ i, Real.log (hA.1.eigenvalues i) := by
    rw [logDet, hA.1.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re,
      Real.log_prod fun i _ => (hpos i).ne']
  have h₂ : re A.trace - Fintype.card n = ∑ i, (hA.1.eigenvalues i - 1) := by
    rw [hA.1.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]
    simp
  rw [h₁, h₂]
  have hle (i : n) := Real.log_le_sub_one_of_pos (hpos i)
  refine ⟨Finset.sum_le_sum fun i _ => hle i, fun h => ?_⟩
  have h₃ : hA.1.eigenvalues = fun _ => 1 := funext fun i => by
    by_contra h₀
    exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 h i (Finset.mem_univ i)).not_lt
      (Real.log_lt_sub_one_of_pos (hpos i) h₀)
  rw [hA.1.spectral_theorem, h₃]
  have h₄ : (RCLike.ofReal ∘ fun _ : n => (1 : ℝ) : n → 𝕜) = fun _ => 1 := by
    funext
    simp
  rw [h₄, diagonal_one, map_one]

/-- **The tangent of the logarithm of the determinant.** The gain from `A` to `B` is at most the
trace of `A⁻¹ * (B - A)`, and equality only holds for `A = B`. -/
theorem logDet_sub_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    logDet B - logDet A ≤ re (A⁻¹ * (B - A)).trace ∧
      (logDet B - logDet A = re (A⁻¹ * (B - A)).trace → A = B) := by
  open scoped MatrixOrder in
  obtain ⟨y, hy, hAy⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hA.isStrictlyPositive
  rw [star_eq_conjTranspose] at hAy
  have hyd : IsUnit y.det := (isUnit_iff_isUnit_det y).1 hy
  have hyd' : IsUnit yᴴ.det := by rw [det_conjTranspose]; exact hyd.star
  set z := y⁻¹ with hz
  have hzy : z * y = 1 := nonsing_inv_mul y hyd
  have hyz : y * z = 1 := mul_nonsing_inv y hyd
  have hzy' : yᴴ * zᴴ = 1 := by rw [← conjTranspose_mul, hzy, conjTranspose_one]
  have hyz' : zᴴ * yᴴ = 1 := by rw [← conjTranspose_mul, hyz, conjTranspose_one]
  have hAi : A⁻¹ = z * zᴴ := by
    refine inv_eq_left_inv ?_
    rw [hAy, Matrix.mul_assoc, ← Matrix.mul_assoc zᴴ, hyz', Matrix.one_mul, hzy]
  have hM : (zᴴ * B * z).PosDef := hB.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det z).2 (by
      rw [hz, det_nonsing_inv]; exact hyd.ringInverse)))
  have hBM : B = yᴴ * (zᴴ * B * z) * y := by
    rw [Matrix.mul_assoc zᴴ, ← Matrix.mul_assoc yᴴ, hzy', Matrix.one_mul, Matrix.mul_assoc, hzy,
      Matrix.mul_one]
  have hdet : B.det = A.det * (zᴴ * B * z).det := by
    conv_lhs => rw [hBM]
    rw [hAy, det_mul, det_mul, det_mul yᴴ]
    ring
  have hlog : logDet B = logDet A + logDet (zᴴ * B * z) := by
    have h₁ := RCLike.pos_iff.1 hA.det_pos
    have h₂ := RCLike.pos_iff.1 hM.det_pos
    rw [logDet, logDet, logDet, hdet, RCLike.mul_re, h₁.2, zero_mul, sub_zero,
      Real.log_mul h₁.1.ne' h₂.1.ne']
  have htr : re (A⁻¹ * (B - A)).trace = re (zᴴ * B * z).trace - Fintype.card n := by
    rw [Matrix.mul_sub, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA.isUnit), hAi,
      Matrix.mul_assoc, trace_sub, trace_mul_comm, trace_one, map_sub]
    simp
  have h := logDet_le_trace_sub_card hM
  rw [hlog, htr, add_sub_cancel_left]
  refine ⟨h.1, fun he => ?_⟩
  rw [hBM, h.2 he, Matrix.mul_one, hAy]

/-- **The logarithm of the determinant is strictly concave** on the positive definite matrices.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §3.1.5, for real matrices and without
strictness. -/
theorem strictConcaveOn_logDet :
    StrictConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} logDet := by
  have hmem {x y : Matrix n n 𝕜} (hx : x.PosDef) (hy : y.PosDef) {a b : ℝ} (ha : 0 < a)
      (hb : 0 < b) : (a • x + b • y).PosDef := (hx.smul ha).add (hy.smul hb)
  refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x hx y hy hxy a b ha hb hab => ?_⟩
  · rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    exact hmem hx hy ha hb
  set z := a • x + b • y with hz
  have hzp : z.PosDef := hmem hx hy ha hb
  have h₁ := logDet_sub_le hzp hx
  have h₂ := logDet_sub_le hzp hy
  have hzx : z - x = b • (y - x) := by
    rw [hz, smul_sub]
    nth_rw 2 [← one_smul ℝ x]
    rw [← hab, add_smul]
    abel
  have hne : z ≠ x := fun h => hxy (by
    rw [h, sub_self] at hzx
    exact (sub_eq_zero.1 ((smul_eq_zero.1 hzx.symm).resolve_left hb.ne')).symm)
  have h₃ := lt_of_le_of_ne h₁.1 fun h => hne (h₁.2 h)
  have h₄ : a * re (z⁻¹ * (x - z)).trace + b * re (z⁻¹ * (y - z)).trace = 0 := by
    have h₅ : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← hz, ← add_smul, hab, one_smul, sub_self]
    rw [← RCLike.smul_re, ← RCLike.smul_re, ← map_add, ← trace_smul, ← trace_smul, ← trace_add,
      ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add, h₅, Matrix.mul_zero, trace_zero,
      map_zero]
  have h₆ := mul_lt_mul_of_pos_left h₃ ha
  have h₇ := mul_le_mul_of_nonneg_left h₂.1 hb.le
  simp only [smul_eq_mul]
  have h₈ : (a + b) * logDet z = logDet z := by rw [hab, one_mul]
  linarith

/-! ### Growth and slope -/

@[simp] theorem logDet_one : logDet (1 : Matrix n n 𝕜) = 0 := by simp [logDet]

/-- The logarithm of the determinant grows with the matrix, and strictly if the matrix changes. -/
theorem logDet_le_logDet {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    logDet A ≤ logDet B ∧ (logDet A = logDet B → A = B) := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef hAB
  have h₁ := logDet_sub_le hB hA
  have h₂ := re_trace_mul_nonneg hB.inv.posSemidef hAB
  have h₃ : re (B⁻¹ * (A - B)).trace = -re (B⁻¹ * (B - A)).trace := by
    rw [← neg_sub B A, Matrix.mul_neg, trace_neg, map_neg]
  rw [h₃] at h₁
  exact ⟨by linarith, fun h => (h₁.2 (by linarith)).symm⟩

/-- If `X` is at least the identity, then `X⁻¹` does not increase the trace of a positive
semidefinite matrix. -/
theorem re_trace_inv_mul_le {X P : Matrix n n 𝕜} (hX : (X - 1).PosSemidef) (hP : P.PosSemidef) :
    re (X⁻¹ * P).trace ≤ re P.trace := by
  have h := re_trace_mul_nonneg (posSemidef_inv_sub_inv PosDef.one hX) hP
  rw [inv_one, Matrix.sub_mul, Matrix.one_mul, trace_sub, map_sub] at h
  linarith

/-- If `X` is at least the identity, then the slope in the direction `P - Q` is at most the sum of
the traces. -/
theorem abs_re_trace_inv_mul_sub_le {X P Q : Matrix n n 𝕜} (hX : (X - 1).PosSemidef)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    |re (X⁻¹ * (P - Q)).trace| ≤ re P.trace + re Q.trace := by
  have hXp : X.PosDef := by simpa using PosDef.one.add_posSemidef hX
  have h₁ := re_trace_mul_nonneg hXp.inv.posSemidef hP
  have h₂ := re_trace_mul_nonneg hXp.inv.posSemidef hQ
  have h₃ := re_trace_inv_mul_le hX hP
  have h₄ := re_trace_inv_mul_le hX hQ
  rw [Matrix.mul_sub, trace_sub, map_sub, abs_le]
  constructor <;> linarith

/-- For a matrix that is at least the identity, the logarithm of the determinant is at least zero
and at most the trace of the difference to the identity. -/
theorem logDet_mem_Icc {X : Matrix n n 𝕜} (hX : (X - 1).PosSemidef) :
    logDet X ∈ Set.Icc 0 (re (X - 1).trace) := by
  have hXp : X.PosDef := by simpa using PosDef.one.add_posSemidef hX
  have h₁ := (logDet_le_logDet PosDef.one hX).1
  have h₂ := (logDet_sub_le PosDef.one hXp).1
  rw [logDet_one] at h₁
  rw [logDet_one, sub_zero, inv_one, Matrix.one_mul] at h₂
  exact ⟨h₁, h₂⟩

/-- Along a segment of positive definite matrices, the change is between the slopes at both ends. -/
private theorem slope_mem {X A : Matrix n n 𝕜} (hX : X.PosDef) {t : ℝ} (ht : 0 < t)
    (hA : (X + t • A).PosDef) : t⁻¹ * (logDet (X + t • A) - logDet X) ∈
      Set.Icc (re ((X + t • A)⁻¹ * A).trace) (re (X⁻¹ * A).trace) := by
  have h₁ := (logDet_sub_le hX hA).1
  have h₂ := (logDet_sub_le hA hX).1
  rw [add_sub_cancel_left, Matrix.mul_smul, trace_smul, RCLike.smul_re] at h₁
  rw [sub_add_cancel_left, Matrix.mul_neg, Matrix.mul_smul, trace_neg, trace_smul, map_neg,
    RCLike.smul_re] at h₂
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ ht]
    linarith
  · rw [inv_mul_eq_div, div_le_iff₀ ht]
    linarith

omit [Fintype n] [DecidableEq n] in
private theorem posDef_segment [Finite n] {X A : Matrix n n 𝕜} (hX : X.PosDef) (hA : (X + A).PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (X + t • A).PosDef := by
  classical
  have := Fintype.ofFinite n
  have h := (strictConcaveOn_logDet (𝕜 := 𝕜) (n := n)).1 hX hA (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)
  have h₁ : (1 - t) • X + t • (X + A) = X + t • A := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  rwa [h₁] at h

/-- **The slope of the logarithm of the determinant** at `X` in the direction `A` is the trace of
`X⁻¹ * A`. -/
theorem tendsto_slope_logDet {X A : Matrix n n 𝕜} (hX : X.PosDef) (hA : (X + A).PosDef) :
    Tendsto (fun t : ℝ => t⁻¹ * (logDet (X + t • A) - logDet X)) (𝓝[>] 0)
      (𝓝 (re (X⁻¹ * A).trace)) := by
  have h₁ : Tendsto (fun t : ℝ => X + t • A) (𝓝[>] 0) (𝓝 X) := by
    have h : Continuous fun t : ℝ => X + t • A := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun t : ℝ => (X + t • A)⁻¹) (𝓝[>] 0) (𝓝 X⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (((continuous_id.matrix_det.tendsto X).comp h₁).inv₀ hX.det_pos.ne').smul
      ((continuous_id.matrix_adjugate.tendsto X).comp h₁)
  have h₃ : Continuous fun Y : Matrix n n 𝕜 => re (Y * A).trace :=
    RCLike.continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((h₃.tendsto _).comp h₂) tendsto_const_nhds
    ?_ ?_
  all_goals
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    have := slope_mem hX ht.1 (posDef_segment hX hA ⟨ht.1.le, ht.2⟩)
  · exact this.1
  · exact this.2

/-- If the matrices on a segment are at least the identity, then the change is at most the length
times the sum of the traces of the positive and negative parts of the direction. -/
theorem abs_logDet_add_smul_sub_le {X P Q : Matrix n n 𝕜} (hX : (X - 1).PosSemidef) {t : ℝ}
    (ht : 0 < t) (hY : (X + t • (P - Q) - 1).PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    |t⁻¹ * (logDet (X + t • (P - Q)) - logDet X)| ≤ re P.trace + re Q.trace := by
  have hXp : X.PosDef := by simpa using PosDef.one.add_posSemidef hX
  have hYp : (X + t • (P - Q)).PosDef := by simpa using PosDef.one.add_posSemidef hY
  have h := slope_mem hXp ht hYp
  have h₁ := abs_le.1 (abs_re_trace_inv_mul_sub_le hX hP hQ)
  have h₂ := abs_le.1 (abs_re_trace_inv_mul_sub_le hY hP hQ)
  exact abs_le.2 ⟨h₂.1.trans h.1, h.2.trans h₁.2⟩

/-! ### An inequality for traces -/

/-- The square of a matrix `U`, weighted with the inverses of `A` and `B`. -/
noncomputable def invSq (A B U : Matrix n n 𝕜) : ℝ := re (U * A⁻¹ * U * B⁻¹).trace

variable {A A' B B' U V : Matrix n n 𝕜}

omit [DecidableEq n] in
private theorem posSemidef_mid (hA : A.PosSemidef) (hU : U.IsHermitian) :
    (U * A * U).PosSemidef := by
  simpa only [hU.eq] using hA.mul_mul_conjTranspose_same U

/-- The weighted square is not negative. -/
theorem invSq_nonneg (hA : A.PosDef) (hB : B.PosDef) (hU : U.IsHermitian) : 0 ≤ invSq A B U :=
  re_trace_mul_nonneg (posSemidef_mid hA.inv.posSemidef hU) hB.inv.posSemidef

/-- The weighted square is only zero for the zero matrix. -/
theorem eq_zero_of_invSq_eq_zero (hA : A.PosDef) (hB : B.PosDef) (hU : U.IsHermitian)
    (h : invSq A B U = 0) : U = 0 := by
  open scoped MatrixOrder in
  obtain ⟨y, hy, hAy⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hA.inv.isStrictlyPositive
  open scoped MatrixOrder in
  obtain ⟨z, hz, hBz⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hB.inv.isStrictlyPositive
  rw [star_eq_conjTranspose] at hAy hBz
  have h₁ : U * A⁻¹ * U * B⁻¹ = (U * A⁻¹ * U * zᴴ) * z := by rw [hBz, ← Matrix.mul_assoc]
  have h₂ : z * (U * A⁻¹ * U * zᴴ) = (y * U * zᴴ)ᴴ * (y * U * zᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hU.eq, hAy, Matrix.mul_assoc]
  have hp := posSemidef_conjTranspose_mul_self (y * U * zᴴ)
  rw [invSq, h₁, trace_mul_comm, h₂] at h
  have h₃ : ((y * U * zᴴ)ᴴ * (y * U * zᴴ)).trace = 0 :=
    RCLike.ext (by simpa using h) (by simpa using (RCLike.nonneg_iff.1 hp.trace_nonneg).2)
  have h₄ := trace_conjTranspose_mul_self_eq_zero_iff.1 h₃
  have hz' : IsUnit zᴴ := hz.star
  rw [Matrix.mul_assoc] at h₄
  have h₅ := (hy.mul_right_eq_zero).1 h₄
  exact (hz'.mul_left_eq_zero).1 h₅

/-- Larger weights in the denominators give a smaller square. -/
theorem invSq_anti (hA : A.PosDef) (hB : B.PosDef) (hAA : (A' - A).PosSemidef)
    (hBB : (B' - B).PosSemidef) (hU : U.IsHermitian) : invSq A' B' U ≤ invSq A B U := by
  have hB' : B'.PosDef := by simpa using hB.add_posSemidef hBB
  have h₁ := re_trace_mul_nonneg
    (posSemidef_mid (posSemidef_inv_sub_inv hA hAA) hU) hB'.inv.posSemidef
  have h₂ := re_trace_mul_nonneg (posSemidef_mid hA.inv.posSemidef hU)
    (posSemidef_inv_sub_inv hB hBB)
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, map_sub] at h₁ h₂
  simp only [invSq]
  linarith

/-- One step of the inequality. Here `V` is the difference before the step and `A - B` the
difference after it. -/
private theorem step_le (hA : A.PosDef) (hB : B.PosDef) (hV : V.IsHermitian) :
    invSq A B (A - B) - invSq A B V + invSq A B (A - B - V) =
      2 * re ((A - B - V) * (B⁻¹ - A⁻¹)).trace := by
  have hAu := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hBu := (isUnit_iff_isUnit_det B).1 hB.isUnit
  set D := A - B with hD
  have hDh : D.IsHermitian := hA.1.sub hB.1
  have h₁ : B⁻¹ - A⁻¹ = A⁻¹ * D * B⁻¹ := by
    rw [hD, Matrix.mul_sub, nonsing_inv_mul A hAu, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv B hBu, Matrix.mul_one]
  -- The two mixed terms have the same real part.
  have h₂ : re (V * A⁻¹ * D * B⁻¹).trace = re (D * A⁻¹ * V * B⁻¹).trace := by
    have h₃ : (V * A⁻¹ * D * B⁻¹)ᴴ = B⁻¹ * (D * A⁻¹ * V) := by
      simp only [conjTranspose_mul, hV.eq, hDh.eq, hA.inv.1.eq, hB.inv.1.eq, Matrix.mul_assoc]
    rw [trace_mul_comm (D * A⁻¹ * V), ← h₃, trace_conjTranspose]
    simp
  rw [h₁]
  simp only [invSq, Matrix.mul_sub, Matrix.sub_mul, trace_sub, map_sub, ← Matrix.mul_assoc]
  linarith

/-- **An inequality for traces.** Two sequences of matrices start from the same positive definite
matrix, and all steps are positive semidefinite. Then the sum of the traces of the products of the
differences of the steps and the differences of the inverses is at least half the sum of the
weighted squares of the differences of the steps.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.2.2,
page 221, which refers to Belmega et al. (2010) for a similar inequality. We have not compared the
paper, and the proof is our own. -/
theorem sum_invSq_le_trace {X Y : ℕ → Matrix n n 𝕜} (h₀ : X 0 = Y 0) (hX₀ : (X 0).PosDef)
    (hX : ∀ m, (X (m + 1) - X m).PosSemidef) (hY : ∀ m, (Y (m + 1) - Y m).PosSemidef) (M : ℕ) :
    ∑ m ∈ Finset.range M,
        invSq (X (m + 1)) (Y (m + 1)) (X (m + 1) - X m - (Y (m + 1) - Y m)) ≤
      2 * ∑ m ∈ Finset.range M,
        re ((X (m + 1) - X m - (Y (m + 1) - Y m)) * ((Y (m + 1))⁻¹ - (X (m + 1))⁻¹)).trace := by
  have hXp (m : ℕ) : (X m).PosDef := by
    induction m with
    | zero => exact hX₀
    | succ m ih => simpa using ih.add_posSemidef (hX m)
  have hYp (m : ℕ) : (Y m).PosDef := by
    induction m with
    | zero => exact h₀ ▸ hX₀
    | succ m ih => simpa using ih.add_posSemidef (hY m)
  have hH (m : ℕ) : (X m - Y m).IsHermitian := (hXp m).1.sub (hYp m).1
  suffices h : ∑ m ∈ Finset.range M,
      invSq (X (m + 1)) (Y (m + 1)) (X (m + 1) - X m - (Y (m + 1) - Y m)) +
        invSq (X M) (Y M) (X M - Y M) ≤ 2 * ∑ m ∈ Finset.range M,
          re ((X (m + 1) - X m - (Y (m + 1) - Y m)) * ((Y (m + 1))⁻¹ - (X (m + 1))⁻¹)).trace from
    le_trans (le_add_of_nonneg_right (invSq_nonneg (hXp M) (hYp M) (hH M))) h
  induction M with
  | zero => simp [h₀, invSq]
  | succ M ih =>
    have h₁ := step_le (hXp (M + 1)) (hYp (M + 1)) (hH M)
    have h₂ := invSq_anti (hXp M) (hYp M) (hX M) (hY M) (hH M)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    rw [sub_sub_sub_comm (X (M + 1)) (X M)]
    linarith

end

end GameTheoryLib.MathlibExtras
