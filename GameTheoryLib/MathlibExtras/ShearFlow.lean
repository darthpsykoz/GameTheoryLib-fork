module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Motions that cannot shrink volume

Let the point `x` in `ℝⁿ` move with the velocity `v x`. Let `v` be bounded and Lipschitz, and
suppose that the speed of each coordinate does not depend on this coordinate itself. Then the motion
cannot carry a set into a compact set with a smaller volume (`volume_le_of_forall_mem`).

This is a case of a theorem of Liouville: a motion preserves volume if the divergence of its
velocity is zero. The usual proof needs the derivative of the present state in the start. Here we
use a simpler argument. In a short time `h`, move one coordinate after the other, each by `h` times
its speed. Each of these moves is a shear, and it preserves volume. After many short steps, the
points are close to the points of the true motion.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι] {v : (ι → ℝ) → ι → ℝ} {K M : ℝ≥0}

/-- Moving one coordinate by a distance that does not depend on it preserves volume. -/
private theorem measurePreserving_shear [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (i : ι) (hi : ∀ x r, f (Function.update x i r) = f x) :
    MeasurePreserving fun x : ι → ℝ => Function.update x i (x i + f x) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ≠ i)
  have he : MeasurePreserving e := volume_preserving_piEquivPiSubtypeProd _ _
  let g (a : {j // j ≠ i} → ℝ) (_ : {j // ¬ j ≠ i}) : ℝ := f (e.symm (a, 0))
  have hg : Measurable g := Measurable.of_eval fun _ =>
    hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hs : MeasurePreserving fun p : ({j // j ≠ i} → ℝ) × ({j // ¬ j ≠ i} → ℝ) =>
      (p.1, p.2 + g p.1) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun a b => b + g a) (measurable_snd.add (hg.comp measurable_fst))
        (ae_of_all _ fun a => map_add_right_eq_self volume (g a))
  have h := (he.symm e).comp (hs.comp he)
  convert h using 1
  funext x
  refine e.injective ?_
  simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  have hfx : f (e.symm ((e x).1, 0)) = f x := by
    rw [← hi x 0]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact Function.update_of_ne j.2 _ _
  · obtain ⟨j, hj⟩ := j
    obtain rfl := not_not.1 hj
    change Function.update x j (x j + f x) j = x j + f (e.symm ((e x).1, 0))
    rw [Function.update_self, hfx]

variable (hv : LipschitzWith K v) (hM : ∀ x, ‖v x‖ ≤ M)
  (hown : ∀ x y i, (∀ j ≠ i, x j = y j) → v x i = v y i)

include hv hM hown

/-- One short step: a map that preserves volume and is close to moving along `v` for the time
`h`. -/
private theorem exists_step {h : ℝ} (hh : 0 ≤ h) : ∃ φ : (ι → ℝ) → ι → ℝ, MeasurePreserving φ ∧
    ∀ x, ‖φ x - x - h • v x‖ ≤ K * M * h ^ 2 := by
  classical
  have key (s : Finset ι) : ∃ φ : (ι → ℝ) → ι → ℝ, MeasurePreserving φ ∧ ∀ x,
      (∀ i ∉ s, φ x i = x i) ∧ ∀ i ∈ s, |φ x i - x i| ≤ h * M ∧
        |φ x i - x i - h * v x i| ≤ K * M * h ^ 2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, .id _, fun x => ⟨fun _ _ => rfl, by simp⟩⟩
    | insert i s hi ih =>
      obtain ⟨φ, hφ, hx⟩ := ih
      refine ⟨_, (measurePreserving_shear (f := fun x => h * v x i)
        (measurable_const.mul ((measurable_pi_apply i).comp hv.continuous.measurable)) i
          fun x r => by rw [hown _ x i fun j hj => Function.update_of_ne hj _ _]).comp hφ,
            fun x => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
      · rw [Finset.mem_insert, not_or] at hj
        rw [Function.comp_apply, Function.update_of_ne hj.1, (hx x).1 j hj.2]
      · rw [Finset.mem_insert] at hj
        by_cases hji : j = i
        · subst hji
          have hdist : ‖φ x - x‖ ≤ h * M := by
            refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
            by_cases hk : k ∈ s
            · exact ((hx x).2 k hk).1
            · rw [Pi.sub_apply, (hx x).1 k hk, sub_self, norm_zero]
              positivity
          rw [Function.comp_apply, Function.update_self, (hx x).1 j hi, add_sub_cancel_left]
          constructor
          · rw [abs_mul, abs_of_nonneg hh]
            exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (v (φ x)) j).trans (hM _)) hh
          · rw [← mul_sub, abs_mul, abs_of_nonneg hh]
            have h₁ : |v (φ x) j - v x j| ≤ K * (h * M) := by
              refine (norm_le_pi_norm (v (φ x) - v x) j).trans ?_
              rw [← dist_eq_norm]
              exact (hv.dist_le_mul _ _).trans
                (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm]) K.coe_nonneg)
            exact (mul_le_mul_of_nonneg_left h₁ hh).trans_eq (by ring)
        · rw [Function.comp_apply, Function.update_of_ne hji]
          exact (hx x).2 j (hj.resolve_left hji)
  obtain ⟨φ, hφ, hx⟩ := key Finset.univ
  exact ⟨φ, hφ, fun x => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    ((hx x).2 i (Finset.mem_univ i)).2⟩

omit hown in
/-- In a short time `h`, the true motion is close to moving with the velocity at the start. -/
private theorem norm_step_le {y : ℝ → ι → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (v (y t)) (Ici 0) t) {t h : ℝ} (ht : 0 ≤ t)
    (hh : 0 ≤ h) : ‖y (t + h) - y t - h • v (y t)‖ ≤ K * M * h ^ 2 := by
  have hmem {s : ℝ} (hs : s ∈ Icc t (t + h)) : 0 ≤ s := ht.trans hs.1
  have h₁ (s : ℝ) (hs : s ∈ Icc t (t + h)) : ‖y s - y t‖ ≤ M * (s - t) := by
    have := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hy s (hmem hs)).mono fun r hr => hmem hr) (fun s _ => hM (y s))
        (left_mem_Icc.2 (le_add_of_nonneg_right hh)) hs
    rwa [Real.norm_of_nonneg (sub_nonneg.2 hs.1)] at this
  have h₂ := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => y s - s • v (y t)) (f' := fun s => v (y s) - v (y t)) (C := K * (M * h))
    (fun s hs => ((hy s (hmem hs)).mono fun r hr => hmem hr).sub
      (((hasDerivAt_id s).smul_const (v (y t))).hasDerivWithinAt.congr_deriv (one_smul ℝ _)))
    (fun s hs => by
      rw [← dist_eq_norm]
      refine (hv.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      rw [dist_eq_norm]
      exact (h₁ s hs).trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) M.coe_nonneg))
    (left_mem_Icc.2 (le_add_of_nonneg_right hh)) (right_mem_Icc.2 (le_add_of_nonneg_right hh))
  rw [add_sub_cancel_left, Real.norm_of_nonneg hh] at h₂
  refine (le_of_eq ?_).trans (h₂.trans_eq (by ring))
  congr 1
  rw [add_smul]
  abel

/-- For each time `T`, there are maps that preserve volume and are as close as we like to the motion
until the time `T`, for all starts at once. -/
theorem exists_measurePreserving_norm_sub_le {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (ι → ℝ) → ι → ℝ, MeasurePreserving φ ∧ ∀ y : ℝ → ι → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt y (v (y t)) (Ici 0) t) → ‖φ (y 0) - y T‖ ≤ ε := by
  let c : ℝ := 2 * (K * M) * T ^ 2 * Real.exp (K * T)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / ε))
  have hn₀ : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  let h : ℝ := T / n
  have hh : 0 ≤ h := div_nonneg hT hn₀.le
  obtain ⟨φ, hφ, hφ'⟩ := exists_step hv hM hown hh
  let q : ℝ := 1 + K * h
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  let b : ℝ := 2 * (K * M * h ^ 2)
  have hb : 0 ≤ b := by positivity
  have key (y : ℝ → ι → ℝ) (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (v (y t)) (Ici 0) t) (k : ℕ) :
      ‖φ^[k] (y 0) - y (k * h)‖ ≤ b * k * q ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_one_mul]
      set x := φ^[k] (y 0)
      have h₁ := hφ' x
      have h₂ := norm_step_le hv hM hy (t := k * h) (by positivity) hh
      have h₃ : ‖h • v x - h • v (y (k * h))‖ ≤ h * (K * ‖x - y (k * h)‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh, ← dist_eq_norm, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hv.dist_le_mul _ _) hh
      have h₄ : φ x - y (k * h + h) = (φ x - x - h • v x) -
          (y (k * h + h) - y (k * h) - h • v (y (k * h))) + (x - y (k * h)) +
            (h • v x - h • v (y (k * h))) := by abel
      have h₅ : ‖φ x - y (k * h + h)‖ ≤ b + q * ‖x - y (k * h)‖ := by
        rw [h₄]
        refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) h₃).trans ?_)
        simp only [b, q]
        linarith
      have h₆ : b ≤ b * q ^ (k + 1) := le_mul_of_one_le_right hb (one_le_pow₀ hq)
      calc _ ≤ b * q ^ (k + 1) + q * (b * k * q ^ k) :=
            h₅.trans (add_le_add h₆ (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hq)))
        _ = _ := by ring
  refine ⟨φ^[n], hφ.iterate n, fun y hy => ?_⟩
  have h₁ := key y hy n
  rw [mul_div_cancel₀ T hn₀.ne'] at h₁
  have h₂ : q ^ n ≤ Real.exp (K * T) := by
    calc q ^ n ≤ Real.exp (K * h) ^ n :=
          pow_le_pow_left₀ (zero_le_one.trans hq) (by linarith [Real.add_one_le_exp (K * h)]) n
      _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp only [h]
          field_simp
  calc _ ≤ b * n * Real.exp (K * T) :=
        h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = c / n := by
        simp only [b, c, h]
        field_simp
    _ ≤ ε := by
        rw [div_le_iff₀ hn₀, ← div_le_iff₀' hε]
        exact ((le_max_right _ _).trans_lt hn).le

/-- **The motion cannot shrink volume.** Let each point of `B` be the start of a path that is in the
compact set `C` at the time `T`. Then the volume of `B` is at most the volume of `C`. -/
theorem volume_le_of_forall_mem {T : ℝ} (hT : 0 ≤ T) {B C : Set (ι → ℝ)} (hC : IsCompact C)
    (h : ∀ x ∈ B, ∃ y : ℝ → ι → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt y (v (y t)) (Ici 0) t) ∧
      y 0 = x ∧ y T ∈ C) : volume B ≤ volume C := by
  refine ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact (μ := volume) hC).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun δ hδ => ?_)
  obtain ⟨φ, hφ, hy⟩ := exists_measurePreserving_norm_sub_le hv hM hown hT hδ
  rw [← hφ.measure_preimage Metric.isClosed_cthickening.measurableSet.nullMeasurableSet]
  refine measure_mono fun x hx => ?_
  obtain ⟨y, hy', rfl, hyT⟩ := h x hx
  exact Metric.mem_cthickening_of_dist_le _ (y T) δ C hyT ((dist_eq_norm _ _).trans_le (hy y hy'))

end

end GameTheoryLib.MathlibExtras
