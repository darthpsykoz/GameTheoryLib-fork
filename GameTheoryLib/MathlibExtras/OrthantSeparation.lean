module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation from the vectors with small coordinates

Let each point in the convex hull of a set have a coordinate that is at least `-C`. Then there are
nonnegative weights `p` with sum one, such that the weighted sum `p ⬝ᵥ v` is at least `-C` for each
point `v` of the set (`exists_weights_of_convexHull`). In economics, the weights are prices.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Finset

/-- **Separation from an orthant.** If each point in the convex hull of `X` has a coordinate that is
at least `-C`, then some weights `p ≥ 0` with sum one satisfy `-C ≤ p ⬝ᵥ v` for all `v ∈ X`. -/
theorem exists_weights_of_convexHull {L : Type*} [Fintype L] {X : Set (L → ℝ)} (hX : X.Nonempty)
    {C : ℝ} (h : ∀ v ∈ convexHull ℝ X, ∃ l, -C ≤ v l) :
    ∃ p : L → ℝ, 0 ≤ p ∧ ∑ l, p l = 1 ∧ ∀ v ∈ X, -C ≤ p ⬝ᵥ v := by
  classical
  obtain ⟨v₀, hv₀⟩ := hX
  let Q : Set (L → ℝ) := {e | ∀ l, e l < -C}
  have hQ : IsOpen Q := by
    have : Q = ⋂ l, {e | e l < -C} := by ext e; simp [Q]
    rw [this]
    exact isOpen_iInter_of_finite fun l => isOpen_lt (continuous_apply l) continuous_const
  have hQ' : Convex ℝ Q := by
    have : Q = ⋂ l, {e | e l < -C} := by ext e; simp [Q]
    rw [this]
    exact convex_iInter fun l => convex_halfSpace_lt (LinearMap.proj (R := ℝ) l).isLinear _
  obtain ⟨f, u, hfQ, hf⟩ := geometric_hahn_banach_open hQ' hQ
    (convex_convexHull ℝ X) (Set.disjoint_left.2 fun v hvQ hv => by
      obtain ⟨l, hl⟩ := h v hv
      exact absurd (hvQ l) (not_lt.2 hl))
  have hfx (x : L → ℝ) : f x = (fun l => f (Pi.single l 1)) ⬝ᵥ x := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
    exact sum_congr rfl fun l _ => mul_comm _ _
  let q : L → ℝ := fun l => f (Pi.single l 1)
  have hq₀ : 0 ≤ q := fun l => by
    -- Otherwise, take a very large negative amount of this good.
    by_contra! hneg
    change q l < 0 at hneg
    let t : ℝ := (|f (fun _ => -C - 1)| + |f v₀|) / -q l
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have h₁ := hfQ ((fun _ => -C - 1) - t • Pi.single l 1) fun k => by
      have : 0 ≤ t * (Pi.single l 1 : L → ℝ) k := mul_nonneg ht (by
        rw [Pi.single_apply]; split_ifs <;> norm_num)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [map_sub, map_smul, smul_eq_mul] at h₁
    change _ - t * q l < u at h₁
    have h₂ : t * q l = -(|f (fun _ => -C - 1)| + |f v₀|) := by
      simp only [t]
      rw [div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hneg.ne]
    linarith [neg_abs_le (f fun _ => -C - 1), le_abs_self (f v₀),
      hf v₀ (subset_convexHull ℝ _ hv₀)]
  have hq₁ : 0 < ∑ l, q l := by
    refine (sum_nonneg fun l _ => hq₀ l).lt_of_ne fun h => ?_
    have h₁ : q = 0 := by
      ext l
      exact (sum_eq_zero_iff_of_nonneg fun l _ => hq₀ l).1 h.symm l (mem_univ l)
    have h₂ := hfQ (fun _ => -C - 1) fun _ => by linarith
    have h₃ := hf v₀ (subset_convexHull ℝ _ hv₀)
    rw [hfx] at h₂ h₃
    change q ⬝ᵥ _ < u at h₂
    change u ≤ q ⬝ᵥ _ at h₃
    rw [h₁, zero_dotProduct] at h₂ h₃
    linarith
  refine ⟨(∑ l, q l)⁻¹ • q, smul_nonneg (inv_nonneg.2 hq₁.le) hq₀, ?_, fun v hv => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hq₁.ne'
  · have h₁ := hf v (subset_convexHull ℝ _ hv)
    have h₂ : -C * ∑ l, q l ≤ u := by
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      have h₃ := hfQ (fun _ => -C - δ / (∑ l, q l) / 2) fun _ => by
        have : 0 < δ / (∑ l, q l) / 2 := by positivity
        linarith
      rw [hfx, dotProduct, ← sum_mul] at h₃
      have h₄ : (∑ l, q l) * (-C - δ / (∑ l, q l) / 2) = -C * ∑ l, q l - δ / 2 := by
        field_simp
      change (∑ l, q l) * _ < u at h₃
      linarith
    rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hq₁]
    rw [hfx] at h₁
    exact h₂.trans h₁

end

end GameTheoryLib.MathlibExtras
