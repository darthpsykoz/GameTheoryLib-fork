module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supergradients of concave functions

At an inner point of its domain, a concave function lies below an affine function with the same
value there (`exists_supergradient`). The slope is a *supergradient*. In economics, the slopes are
prices.

For a concave function of vectors with nonnegative coordinates, there may be no supergradient at the
boundary, for example for the square root at zero. But there is one if we only compare vectors that
are zero in the same coordinates (`exists_supergradient_of_nonneg`).
-/

namespace GameTheoryLib.MathlibExtras

public section

open Set

variable {L : Type*} [Fintype L] {f : (L → ℝ) → ℝ} {a : L → ℝ}

/-- A concave function has a supergradient at each inner point of its domain. -/
theorem exists_supergradient {s : Set (L → ℝ)} (hf : ConcaveOn ℝ s f) (ha : a ∈ interior s) :
    ∃ p : L → ℝ, ∀ x ∈ s, f x ≤ f a + p ⬝ᵥ (x - a) := by
  classical
  have hf' : ConcaveOn ℝ (interior s) f := hf.subset interior_subset hf.1.interior
  let G : Set ((L → ℝ) × ℝ) := {z | z.1 ∈ interior s ∧ z.2 < f z.1}
  have hG : IsOpen G := by
    have h₁ : ContinuousOn (fun z : (L → ℝ) × ℝ => f z.1 - z.2) (Prod.fst ⁻¹' interior s) :=
      (hf.continuousOn_interior.comp continuousOn_fst fun _ hz => hz).sub continuousOn_snd
    have h₂ := h₁.isOpen_inter_preimage (isOpen_interior.preimage continuous_fst)
      (isOpen_Ioi (a := (0 : ℝ)))
    convert h₂ using 1
    ext z
    simp [G]
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point (x := (a, f a)) hf'.convex_strict_hypograph hG
    fun h => lt_irrefl _ h.2
  -- Split the functional into the part for the vector and the part for the value.
  let q : L → ℝ := fun l => g (Pi.single l 1, 0)
  have hgz (x : L → ℝ) (r : ℝ) : g (x, r) = q ⬝ᵥ x + r * g (0, 1) := by
    have h₁ : (x, r) = (LinearMap.inl ℝ (L → ℝ) ℝ) x + r • ((0 : L → ℝ), (1 : ℝ)) := by simp
    have h₂ : g ((LinearMap.inl ℝ (L → ℝ) ℝ) x) = q ⬝ᵥ x := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, q, LinearMap.inl_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h₁, map_add, map_smul, h₂, smul_eq_mul]
  set β := g (0, 1)
  have hβ : 0 < β := by
    have := hg (a, f a - 1) ⟨ha, by simp⟩
    rw [hgz, hgz] at this
    linarith
  have hin (x : L → ℝ) (hx : x ∈ interior s) : β * f x ≤ β * f a + q ⬝ᵥ (a - x) := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hg (x, f x - ε / β) ⟨hx, sub_lt_self _ (by positivity)⟩
    rw [hgz, hgz, sub_mul, div_mul_cancel₀ _ hβ.ne'] at this
    rw [dotProduct_sub]
    linarith
  refine ⟨-β⁻¹ • q, fun x hx => ?_⟩
  -- The middle between `a` and `x` is an inner point.
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • x ∈ interior s :=
    hf.1.combo_interior_self_mem_interior ha hx (by norm_num) (by norm_num) (by norm_num)
  have h₁ : (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f x ≤ f ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • x) :=
    hf.2 (interior_subset ha) hx (by norm_num) (by norm_num) (by norm_num)
  have h₂ := hin _ hmid
  have h₃ : a - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • x) = (1 / 2 : ℝ) • (a - x) := by
    ext l
    simp
    ring
  rw [h₃, dotProduct_smul] at h₂
  have h₄ := mul_le_mul_of_nonneg_left h₁ hβ.le
  simp only [smul_eq_mul] at h₂ h₄
  have h₅ : β * f x ≤ β * f a + q ⬝ᵥ (a - x) := by linarith
  have h₆ : (-β⁻¹ • q) ⬝ᵥ (x - a) = β⁻¹ * q ⬝ᵥ (a - x) := by
    rw [smul_dotProduct, ← neg_sub a x, dotProduct_neg, smul_eq_mul]
    ring
  rw [h₆]
  have h₇ := mul_le_mul_of_nonneg_left h₅ (inv_nonneg.2 hβ.le)
  rwa [mul_add, inv_mul_cancel_left₀ hβ.ne', inv_mul_cancel_left₀ hβ.ne'] at h₇

/-- A concave function of vectors with nonnegative coordinates has a supergradient at each point, if
we only compare it with vectors that are zero in the same coordinates. -/
theorem exists_supergradient_of_nonneg (hf : ConcaveOn ℝ (Ici 0) f) (ha : 0 ≤ a) :
    ∃ p : L → ℝ, ∀ x, 0 ≤ x → (∀ l, a l = 0 → x l = 0) → f x ≤ f a + p ⬝ᵥ (x - a) := by
  classical
  let P := {l // a l ≠ 0}
  -- Fill up the other coordinates with zeros.
  let e : (P → ℝ) →ₗ[ℝ] (L → ℝ) :=
    LinearMap.pi fun l => if h : a l ≠ 0 then LinearMap.proj ⟨l, h⟩ else 0
  have he (z : P → ℝ) (l : L) : e z l = if h : a l ≠ 0 then z ⟨l, h⟩ else 0 := by
    simp only [e, LinearMap.pi_apply]
    split_ifs <;> rfl
  have heq {x : L → ℝ} (hx : ∀ l, a l = 0 → x l = 0) : e (fun l => x l.1) = x := by
    ext l
    rw [he]
    split_ifs with h
    · rfl
    · exact (hx l (not_not.1 h)).symm
  have hf' : ConcaveOn ℝ (Ici (0 : P → ℝ)) (f ∘ e) := by
    refine (hf.comp_linearMap e).subset (fun z hz l => ?_) (convex_Ici _)
    rw [he]
    split_ifs with h
    · exact hz _
    · exact le_rfl
  have ha' : (fun l : P => a l.1) ∈ interior (Ici (0 : P → ℝ)) := by
    rw [mem_interior]
    refine ⟨⋂ l : P, {z | 0 < z l}, fun z hz l => (mem_iInter.1 hz l).le,
      isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_apply l),
      mem_iInter.2 fun l => (ha l.1).lt_of_ne' l.2⟩
  obtain ⟨p, hp⟩ := exists_supergradient hf' ha'
  refine ⟨e p, fun x hx₀ hx => ?_⟩
  have h := hp (fun l => x l.1) fun l => hx₀ l.1
  rw [Function.comp_apply, Function.comp_apply, heq hx, heq fun _ h => h] at h
  refine h.trans_eq (congrArg _ ?_)
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun l hl => ?_) fun l => ?_
  · rw [he, dite_eq_right_iff.2 fun h => absurd ⟨⟨l, h⟩, rfl⟩ hl, zero_mul]
  · rw [he, dite_eq_left l.2]
    rfl

end

end GameTheoryLib.MathlibExtras
