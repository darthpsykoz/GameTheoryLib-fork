module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Products on few places

A positive matrix `h` can agree with a product `x i * y q` on some places. For almost all matrices,
these places cannot support a nonzero matrix whose rows and columns all have the sum zero.

In terms of graphs, the places form a graph between rows and columns, and the result says that this
graph has no cycle. The proof uses no graphs. On a logarithmic scale, the matrices that agree with
a product on a given set of places are in a subspace. If this set supports a nonzero matrix with
zero sums, then the subspace is not the whole space, so it has measure zero. There are only finitely
many sets of places.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory

variable {N Q : Type*} [Fintype N] [Fintype Q]

/-- Let `e` be a matrix whose rows and columns have the sum zero. If `h` is a product at all places
where `e` is not zero, then `e = 0`. -/
@[expose]
def HasFewProducts (h : N → Q → ℝ) : Prop :=
  ∀ (e : N → Q → ℝ) (x : N → ℝ) (y : Q → ℝ), (∀ i, ∑ q, e i q = 0) → (∀ q, ∑ i, e i q = 0) →
    (∀ i, 0 < x i) → (∀ q, 0 < y q) → (∀ i q, e i q ≠ 0 → h i q = x i * y q) → e = 0

/-- The matrices that are orthogonal to `e`. -/
private def orthogonal (e : N → Q → ℝ) : Submodule ℝ (N → Q → ℝ) where
  carrier := {a | ∑ i, ∑ q, a i q * e i q = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at *
    rw [ha, mul_zero]

private theorem orthogonal_ne_top {e : N → Q → ℝ} (he : e ≠ 0) : orthogonal e ≠ ⊤ := by
  intro h
  have h₁ : ∑ i, ∑ q, e i q * e i q = 0 := by
    have : e ∈ orthogonal e := h ▸ Submodule.mem_top
    exact this
  refine he (funext fun i => funext fun q => ?_)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun q _ => mul_self_nonneg (e i q)).1 h₁ i (Finset.mem_univ i)
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
    mul_self_nonneg (e i q)).1 h₂ q (Finset.mem_univ q))

/-- **Almost all matrices agree with products only on few places.** -/
theorem ae_hasFewProducts : ∀ᵐ h : N → Q → ℝ, (∀ i q, 0 < h i q) → HasFewProducts h := by
  classical
  -- For each set of places that supports some matrix with zero sums, choose such a matrix.
  let good (S : Set (N × Q)) (e : N → Q → ℝ) : Prop :=
    e ≠ 0 ∧ (∀ i, ∑ q, e i q = 0) ∧ (∀ q, ∑ i, e i q = 0) ∧ ∀ i q, e i q ≠ 0 → (i, q) ∈ S
  let c (S : Set (N × Q)) : N → Q → ℝ := if h : ∃ e, good S e then h.choose else 0
  let bad : Set (N → Q → ℝ) := ⋃ S ∈ {S | ∃ e, good S e}, (orthogonal (c S) : Set (N → Q → ℝ))
  have hbad : volume bad = 0 := by
    refine (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun S hS => ?_
    refine Measure.addHaar_submodule _ _ (orthogonal_ne_top ?_)
    simp only [c, dite_eq_left (show ∃ e, good S e from hS)]
    exact (show ∃ e, good S e from hS).choose_spec.1
  -- The exponential function maps this null set to a null set.
  have himage : volume ((fun a : N → Q → ℝ => fun i q => Real.exp (a i q)) '' bad) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_ hbad
    exact Differentiable.differentiableOn (by fun_prop)
  filter_upwards [compl_mem_ae_iff.2 himage] with h hh hpos e x y hrow hcol hx hy hprod
  by_contra he
  refine hh ⟨fun i q => Real.log (h i q), ?_, ?_⟩
  · let S : Set (N × Q) := {z | e z.1 z.2 ≠ 0}
    have hS : ∃ e, good S e := ⟨e, he, hrow, hcol, fun i q h => h⟩
    refine Set.mem_biUnion (x := S) hS ?_
    obtain ⟨-, h₁, h₂, h₃⟩ := hS.choose_spec
    have hc : c S = hS.choose := dite_eq_left hS
    change ∑ i, ∑ q, Real.log (h i q) * c S i q = 0
    rw [hc]
    calc _ = ∑ i, ∑ q, (Real.log (x i) * hS.choose i q + Real.log (y q) * hS.choose i q) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
          by_cases h₀ : hS.choose i q = 0
          · simp [h₀]
          · rw [hprod i q (h₃ i q h₀), Real.log_mul (hx i).ne' (hy q).ne', add_mul]
      _ = 0 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, mul_zero, zero_add]
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, h₂, mul_zero, Finset.sum_const_zero]
  · funext i q
    exact Real.exp_log (hpos i q)

end

end GameTheoryLib.MathlibExtras
