module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# A sum rule for concave functions

Let a point of a convex set maximize a sum of concave functions minus a linear function. Then the
linear function is a sum of linear functions, one for each concave function, such that the point
maximizes each difference. This is a version of the sum rule for supergradients, due to Moreau and
Rockafellar. The point can be on the boundary of the set. It is enough that the set has an interior
point.

For the proof, each function gets its own copy of the point. The sum can become larger if the copies
do not agree. A hyperplane gives prices for the differences between the copies.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Finset Topology

variable {N B : Type*} [Fintype N] [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem exists_prices_interior [Nonempty N] {C : Set B} (hC : Convex ℝ C)
    (hC' : (interior C).Nonempty) {b : N → B → ℝ} (hb : ∀ i, ConcaveOn ℝ C (b i))
    (hb' : ∀ i, ContinuousOn (b i) (interior C)) (c : B →L[ℝ] ℝ) {m : ℝ}
    (hm : ∀ y ∈ C, ∑ i, b i y - c y ≤ m) :
    ∃ q : N → B →L[ℝ] ℝ, ∀ z : N → B, (∀ i, z i ∈ interior C) → ∀ y,
      ∑ i, (b i (z i) - q i (z i - y)) - c y ≤ m := by
  classical
  let D : Set ((N → B) × ℝ) := ⋃ y : B, {p | (∀ i, p.1 i + y ∈ interior C) ∧
    p.2 < ∑ i, b i (p.1 i + y) - c y}
  have hD : Convex ℝ D := by
    intro p hp r hr s t hs ht hst
    obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion.1 hp
    obtain ⟨y', hz, hz'⟩ := Set.mem_iUnion.1 hr
    have heq (i : N) : (s • p + t • r).1 i + (s • y + t • y') =
        s • (p.1 i + y) + t • (r.1 i + y') := by
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
      module
    refine Set.mem_iUnion.2 ⟨s • y + t • y', fun i => ?_, ?_⟩
    · rw [heq]
      exact hC.interior (hy i) (hz i) hs ht hst
    · have h₁ : ∑ i, (s * b i (p.1 i + y) + t * b i (r.1 i + y')) ≤
          ∑ i, b i ((s • p + t • r).1 i + (s • y + t • y')) :=
        sum_le_sum fun i _ => by
          rw [heq]
          exact (hb i).2 (interior_subset (hy i)) (interior_subset (hz i)) hs ht hst
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h₁
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, map_add, map_smul] at h₁ ⊢
      rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        linarith
      · have h₂ := mul_lt_mul_of_pos_left hy' hs
        have h₃ := mul_le_mul_of_nonneg_left hz'.le ht
        linarith
  have hDo : IsOpen D := isOpen_iUnion fun y => by
    have hopen : IsOpen {p : (N → B) × ℝ | ∀ i, p.1 i + y ∈ interior C} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_interior.preimage (by fun_prop)
    have hcont : ContinuousOn (fun p : (N → B) × ℝ => ∑ i, b i (p.1 i + y) - c y - p.2)
        {p | ∀ i, p.1 i + y ∈ interior C} := by
      refine ((continuousOn_finsetSum _ fun i _ => ?_).sub continuousOn_const).sub
        continuous_snd.continuousOn
      exact (hb' i).comp (by fun_prop) fun p hp => hp i
    have h := hcont.isOpen_inter_preimage hopen (isOpen_Ioi (a := (0 : ℝ)))
    convert h using 1
    ext p
    simp [sub_pos]
  have hmD : ((0 : N → B), m) ∉ D := fun h => by
    obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion.1 h
    simp only [Pi.zero_apply, zero_add] at hy hy'
    obtain ⟨i⟩ := ‹Nonempty N›
    exact (hm y (interior_subset (hy i))).not_gt hy'
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hD hDo hmD
  set τ := f (0, 1) with hτ_def
  let g (i : N) : B →L[ℝ] ℝ :=
    f.comp ((ContinuousLinearMap.inl ℝ (N → B) ℝ).comp
      (ContinuousLinearMap.single ℝ (fun _ => B) i))
  have hfz (z : N → B) (t : ℝ) : f (z, t) = ∑ i, g i (z i) + t * τ := by
    have h₁ : (z, t) = (z, (0 : ℝ)) + t • ((0 : N → B), (1 : ℝ)) := by simp
    have h₂ : (z, (0 : ℝ)) = ∑ i, ((Pi.single i (z i) : N → B), (0 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact (univ_sum_single z).symm
      · rw [Prod.snd_sum]
        simp
    rw [h₁, map_add, map_smul, h₂, map_sum, smul_eq_mul]
    rfl
  have hin (z : N → B) (hz : ∀ i, z i ∈ interior C) (y : B) (t : ℝ)
      (ht : t < ∑ i, b i (z i) - c y) : ∑ i, g i (z i - y) + t * τ < m * τ := by
    have h := hf (fun i => z i - y, t) (Set.mem_iUnion.2 ⟨y, by simpa using hz, by simpa using ht⟩)
    rw [hfz, hfz] at h
    simpa using h
  have hτ : 0 < τ := by
    obtain ⟨e, he⟩ := hC'
    have h := hin (fun _ => e) (fun _ => he) e (min (∑ i, b i e - c e) m - 1)
      (by linarith [min_le_left (∑ i, b i e - c e) m])
    simp only [sub_self, map_zero, sum_const_zero, zero_add] at h
    by_contra! hτ
    have h₁ : min (∑ i, b i e - c e) m - 1 ≤ m := by linarith [min_le_right (∑ i, b i e - c e) m]
    exact (mul_le_mul_of_nonpos_right h₁ hτ).not_gt h
  refine ⟨fun i => -τ⁻¹ • g i, fun z hz y => ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have h := hin z hz y (∑ i, b i (z i) - c y - ε) (by linarith)
  have h₁ : ∑ i, (b i (z i) - (-τ⁻¹ • g i) (z i - y)) =
      ∑ i, b i (z i) + τ⁻¹ * ∑ i, g i (z i - y) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp
  rw [h₁]
  have h₂ := mul_lt_mul_of_pos_left h (inv_pos.2 hτ)
  have h₃ (a : ℝ) : τ⁻¹ * (a * τ) = a := by field_simp
  rw [mul_add, h₃, h₃] at h₂
  linarith

/-- **The sum rule.** Let `y₀` maximize the sum of the concave functions `b i` minus the linear
function `c` on a convex set with an interior point. Then `c` is a sum of linear functions `q i`
such that `y₀` maximizes each `b i - q i`. -/
theorem exists_sum_eq_and_isMaxOn [Nonempty N] {C : Set B} (hC : Convex ℝ C)
    (hC' : (interior C).Nonempty) {b : N → B → ℝ} (hb : ∀ i, ConcaveOn ℝ C (b i))
    (hb' : ∀ i, ContinuousOn (b i) (interior C)) {c : B →L[ℝ] ℝ} {y₀ : B} (hy₀ : y₀ ∈ C)
    (hmax : IsMaxOn (fun y => ∑ i, b i y - c y) C y₀) :
    ∃ q : N → B →L[ℝ] ℝ, ∑ i, q i = c ∧ ∀ i, IsMaxOn (fun y => b i y - q i y) C y₀ := by
  classical
  obtain ⟨q, hq⟩ := exists_prices_interior hC hC' hb hb' c (m := ∑ i, b i y₀ - c y₀)
    fun y hy => isMaxOn_iff.1 hmax y hy
  -- The inequality is also true for points on the boundary.
  have key (z : N → B) (hz : ∀ i, z i ∈ C) (y : B) :
      ∑ i, (b i (z i) - q i (z i - y)) - c y ≤ ∑ i, b i y₀ - c y₀ := by
    obtain ⟨e, he⟩ := hC'
    let F (z : N → B) : ℝ := ∑ i, (b i (z i) - q i (z i - y)) - c y
    have h (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
        (1 - t) * F z + t * F (fun _ => e) ≤ ∑ i, b i y₀ - c y₀ := by
      have h₁ := hq (fun i => t • e + (1 - t) • z i) (fun i =>
        hC.combo_interior_self_mem_interior he (hz i) ht.1 (sub_nonneg.2 ht.2.le) (by ring)) y
      refine le_trans ?_ h₁
      simp only [F, mul_sub, mul_sum]
      rw [sub_add_sub_comm, ← sum_add_distrib]
      refine sub_le_sub (sum_le_sum fun i _ => ?_) (le_of_eq (by ring))
      have h₂ := (hb i).2 (interior_subset he) (hz i) ht.1.le (sub_nonneg.2 ht.2.le) (by ring)
      simp only [map_sub, map_add, map_smul, smul_eq_mul] at h₂ ⊢
      linarith
    refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun t => (1 - t) * F z + t * F fun _ => e) ?_
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) h)
    have hcont : Continuous fun t : ℝ => (1 - t) * F z + t * F fun _ => e := by fun_prop
    have h₀ := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using h₀
  refine ⟨q, ContinuousLinearMap.ext fun v => ?_, fun i => isMaxOn_iff.2 fun y hy => ?_⟩
  · have h (v : B) : (∑ i, q i) v ≤ c v := by
      have h₁ := key (fun _ => y₀) (fun _ => hy₀) (y₀ + v)
      simp only [sub_add_cancel_left, map_neg, sub_neg_eq_add, sum_add_distrib, map_add] at h₁
      rw [_root_.sum_apply]
      linarith
    have h₁ := h (-v)
    rw [map_neg, map_neg, neg_le_neg_iff] at h₁
    exact (h v).antisymm h₁
  · have h := key (Function.update (fun _ => y₀) i y) (fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rwa [Function.update_of_ne hj]) y₀
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun i => b i y₀) (mem_univ i),
      Function.update_self, sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj), sub_self, map_zero, sub_zero]] at h
    rw [map_sub] at h
    linarith

end

end GameTheoryLib.MathlibExtras
