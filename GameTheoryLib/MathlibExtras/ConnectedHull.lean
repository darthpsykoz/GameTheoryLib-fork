module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Mixtures of points in a connected set

In dimension `n`, each point of a convex hull is a mixture of `n + 1` points of the set
(Carathéodory). If the set is connected, then `n` points are enough. This is a theorem of Fenchel
and Bunt.

For the proof, write the point `x` as a mixture of `n + 1` points `z i` with the weights `w i`, and
compare the barycentric coordinates of each point `y` of the set with these weights. If the largest
ratio is attained for two coordinates, then `y` can replace two of the points. Otherwise the index
with the largest ratio cuts the set into open parts.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {x : E} {n : ℕ}

/-- Number the points of a mixture, with some weights equal to zero. -/
private theorem exists_fin_of_card_le {ι : Type*} [Fintype ι] {z : ι → E} {w : ι → ℝ}
    (hz : ∀ i, z i ∈ K) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hcard : Fintype.card ι ≤ n) :
    ∃ (f : Fin n → E) (p : Fin n → ℝ), (∀ i, f i ∈ K) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • f i = ∑ i, w i • z i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (by simpa using hcard)
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw₁
  have hinv (i : ι) : Function.invFun e (e i) = i := Function.leftInverse_invFun e.injective i
  refine ⟨fun j => z (Function.invFun e j), Function.extend e w 0, fun j => hz _, fun j => ?_, ?_,
    ?_⟩
  · by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hw i
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply]
  · rw [← hw₁]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
    · exact Function.extend_apply' _ _ _ hj
    · exact (e.injective.extend_apply _ _ _).symm
  · refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]
    · simp only [e.injective.extend_apply, hinv]

private theorem sum_ne_eq {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] {i : ι}
    (g : ι → F) (hg : g i = 0) : ∑ k : {k // k ≠ i}, g k = ∑ k, g k :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun k hk => by
      have : k = i := by simpa using hk
      rw [this, hg]) fun _ => rfl

private theorem sum_update {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] {j : ι}
    (g : ι → F) (a : F) (hg : g j = 0) : ∑ k, Function.update g j a k = ∑ k, g k + a := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), add_comm, Finset.sdiff_singleton_eq_erase,
    Finset.sum_erase _ hg]

/-- A point with the weight zero is not needed. -/
private theorem exists_fin_of_eq_zero {ι : Type*} [Fintype ι] {z : ι → E} {w : ι → ℝ}
    (hz : ∀ i, z i ∈ K) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hcard : Fintype.card ι ≤ n + 1) {i : ι} (hi : w i = 0) :
    ∃ (f : Fin n → E) (p : Fin n → ℝ), (∀ i, f i ∈ K) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • f i = ∑ i, w i • z i := by
  classical
  have hw' : ∑ k : {k // k ≠ i}, w k = 1 := (sum_ne_eq w hi).trans hw₁
  obtain ⟨f, p, hf, hp, hp₁, h⟩ := exists_fin_of_card_le (n := n)
    (z := fun k : {k // k ≠ i} => z k) (w := fun k => w k) (fun k => hz k) (fun k => hw k) hw' (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega)
  exact ⟨f, p, hf, hp, hp₁, h.trans (sum_ne_eq (fun k => w k • z k) (by simp only [hi, zero_smul]))⟩

/-- **The theorem of Fenchel and Bunt.** Let `K` be a connected set in dimension at most `n`, with
`n > 0`. Then each point in the convex hull of `K` is a mixture of `n` points of `K`. -/
theorem exists_fin_of_isPreconnected [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (hK : IsPreconnected K)
    (hx : x ∈ convexHull ℝ K) (hn : 0 < n) (hd : finrank ℝ E ≤ n) :
    ∃ (f : Fin n → E) (p : Fin n → ℝ), (∀ i, f i ∈ K) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • f i = x := by
  classical
  obtain ⟨ι, _, z, w, hz, hind, hw, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  replace hz (i : ι) : z i ∈ K := hz ⟨i, rfl⟩
  have hle : Fintype.card ι ≤ finrank ℝ E + 1 :=
    hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  rcases le_or_gt (Fintype.card ι) n with hcard | hcard
  · exact exists_fin_of_card_le hz (fun i => (hw i).le) hw₁ hcard
  let b : AffineBasis ι ℝ E := ⟨z, hind,
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by omega)⟩
  have hbz (i : ι) : b i = z i := rfl
  let r (i : ι) (y : E) : ℝ := b.coord i y / w i
  have hr (i : ι) : Continuous (r i) := by
    have : Continuous (b.coord i) := by
      rw [(b.coord i).decomp]
      exact (b.coord i).linear.continuous_of_finiteDimensional.add continuous_const
    exact this.div_const _
  -- If two ratios are both the largest, then `y` replaces two points.
  by_cases htie : ∃ y ∈ K, ∃ i j, i ≠ j ∧ r i y = r j y ∧ ∀ k, r k y ≤ r i y
  · obtain ⟨y, hy, i, j, hij, heq, hmax⟩ := htie
    have hb (k : ι) : b.coord k y = r k y * w k := (div_mul_cancel₀ _ (hw k).ne').symm
    have hM : 1 ≤ r i y := by
      calc 1 = ∑ k, r k y * w k := by simp only [← hb, b.sum_coord_apply_eq_one]
        _ ≤ ∑ k, r i y * w k := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (hmax k) (hw k).le
        _ = r i y := by rw [← Finset.mul_sum, hw₁, mul_one]
    have hM₀ : 0 < r i y := one_pos.trans_le hM
    let c (k : ι) : ℝ := w k - b.coord k y / r i y
    have hc (k : ι) : 0 ≤ c k := by
      rw [sub_nonneg, div_le_iff₀ hM₀, hb, mul_comm (w k)]
      exact mul_le_mul_of_nonneg_right (hmax k) (hw k).le
    have hci : c i = 0 := by simp only [c, hb i]; field_simp; ring
    have hcj : c j = 0 := by simp only [c, hb j, ← heq]; field_simp; ring
    have hsum : ∑ k, Function.update c j (1 / r i y) k = 1 := by
      rw [sum_update c _ hcj]
      simp only [c, Finset.sum_sub_distrib, hw₁, div_eq_mul_inv, ← Finset.sum_mul,
        b.sum_coord_apply_eq_one]
      ring
    have hx' : ∑ k, Function.update c j (1 / r i y) k • Function.update z j y k =
        ∑ k, w k • z k := by
      have : (fun k => Function.update c j (1 / r i y) k • Function.update z j y k) =
          Function.update (fun k => c k • z k) j ((1 / r i y) • y) := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp
        · simp [Function.update_of_ne hk]
      rw [this, sum_update _ _ (by simp only [hcj, zero_smul])]
      have hy' : ∑ k, b.coord k y • z k = y := b.linear_combination_coord_eq_self y
      simp only [c, sub_smul, Finset.sum_sub_distrib, div_eq_inv_mul, mul_smul, ← Finset.smul_sum,
        hy', mul_one]
      exact sub_add_cancel _ _
    rw [← hx']
    refine exists_fin_of_eq_zero (i := i) (fun k => ?_) (fun k => ?_) hsum (by omega) ?_
    · by_cases hk : k = j
      · subst hk
        simpa using hy
      · simpa [Function.update_of_ne hk] using hz k
    · by_cases hk : k = j
      · subst hk
        simpa using hM₀.le
      · simpa [Function.update_of_ne hk] using hc k
    · rw [Function.update_of_ne hij, hci]
  -- Otherwise the largest ratio cuts `K` into two open parts.
  · exfalso
    push Not at htie
    obtain ⟨i₀, i₁, h01⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
    have hopen (i : ι) : IsOpen {y | ∀ k, k ≠ i → r k y < r i y} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (hr k) (hr i)
    have hself (i : ι) : ∀ k, k ≠ i → r k (z i) < r i (z i) := fun k hk => by
      simp only [r, ← hbz, b.coord_apply_ne hk, b.coord_apply_eq, zero_div]
      exact one_div_pos.2 (hw i)
    obtain ⟨y, -, h₀, i, hi, h₁⟩ := hK {y | ∀ k, k ≠ i₀ → r k y < r i₀ y}
      {y | ∃ i, i ≠ i₀ ∧ ∀ k, k ≠ i → r k y < r i y} (hopen i₀)
      (by
        have : {y | ∃ i, i ≠ i₀ ∧ ∀ k, k ≠ i → r k y < r i y} =
            ⋃ i, ⋃ _ : i ≠ i₀, {y | ∀ k, k ≠ i → r k y < r i y} := by
          ext
          simp
        rw [this]
        exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hopen i)
      (fun y hy => by
        have : Nonempty ι := ⟨i₀⟩
        obtain ⟨i, hi⟩ := Finite.exists_max (r · y)
        have hlt (k : ι) (hk : k ≠ i) : r k y < r i y := by
          refine (hi k).lt_of_ne fun h => ?_
          obtain ⟨l, hl⟩ := htie y hy i k hk.symm h.symm
          exact hl.not_ge (hi l)
        by_cases h : i = i₀
        · subst h
          exact .inl hlt
        · exact .inr ⟨i, h, hlt⟩)
      ⟨z i₀, hz i₀, hself i₀⟩ ⟨z i₁, hz i₁, i₁, h01.symm, hself i₁⟩
    exact (h₀ i hi).not_gt (h₁ i₀ hi.symm)

end

end GameTheoryLib.MathlibExtras
