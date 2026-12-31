module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.MathlibExtras.KakutaniFan
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balanced covers of a simplex

The theorem of Knaster, Kuratowski, Mazurkiewicz and Shapley: a simplex is covered by closed sets
`C S`, one for each nonempty set `S` of vertices. Each point lies in a set `C S` such that `S`
contains only vertices with a positive weight. Then some point lies in all sets `C S` of a balanced
collection. With only one vertex in each set `S`, this is the theorem of Knaster, Kuratowski and
Mazurkiewicz.

The proof uses Kakutani's theorem on a larger simplex, whose coordinates can be negative down to
`-1`. A point `y` there belongs to the set of `S` if its projection does and no coordinate in `S` is
negative. One player chooses weights for the sets that contain `y`. This gives each vertex a share.
Another player moves `y` away from the vertices with a large share. In a fixed point, all shares are
equal, because a vertex with a positive share has `0 ≤ y i`, and one could still move away from it.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Finset

variable {N : Type*} [Fintype N]

/-- What the vertex `i` gets if each set shares its weight equally. -/
private noncomputable def share [DecidableEq N] (l : Finset N → ℝ) (i : N) : ℝ :=
  ∑ S with i ∈ S, l S / #S

private theorem sum_share [DecidableEq N] {l : Finset N → ℝ} (h : l ∅ = 0) :
    ∑ i, share l i = ∑ S, l S := by
  simp only [share, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [h]
  · have := hS.card_pos
    field_simp

/-- Points with the coordinate sum one and coordinates of at least `a`. -/
private def slice (ι : Type*) [Fintype ι] (a : ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, a ≤ y i) ∧ ∑ i, y i = 1}

private theorem convex_slice (ι : Type*) [Fintype ι] (a : ℝ) : Convex ℝ (slice ι a) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun i => ?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left (hx.1 i) hs
    have h₂ := mul_le_mul_of_nonneg_left (hy.1 i) ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
      _ ≤ _ := add_le_add h₁ h₂
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2,
      mul_one, hst]

private theorem isClosed_slice (ι : Type*) [Fintype ι] (a : ℝ) : IsClosed (slice ι a) := by
  have h : IsClosed {y : ι → ℝ | ∀ i, a ≤ y i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact h.inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const)

private theorem isCompact_slice (ι : Type*) [Fintype ι] (a : ℝ) : IsCompact (slice ι a) := by
  classical
  refine (isCompact_Icc (a := fun _ : ι => a)
    (b := fun i => 1 - ∑ _k ∈ univ.erase i, a)).of_isClosed_subset (isClosed_slice ι a)
    fun y hy => ⟨hy.1, fun i => ?_⟩
  have h := sum_le_sum fun k (_ : k ∈ univ.erase i) => hy.1 k
  have h' := (add_sum_erase univ y (mem_univ i)).trans hy.2
  linarith

/-- **The theorem of Knaster, Kuratowski, Mazurkiewicz and Shapley.** Each point `x` of the simplex
lies in some closed set `C S` such that the coordinates of `x` in `S` are positive. Then there are a
point `x` and nonnegative weights of the sets `S` such that each `i` is in sets with the total
weight one, and `x ∈ C S` for each `S` with a positive weight.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 5.3. -/
theorem exists_balanced_mem_of_cover [Nonempty N] [DecidableEq N] {C : Finset N → Set (N → ℝ)}
    (hC : ∀ S, IsClosed (C S)) (hcover : ∀ x : N → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      ∃ S : Finset N, S.Nonempty ∧ (∀ i ∈ S, 0 < x i) ∧ x ∈ C S) :
    ∃ x : N → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ w : Finset N → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ i, ∑ S with i ∈ S, w S = 1) ∧ ∀ S, w S ≠ 0 → S.Nonempty ∧ x ∈ C S := by
  -- The larger simplex, and its projection to the simplex.
  let D : Set (N → ℝ) := slice N (-1)
  let r (y : N → ℝ) (i : N) : ℝ := max (y i) 0 / ∑ k, max (y k) 0
  have hrpos {y : N → ℝ} (hy : y ∈ D) : 0 < ∑ k, max (y k) 0 :=
    one_pos.trans_le (hy.2.symm.trans_le (sum_le_sum fun k _ => le_max_left _ _))
  have hr₀ (y : N → ℝ) (i : N) : 0 ≤ r y i :=
    div_nonneg (le_max_right _ _) (sum_nonneg fun k _ => le_max_right _ _)
  have hr₁ {y : N → ℝ} (hy : y ∈ D) : ∑ i, r y i = 1 := by
    rw [← sum_div, div_self (hrpos hy).ne']
  have hrcont : ContinuousOn r D := by
    refine continuousOn_pi.2 fun i => ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
    exact (hrpos hy).ne'
  -- The sets on the larger simplex.
  let E (S : Finset N) : Set (N → ℝ) :=
    {y | y ∈ D ∧ r y ∈ C S ∧ S.Nonempty ∧ ∀ i ∈ S, 0 ≤ y i}
  have hE (S : Finset N) : IsClosed (E S) := by
    have h₁ := hrcont.preimage_isClosed_of_isClosed (isClosed_slice N (-1)) (hC S)
    have h₂ : IsClosed {y : N → ℝ | S.Nonempty ∧ ∀ i ∈ S, 0 ≤ y i} := by
      have h : IsClosed {_y : N → ℝ | S.Nonempty} := isClosed_const
      have h' : IsClosed {y : N → ℝ | ∀ i ∈ S, 0 ≤ y i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_apply i)
      exact h.inter h'
    convert h₁.inter h₂ using 1
    ext y
    exact and_assoc.symm
  have hEcover {y : N → ℝ} (hy : y ∈ D) : ∃ S, y ∈ E S := by
    obtain ⟨S, hS, hpos, hmem⟩ := hcover (r y) (hr₀ y) (hr₁ hy)
    refine ⟨S, hy, hmem, hS, fun i hi => le_of_not_gt fun h => ?_⟩
    have := hpos i hi
    simp [r, max_eq_right h.le] at this
  -- One player moves away from large shares, and the other one chooses weights.
  let Φ (p : (N → ℝ) × (Finset N → ℝ)) : Set ((N → ℝ) × (Finset N → ℝ)) :=
    {q | (q.1 ∈ D ∧ ∀ v ∈ D, ∑ i, q.1 i * share p.2 i ≤ ∑ i, v i * share p.2 i) ∧
      q.2 ∈ slice (Finset N) 0 ∧ ∀ S, q.2 S = 0 ∨ p.1 ∈ E S}
  have hshare (i : N) : Continuous fun l : Finset N → ℝ => share l i := by
    unfold share
    fun_prop
  have hDne : (Pi.single (Classical.arbitrary N) 1 : N → ℝ) ∈ D := by
    refine ⟨fun i => ?_, by simp⟩
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hLne (S : Finset N) : (Pi.single S 1 : Finset N → ℝ) ∈ slice (Finset N) 0 := by
    refine ⟨fun i => ?_, by simp⟩
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  obtain ⟨⟨y, l⟩, ⟨hy, hl'⟩, ⟨-, hmin⟩, hl, hlE⟩ := exists_mem_of_isClosed_graph
    (C := D ×ˢ slice (Finset N) 0) (Φ := Φ) ⟨(_, _), hDne, hLne ∅⟩
    ((isCompact_slice N _).prod (isCompact_slice _ _))
    ((convex_slice N _).prod (convex_slice _ _)) (fun p _ q hq => ⟨hq.1.1, hq.2.1⟩)
    (fun p hp => by
      have hcont : Continuous fun v : N → ℝ => ∑ i, v i * share p.2 i := by fun_prop
      obtain ⟨v, hv, hvmin⟩ := (isCompact_slice N (-1)).exists_isMinOn ⟨_, hDne⟩ hcont.continuousOn
      obtain ⟨S, hS⟩ := hEcover hp.1
      refine ⟨(v, Pi.single S 1), ⟨hv, fun u hu => hvmin hu⟩, hLne S, fun T => ?_⟩
      rcases eq_or_ne T S with rfl | hT
      exacts [.inr hS, .inl (Pi.single_eq_of_ne hT _)])
    (fun p _ q hq q' hq' s t hs ht hst => by
      refine ⟨⟨convex_slice N _ hq.1.1 hq'.1.1 hs ht hst, fun v hv => ?_⟩,
        convex_slice _ _ hq.2.1 hq'.2.1 hs ht hst, fun S => ?_⟩
      · have h₁ := mul_le_mul_of_nonneg_left (hq.1.2 v hv) hs
        have h₂ := mul_le_mul_of_nonneg_left (hq'.1.2 v hv) ht
        have h₃ : ∑ i, (s • q + t • q').1 i * share p.2 i =
            s * ∑ i, q.1 i * share p.2 i + t * ∑ i, q'.1 i * share p.2 i := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [h₃]
        calc _ ≤ _ := add_le_add h₁ h₂
          _ = _ := by rw [← add_mul, hst, one_mul]
      · rcases hq.2.2 S with h | h
        · rcases hq'.2.2 S with h' | h'
          · left
            simp [h, h']
          · exact .inr h'
        · exact .inr h)
    (by
      have h₁ : IsClosed {p : ((N → ℝ) × (Finset N → ℝ)) × ((N → ℝ) × (Finset N → ℝ)) |
          ∀ v ∈ D, ∑ i, p.2.1 i * share p.1.2 i ≤ ∑ i, v i * share p.1.2 i} := by
        simp only [Set.ofPred_forall]
        refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le ?_ ?_ <;> fun_prop
      have h₂ : IsClosed {p : ((N → ℝ) × (Finset N → ℝ)) × ((N → ℝ) × (Finset N → ℝ)) |
          ∀ S, p.2.2 S = 0 ∨ p.1.1 ∈ E S} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun S => (isClosed_eq (by fun_prop) continuous_const).union
          ((hE S).preimage (by fun_prop))
      have h₃ := ((isClosed_slice N (-1)).prod (isClosed_slice (Finset N) 0)).preimage
        (continuous_fst (X := (N → ℝ) × (Finset N → ℝ)) (Y := (N → ℝ) × (Finset N → ℝ)))
      have h₄ := (isClosed_slice N (-1)).preimage
        (f := fun p : ((N → ℝ) × (Finset N → ℝ)) × ((N → ℝ) × (Finset N → ℝ)) => p.2.1)
        (by fun_prop)
      have h₅ := (isClosed_slice (Finset N) 0).preimage
        (f := fun p : ((N → ℝ) × (Finset N → ℝ)) × ((N → ℝ) × (Finset N → ℝ)) => p.2.2)
        (by fun_prop)
      exact h₃.inter ((h₄.inter h₁).inter (h₅.inter h₂)))
  -- A vertex with a positive share has the smallest share.
  have hl₀ : l ∅ = 0 := (hlE ∅).resolve_right fun h => not_nonempty_empty h.2.2.1
  have hsum : ∑ i, share l i = 1 := (sum_share hl₀).trans hl.2
  have hsmall {i : N} (hi : 0 < share l i) (k : N) : share l i ≤ share l k := by
    obtain ⟨S, hS, hlS⟩ : ∃ S : Finset N, i ∈ S ∧ l S ≠ 0 := by
      by_contra! h
      refine hi.ne' (sum_eq_zero fun S hS => ?_)
      rw [h S (mem_filter.1 hS).2, zero_div]
    have hyi : 0 ≤ y i := ((hlE S).resolve_left hlS).2.2.2 i hS
    rcases eq_or_ne k i with rfl | hki
    · exact le_rfl
    have h := hmin (y + Pi.single k 1 - Pi.single i 1) ⟨fun j => ?_, by
      simp [sum_add_distrib, hy.2]⟩
    · simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
        Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h
      linarith
    · have hj := hy.1 j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
      split_ifs with h₁ h₂ h₂
      · exact absurd (h₁.symm.trans h₂) hki
      · linarith
      · rw [h₂]
        linarith
      · linarith
  obtain ⟨i, hi⟩ : ∃ i, 0 < share l i := by
    by_contra! h
    linarith [sum_nonpos fun i (_ : i ∈ univ) => h i]
  have hconst (k : N) : share l k = share l i :=
    (hsmall (hi.trans_le (hsmall hi k)) i).antisymm (hsmall hi k)
  have hcard : Fintype.card N * share l i = 1 := by
    rw [← hsum, sum_congr rfl fun k _ => hconst k, sum_const, card_univ, nsmul_eq_mul]
  refine ⟨r y, hr₀ y, hr₁ hy, fun S => Fintype.card N * (l S / #S), fun S => ?_, fun k => ?_,
    fun S hS => ?_⟩
  · have := hl.1 S
    positivity
  · rw [← mul_sum]
    exact (congrArg _ (hconst k)).trans hcard
  · have hlS : l S ≠ 0 := fun h => hS (by simp [h])
    have h := (hlE S).resolve_left hlS
    exact ⟨h.2.2.1, h.2.1⟩

end

end GameTheoryLib.MathlibExtras
