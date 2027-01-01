module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

import GameTheoryLib.MathlibExtras.Brouwer
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Committees that each decide one issue

An outcome has a number for each issue. For each issue, a committee decides by majority. It takes
the decisions of the other committees as given. In an equilibrium, no majority of a committee
prefers another number for its issue.

Let the preferences be continuous and strictly convex. Then an equilibrium exists
(`exists_isCommitteeEquilibrium`). For given decisions on the other issues, each member has a best
number, and the median of these numbers wins each vote. The medians depend continuously on the
other decisions, so Brouwer's theorem gives an equilibrium.

Reference: Banks, *Strategic Aspects of Political Systems*, in *Handbook of Game Theory* 3 (2002),
ch. 59, §4, Proposition 8 (Shepsle 1979).
-/

namespace GameTheoryLib

public section

open Set

variable {N K : Type*} [DecidableEq K]

/-- No majority of the committee `C j` prefers another number for issue `j`, for each issue `j`. The
numbers for issue `j` are between `lo j` and `hi j`.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §4. -/
@[expose]
def IsCommitteeEquilibrium (lo hi : K → ℝ) (u : N → (K → ℝ) → ℝ) (C : K → Finset N)
    (x : K → ℝ) : Prop :=
  x ∈ Icc lo hi ∧ ∀ j, ∀ t ∈ Icc (lo j) (hi j),
    open scoped Classical in
    ¬ (C j).card < 2 * ((C j).filter fun i => u i x < u i (Function.update x j t)).card

private theorem update_mem {lo hi x : K → ℝ} (hx : x ∈ Icc lo hi) {j : K} {t : ℝ}
    (ht : t ∈ Icc (lo j) (hi j)) : Function.update x j t ∈ Icc lo hi :=
  ⟨le_update_iff.2 ⟨ht.1, fun k _ => hx.1 k⟩, update_le_iff.2 ⟨ht.2, fun k _ => hx.2 k⟩⟩

/-- Preferences are strictly convex on `X`: a mixture of two outcomes is better than the worse one.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §2. -/
@[expose]
def IsStrictlyConvexPreference {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E)
    (v : E → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    min (v x) (v y) < v (a • x + b • y)

/-- A strictly concave utility gives strictly convex preferences. -/
theorem _root_.StrictConcaveOn.isStrictlyConvexPreference {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {v : E → ℝ} (hv : StrictConcaveOn ℝ X v) : IsStrictlyConvexPreference X v := by
  intro x hx y hy hne a b ha hb hab
  refine lt_of_le_of_lt ?_ (hv.2 hx hy hne ha hb hab)
  calc min (v x) (v y) = a * min (v x) (v y) + b * min (v x) (v y) := by
        rw [← add_mul, hab, one_mul]
    _ ≤ a • v x + b • v y := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)

variable {lo hi : K → ℝ} {v : (K → ℝ) → ℝ}

/-- On one issue, a number is better than all numbers that are further away from the best one. -/
private theorem lt_of_between (hv : IsStrictlyConvexPreference (Icc lo hi) v) {x : K → ℝ}
    (hx : x ∈ Icc lo hi) {j : K} {p s t : ℝ} (hp : p ∈ Icc (lo j) (hi j))
    (ht : t ∈ Icc (lo j) (hi j))
    (hmax : ∀ r ∈ Icc (lo j) (hi j), v (Function.update x j r) ≤ v (Function.update x j p))
    (hs : t < s ∧ s ≤ p ∨ p ≤ s ∧ s < t) :
    v (Function.update x j t) < v (Function.update x j s) := by
  have hne : p ≠ t := by rcases hs with h | h <;> intro h' <;> linarith [h.1, h.2]
  have hne' : Function.update x j t ≠ Function.update x j p := fun h =>
    hne (by simpa using (congrFun h j).symm)
  have hmix (a b : ℝ) (hab : a + b = 1) :
      a • Function.update x j t + b • Function.update x j p =
        Function.update x j (a * t + b * p) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hk]
      rw [← add_mul, hab, one_mul]
  have key (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
      v (Function.update x j t) < v (Function.update x j (a * t + b * p)) := by
    have := hv _ (update_mem hx ht) _ (update_mem hx hp) hne' a b ha hb hab
    rwa [min_eq_left (hmax t ht), hmix a b hab] at this
  by_cases hsp : s = p
  · subst hsp
    -- The best number is strictly better, because it is not worse than the middle.
    have h := key 2⁻¹ 2⁻¹ (by norm_num) (by norm_num) (by norm_num)
    refine h.trans_le (hmax _ ⟨?_, ?_⟩)
    · linarith [ht.1, hp.1]
    · linarith [ht.2, hp.2]
  · have hd : p - t ≠ 0 := sub_ne_zero.2 hne
    have h := key ((p - s) / (p - t)) ((s - t) / (p - t)) ?_ ?_ (by field_simp; ring)
    · have e : (p - s) / (p - t) * t + (s - t) / (p - t) * p = s := by
        field_simp
        ring
      rwa [e] at h
    · rcases hs with h | h
      · exact div_pos (sub_pos.2 (lt_of_le_of_ne h.2 hsp)) (by linarith [h.1, h.2])
      · exact div_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_ne h.1 (Ne.symm hsp)))
          (by linarith [h.1, h.2])
    · rcases hs with h | h
      · exact div_pos (by linarith [h.1]) (by linarith [h.1, h.2])
      · exact div_pos_of_neg_of_neg (by linarith [h.2]) (by linarith [h.1, h.2])

/-- The best number for one issue depends continuously on the other numbers. -/
private theorem exists_peak (hle : lo ≤ hi) (hc : ContinuousOn v (Icc lo hi))
    (hv : IsStrictlyConvexPreference (Icc lo hi) v) (j : K) :
    ∃ p : (K → ℝ) → ℝ, ContinuousOn p (Icc lo hi) ∧ ∀ x ∈ Icc lo hi, p x ∈ Icc (lo j) (hi j) ∧
      ∀ t ∈ Icc (lo j) (hi j), v (Function.update x j t) ≤ v (Function.update x j (p x)) := by
  let F (z : Icc lo hi × Icc (lo j) (hi j)) : ℝ := v (Function.update z.1 j z.2)
  have hF : Continuous F := by
    refine hc.comp_continuous ?_ fun z => update_mem z.1.2 z.2.2
    exact (continuous_subtype_val.comp continuous_fst).update j
      (continuous_subtype_val.comp continuous_snd)
  have hne : Nonempty (Icc (lo j) (hi j)) := ⟨⟨lo j, le_rfl, hle j⟩⟩
  have hex (x : Icc lo hi) : ∃ s, ∀ t, F (x, t) ≤ F (x, s) := by
    obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (hF.comp (Continuous.prodMk_right x)).continuousOn
    exact ⟨s, fun t => hs (mem_univ t)⟩
  choose P hP using hex
  have huniq (x : Icc lo hi) (s : Icc (lo j) (hi j)) (hs : ∀ t, F (x, t) ≤ F (x, s)) : s = P x := by
    by_contra hne
    have hne' : (s : ℝ) ≠ P x := fun h => hne (Subtype.ext h)
    refine (lt_of_between hv x.2 (P x).2 s.2 (fun r hr => hP x ⟨r, hr⟩)
      (s := P x) ?_).not_ge (hs (P x))
    rcases lt_or_gt_of_ne hne' with h | h
    · exact .inl ⟨h, le_rfl⟩
    · exact .inr ⟨le_rfl, h⟩
  have hgraph : IsClosed {z : Icc lo hi × Icc (lo j) (hi j) | z.2 = P z.1} := by
    have h : {z : Icc lo hi × Icc (lo j) (hi j) | z.2 = P z.1} =
        ⋂ t, {z | F (z.1, t) ≤ F z} := by
      ext ⟨x, s⟩
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h t => h ▸ hP x t, huniq x s⟩
    rw [h]
    exact isClosed_iInter fun t => isClosed_le (hF.comp (continuous_fst.prodMk continuous_const)) hF
  have hPc : Continuous P := by
    have : CompactSpace (Icc (lo j) (hi j)) := isCompact_iff_compactSpace.1 isCompact_Icc
    refine continuous_of_isClosed_graph ?_
    convert hgraph using 1
    ext z
    exact eq_comm
  classical
  refine ⟨fun x => if h : x ∈ Icc lo hi then P ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp hPc).congr fun x => ?_
    exact (dite_eq_left (c := (x : K → ℝ) ∈ Icc lo hi) (t := fun h => (P ⟨x, h⟩ : ℝ))
      (e := fun _ => 0) x.2).symm
  · simp only [hx, dite_true]
    exact ⟨(P ⟨x, hx⟩).2, fun t ht => hP ⟨x, hx⟩ ⟨t, ht⟩⟩

/-- A median of finitely many numbers that depends continuously on them: the smallest number that is
not exceeded by some majority. -/
private theorem exists_median {X : Type*} [TopologicalSpace X] {A : Set X} (C : Finset N)
    (hC : C.Nonempty) {p : N → X → ℝ} (hp : ∀ i ∈ C, ContinuousOn (p i) A) :
    ∃ m : X → ℝ, ContinuousOn m A ∧ ∀ x, (∃ i ∈ C, m x = p i x) ∧
      C.card < 2 * (C.filter fun i => p i x ≤ m x).card ∧
      C.card ≤ 2 * (C.filter fun i => m x ≤ p i x).card := by
  classical
  let W := C.powerset.filter fun S => C.card < 2 * S.card
  have hW : W.Nonempty := ⟨C, by
    have := hC.card_pos
    simp only [W, Finset.mem_filter, Finset.mem_powerset_self, true_and]
    omega⟩
  have hWne : ∀ S ∈ W, S.Nonempty := fun S hS => by
    have := (Finset.mem_filter.1 hS).2
    exact Finset.card_pos.1 (by omega)
  let f (S : Finset N) (x : X) : ℝ := if h : S.Nonempty then S.sup' h fun i => p i x else 0
  refine ⟨fun x => W.inf' hW fun S => f S x, ?_, fun x => ?_⟩
  · refine ContinuousOn.finset_inf'_apply hW fun S hS => ?_
    simp only [f, hWne S hS, dite_true]
    exact ContinuousOn.finset_sup'_apply _ fun i hi =>
      hp i (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1 hi)
  · obtain ⟨S, hS, hSm⟩ := W.exists_mem_eq_inf' hW fun S => f S x
    have hS' := Finset.mem_filter.1 hS
    have hSC := Finset.mem_powerset.1 hS'.1
    have hfS : f S x = S.sup' (hWne S hS) fun i => p i x := dite_eq_left (hWne S hS)
    obtain ⟨i, hi, him⟩ := S.exists_mem_eq_sup' (hWne S hS) fun i => p i x
    refine ⟨⟨i, hSC hi, (hSm.trans hfS).trans him⟩, hS'.2.trans_le ?_, ?_⟩
    · refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_)
      exact Finset.mem_filter.2 ⟨hSC hk,
        (Finset.le_sup' (fun i => p i x) hk).trans_eq (hSm.trans hfS).symm⟩
    · by_contra! h
      -- Otherwise, a majority is below, and the median would be smaller.
      let L := C.filter fun i => p i x < W.inf' hW fun S => f S x
      have hL : C.card < 2 * L.card := by
        have h₁ := Finset.card_filter_add_card_filter_not (s := C)
          (fun i => (W.inf' hW fun S => f S x) ≤ p i x)
        simp only [not_le] at h₁
        have h₂ : 2 * (C.filter fun i => (W.inf' hW fun S => f S x) ≤ p i x).card < C.card := h
        have h₃ : L.card = (C.filter fun i => p i x < W.inf' hW fun S => f S x).card := rfl
        omega
      have hLW : L ∈ W := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hL⟩
      have h₁ := Finset.inf'_le (fun S => f S x) hLW
      have h₂ : f L x < W.inf' hW fun S => f S x := by
        simp only [f, hWne L hLW, dite_true]
        exact (Finset.sup'_lt_iff _).2 fun k hk => (Finset.mem_filter.1 hk).2
      exact h₁.not_gt h₂

/-- **Committees have an equilibrium.** Let the preferences of all voters be continuous and strictly
convex on a box. Then there is an outcome such that no majority of a committee wants to change its
issue. The committees can have any size, and a voter can be in several committees.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 8, for disjoint
committees with an odd number of members. -/
theorem exists_isCommitteeEquilibrium [Finite K] (hle : lo ≤ hi) {u : N → (K → ℝ) → ℝ}
    (hc : ∀ i, ContinuousOn (u i) (Icc lo hi))
    (hu : ∀ i, IsStrictlyConvexPreference (Icc lo hi) (u i)) (C : K → Finset N) :
    ∃ x, IsCommitteeEquilibrium lo hi u C x := by
  classical
  let := Fintype.ofFinite K
  choose p hpc hp using fun i j => exists_peak hle (hc i) (hu i) j
  have hm (j : K) : ∃ m : (K → ℝ) → ℝ, ContinuousOn m (Icc lo hi) ∧
      ∀ x ∈ Icc lo hi, m x ∈ Icc (lo j) (hi j) ∧ ((C j).Nonempty →
        (C j).card < 2 * ((C j).filter fun i => p i j x ≤ m x).card ∧
          (C j).card ≤ 2 * ((C j).filter fun i => m x ≤ p i j x).card) := by
    rcases (C j).eq_empty_or_nonempty with hC | hC
    · exact ⟨fun x => x j, (continuous_apply j).continuousOn, fun x hx =>
        ⟨⟨hx.1 j, hx.2 j⟩, fun h => absurd hC h.ne_empty⟩⟩
    · obtain ⟨m, hm, hm'⟩ := exists_median (C j) hC fun i _ => hpc i j
      refine ⟨m, hm, fun x hx => ⟨?_, fun _ => (hm' x).2⟩⟩
      obtain ⟨i, -, hi⟩ := (hm' x).1
      rw [hi]
      exact (hp i j x hx).1
  choose m hmc hm using hm
  obtain ⟨x, hx, hfix⟩ := MathlibExtras.exists_fixedPoint_of_isCompact_convex
    (C := Icc lo hi) (f := fun x j => m j x) ⟨lo, le_rfl, hle⟩ isCompact_Icc (convex_Icc _ _)
    (continuousOn_pi.2 hmc)
    fun x hx => ⟨fun j => (hm j x hx).1.1, fun j => (hm j x hx).1.2⟩
  refine ⟨x, hx, fun j t ht => ?_⟩
  intro hmaj
  have hxj : m j x = x j := congrFun hfix j
  have hC : (C j).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h] at hmaj
    simp at hmaj
  obtain ⟨h₁, h₂⟩ := (hm j x hx).2 hC
  rw [hxj] at h₁ h₂
  -- The voters whose best number is on the other side of `x j` do not prefer `t`.
  have key (s : Finset N) (hs : s ⊆ C j) (hcard : (C j).card ≤ 2 * s.card)
      (hsx : ∀ i ∈ s, t < x j ∧ x j ≤ p i j x ∨ p i j x ≤ x j ∧ x j < t) : False := by
    have h₃ : Disjoint ((C j).filter fun i => u i x < u i (Function.update x j t)) s := by
      rw [Finset.disjoint_left]
      intro i hi his
      have h₄ := lt_of_between (hu i) hx (hp i j x hx).1 ht (hp i j x hx).2 (hsx i his)
      rw [Function.update_eq_self] at h₄
      exact (Finset.mem_filter.1 hi).2.not_gt h₄
    have h₄ := Finset.card_le_card (Finset.union_subset (Finset.filter_subset
      (fun i => u i x < u i (Function.update x j t)) (C j)) hs)
    rw [Finset.card_union_of_disjoint h₃] at h₄
    omega
  rcases lt_trichotomy t (x j) with h | h | h
  · exact key _ (Finset.filter_subset _ _) h₂ fun i hi => .inl ⟨h, (Finset.mem_filter.1 hi).2⟩
  · rw [h, Function.update_eq_self] at hmaj
    simp at hmaj
  · exact key _ (Finset.filter_subset _ _) h₁.le fun i hi => .inr ⟨(Finset.mem_filter.1 hi).2, h⟩

end

end GameTheoryLib
