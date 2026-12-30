module

public import GameTheoryLib.Coalitional.Bargaining.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Nash bargaining solution

The Nash solution maximizes the product of the gains of the players over the disagreement point. It
is the only solution concept that is symmetric, efficient, covariant under positive affine
transformations, and independent of irrelevant alternatives.

The main step is a characterization by a supporting hyperplane: `x` maximizes the product of the
gains exactly if, measured in units of the gains at `x`, the gains at any other agreement add up to
at most the number of players.
-/

open Filter Set
open scoped Topology

namespace GameTheoryLib

namespace BargainingGame

variable {N : Type*} [Fintype N]

@[expose] public section

/-- The product of the gains over the disagreement point. -/
def nashProduct (G : BargainingGame N) (x : N → ℝ) : ℝ := ∏ i, (x i - G.disagreement i)

/-- The agreement `x` maximizes the product of the gains among the agreements that are at least as
good as the disagreement point for everybody.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), equation (16.15) and Theorem
16.35. -/
def IsNashSolution (G : BargainingGame N) (x : N → ℝ) : Prop :=
  x ∈ G.alternatives ∧ G.disagreement ≤ x ∧
    ∀ y ∈ G.alternatives, G.disagreement ≤ y → G.nashProduct y ≤ G.nashProduct x

/-- The product of the gains has a maximum.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Lemma 16.16. -/
theorem exists_isNashSolution (G : BargainingGame N) : ∃ x, G.IsNashSolution x := by
  obtain ⟨x, ⟨hx, hd⟩, h⟩ := (G.isCompact.inter_right (isClosed_Ici (a := G.disagreement)))
    |>.exists_isMaxOn ⟨_, G.disagreement_mem, mem_Ici.2 le_rfl⟩
      (f := G.nashProduct) (by unfold nashProduct; fun_prop)
  exact ⟨x, hx, hd, fun y hy hy' => h ⟨hy, hy'⟩⟩

variable {G : BargainingGame N} {x y : N → ℝ}

/-- At the Nash solution everybody gains.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), after equation (16.25). -/
theorem IsNashSolution.lt (h : G.IsNashSolution x) (i : N) : G.disagreement i < x i := by
  obtain ⟨y, hy, hlt⟩ := G.exists_lt
  have hpos : 0 < G.nashProduct x :=
    (Finset.prod_pos fun i _ => sub_pos.2 (hlt i)).trans_le (h.2.2 y hy fun i => (hlt i).le)
  refine lt_of_le_of_ne (h.2.1 i) fun hi => hpos.ne' ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 hi.symm)

/-- **Supporting hyperplane at the Nash solution.** In units of the gains at `x`, the gains at any
other agreement add up to at most the number of players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.20 (two players) and
Step 2 of Lemma 16.18. -/
theorem IsNashSolution.sum_div_le (h : G.IsNashSolution x) (hy : y ∈ G.alternatives) :
    ∑ i, (y i - G.disagreement i) / (x i - G.disagreement i) ≤ Fintype.card N := by
  classical
  set c : N → ℝ := fun i => (y i - x i) / (x i - G.disagreement i) with hc
  have hgain (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (h.lt i)
  have hderiv : HasDerivAt (fun t : ℝ => ∏ i, (1 + t * c i)) (∑ i, c i) 0 := by
    have := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i (t : ℝ) => 1 + t * c i)
      (f' := c) (x := 0) fun i _ => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_add 1
    simpa using this
  have hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, ∏ i, (1 + t * c i) ≤ 1 := by
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < 1 + t * c i := by
      refine eventually_all.2 fun i => nhdsWithin_le_nhds ?_
      refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      simp
    filter_upwards [hnear, Ioc_mem_nhdsGT one_pos] with t ht ht'
    have hz (i : N) : ((1 - t) • x + t • y) i - G.disagreement i =
        (1 + t * c i) * (x i - G.disagreement i) := by
      have := (hgain i).ne'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]
      field_simp
      ring
    have := h.2.2 ((1 - t) • x + t • y)
      (G.convex h.1 hy (sub_nonneg.2 ht'.2) ht'.1.le (by ring))
      fun i => sub_nonneg.1 ((hz i).symm ▸ (mul_pos (ht i) (hgain i)).le)
    simp only [nashProduct, hz, Finset.prod_mul_distrib] at this
    exact le_of_mul_le_mul_right (by simpa using this) (Finset.prod_pos fun i _ => hgain i)
  have hle : ∑ i, c i ≤ 0 := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
      (hderiv.hasDerivWithinAt (s := Ioi 0))
    refine le_of_tendsto hslope ?_
    filter_upwards [hmax, self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by simpa using ht) (by simpa using (mem_Ioi.1 ht').le)
  have hsum : ∑ i, (y i - G.disagreement i) / (x i - G.disagreement i) = ∑ i, (1 + c i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hgain i).ne'
    simp only [hc]
    field_simp
    ring
  rw [hsum, Finset.sum_add_distrib]
  simpa using hle

/-- An agreement at which everybody gains is a Nash solution exactly if the hyperplane condition
holds.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.20 (two players). -/
theorem isNashSolution_iff_sum_div_le (hx : x ∈ G.alternatives)
    (hlt : ∀ i, G.disagreement i < x i) :
    G.IsNashSolution x ↔ ∀ y ∈ G.alternatives,
      ∑ i, (y i - G.disagreement i) / (x i - G.disagreement i) ≤ Fintype.card N := by
  refine ⟨fun h y hy => h.sum_div_le hy, fun h => ⟨hx, fun i => (hlt i).le, fun y hy hd => ?_⟩⟩
  have hgain (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (hlt i)
  have hratio (i : N) : 0 ≤ (y i - G.disagreement i) / (x i - G.disagreement i) :=
    div_nonneg (sub_nonneg.2 (hd i)) (hgain i).le
  have hprod : ∏ i, (y i - G.disagreement i) / (x i - G.disagreement i) ≤ 1 := by
    calc ∏ i, (y i - G.disagreement i) / (x i - G.disagreement i)
        ≤ ∏ i, Real.exp ((y i - G.disagreement i) / (x i - G.disagreement i) - 1) :=
          Finset.prod_le_prod₀ (fun i _ => hratio i) fun i _ => by
            simpa using Real.add_one_le_exp
              ((y i - G.disagreement i) / (x i - G.disagreement i) - 1)
      _ = Real.exp (∑ i, ((y i - G.disagreement i) / (x i - G.disagreement i) - 1)) :=
          (Real.exp_sum _ _).symm
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff, Finset.sum_sub_distrib]
          simpa using h y hy
  rwa [Finset.prod_div_distrib, div_le_one (Finset.prod_pos fun i _ => hgain i)] at hprod

/-- The maximizer of the product of the gains is unique.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Lemma 16.16. -/
theorem IsNashSolution.unique (hx : G.IsNashSolution x) (hy : G.IsNashSolution y) : x = y := by
  have ha (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (hx.lt i)
  have hb (i : N) : 0 < y i - G.disagreement i := sub_pos.2 (hy.lt i)
  have hterm (i : N) : 0 ≤ (y i - G.disagreement i) / (x i - G.disagreement i) +
      (x i - G.disagreement i) / (y i - G.disagreement i) - 2 := by
    have : (y i - G.disagreement i) / (x i - G.disagreement i) +
        (x i - G.disagreement i) / (y i - G.disagreement i) - 2 =
        (x i - y i) ^ 2 / ((x i - G.disagreement i) * (y i - G.disagreement i)) := by
      have := (ha i).ne'
      have := (hb i).ne'
      field_simp
      ring
    rw [this]
    exact div_nonneg (sq_nonneg _) (mul_pos (ha i) (hb i)).le
  have hsum : ∑ i, ((y i - G.disagreement i) / (x i - G.disagreement i) +
      (x i - G.disagreement i) / (y i - G.disagreement i) - 2) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => hterm i)
    have h₁ := hx.sum_div_le hy.1
    have h₂ := hy.sum_div_le hx.1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 hsum i (Finset.mem_univ i)
  have h₁ := (ha i).ne'
  have h₂ := (hb i).ne'
  field_simp at hi
  have : (x i - y i) ^ 2 = 0 := by linarith
  linarith [pow_eq_zero_iff two_ne_zero |>.1 this]

/-- The agreement that maximizes the product of the gains.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), equation (16.25) and Theorem
16.35. -/
noncomputable def nashSolution (G : BargainingGame N) : N → ℝ := G.exists_isNashSolution.choose

theorem isNashSolution_nashSolution (G : BargainingGame N) : G.IsNashSolution G.nashSolution :=
  G.exists_isNashSolution.choose_spec

theorem isNashSolution_iff_eq : G.IsNashSolution x ↔ x = G.nashSolution :=
  ⟨fun h => h.unique G.isNashSolution_nashSolution, fun h => h ▸ G.isNashSolution_nashSolution⟩

/-- The Nash solution is efficient.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Lemma 16.17. -/
theorem isEfficient_nashSolution (G : BargainingGame N) : G.IsEfficient G.nashSolution := by
  have h := G.isNashSolution_nashSolution
  intro y hy hle
  refine (h.unique ⟨hy, h.2.1.trans hle, fun z hz hd => (h.2.2 z hz hd).trans ?_⟩).symm
  exact Finset.prod_le_prod₀ (fun i _ => (sub_pos.2 (h.lt i)).le) fun i _ =>
    sub_le_sub_right (hle i) _

/-- In a symmetric game everybody gets the same at the Nash solution.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Lemma 16.17. -/
theorem nashSolution_apply_eq (hG : G.IsSymmetric) (i j : N) :
    G.nashSolution i = G.nashSolution j := by
  classical
  have h := G.isNashSolution_nashSolution
  have hd (k : N) : G.disagreement (Equiv.swap i j k) = G.disagreement k := hG.1 _ _
  have hprod : G.nashProduct (G.nashSolution ∘ Equiv.swap i j) = G.nashProduct G.nashSolution := by
    unfold nashProduct
    rw [← Equiv.prod_comp (Equiv.swap i j)
      fun k => G.nashSolution k - G.disagreement k]
    exact Finset.prod_congr rfl fun k _ => by rw [hd, Function.comp_apply]
  have : G.IsNashSolution (G.nashSolution ∘ Equiv.swap i j) :=
    ⟨hG.2 _ h.1 _, fun k => by simpa [hd] using h.2.1 (Equiv.swap i j k),
      fun y hy hy' => hprod ▸ h.2.2 y hy hy'⟩
  simpa using congrFun (this.unique h) j

/-- The Nash solution does not depend on the units and the origins of the utilities.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Lemma 16.17. -/
theorem nashSolution_rescale (G : BargainingGame N) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    (G.rescale a b ha).nashSolution = a * G.nashSolution + b := by
  have h := G.isNashSolution_nashSolution
  have hlt (i : N) : (G.rescale a b ha).disagreement i < (a * G.nashSolution + b) i :=
    add_lt_add_left (mul_lt_mul_of_pos_left (h.lt i) (ha i)) _
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le
    (mem_image_of_mem _ h.1) hlt).2 ?_)).symm
  rintro _ ⟨y, hy, rfl⟩
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (h.sum_div_le hy)
  have hai := (ha i).ne'
  have hgi := (sub_pos.2 (h.lt i)).ne'
  simp only [rescale, Pi.add_apply, Pi.mul_apply, add_sub_add_right_eq_sub, ← mul_sub]
  exact mul_div_mul_left _ _ hai

/-- Agreements that were not chosen do not matter for the Nash solution.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Lemma 16.17. -/
theorem nashSolution_eq_of_subset {H : BargainingGame N} (hd : G.disagreement = H.disagreement)
    (hsub : G.alternatives ⊆ H.alternatives) (hmem : H.nashSolution ∈ G.alternatives) :
    G.nashSolution = H.nashSolution := by
  have h := H.isNashSolution_nashSolution
  refine (isNashSolution_iff_eq.1 ⟨hmem, hd ▸ h.2.1, fun y hy hy' => ?_⟩).symm
  simpa only [nashProduct, hd] using h.2.2 y (hsub hy) (hd ▸ hy')

omit [Fintype N] in
/-- Four properties of a solution concept `φ`, which proposes an agreement for each bargaining game:
symmetry, efficiency, covariance under positive affine transformations, and independence of
irrelevant alternatives.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definitions 16.4, 16.6, 16.8,
16.13, and 16.14. -/
structure SatisfiesNashAxioms (φ : BargainingGame N → N → ℝ) : Prop where
  mem (G : BargainingGame N) : φ G ∈ G.alternatives
  symmetric (G : BargainingGame N) : G.IsSymmetric → ∀ i j, φ G i = φ G j
  efficient (G : BargainingGame N) : G.IsEfficient (φ G)
  covariant (G : BargainingGame N) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    φ (G.rescale a b ha) = a * φ G + b
  independent (G H : BargainingGame N) : G.disagreement = H.disagreement →
    G.alternatives ⊆ H.alternatives → φ H ∈ G.alternatives → φ G = φ H

/-- **Nash's theorem on bargaining.** The solution that maximizes the product of the gains is the
only one that is symmetric, efficient, covariant under positive affine transformations, and
independent of irrelevant alternatives.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorems 16.15 and 16.35. -/
theorem satisfiesNashAxioms_iff {φ : BargainingGame N → N → ℝ} :
    SatisfiesNashAxioms φ ↔ φ = nashSolution := by
  constructor
  · intro h
    funext G
    have hx := G.isNashSolution_nashSolution
    set x := G.nashSolution
    have hgain (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (hx.lt i)
    set a : N → ℝ := fun i => (x i - G.disagreement i)⁻¹
    set b : N → ℝ := fun i => -(G.disagreement i / (x i - G.disagreement i))
    have ha (i : N) : 0 < a i := inv_pos.2 (hgain i)
    have hval (y : N → ℝ) (i : N) :
        (a * y + b) i = (y i - G.disagreement i) / (x i - G.disagreement i) := by
      simp only [a, b, Pi.add_apply, Pi.mul_apply]
      ring
    set G' := G.rescale a b ha
    have hd' : G'.disagreement = 0 := funext fun i => (hval _ i).trans (by simp)
    have hone : a * x + b = 1 := funext fun i => (hval _ i).trans (div_self (hgain i).ne')
    have hone_mem : (1 : N → ℝ) ∈ G'.alternatives := ⟨x, hx.1, hone⟩
    obtain ⟨M, hM⟩ := G'.isCompact.isBounded.subset_closedBall 0
    -- The symmetric game that contains all alternatives of the normalized game.
    let H : BargainingGame N :=
      { alternatives := Metric.closedBall 0 M ∩ {y | ∑ i, y i ≤ Fintype.card N}
        disagreement := 0
        isCompact := (isCompact_closedBall _ _).inter_right
          (isClosed_le (by fun_prop) continuous_const)
        convex := (convex_closedBall _ _).inter (by
          intro y hy z hz s t hs ht hst
          simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum] at hy hz ⊢
          calc s * ∑ i, y i + t * ∑ i, z i ≤ s * Fintype.card N + t * Fintype.card N :=
                add_le_add (mul_le_mul_of_nonneg_left hy hs) (mul_le_mul_of_nonneg_left hz ht)
            _ = Fintype.card N := by rw [← add_mul, hst, one_mul])
        disagreement_mem :=
          ⟨by simpa using dist_nonneg.trans (Metric.mem_closedBall.1 (hM hone_mem)), by simp⟩
        exists_lt := ⟨1, ⟨hM hone_mem, by simp⟩, fun i => by simp⟩ }
    have hsub : G'.alternatives ⊆ H.alternatives := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨hM ⟨y, hy, rfl⟩, ?_⟩
      simp only [mem_ofPred_eq, hval]
      exact hx.sum_div_le hy
    have hsymm : H.IsSymmetric := by
      refine ⟨fun _ _ => rfl, fun y hy π => ⟨?_, ?_⟩⟩
      · have hM0 : 0 ≤ M := dist_nonneg.trans (Metric.mem_closedBall.1 hy.1)
        have := hy.1
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM0] at this ⊢
        exact fun i => this (π i)
      · have := hy.2
        simp only [mem_ofPred_eq, Function.comp_apply] at this ⊢
        rwa [Equiv.sum_comp π y]
    have hφH : φ H = 1 := by
      refine (h.efficient H 1 (hsub hone_mem) fun i => ?_).symm
      have hsum := (h.mem H).2
      simp only [mem_ofPred_eq, h.symmetric H hsymm _ i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hsum
      have : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
      simpa using le_of_mul_le_mul_left (by simpa using hsum) this
    have hφG' : φ G' = 1 := by
      rw [← hφH]
      exact h.independent G' H hd' hsub (hφH ▸ hone_mem)
    have hφ : a * φ G + b = a * x + b := by rw [← h.covariant G a b ha, hone, hφG']
    funext i
    have := congrFun hφ i
    exact mul_left_cancel₀ (ha i).ne' (add_right_cancel this)
  · rintro rfl
    exact ⟨fun G => G.isNashSolution_nashSolution.1, fun _ => nashSolution_apply_eq,
      isEfficient_nashSolution, nashSolution_rescale, fun _ _ => nashSolution_eq_of_subset⟩

end

end BargainingGame

end GameTheoryLib
