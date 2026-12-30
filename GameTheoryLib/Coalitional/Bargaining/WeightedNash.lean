module

public import GameTheoryLib.Coalitional.Bargaining.Nash
public import GameTheoryLib.Coalitional.Bargaining.Welfare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Nash bargaining solution with unequal weights

Players can have unequal bargaining power. For positive weights `w`, the weighted Nash solution
maximizes the product of the gains to the powers `w i`. With equal weights, it is the Nash solution.

The weighted solutions have all properties of the Nash solution except symmetry. Conversely, if a
solution concept gives everybody a gain and has these properties, then it is a weighted Nash
solution. The weights are what the players get when they divide one unit.
-/

open Filter Set
open scoped Topology

namespace GameTheoryLib

namespace BargainingGame

variable {N : Type*} [Fintype N]

@[expose] public section

/-- The product of the gains to the powers `w i`. -/
noncomputable def weightedProduct (w g : N → ℝ) : ℝ := ∏ i, g i ^ w i

/-- The **weighted Nash solution** maximizes the product of the gains to the powers `w i`. -/
noncomputable def weightedNashSolution (w : N → ℝ) (G : BargainingGame N) : N → ℝ :=
  G.welfareSolution (weightedProduct w)

variable {w : N → ℝ} {G : BargainingGame N} {x y : N → ℝ}

private theorem pos_of_weightedProduct_pos (hw : ∀ i, 0 < w i) {g : N → ℝ} (hg : 0 ≤ g)
    (h : 0 < weightedProduct w g) (i : N) : 0 < g i := by
  refine lt_of_le_of_ne (hg i) fun h0 => h.ne' ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← h0]; exact Real.zero_rpow (hw i).ne')

theorem weightedProduct_mul {a g : N → ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) :
    weightedProduct w (a * g) = weightedProduct w a * weightedProduct w g := by
  simp only [weightedProduct, Pi.mul_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (ha i) (hg i)

theorem isWelfare_weightedProduct (hw : ∀ i, 0 < w i) : IsWelfare (weightedProduct w) where
  continuousOn := continuousOn_finsetProd _ fun i _ =>
    (continuous_apply i).continuousOn.rpow_const fun _ _ => .inr (hw i).le
  pos g hg := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hg i) _
  lt_of_le g h hg hgh hne hpos := by
    have hg' := pos_of_weightedProduct_pos hw hg hpos
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact Finset.prod_lt_prod₀ (fun i _ => Real.rpow_pos_of_pos (hg' i) _)
      (fun i _ => Real.rpow_le_rpow (hg i) (hgh i) (hw i).le)
      ⟨i, Finset.mem_univ i, Real.rpow_lt_rpow (hg i) (lt_of_le_of_ne (hgh i) hi) (hw i)⟩
  lt_midpoint g h hg hh hne hpos heq := by
    have hg' := pos_of_weightedProduct_pos hw hg hpos
    have hh' := pos_of_weightedProduct_pos hw hh (heq ▸ hpos)
    set m := (1 / 2 : ℝ) • g + (1 / 2 : ℝ) • h
    have hm (i : N) : m i = (g i + h i) / 2 := by
      simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hm0 : 0 ≤ m := fun i => (hm i).symm ▸ by have := hg' i; have := hh' i; positivity
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    -- The square of the mean is at least the product.
    have hlt : weightedProduct w (g * h) < weightedProduct w (m * m) := by
      refine Finset.prod_lt_prod₀ (fun i _ => Real.rpow_pos_of_pos (mul_pos (hg' i) (hh' i)) _)
        (fun i _ => Real.rpow_le_rpow (mul_pos (hg' i) (hh' i)).le ?_ (hw i).le)
        ⟨i, Finset.mem_univ i, Real.rpow_lt_rpow (mul_pos (hg' i) (hh' i)).le ?_ (hw i)⟩
      · rw [Pi.mul_apply, Pi.mul_apply, hm]
        linarith [sq_nonneg (g i - h i)]
      · rw [Pi.mul_apply, Pi.mul_apply, hm]
        linarith [sq_pos_of_ne_zero (sub_ne_zero.2 hi)]
    rw [weightedProduct_mul hg hh, weightedProduct_mul hm0 hm0, ← heq] at hlt
    exact lt_of_mul_self_lt_mul_self₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hm0 i) _) hlt

private theorem exists_scale (w : N → ℝ) (a : N → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ c, 0 < c ∧ ∀ g, 0 ≤ g → weightedProduct w (a * g) = c * weightedProduct w g :=
  ⟨_, Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) (w i), fun _ hg =>
    weightedProduct_mul (fun i => (ha i).le) hg⟩

/-- With equal weights, the weighted solution is the Nash solution. -/
theorem weightedNashSolution_one (G : BargainingGame N) :
    G.weightedNashSolution 1 = G.nashSolution := by
  have h := (isWelfare_weightedProduct (w := (1 : N → ℝ)) fun _ => one_pos)
    |>.isWelfareSolution_welfareSolution G
  refine isNashSolution_iff_eq.1 ⟨h.1, h.2.1, fun y hy hy' => ?_⟩
  simpa [weightedNashSolution, weightedProduct, nashProduct] using h.2.2 y hy hy'

/-- At the weighted Nash solution everybody gains. -/
theorem disagreement_lt_weightedNashSolution (hw : ∀ i, 0 < w i) (G : BargainingGame N) (i : N) :
    G.disagreement i < G.weightedNashSolution w i := by
  have hW := isWelfare_weightedProduct hw
  have h := hW.isWelfareSolution_welfareSolution G
  exact sub_pos.1 (pos_of_weightedProduct_pos hw (fun i => sub_nonneg.2 (h.2.1 i))
    (hW.pos_of_isWelfareSolution h) i)

/-- **Supporting hyperplane at the weighted Nash solution.** An agreement `x` at which everybody
gains is the weighted Nash solution exactly if, in units of the gains at `x`, the weighted sum of
the gains at any other agreement is at most the sum of the weights. -/
theorem eq_weightedNashSolution_iff_sum_le (hw : ∀ i, 0 < w i) (hx : x ∈ G.alternatives)
    (hlt : ∀ i, G.disagreement i < x i) :
    x = G.weightedNashSolution w ↔ ∀ y ∈ G.alternatives,
      ∑ i, w i * ((y i - G.disagreement i) / (x i - G.disagreement i)) ≤ ∑ i, w i := by
  rw [weightedNashSolution, ← (isWelfare_weightedProduct hw).isWelfareSolution_iff_eq]
  have hgain (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (hlt i)
  have hratio {z : N → ℝ} (hz : G.disagreement ≤ z) :
      weightedProduct w (z - G.disagreement) = weightedProduct w (x - G.disagreement) *
        weightedProduct w fun i => (z i - G.disagreement i) / (x i - G.disagreement i) := by
    rw [← weightedProduct_mul (a := x - G.disagreement) (fun i => (hgain i).le)
      fun i => div_nonneg (sub_nonneg.2 (hz i)) (hgain i).le]
    congr 1
    funext i
    exact (mul_div_cancel₀ _ (hgain i).ne').symm
  have hpos : 0 < weightedProduct w (x - G.disagreement) :=
    (isWelfare_weightedProduct hw).pos _ hgain
  constructor
  · intro h y hy
    set c : N → ℝ := fun i => (y i - x i) / (x i - G.disagreement i) with hc
    -- Move from `x` a little towards `y`.
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ i, w i * (c i / (1 + t * c i)) ≤ 0 := by
      have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < 1 + t * c i := by
        refine eventually_all.2 fun i => nhdsWithin_le_nhds ?_
        exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
      filter_upwards [hnear, Ioc_mem_nhdsGT one_pos] with t ht ht'
      set z := (1 - t) • x + t • y
      have hz (i : N) : z i - G.disagreement i = (1 + t * c i) * (x i - G.disagreement i) := by
        have := (hgain i).ne'
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]
        field_simp
        ring
      have hzd : G.disagreement ≤ z := fun i =>
        sub_nonneg.1 ((hz i).symm ▸ (mul_pos (ht i) (hgain i)).le)
      have hle := h.2.2 z (G.convex h.1 hy (sub_nonneg.2 ht'.2) ht'.1.le (by ring)) hzd
      rw [hratio hzd] at hle
      have hle : weightedProduct w (fun i => 1 + t * c i) ≤ 1 := by
        have := le_of_mul_le_mul_left (hle.trans_eq (mul_one _).symm) hpos
        simpa only [hz, mul_div_assoc, div_self (hgain _).ne', mul_one] using this
      have hlog : ∑ i, w i * Real.log (1 + t * c i) ≤ 0 := by
        have := Real.log_nonpos (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ht i).le _) hle
        rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (ht i) _).ne'] at this
        simpa only [Real.log_rpow (ht _)] using this
      have hterm : t * ∑ i, w i * (c i / (1 + t * c i)) ≤ 0 := by
        refine le_trans ?_ hlog
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h₁ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (ht i)) (hw i).le
        refine le_trans (le_of_eq ?_) h₁
        have := (ht i).ne'
        field_simp
        ring
      exact nonpos_of_mul_nonpos_right hterm ht'.1
    have hlim : Tendsto (fun t : ℝ => ∑ i, w i * (c i / (1 + t * c i))) (𝓝[>] 0)
        (𝓝 (∑ i, w i * c i)) := by
      have : ContinuousAt (fun t : ℝ => ∑ i, w i * (c i / (1 + t * c i))) 0 :=
        tendsto_finsetSum _ fun i _ => (ContinuousAt.div (by fun_prop) (by fun_prop)
          (by simp)).const_mul (w i)
      have := this.tendsto
      simp only [zero_mul, add_zero, div_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hsum : ∑ i, w i * ((y i - G.disagreement i) / (x i - G.disagreement i)) =
        ∑ i, w i + ∑ i, w i * c i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hgain i).ne'
      simp only [hc]
      field_simp
      ring
    rw [hsum]
    linarith [le_of_tendsto hlim hev]
  · intro h
    refine ⟨hx, fun i => (hlt i).le, fun y hy hd => ?_⟩
    rw [hratio hd]
    refine mul_le_of_le_one_right hpos.le ?_
    have hr (i : N) : 0 ≤ (y i - G.disagreement i) / (x i - G.disagreement i) :=
      div_nonneg (sub_nonneg.2 (hd i)) (hgain i).le
    calc weightedProduct w (fun i => (y i - G.disagreement i) / (x i - G.disagreement i))
        ≤ ∏ i, Real.exp (w i * ((y i - G.disagreement i) / (x i - G.disagreement i) - 1)) := by
          refine Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hr i) _) fun i _ => ?_
          rw [mul_comm, Real.exp_mul]
          refine Real.rpow_le_rpow (hr i) ?_ (hw i).le
          simpa using Real.add_one_le_exp
            ((y i - G.disagreement i) / (x i - G.disagreement i) - 1)
      _ = Real.exp (∑ i, w i * ((y i - G.disagreement i) / (x i - G.disagreement i) - 1)) :=
          (Real.exp_sum _ _).symm
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
          linarith [h y hy]

omit [Fintype N] in
/-- The properties of a solution concept in Nash's theorem without symmetry. Everybody has to gain.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definitions 16.4, 16.8, 16.13,
and 16.14, and, for the gain of everybody, Definition 16.30. -/
structure SatisfiesNashAxiomsWithoutSymmetry (φ : BargainingGame N → N → ℝ) : Prop where
  mem (G : BargainingGame N) : φ G ∈ G.alternatives
  lt (G : BargainingGame N) (i : N) : G.disagreement i < φ G i
  efficient (G : BargainingGame N) : G.IsEfficient (φ G)
  covariant (G : BargainingGame N) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    φ (G.rescale a b ha) = a * φ G + b
  independent (G H : BargainingGame N) : G.disagreement = H.disagreement →
    G.alternatives ⊆ H.alternatives → φ H ∈ G.alternatives → φ G = φ H

/-- The weighted Nash solutions have all properties of the Nash solution except symmetry. -/
theorem satisfiesNashAxiomsWithoutSymmetry_weightedNashSolution (hw : ∀ i, 0 < w i) :
    SatisfiesNashAxiomsWithoutSymmetry (weightedNashSolution w) where
  mem G := ((isWelfare_weightedProduct hw).isWelfareSolution_welfareSolution G).1
  lt := disagreement_lt_weightedNashSolution hw
  efficient := (isWelfare_weightedProduct hw).isEfficient
  covariant := (isWelfare_weightedProduct hw).welfareSolution_rescale (exists_scale w)
  independent _ _ := (isWelfare_weightedProduct hw).welfareSolution_eq_of_subset

/-- **Nash's theorem without symmetry.** A solution concept gives everybody a gain and is efficient,
covariant under positive affine transformations, and independent of irrelevant alternatives, exactly
if it is a weighted Nash solution for some positive weights. -/
theorem satisfiesNashAxiomsWithoutSymmetry_iff {φ : BargainingGame N → N → ℝ} :
    SatisfiesNashAxiomsWithoutSymmetry φ ↔
      ∃ w : N → ℝ, (∀ i, 0 < w i) ∧ φ = weightedNashSolution w := by
  classical
  refine ⟨fun h => ?_, fun ⟨w, hw, hφ⟩ =>
    hφ ▸ satisfiesNashAxiomsWithoutSymmetry_weightedNashSolution hw⟩
  rcases isEmpty_or_nonempty N with _ | _
  · exact ⟨fun _ => 1, fun _ => one_pos, funext fun G => Subsingleton.elim _ _⟩
  have hcard : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have hhalf : ((fun _ => 1 / Fintype.card N : N → ℝ)) ∈ {y : N → ℝ | ∑ i, y i ≤ 1} := by
    simp [hcard.ne']
  have hconv : Convex ℝ {y : N → ℝ | ∑ i, y i ≤ 1} := by
    intro y hy z hz s t hs ht hst
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hy hz ⊢
    calc s * ∑ i, y i + t * ∑ i, z i ≤ s * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hy hs) (mul_le_mul_of_nonneg_left hz ht)
      _ = 1 := by rw [mul_one, mul_one, hst]
  have hle1 {y : N → ℝ} (h0 : 0 ≤ y) (h1 : ∑ i, y i ≤ 1) (i : N) : y i ≤ 1 :=
    (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)).trans h1
  -- The players divide one unit, possibly with debts up to `M`.
  let H (l M : ℝ) (hl : l ≤ 0) (hM : 1 ≤ M) : BargainingGame N :=
    { alternatives := Icc (fun _ => l) (fun _ => M) ∩ {y | ∑ i, y i ≤ 1}
      disagreement := 0
      isCompact := isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
      convex := by
        refine Convex.inter ?_ hconv
        intro y hy z hz s t hs ht hst
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have := add_le_add (mul_le_mul_of_nonneg_left (hy.1 i) hs)
            (mul_le_mul_of_nonneg_left (hz.1 i) ht)
          rwa [← add_mul, hst, one_mul] at this
        · have := add_le_add (mul_le_mul_of_nonneg_left (hy.2 i) hs)
            (mul_le_mul_of_nonneg_left (hz.2 i) ht)
          rwa [← add_mul, hst, one_mul] at this
      disagreement_mem := ⟨⟨fun _ => hl, fun _ => zero_le_one.trans hM⟩, by simp⟩
      exists_lt := ⟨fun _ => 1 / Fintype.card N, ⟨⟨fun _ => hl.trans (by positivity), fun i =>
        (hle1 (y := fun _ => 1 / Fintype.card N) (fun _ => by positivity) hhalf i).trans hM⟩,
          hhalf⟩, fun _ => by
        change (0 : ℝ) < _
        positivity⟩ }
  let D := H 0 1 le_rfl le_rfl
  set w := φ D with hwD
  have hw : ∀ i, 0 < w i := h.lt D
  have hsum : ∑ i, w i = 1 := by
    refine le_antisymm (h.mem D).2 (le_of_not_gt fun hlt => ?_)
    have i := Classical.arbitrary N
    have hge : w ≤ w + Pi.single i (1 - ∑ i, w i) := fun j => by
      rw [Pi.add_apply, Pi.single_apply]
      split <;> linarith
    have hs : ∑ j, (w + Pi.single i (1 - ∑ i, w i) : N → ℝ) j = 1 := by
      simp [Finset.sum_add_distrib]
    have h0 : 0 ≤ w + Pi.single i (1 - ∑ i, w i) := fun j => (hw j).le.trans (hge j)
    have := congrFun (h.efficient D _ ⟨⟨h0, hle1 h0 hs.le⟩, hs.le⟩ hge) i
    simp only [Pi.add_apply, Pi.single_eq_same] at this
    linarith
  have hH (l M : ℝ) (hl : l ≤ 0) (hM : 1 ≤ M) : φ (H l M hl hM) = w := by
    have h0 : 0 ≤ φ (H l M hl hM) := fun i => (h.lt (H l M hl hM) i).le
    have h1 := (h.mem (H l M hl hM)).2
    exact (h.independent D (H l M hl hM) rfl
      (fun y hy => ⟨⟨fun i => hl.trans (hy.1.1 i), fun i => (hy.1.2 i).trans hM⟩, hy.2⟩)
      ⟨⟨h0, hle1 h0 h1⟩, h1⟩).symm
  refine ⟨w, hw, funext fun G => ?_⟩
  set x := G.weightedNashSolution w with hxG
  have hx := ((isWelfare_weightedProduct hw).isWelfareSolution_welfareSolution G).1
  have hlt := disagreement_lt_weightedNashSolution hw G
  have hgain (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (hlt i)
  -- Choose units such that the weighted solution is `w` and the disagreement point is `0`.
  set a : N → ℝ := fun i => w i / (x i - G.disagreement i)
  set b : N → ℝ := fun i => -(w i / (x i - G.disagreement i) * G.disagreement i)
  have ha (i : N) : 0 < a i := div_pos (hw i) (hgain i)
  have hval (y : N → ℝ) (i : N) :
      (a * y + b) i = w i * ((y i - G.disagreement i) / (x i - G.disagreement i)) := by
    simp only [a, b, Pi.add_apply, Pi.mul_apply]
    ring
  set G' := G.rescale a b ha
  have hd' : G'.disagreement = 0 := funext fun i => (hval _ i).trans (by simp)
  have hone : a * x + b = w := funext fun i => (hval _ i).trans (by
    rw [div_self (hgain i).ne', mul_one])
  obtain ⟨M, hM⟩ := G'.isCompact.isBounded.subset_closedBall 0
  have hbound {y : N → ℝ} (hy : y ∈ G'.alternatives) (i : N) : |y i| ≤ M := by
    have := hM hy
    rw [mem_closedBall_zero_iff] at this
    exact (norm_le_pi_norm y i).trans this
  have hsub : G'.alternatives ⊆
      (H (-max M 1) (max M 1) (by simp) (le_max_right _ _)).alternatives := by
    intro y hy
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · exact (neg_le_neg ((hbound hy i).trans (le_max_left _ _))).trans (neg_abs_le _)
    · exact (le_abs_self _).trans ((hbound hy i).trans (le_max_left _ _))
    · obtain ⟨z, hz, rfl⟩ := hy
      simp only [mem_ofPred_eq, hval]
      exact hsum ▸ (eq_weightedNashSolution_iff_sum_le hw hx hlt).1 rfl z hz
  have hφ : φ G' = w := by
    have hφH := hH (-max M 1) (max M 1) (by simp) (le_max_right _ _)
    exact (h.independent G' _ hd' hsub (hφH.symm ▸ ⟨x, hx, hone⟩)).trans hφH
  rw [h.covariant G a b ha, ← hone] at hφ
  exact funext fun i => mul_left_cancel₀ (ha i).ne' (add_right_cancel (congrFun hφ i))

end

end BargainingGame

end GameTheoryLib
