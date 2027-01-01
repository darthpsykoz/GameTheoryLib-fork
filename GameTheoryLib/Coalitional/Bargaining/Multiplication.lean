module

public import GameTheoryLib.Coalitional.Bargaining.KalaiSmorodinsky
public import GameTheoryLib.Coalitional.Bargaining.WeightedNash
public import Mathlib.Data.Set.NAry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Products of bargaining games

The payoff of each player can be a product, for example hours times wage. The players can first
bargain about the hours and then about the wages, or about both at the same time. When is the result
the same? A solution with this property is called separable.

The Nash solution is the only separable solution that is efficient and symmetric. This is a theorem
of Binmore for two players, and it is true for any number of players. Without symmetry, the
solutions with unequal weights are the only ones, if everybody gains.

The proof multiplies a game with its dual game. The dual game contains the prices such that no
agreement costs more than one unit. The product is always the game in which the players share one
unit. This is the reason why one game determines all others.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

public section

variable {N : Type*}

/-- The disagreement point is zero, all payoffs are nonnegative, and the players can give up
payoffs.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §2, the domain with the disagreement
point zero. -/
@[expose] def IsNormalized (G : BargainingGame N) : Prop :=
  G.disagreement = 0 ∧ G.IsComprehensive

/-- **Separability.** If the payoffs of the game `K` are exactly the products of a payoff in `G` and
a payoff in `H`, then the solution of `K` is the product of the two solutions.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §4.4. -/
@[expose] def IsSeparable (φ : BargainingGame N → N → ℝ) : Prop :=
  ∀ G H K : BargainingGame N, G.IsNormalized → H.IsNormalized → K.IsNormalized →
    K.alternatives = image2 (· * ·) G.alternatives H.alternatives → φ K = φ G * φ H

theorem IsNormalized.nonneg {G : BargainingGame N} (hG : G.IsNormalized) {x : N → ℝ}
    (hx : x ∈ G.alternatives) : 0 ≤ x := hG.1 ▸ (hG.2 x hx).1

variable [Fintype N]

/-- The players share one unit. -/
@[expose] noncomputable def shareOne (N : Type*) [Fintype N] : BargainingGame N where
  alternatives := {x | 0 ≤ x ∧ ∑ i, x i ≤ 1}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : N → ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_Ici.inter (isClosed_le (f := fun x : N → ℝ => ∑ i, x i) (by fun_prop)
        continuous_const)) fun x hx => ⟨hx.1, fun i =>
        (Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ i)).trans hx.2⟩
  convex := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc s * ∑ i, x i + t * ∑ i, y i ≤ s * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx' hs) (mul_le_mul_of_nonneg_left hy' ht)
      _ = 1 := by rw [mul_one, mul_one, hst]
  disagreement_mem := ⟨le_rfl, by simp⟩
  exists_lt := by
    refine ⟨fun _ => 1 / (Fintype.card N + 1), ⟨fun _ => by positivity, ?_⟩, fun _ => by
      change (0 : ℝ) < _; positivity⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    linarith

theorem isNormalized_shareOne : (shareOne N).IsNormalized :=
  ⟨rfl, fun _ hx => ⟨hx.1, fun _ hy hyx => ⟨hy, (Finset.sum_le_sum fun i _ => hyx i).trans hx.2⟩⟩⟩

/-- **The dual game.** It contains the prices such that no agreement of `G` costs more than one
unit. -/
@[expose] noncomputable def dual (G : BargainingGame N) (hG : G.IsNormalized) :
    BargainingGame N where
  alternatives := {t | 0 ≤ t ∧ ∀ x ∈ G.alternatives, ∑ i, x i * t i ≤ 1}
  disagreement := 0
  isCompact := by
    obtain ⟨p, hp, hlt⟩ := G.exists_lt
    have hpos (i : N) : 0 < p i := by simpa [hG.1] using hlt i
    refine (isCompact_Icc (a := (0 : N → ℝ)) (b := fun i => (p i)⁻¹)).of_isClosed_subset ?_
      fun t ht => ⟨ht.1, fun i => ?_⟩
    · simp only [ofPred_and, ofPred_forall]
      exact isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const)
    · change t i ≤ (p i)⁻¹
      rw [← one_div, le_div_iff₀ (hpos i), mul_comm]
      exact (Finset.single_le_sum (f := fun i => p i * t i)
        (fun i _ => mul_nonneg (hpos i).le (ht.1 i)) (Finset.mem_univ i)).trans (ht.2 p hp)
  convex := by
    rintro t ⟨ht, ht'⟩ u ⟨hu, hu'⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (ht i)) (mul_nonneg hb (hu i)), fun x hx => ?_⟩
    calc ∑ i, x i * (a • t + b • u) i = a * ∑ i, x i * t i + b * ∑ i, x i * u i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (ht' x hx) ha)
          (mul_le_mul_of_nonneg_left (hu' x hx) hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  disagreement_mem := ⟨le_rfl, fun x _ => by simp⟩
  exists_lt := by
    obtain ⟨M, hM⟩ := G.isCompact.isBounded.subset_closedBall 0
    have hbound {x : N → ℝ} (hx : x ∈ G.alternatives) (i : N) : x i ≤ |M| := by
      have := hM hx
      rw [mem_closedBall_zero_iff] at this
      exact (le_abs_self _).trans ((norm_le_pi_norm x i).trans (this.trans (le_abs_self M)))
    refine ⟨fun _ => 1 / (Fintype.card N * |M| + 1), ⟨fun _ => by positivity, fun x hx => ?_⟩,
      fun _ => by change (0 : ℝ) < _; positivity⟩
    rw [← Finset.sum_mul, mul_one_div, div_le_one (by positivity)]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbound hx i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith

theorem isNormalized_dual {G : BargainingGame N} (hG : G.IsNormalized) :
    (G.dual hG).IsNormalized :=
  ⟨rfl, fun _ ht => ⟨ht.1, fun _ hu hut => ⟨hu, fun x hx => (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hut i) (hG.nonneg hx i)).trans (ht.2 x hx)⟩⟩⟩

/-- **A game times its dual game.** The products of an agreement and a price vector are exactly the
ways to share one unit. -/
theorem shareOne_eq_image2_dual {G : BargainingGame N} (hG : G.IsNormalized) :
    (shareOne N).alternatives = image2 (· * ·) G.alternatives (G.dual hG).alternatives := by
  refine Subset.antisymm ?_ ?_
  · -- The products form a closed set, so positive shares are enough.
    have hclosed : IsClosed (image2 (· * ·) G.alternatives (G.dual hG).alternatives) := by
      rw [← image_prod]
      exact ((G.isCompact.prod (G.dual hG).isCompact).image continuous_mul).isClosed
    have hpos {w : N → ℝ} (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i ≤ 1) :
        w ∈ image2 (· * ·) G.alternatives (G.dual hG).alternatives := by
      have hlt := disagreement_lt_weightedNashSolution hw G
      have hmem := ((isWelfare_weightedProduct hw).isWelfareSolution_welfareSolution G).1
      have h := (eq_weightedNashSolution_iff_sum_le hw hmem hlt).1 rfl
      change ∀ y ∈ G.alternatives, ∑ i, w i * ((y i - G.disagreement i) /
        (G.weightedNashSolution w i - G.disagreement i)) ≤ ∑ i, w i at h
      change G.weightedNashSolution w ∈ G.alternatives at hmem
      set x := G.weightedNashSolution w
      have hx (i : N) : 0 < x i := by simpa [hG.1] using hlt i
      refine ⟨x, hmem, fun i => w i / x i, ⟨fun i => (div_pos (hw i) (hx i)).le, fun y hy => ?_⟩,
        funext fun i => mul_div_cancel₀ _ (hx i).ne'⟩
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) ((h y hy).trans hsum)
      simp only [hG.1, Pi.zero_apply, sub_zero]
      ring
    intro w hw
    obtain ⟨p, hp, hlt⟩ := (shareOne N).exists_lt
    have hlim : Filter.Tendsto (fun t : ℝ => (1 - t) • w + t • p) (nhdsWithin 0 (Ioi 0))
        (nhds w) := by
      have : Continuous fun t : ℝ => (1 - t) • w + t • p := by fun_prop
      have := this.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hclosed.mem_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    refine hpos (fun i => ?_)
      ((shareOne N).convex hw hp (sub_nonneg.2 ht.2) ht.1.le (by ring)).2
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (hw.1 i))
      (mul_pos ht.1 (hlt i))
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    exact ⟨mul_nonneg (hG.nonneg hx) ht.1, ht.2 x hx⟩

/-- The solution of one game gives a bound for the agreements of all others. -/
private theorem IsSeparable.sum_le {φ : BargainingGame N → N → ℝ} (h : IsSeparable φ)
    (hmem : ∀ G : BargainingGame N, G.IsNormalized → φ G ∈ G.alternatives)
    (hpos : ∀ i, 0 < φ (shareOne N) i) {G : BargainingGame N} (hG : G.IsNormalized) :
    (∀ i, 0 < φ G i) ∧ ∀ x ∈ G.alternatives, ∑ i, φ (shareOne N) i * (x i / φ G i) ≤ 1 := by
  have hmul := h G (G.dual hG) _ hG (isNormalized_dual hG) isNormalized_shareOne
    (shareOne_eq_image2_dual hG)
  have hφ (i : N) : 0 < φ G i := by
    refine lt_of_le_of_ne (hG.nonneg (hmem G hG) i) fun h0 => (hpos i).ne' ?_
    rw [hmul, Pi.mul_apply, ← h0]
    exact zero_mul _
  refine ⟨hφ, fun x hx => ?_⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    ((hmem _ (isNormalized_dual hG)).2 x hx)
  rw [hmul, Pi.mul_apply]
  have := (hφ i).ne'
  field_simp

/-- Efficient shares sum to one. -/
private theorem sum_eq_one [Nonempty N] {w : N → ℝ} (hw : w ∈ (shareOne N).alternatives)
    (h : (shareOne N).IsEfficient w) : ∑ i, w i = 1 := by
  classical
  refine le_antisymm hw.2 (le_of_not_gt fun hlt => ?_)
  have i := Classical.arbitrary N
  have hge : w ≤ w + Pi.single i (1 - ∑ i, w i) :=
    le_add_of_nonneg_right (Pi.single_nonneg.2 (sub_nonneg.2 hlt.le))
  have := congrFun (h _ ⟨hw.1.trans hge, by simp [Finset.sum_add_distrib]⟩ hge) i
  simp only [Pi.add_apply, Pi.single_eq_same] at this
  linarith

/-- The weighted Nash solutions are separable. -/
theorem isSeparable_weightedNashSolution {w : N → ℝ} (hw : ∀ i, 0 < w i) :
    IsSeparable (weightedNashSolution w) := by
  intro G H K hG hH hK h
  have hW := isWelfare_weightedProduct hw
  have hx := hW.isWelfareSolution_welfareSolution G
  have hy := hW.isWelfareSolution_welfareSolution H
  have hx₀ := hG.nonneg hx.1
  have hy₀ := hH.nonneg hy.1
  refine (hW.isWelfareSolution_iff_eq.1 ⟨?_, ?_, fun z hz _ => ?_⟩).symm
  · rw [h]
    exact mem_image2_of_mem hx.1 hy.1
  · rw [hK.1]
    exact mul_nonneg hx₀ hy₀
  · rw [h] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    have ha₀ := hG.nonneg ha
    have hb₀ := hH.nonneg hb
    have h₁ := hx.2.2 a ha (hG.1 ▸ ha₀)
    have h₂ := hy.2.2 b hb (hH.1 ▸ hb₀)
    rw [hG.1, sub_zero, sub_zero] at h₁
    rw [hH.1, sub_zero, sub_zero] at h₂
    have hnn {g : N → ℝ} (hg : 0 ≤ g) : 0 ≤ weightedProduct w g :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hg i) _
    rw [hK.1, sub_zero, sub_zero]
    exact (weightedProduct_mul ha₀ hb₀).trans_le ((mul_le_mul h₁ h₂ (hnn hb₀) (hnn hx₀)).trans_eq
      (weightedProduct_mul hx₀ hy₀).symm)

/-- **Separable solutions without symmetry.** On normalized games, a solution is efficient, gives
everybody a gain, and is separable if and only if it is a weighted Nash solution for some positive
weights. -/
theorem isSeparable_iff_exists_weights [Nonempty N] {φ : BargainingGame N → N → ℝ} :
    ((∀ G : BargainingGame N, G.IsNormalized →
      φ G ∈ G.alternatives ∧ G.IsEfficient (φ G) ∧ ∀ i, 0 < φ G i) ∧ IsSeparable φ) ↔
      ∃ w : N → ℝ, (∀ i, 0 < w i) ∧ ∀ G : BargainingGame N, G.IsNormalized →
        φ G = G.weightedNashSolution w := by
  constructor
  · rintro ⟨h, hsep⟩
    have h₁ := h _ (isNormalized_shareOne (N := N))
    refine ⟨φ (shareOne N), h₁.2.2, fun G hG => ?_⟩
    obtain ⟨hpos, hle⟩ := hsep.sum_le (fun G hG => (h G hG).1) h₁.2.2 hG
    rw [eq_weightedNashSolution_iff_sum_le h₁.2.2 (h G hG).1 (by simpa [hG.1] using hpos),
      sum_eq_one h₁.1 h₁.2.1]
    simpa [hG.1] using hle
  · rintro ⟨w, hw, h⟩
    have hW := isWelfare_weightedProduct hw
    refine ⟨fun G hG => ?_, fun G H K hG hH hK hGH => ?_⟩
    · rw [h G hG]
      exact ⟨(hW.isWelfareSolution_welfareSolution G).1, hW.isEfficient G, fun i => by
        simpa [hG.1] using disagreement_lt_weightedNashSolution hw G i⟩
    · rw [h G hG, h H hH, h K hK]
      exact isSeparable_weightedNashSolution hw G H K hG hH hK hGH

/-- **The theorem of Binmore.** On normalized games, the Nash solution is the only solution that is
efficient, symmetric and separable. This is true for any number of players.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 11, for two players. -/
theorem isSeparable_iff_eq_nashSolution [Nonempty N] {φ : BargainingGame N → N → ℝ} :
    ((∀ G : BargainingGame N, G.IsNormalized → φ G ∈ G.alternatives ∧ G.IsEfficient (φ G) ∧
      (G.IsSymmetric → ∀ i j, φ G i = φ G j)) ∧ IsSeparable φ) ↔
      ∀ G : BargainingGame N, G.IsNormalized → φ G = G.nashSolution := by
  constructor
  · rintro ⟨h, hsep⟩ G hG
    have h₁ := h _ (isNormalized_shareOne (N := N))
    have hsym : (shareOne N).IsSymmetric := ⟨fun _ _ => rfl, fun x hx π => ⟨fun i => hx.1 (π i),
      (Equiv.sum_comp π x).trans_le hx.2⟩⟩
    have hsum := sum_eq_one h₁.1 h₁.2.1
    have hcard : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
    have hval (i : N) : φ (shareOne N) i = (Fintype.card N : ℝ)⁻¹ := by
      rw [Finset.sum_congr rfl fun j _ => h₁.2.2 hsym j i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hsum
      exact eq_inv_of_mul_eq_one_right hsum
    have hpos (i : N) : 0 < φ (shareOne N) i := by rw [hval]; exact inv_pos.2 hcard
    obtain ⟨hφ, hle⟩ := hsep.sum_le (fun G hG => (h G hG).1) hpos hG
    refine isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le (h G hG).1
      (by simpa [hG.1] using hφ)).2 fun y hy => ?_)
    have := hle y hy
    simp only [hval, ← Finset.mul_sum] at this
    rw [inv_mul_le_iff₀ hcard, mul_one] at this
    simpa [hG.1] using this
  · intro h
    refine ⟨fun G hG => ?_, fun G H K hG hH hK hGH => ?_⟩
    · rw [h G hG]
      exact ⟨G.isNashSolution_nashSolution.1, G.isEfficient_nashSolution, nashSolution_apply_eq⟩
    · rw [h G hG, h H hH, h K hK]
      have := isSeparable_weightedNashSolution (w := (1 : N → ℝ)) (fun _ => one_pos) G H K hG hH hK
        hGH
      simpa only [weightedNashSolution_one] using this

end

end BargainingGame

end GameTheoryLib
