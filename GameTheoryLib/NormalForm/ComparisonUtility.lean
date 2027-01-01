module

public import GameTheoryLib.NormalForm.ExpectedUtility
public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Analysis.Convex.Hull

import GameTheoryLib.MathlibExtras.SimplexProduct
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Preferences that can go in a circle

Expected utility gives every lottery one number. Then the preferences cannot go in a circle. Here
the number `φ p q` belongs to a pair of lotteries. It says how much better `p` is than `q`, and
`φ q p` is its negative. The function `φ` is linear in the probabilities of both lotteries. It is
called skew-symmetric and bilinear (SSB).

* Two such functions describe the same strict preference if and only if they are equal up to a
  positive factor (`IsComparisonUtility.pos_iff_pos_iff`).
* The preferences can go in a circle. But among all mixtures of finitely many lotteries, there is
  one that is at least as good as all others (`IsComparisonUtility.exists_forall_nonneg`).
* Each finite game with such players has a Nash equilibrium
  (`IsComparisonUtility.exists_equilibrium`).
* If each lottery also has a positive weight, then `p` is better than `q` if it has the larger value
  per weight (`isComparisonUtility_weighted`, `weighted_pos_iff`). These preferences have no
  circles.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §5, after Kreweras (1961), Fishburn (1982, 1984) and Chew (1983).
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Set
open StrategicGame (deviate)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {φ ψ : E → E → ℝ}

/-- The number `φ p q` says how much better the lottery `p` is than the lottery `q`. It is
skew-symmetric, and linear in the probabilities of the first lottery. So it is also linear in the
probabilities of the second one. -/
structure IsComparisonUtility (C : Set E) (φ : E → E → ℝ) : Prop where
  /-- If we exchange the lotteries, then the number changes its sign. -/
  skew : ∀ p ∈ C, ∀ q ∈ C, φ q p = -φ p q
  /-- The number is linear in the probabilities of the first lottery. -/
  linear : ∀ q ∈ C, IsLinearUtility C fun p => φ p q

namespace IsComparisonUtility

/-- No lottery is better than itself. -/
theorem self (h : IsComparisonUtility C φ) {p : E} (hp : p ∈ C) : φ p p = 0 := by
  linarith [h.skew p hp p hp]

/-- A comparison is linear in the probabilities of the second lottery. -/
theorem linear_right (hC : Convex ℝ C) (h : IsComparisonUtility C φ) {p : E} (hp : p ∈ C) :
    IsLinearUtility C (φ p) := by
  intro q hq r hr t h₀ h₁
  have hm : t • q + (1 - t) • r ∈ C := hC hq hr h₀ (sub_nonneg.2 h₁) (by ring)
  have := h.linear p hp q hq r hr t h₀ h₁
  simp only at this
  rw [h.skew _ hm p hp, this, h.skew p hp q hq, h.skew p hp r hr]
  ring

/-- A multiple of a comparison utility is a comparison utility. -/
theorem const_mul (h : IsComparisonUtility C φ) (c : ℝ) :
    IsComparisonUtility C fun p q => c * φ p q := by
  refine ⟨fun p hp q hq => by rw [h.skew p hp q hq, mul_neg], fun q hq p hp r hr t h₀ h₁ => ?_⟩
  have := h.linear q hq p hp r hr t h₀ h₁
  simp only at this ⊢
  rw [this]
  ring

/-- If `φ` and `ψ` describe the same strict preference, then they are zero for the same pairs. -/
private theorem eq_zero (h : IsComparisonUtility C φ) (h' : IsComparisonUtility C ψ)
    (hs : ∀ p ∈ C, ∀ q ∈ C, 0 < φ p q ↔ 0 < ψ p q) {p q : E} (hp : p ∈ C) (hq : q ∈ C)
    (h₀ : φ p q = 0) : ψ p q = 0 := by
  have h₁ := hs p hp q hq
  have h₂ := hs q hq p hp
  rw [h.skew p hp q hq, h'.skew p hp q hq] at h₂
  rw [h₀] at h₁ h₂
  simp only [lt_irrefl, neg_zero, false_iff, not_lt] at h₁ h₂
  linarith

/-- If `x` is worse than `z` and `y` is better, then the ratios of the two functions agree. To see
this, mix `x` and `y` such that the mixture is as good as `z`. -/
private theorem ratio (hC : Convex ℝ C) (h : IsComparisonUtility C φ)
    (h' : IsComparisonUtility C ψ) (hs : ∀ p ∈ C, ∀ q ∈ C, 0 < φ p q ↔ 0 < ψ p q) {z x y : E}
    (hz : z ∈ C) (hx : x ∈ C) (hy : y ∈ C) (h₁ : 0 < φ z x) (h₂ : φ z y < 0) :
    ψ z x * φ z y = ψ z y * φ z x := by
  have hd : 0 < φ z x - φ z y := by linarith
  have ht₀ : 0 ≤ -φ z y / (φ z x - φ z y) := div_nonneg (by linarith) hd.le
  have ht₁ : -φ z y / (φ z x - φ z y) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hm := hC hx hy ht₀ (sub_nonneg.2 ht₁) (by ring)
  have h₃ := h.linear_right hC hz x hx y hy _ ht₀ ht₁
  have h₄ := h'.linear_right hC hz x hx y hy _ ht₀ ht₁
  rw [eq_zero h h' hs hz hm (by rw [h₃]; field_simp; ring)] at h₄
  field_simp at h₄
  linear_combination h₄

/-- If `a` is better than `b`, then the ratio for `a` and any `q` is the same as for `a` and `b`,
and also for `b` and any `q`. -/
private theorem ratio_pair (hC : Convex ℝ C) (h : IsComparisonUtility C φ)
    (h' : IsComparisonUtility C ψ) (hs : ∀ p ∈ C, ∀ q ∈ C, 0 < φ p q ↔ 0 < ψ p q) {a b q : E}
    (ha : a ∈ C) (hb : b ∈ C) (hq : q ∈ C) (hab : 0 < φ a b) :
    ψ a q * φ a b = ψ a b * φ a q ∧ ψ b q * φ a b = ψ a b * φ b q := by
  have key (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) :
      (t * ψ a q + (1 - t) * ψ b q) * φ a b = ψ a b * (t * φ a q + (1 - t) * φ b q) := by
    have hm : t • a + (1 - t) • b ∈ C := hC ha hb h₀.le (sub_nonneg.2 h₁.le) (by ring)
    have e₁ {r : E} (hr : r ∈ C) := h.linear r hr a ha b hb t h₀.le h₁.le
    have e₂ {r : E} (hr : r ∈ C) := h'.linear r hr a ha b hb t h₀.le h₁.le
    simp only at e₁ e₂
    have ha₁ : φ (t • a + (1 - t) • b) a = -((1 - t) * φ a b) := by
      rw [e₁ ha, h.self ha, h.skew a ha b hb]; ring
    have ha₂ : ψ (t • a + (1 - t) • b) a = -((1 - t) * ψ a b) := by
      rw [e₂ ha, h'.self ha, h'.skew a ha b hb]; ring
    have hb₁ : φ (t • a + (1 - t) • b) b = t * φ a b := by rw [e₁ hb, h.self hb]; ring
    have hb₂ : ψ (t • a + (1 - t) • b) b = t * ψ a b := by rw [e₂ hb, h'.self hb]; ring
    have hn : φ (t • a + (1 - t) • b) a < 0 := by
      rw [ha₁]; exact neg_lt_zero.2 (mul_pos (by linarith) hab)
    have hp : 0 < φ (t • a + (1 - t) • b) b := by rw [hb₁]; exact mul_pos h₀ hab
    rw [← e₁ hq, ← e₂ hq]
    rcases lt_trichotomy (φ (t • a + (1 - t) • b) q) 0 with hlt | heq | hgt
    · have := ratio hC h h' hs hm hb hq hp hlt
      rw [hb₁, hb₂] at this
      exact mul_left_cancel₀ h₀.ne' (by linear_combination -this)
    · rw [heq, eq_zero h h' hs hm hq heq]
      ring
    · have := ratio hC h h' hs hm hq ha hgt hn
      rw [ha₁, ha₂] at this
      exact mul_left_cancel₀ (by linarith : 1 - t ≠ 0) (by linear_combination -this)
  have k₁ := key (1 / 2) (by norm_num) (by norm_num)
  have k₂ := key (1 / 3) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- **Uniqueness.** Two comparison utilities describe the same strict preference if and only if one
is a positive multiple of the other.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §5. The proof is our own. -/
theorem pos_iff_pos_iff (hC : Convex ℝ C) (h : IsComparisonUtility C φ)
    (h' : IsComparisonUtility C ψ) :
    (∀ p ∈ C, ∀ q ∈ C, 0 < φ p q ↔ 0 < ψ p q) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ p ∈ C, ∀ q ∈ C, ψ p q = c * φ p q := by
  refine ⟨fun hs => ?_, fun ⟨c, hc, he⟩ p hp q hq => by
    rw [he p hp q hq, mul_pos_iff_of_pos_left hc]⟩
  by_cases hex : ∃ a ∈ C, ∃ b ∈ C, 0 < φ a b
  swap
  · push Not at hex
    refine ⟨1, one_pos, fun p hp q hq => ?_⟩
    have h₀ : φ p q = 0 := (hex p hp q hq).antisymm (by
      linarith [hex q hq p hp, h.skew p hp q hq])
    rw [h₀, eq_zero h h' hs hp hq h₀, mul_zero]
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  refine ⟨ψ a b / φ a b, div_pos ((hs a ha b hb).1 hab) hab, fun p hp q hq => ?_⟩
  suffices ψ p q * φ a b = ψ a b * φ p q by field_simp; exact this
  -- The ratio goes from `x` to each `p` that is not equally good.
  have step {x p : E} (hx : x ∈ C) (hp : p ∈ C) (hxp : φ x p ≠ 0)
      (hxq : ∀ q ∈ C, ψ x q * φ a b = ψ a b * φ x q) : ψ p q * φ a b = ψ a b * φ p q := by
    have h₁ : ψ p q * φ x p = ψ x p * φ p q := by
      rcases hxp.lt_or_gt with hlt | hgt
      · have := (ratio_pair hC h h' hs hp hx hq (by rw [h.skew x hx p hp]; linarith)).1
        rw [h.skew x hx p hp, h'.skew x hx p hp] at this
        linarith
      · exact (ratio_pair hC h h' hs hx hp hq hgt).2
    exact mul_right_cancel₀ hxp (by linear_combination φ a b * h₁ + φ p q * hxq p hp)
  have hA (q : E) (hq : q ∈ C) := (ratio_pair hC h h' hs ha hb hq hab).1
  have hB (q : E) (hq : q ∈ C) := (ratio_pair hC h h' hs ha hb hq hab).2
  by_cases hbp : φ b p = 0
  swap
  · exact step hb hp hbp hB
  -- Otherwise, use the middle between `p` and `a`.
  have hm : (1 / 2 : ℝ) • p + (1 - 1 / 2 : ℝ) • a ∈ C :=
    hC hp ha (by norm_num) (by norm_num) (by norm_num)
  have e₁ := h.linear_right hC hb p hp a ha (1 / 2) (by norm_num) (by norm_num)
  have e₂ := h.linear q hq p hp a ha (1 / 2) (by norm_num) (by norm_num)
  have e₃ := h'.linear q hq p hp a ha (1 / 2) (by norm_num) (by norm_num)
  have := step hb hm (by rw [e₁, hbp, h.skew a ha b hb]; intro h₀; linarith) hB
  simp only at e₂ e₃
  rw [e₂, e₃] at this
  linarith [hA q hq]

/-- **A best lottery.** The preferences can go in a circle. But among the mixtures of finitely many
lotteries, one is at least as good as all others.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §5, after Kreweras (1961). -/
theorem exists_forall_nonneg (hC : Convex ℝ C) (h : IsComparisonUtility C φ) {s : Set E}
    (hs : s.Finite) (hne : s.Nonempty) (hsC : s ⊆ C) :
    ∃ p ∈ convexHull ℝ s, ∀ q ∈ convexHull ℝ s, 0 ≤ φ p q := by
  have := hs.fintype
  have : Nonempty s := hne.to_subtype
  have hsub : convexHull ℝ s ⊆ C := convexHull_min hsC hC
  obtain ⟨w, hw⟩ := exists_forall_iConvexComb_le (ι := Unit) (A := fun _ => s)
    (F := fun w _ x => ∑ y : s, (w ()).weights y * φ x y) fun _ x =>
      continuous_finsetSum _ fun y _ => ((StdSimplex.continuous_weights_apply ℝ y).comp
        (continuous_apply ())).mul continuous_const
  have h₀ (y : s) : 0 ≤ (w ()).weights y := (w ()).nonneg y
  have h₁ : ∑ y : s, (w ()).weights y = 1 := by
    simp
  have hp : ∑ y : s, (w ()).weights y • (y : E) ∈ convexHull ℝ s :=
    (convex_convexHull ℝ s).sum_mem (fun y _ => h₀ y) h₁ fun y _ => subset_convexHull ℝ s y.2
  have hlin (x : E) (hx : x ∈ C) :
      φ x (∑ y : s, (w ()).weights y • (y : E)) = ∑ y : s, (w ()).weights y * φ x y :=
    (h.linear_right hC hx).map_sum hC (fun y _ => h₀ y) h₁ fun y _ => hsC y.2
  refine ⟨_, hp, fun q hq => ?_⟩
  -- The value of the best lottery against itself is zero.
  have hzero : (w ()).iConvexComb (fun x : s => ∑ y : s, (w ()).weights y * φ x y) = 0 := by
    rw [iConvexComb_eq_univ_sum, ← h.self (hsub hp),
      (h.linear _ (hsub hp)).map_sum hC (fun y _ => h₀ y) h₁ fun y _ => hsC y.2]
    exact Finset.sum_congr rfl fun x _ => by rw [hlin x (hsC x.2)]
  have hvert (x : s) : φ x (∑ y : s, (w ()).weights y • (y : E)) ≤ 0 := by
    have := hw () (.single x)
    rw [hzero, iConvexComb_single] at this
    rwa [hlin x (hsC x.2)]
  rw [h.skew q (hsub hq) _ (hsub hp), neg_nonneg]
  -- The lotteries that are not better form a convex set.
  have hconv : Convex ℝ {q ∈ C | φ q (∑ y : s, (w ()).weights y • (y : E)) ≤ 0} := by
    intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    refine ⟨hC hx.1 hy.1 ha hb hab, ?_⟩
    have := h.linear _ (hsub hp) x hx.1 y hy.1 a ha (by linarith)
    simp only at this
    rw [this]
    nlinarith [mul_nonneg ha (neg_nonneg.2 hx.2), mul_nonneg hb (neg_nonneg.2 hy.2)]
  have hsq : s ⊆ {q ∈ C | φ q (∑ y : s, (w ()).weights y • (y : E)) ≤ 0} :=
    fun x hx => ⟨hsC hx, hvert ⟨x, hx⟩⟩
  exact (convexHull_min hsq hconv hq).2

end IsComparisonUtility

/-- The lottery over outcomes if each player `i` uses the mixed strategy `μ i`, and the actions `s`
lead to the outcome or lottery `g s`. -/
@[expose] noncomputable def mixedOutcome {N : Type*} [Fintype N] [DecidableEq N] {A : N → Type*}
    [∀ i, Fintype (A i)] (g : (∀ i, A i) → E) (μ : ∀ i, MixedStrategy (A i)) : E :=
  ∑ s, (∏ i, (μ i).weights (s i)) • g s

section Game

variable {N : Type*} [Fintype N] [DecidableEq N] {A : N → Type*} [∀ i, Fintype (A i)]

/-- The probabilities of all action profiles have the sum one. -/
private theorem sum_prod_weights (μ : ∀ i, MixedStrategy (A i)) :
    ∑ s : ∀ i, A i, ∏ i, (μ i).weights (s i) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => by simp

/-- **Nash equilibrium without expected utility.** In a finite game, each player `i` compares
lotteries with their own comparison utility `φ i`. Then there are mixed strategies from which no
player has a better deviation.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §5, after Kreweras (1961) and
Fishburn and Rosenthal (1986). -/
theorem IsComparisonUtility.exists_equilibrium [∀ i, Nonempty (A i)] (hC : Convex ℝ C)
    {φ : N → E → E → ℝ} (h : ∀ i, IsComparisonUtility C (φ i)) {g : (∀ i, A i) → E}
    (hg : ∀ s, g s ∈ C) :
    ∃ μ : ∀ i, MixedStrategy (A i), ∀ i (p : MixedStrategy (A i)),
      0 ≤ φ i (mixedOutcome g μ) (mixedOutcome g (Function.update μ i p)) := by
  have h₀ (μ : ∀ i, MixedStrategy (A i)) (s : ∀ i, A i) : 0 ≤ ∏ i, (μ i).weights (s i) :=
    Finset.prod_nonneg fun i _ => (μ i).nonneg _
  have hmem (μ : ∀ i, MixedStrategy (A i)) : mixedOutcome g μ ∈ C :=
    hC.sum_mem (fun s _ => h₀ μ s) (sum_prod_weights μ) fun s _ => hg s
  -- Compare all outcomes with the outcome of `μ`. This is a usual game.
  let G (μ : ∀ i, MixedStrategy (A i)) : StrategicGame N ℝ :=
    { strategy := A, payoff := fun s i => φ i (g s) (mixedOutcome g μ) }
  have hG (μ ν : ∀ i, MixedStrategy (A i)) (i : N) :
      φ i (mixedOutcome g ν) (mixedOutcome g μ) = (G μ).expectedPayoff ν i := by
    let : ∀ j, Fintype ((G μ).strategy j) := fun j => inferInstanceAs (Fintype (A j))
    rw [(G μ).expectedPayoff_eq_sum]
    exact ((h i).linear _ (hmem μ)).map_sum hC (fun s _ => h₀ ν s) (sum_prod_weights ν)
      fun s _ => hg s
  have hcont (i : N) (a : A i) : Continuous fun μ : ∀ i, MixedStrategy (A i) =>
      (G μ).expectedPayoff (Function.update μ i (.single a)) i := by
    have hφ (s : ∀ i, A i) (μ : ∀ i, MixedStrategy (A i)) : φ i (g s) (mixedOutcome g μ) =
        ∑ t : ∀ i, A i, (∏ j, (μ j).weights (t j)) * φ i (g s) (g t) :=
      ((h i).linear_right hC (hg s)).map_sum hC (fun t _ => h₀ μ t) (sum_prod_weights μ)
        fun t _ => hg t
    have hw (s : ∀ i, A i) (j : N) :
        Continuous fun μ : ∀ i, MixedStrategy (A i) => (μ j).weights (s j) :=
      (StdSimplex.continuous_weights_apply ℝ (s j)).comp (continuous_apply j)
    simp only [← hG]
    have e (μ : ∀ i, MixedStrategy (A i)) :
        φ i (mixedOutcome g (Function.update μ i (.single a))) (mixedOutcome g μ) =
        ∑ s : ∀ i, A i, (∏ j, (Function.update μ i (.single a) j).weights (s j)) *
          ∑ t : ∀ i, A i, (∏ j, (μ j).weights (t j)) * φ i (g s) (g t) := by
      refine (((h i).linear _ (hmem μ)).map_sum hC (fun s _ => h₀ _ s) (sum_prod_weights _)
        fun s _ => hg s).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [hφ]
    simp only [e]
    refine continuous_finsetSum _ fun s _ => .mul (continuous_finsetProd _ fun j _ => ?_)
      (continuous_finsetSum _ fun t _ => .mul (continuous_finsetProd _ fun j _ => hw t j)
        continuous_const)
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      exact continuous_const
    · simp only [Function.update_of_ne hj]
      exact hw s j
  obtain ⟨μ, hμ⟩ := exists_forall_iConvexComb_le
    (F := fun μ i a => (G μ).expectedPayoff (Function.update μ i (.single a)) i) hcont
  refine ⟨μ, fun i p => ?_⟩
  have h₁ := (G μ).expectedPayoff_update μ i p
  have h₂ := (G μ).expectedPayoff_update μ i (μ i)
  simp only [deviate, Function.update_eq_self] at h₁ h₂
  have h₃ := hμ i p
  rw [(h i).skew _ (hmem _) _ (hmem _), neg_nonneg, hG]
  refine (h₁.trans_le h₃).trans_eq (h₂.symm.trans ?_)
  rw [← hG, (h i).self (hmem μ)]

end Game

/-- Each outcome has a value `u`, and a weight `w`. The first lottery is better if its value is
larger than the value of the second one, and both are measured in units of their weights.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §5, after Chew (1983). -/
theorem isComparisonUtility_weighted {u w : E → ℝ} (hu : IsLinearUtility C u)
    (hw : IsLinearUtility C w) : IsComparisonUtility C fun p q => u p * w q - u q * w p := by
  refine ⟨fun p _ q _ => by ring, fun q _ p hp r hr t h₀ h₁ => ?_⟩
  simp only [hu p hp r hr t h₀ h₁, hw p hp r hr t h₀ h₁]
  ring

omit [AddCommGroup E] [Module ℝ E] in
/-- With positive weights, the better lottery has the larger value per weight. -/
theorem weighted_pos_iff {u w : E → ℝ} {p q : E} (hp : 0 < w p) (hq : 0 < w q) :
    0 < u p * w q - u q * w p ↔ u q / w q < u p / w p := by
  rw [div_lt_div_iff₀ hq hp, sub_pos]

/-- For finitely many outcomes, the comparison utilities are the mean values of a comparison of two
outcomes that are drawn independently.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §5. -/
theorem isComparisonUtility_lotteries_iff {O : Type*} [Fintype O] {φ : (O → ℝ) → (O → ℝ) → ℝ} :
    IsComparisonUtility (lotteries O) φ ↔ ∃ f : O → O → ℝ, (∀ x y, f y x = -f x y) ∧
      ∀ p ∈ lotteries O, ∀ q ∈ lotteries O, φ p q = ∑ x, ∑ y, p x * q y * f x y := by
  classical
  have hC := convex_lotteries O
  have hsum (p : O → ℝ) : ∑ o, p o • (Pi.single o 1 : O → ℝ) = p := by
    ext o
    simp [Finset.sum_apply, Pi.single_apply]
  constructor
  · intro h
    refine ⟨fun x y => φ (Pi.single x 1) (Pi.single y 1), fun x y =>
      h.skew _ (single_mem_lotteries x) _ (single_mem_lotteries y), fun p hp q hq => ?_⟩
    have h₁ := (h.linear q hq).map_sum hC (fun o _ => hp.1 o) hp.2
      fun o _ => single_mem_lotteries o
    rw [hsum] at h₁
    rw [h₁]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h₂ := (h.linear_right hC (single_mem_lotteries x)).map_sum hC (fun o _ => hq.1 o) hq.2
      fun o _ => single_mem_lotteries o
    rw [hsum] at h₂
    rw [h₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · rintro ⟨f, hf, h⟩
    refine ⟨fun p hp q hq => ?_, fun q hq p hp r hr t h₀ h₁ => ?_⟩
    · rw [h p hp q hq, h q hq p hp, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [hf x y]; ring
    · have hm := hC hp hr h₀ (sub_nonneg.2 h₁) (by ring)
      simp only [h _ hm q hq, h p hp q hq, h r hr q hq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

end

end GameTheoryLib
