module

public import GameTheoryLib.Population.Revision

import GameTheoryLib.MathlibExtras.GlobalSolution
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of paths for rules of changing the action

If the rates of a rule are not negative and Lipschitz in the state, then a path starts at each
state, and it exists for all nonnegative times (`exists_isRevisionPath`). If the payoffs are
Lipschitz, then this holds for the excess payoff rule and for the comparison rule with an exponent
of at least `1`.

The proof extends the drift to all vectors. The extended equation has a solution. Its shares add up
to one. A share cannot become negative, because the drift of an action that is not in use is not
negative.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity MathlibExtras Set
open scoped NNReal

variable {A : Type*} [Fintype A] {G : PopulationGame A} {K : ℝ}
  {ρ : StdSimplex ℝ A → A → A → ℝ}

/-- The rates of a rule change by at most `K` times the `ℓ¹` distance of the states. -/
@[expose]
def IsLipschitzRule (ρ : StdSimplex ℝ A → A → A → ℝ) (K : ℝ) : Prop :=
  ∀ x y b a, |ρ x b a - ρ y b a| ≤ K * l1Dist x y

/-! ### A map to the simplex -/

private noncomputable def pos (w : A → ℝ) : ℝ := ∑ a, max 0 (w a)

private noncomputable def scale (w : A → ℝ) : ℝ := max 1 (pos w)

private theorem scale_pos (w : A → ℝ) : 0 < scale w := lt_max_of_lt_left one_pos

private noncomputable def numer (w : A → ℝ) (a : A) : ℝ :=
  max 0 (w a) + (scale w - pos w) / Fintype.card A

private theorem numer_nonneg (w : A → ℝ) (a : A) : 0 ≤ numer w a :=
  add_nonneg (le_max_left _ _) (div_nonneg (sub_nonneg.2 (le_max_right _ _)) (Nat.cast_nonneg _))

private theorem sum_numer [Nonempty A] (w : A → ℝ) : ∑ a, numer w a = scale w := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [numer, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn, ← pos]
  ring

/-- A Lipschitz map from all vectors to the simplex. It keeps the points of the simplex. -/
private noncomputable def toSimplex [Nonempty A] (w : A → ℝ) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a => numer w a / scale w
  nonneg a := div_nonneg (numer_nonneg w a) (scale_pos w).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, numer w a / scale w = 1
    rw [← Finset.sum_div, sum_numer, div_self (scale_pos w).ne']

private theorem toSimplex_weights [Nonempty A] (w : A → ℝ) (a : A) :
    (toSimplex w).weights a = numer w a / scale w := rfl

private theorem abs_max_sub_le (c r s : ℝ) : |max c r - max c s| ≤ |r - s| := by
  rw [max_comm c, max_comm c]
  exact abs_max_sub_max_le_abs r s c

private theorem l1Dist_toSimplex_le [Nonempty A] (w v : A → ℝ) :
    l1Dist (toSimplex w) (toSimplex v) ≤
      Fintype.card A * (3 + Fintype.card A) * ‖w - v‖ := by
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have hd (a : A) : |max 0 (w a) - max 0 (v a)| ≤ ‖w - v‖ :=
    (abs_max_sub_le _ _ _).trans (norm_le_pi_norm (w - v) a)
  have hS : |pos w - pos v| ≤ Fintype.card A * ‖w - v‖ := by
    rw [pos, pos, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hd a).trans_eq ?_)
    simp
  have hm : |scale w - scale v| ≤ Fintype.card A * ‖w - v‖ :=
    (abs_max_sub_le _ _ _).trans hS
  have hN (a : A) : |numer w a - numer v a| ≤ 3 * ‖w - v‖ := by
    have h₁ : numer w a - numer v a = (max 0 (w a) - max 0 (v a)) +
        ((scale w - scale v) - (pos w - pos v)) / Fintype.card A := by
      simp only [numer]
      ring
    have h₂ : |((scale w - scale v) - (pos w - pos v)) / Fintype.card A| ≤ 2 * ‖w - v‖ := by
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      refine (abs_sub _ _).trans ?_
      linarith
    rw [h₁]
    refine (abs_add_le _ _).trans ?_
    linarith [hd a]
  have key (a : A) : |(toSimplex w).weights a - (toSimplex v).weights a| ≤
      (3 + Fintype.card A) * ‖w - v‖ := by
    have hw := scale_pos w
    have hv := scale_pos v
    have h₁ : (toSimplex w).weights a - (toSimplex v).weights a =
        ((numer w a - numer v a) - (toSimplex v).weights a * (scale w - scale v)) / scale w := by
      rw [toSimplex_weights, toSimplex_weights]
      field_simp
      ring
    rw [h₁, abs_div, abs_of_pos hw]
    refine (div_le_self (abs_nonneg _) (le_max_left _ _)).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_of_nonneg ((toSimplex v).weights_nonneg a), add_mul]
    exact add_le_add (hN a) ((mul_le_of_le_one_left (abs_nonneg _)
      ((toSimplex v).weights_apply_le_one a)).trans hm)
  refine (Finset.sum_le_sum fun a _ => key a).trans_eq ?_
  simp [mul_assoc]

/-! ### Existence -/

/-- A function that starts at zero or above does not become negative, if it does not decrease while
it is not positive. -/
private theorem nonneg_of_deriv {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h₀ : 0 ≤ f 0)
    (hf' : ∀ t, 0 ≤ t → f t ≤ 0 → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  by_contra! hlt
  have hc : ContinuousOn f (Icc 0 t) := fun s hs =>
    (hf s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨s, ⟨⟨hs₀, hst⟩, hs⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ))))
    inter_subset_left).exists_isGreatest ⟨0, ⟨le_rfl, ht⟩, h₀⟩
  have hmono : MonotoneOn f (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (hc.mono (Icc_subset_Icc_left hs₀)) (f' := f') (fun q hq => ?_) fun q hq => ?_
    all_goals rw [interior_Icc] at hq
    · rw [interior_Icc]
      exact (hf q (hs₀.trans hq.1.le)).mono fun p hp => hs₀.trans hp.1.le
    · refine hf' q (hs₀.trans hq.1.le) (not_lt.1 fun hpos => ?_)
      exact absurd (hmax ⟨⟨hs₀.trans hq.1.le, hq.2.le⟩, hpos.le⟩) (not_le.2 hq.1)
  exact absurd ((show (0 : ℝ) ≤ f s from hs).trans (hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst))
    (not_le.2 hlt)

/-- The rates of a Lipschitz rule are bounded, and the drift is Lipschitz. -/
private theorem IsLipschitzRule.exists_bound (hK : IsLipschitzRule ρ K) (p : StdSimplex ℝ A) :
    ∃ L M : ℝ≥0, (∀ x a, |drift ρ x a| ≤ M) ∧
      ∀ x y a, |drift ρ x a - drift ρ y a| ≤ L * l1Dist x y := by
  let R : ℝ := |K| * 2 + ∑ b, ∑ a, |ρ p b a|
  have hR₀ : 0 ≤ R := by positivity
  have hR (x : StdSimplex ℝ A) (b a : A) : |ρ x b a| ≤ R := by
    have h₁ := (hK x p b a).trans (mul_le_mul (le_abs_self K) (l1Dist_le_two x p)
      (l1Dist_nonneg _ _) (abs_nonneg K))
    have h₂ : |ρ p b a| ≤ ∑ b, ∑ a, |ρ p b a| :=
      (Finset.single_le_sum (f := fun a => |ρ p b a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun b => ∑ a, |ρ p b a|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))
    have h₃ := abs_add_le (ρ x b a - ρ p b a) (ρ p b a)
    rw [sub_add_cancel] at h₃
    simp only [R]
    linarith
  have hprod (x y : StdSimplex ℝ A) (c a b d : A) :
      |x.weights c * ρ x b d - y.weights c * ρ y b d| ≤ (|K| + R) * l1Dist x y := by
    have h₁ : x.weights c * ρ x b d - y.weights c * ρ y b d =
        x.weights c * (ρ x b d - ρ y b d) + (x.weights c - y.weights c) * ρ y b d := by ring
    have h₂ : |x.weights c - y.weights c| ≤ l1Dist x y :=
      Finset.single_le_sum (f := fun c => |x.weights c - y.weights c|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have h₃ : |ρ x b d - ρ y b d| ≤ |K| * l1Dist x y :=
      (hK x y b d).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (l1Dist_nonneg _ _))
    rw [h₁, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (x.weights_nonneg c)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (x.weights_apply_le_one c)).trans h₃
    · rw [abs_mul, mul_comm]
      exact mul_le_mul (hR y b d) h₂ (abs_nonneg _) hR₀
  let n : ℝ := Fintype.card A
  have hdiff (x y : StdSimplex ℝ A) (a : A) :
      |drift ρ x a - drift ρ y a| ≤ 2 * n * (|K| + R) * l1Dist x y := by
    have h₁ : drift ρ x a - drift ρ y a =
        ∑ b, (x.weights b * ρ x b a - y.weights b * ρ y b a) -
          ∑ b, (x.weights a * ρ x a b - y.weights a * ρ y a b) := by
      simp only [drift, Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    have h₂ : |∑ b, (x.weights b * ρ x b a - y.weights b * ρ y b a)| ≤
        n * ((|K| + R) * l1Dist x y) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ =>
        hprod x y b a b a).trans_eq (by simp [n]))
    have h₃ : |∑ b, (x.weights a * ρ x a b - y.weights a * ρ y a b)| ≤
        n * ((|K| + R) * l1Dist x y) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ =>
        hprod x y a a a b).trans_eq (by simp [n]))
    rw [h₁]
    refine (abs_sub _ _).trans ?_
    linarith
  have hD : 0 ≤ 2 * n * (|K| + R) := by positivity
  refine ⟨⟨2 * n * (|K| + R), hD⟩, ⟨2 * n * (|K| + R) * 2 + ∑ a, |drift ρ p a|,
    add_nonneg (mul_nonneg hD zero_le_two) (Finset.sum_nonneg fun _ _ => abs_nonneg _)⟩,
    fun x a => ?_, hdiff⟩
  have h₁ := (hdiff x p a).trans (mul_le_mul_of_nonneg_left (l1Dist_le_two x p) hD)
  have h₂ : |drift ρ p a| ≤ ∑ a, |drift ρ p a| :=
    Finset.single_le_sum (f := fun a => |drift ρ p a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
  have h₃ := abs_add_le (drift ρ x a - drift ρ p a) (drift ρ p a)
  rw [sub_add_cancel] at h₃
  change |drift ρ x a| ≤ 2 * n * (|K| + R) * 2 + ∑ a, |drift ρ p a|
  linarith

/-- **Existence.** If the rates of a rule are not negative and Lipschitz in the state, then a path
starts at each state, and it exists for all nonnegative times. -/
theorem IsLipschitzRule.exists_isRevisionPath (hK : IsLipschitzRule ρ K)
    (hρ : ∀ x b a, 0 ≤ ρ x b a) (p : StdSimplex ℝ A) :
    ∃ x, IsRevisionPath ρ x ∧ x 0 = p := by
  have : Nonempty A := by
    by_contra hA
    have := not_nonempty_iff.1 hA
    simpa using p.total_of_fintype
  obtain ⟨L, M, hM, hL⟩ := hK.exists_bound p
  let n : ℝ≥0 := Fintype.card A
  have hlip : LipschitzWith (L * (n * (3 + n))) fun w : A → ℝ => drift ρ (toSimplex w) := by
    refine LipschitzWith.of_dist_le_mul fun w v => ?_
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    refine (hL _ _ a).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (l1Dist_toSimplex_le w v) L.coe_nonneg
  obtain ⟨w, hw₀, hw⟩ := exists_forall_hasDerivWithinAt_Ici hlip (L := M)
    (fun w => (pi_norm_le_iff_of_nonneg M.coe_nonneg).2 fun a => hM _ a) fun a => p.weights a
  have hwa (a : A) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => w s a) (drift ρ (toSimplex (w t)) a) (Ici 0) t :=
    hasDerivWithinAt_pi.1 (hw t ht) a
  -- The shares add up to one.
  have hsum (t : ℝ) (ht : 0 ≤ t) : ∑ a, w t a = 1 := by
    have h₁ := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun s => ∑ a, w s a) (f' := fun _ => 0) (fun s hs => by
        have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ => hwa a s hs
        rwa [sum_drift] at this) (fun _ _ => by simp) self_mem_Ici ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hw₀, p.total_of_fintype] at h₁
    exact h₁
  have hge (t : ℝ) (ht : 0 ≤ t) : 1 ≤ pos (w t) :=
    (hsum t ht).symm.le.trans (Finset.sum_le_sum fun a _ => le_max_right _ _)
  have hweights (t : ℝ) (ht : 0 ≤ t) (a : A) :
      (toSimplex (w t)).weights a = max 0 (w t a) / pos (w t) := by
    rw [toSimplex_weights, numer, scale, max_eq_right (hge t ht), sub_self, zero_div, add_zero]
  have hnonneg (a : A) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t a := by
    refine nonneg_of_deriv (hwa a) (by rw [hw₀]; exact p.weights_nonneg a) (fun s hs hle => ?_) ht
    rw [drift, hweights s hs a, max_eq_left hle, zero_div, zero_mul, sub_zero]
    exact Finset.sum_nonneg fun b _ => mul_nonneg ((toSimplex (w s)).weights_nonneg b) (hρ _ b a)
  have hx (t : ℝ) (ht : 0 ≤ t) (a : A) : (toSimplex (w t)).weights a = w t a := by
    have h₁ : pos (w t) = 1 := by
      rw [← hsum t ht]
      exact Finset.sum_congr rfl fun b _ => max_eq_right (hnonneg b t ht)
    rw [hweights t ht, h₁, div_one, max_eq_right (hnonneg a t ht)]
  refine ⟨fun t => toSimplex (w t), fun t ht a => ?_, ?_⟩
  · exact (hwa a t ht).congr (fun s hs => hx s hs a) (hx t ht a)
  · exact StdSimplex.weights_inj.1 (Finsupp.ext fun a => by rw [hx 0 le_rfl a, hw₀])

/-! ### The three rules -/

private theorem abs_groupPayoff_sub_le (hK : G.IsLipschitz K) (p : StdSimplex ℝ A) :
    ∃ D, ∀ x y, |G.groupPayoff x x - G.groupPayoff y y| ≤ D * l1Dist x y := by
  let M : ℝ := ∑ a, |G.payoff p a| + |K| * 2
  have hM (x : StdSimplex ℝ A) (a : A) : |G.payoff x a| ≤ M := by
    have h₁ := (hK x p a).trans (mul_le_mul (le_abs_self K) (l1Dist_le_two x p)
      (l1Dist_nonneg _ _) (abs_nonneg K))
    have h₂ : |G.payoff p a| ≤ ∑ a, |G.payoff p a| :=
      Finset.single_le_sum (f := fun a => |G.payoff p a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    have h₃ := abs_add_le (G.payoff x a - G.payoff p a) (G.payoff p a)
    rw [sub_add_cancel] at h₃
    simp only [M]
    linarith
  refine ⟨K + M, fun x y => ?_⟩
  have h₁ : G.groupPayoff x x - G.groupPayoff y y =
      ∑ a, (x.weights a * (G.payoff x a - G.payoff y a) +
        (x.weights a - y.weights a) * G.payoff y a) := by
    rw [groupPayoff_eq_sum, groupPayoff_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h₂ (a : A) : |x.weights a * (G.payoff x a - G.payoff y a) +
      (x.weights a - y.weights a) * G.payoff y a| ≤
        x.weights a * (K * l1Dist x y) + |x.weights a - y.weights a| * M := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (x.weights_nonneg a)]
      exact mul_le_mul_of_nonneg_left (hK x y a) (x.weights_nonneg a)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM y a) (abs_nonneg _)
  rw [h₁]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h₂ a)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, x.total_of_fintype, ← l1Dist]
  ring

/-- If payoffs are Lipschitz, then a path of the excess payoff rule starts at each state. -/
theorem IsLipschitz.exists_isRevisionPath_excessPayoffRule (hK : G.IsLipschitz K)
    (p : StdSimplex ℝ A) : ∃ x, IsRevisionPath G.excessPayoffRule x ∧ x 0 = p := by
  obtain ⟨D, hD⟩ := abs_groupPayoff_sub_le hK p
  refine IsLipschitzRule.exists_isRevisionPath (K := K + D) (fun x y b a => ?_)
    (fun x b a => le_max_left _ _) p
  refine (abs_max_sub_le _ _ _).trans ?_
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hK x y a) (hD x y))

/-- If payoffs are Lipschitz, then a path of the comparison rule starts at each state, for each
exponent of at least `1`. -/
theorem IsLipschitz.exists_isRevisionPath_comparisonRule (hK : G.IsLipschitz K) {γ : ℝ}
    (hγ : 1 ≤ γ) (p : StdSimplex ℝ A) :
    ∃ x, IsRevisionPath (G.comparisonRule γ) x ∧ x 0 = p := by
  -- All differences of payoffs are at most `R`.
  obtain ⟨R, hR⟩ : ∃ R, ∀ x b a, max 0 (G.payoff x a - G.payoff x b) ≤ R := by
    have hc (s : A × A) : Continuous fun x => max 0 (G.payoff x s.1 - G.payoff x s.2) :=
      continuous_const.max ((hK.continuous_payoff s.1).sub (hK.continuous_payoff s.2))
    choose C hC using fun s => (isCompact_range (hc s)).bddAbove
    obtain ⟨R, hR⟩ := (Set.finite_range C).bddAbove
    exact ⟨R, fun x b a => (hC (a, b) ⟨x, rfl⟩).trans (hR ⟨(a, b), rfl⟩)⟩
  have hpow {r s : ℝ} (hr : r ∈ Icc 0 R) (hs : s ∈ Icc 0 R) :
      |r ^ γ - s ^ γ| ≤ γ * R ^ (γ - 1) * |r - s| := by
    refine (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ => r ^ γ) (f' := fun r => γ * r ^ (γ - 1))
      (fun q _ => (Real.hasDerivAt_rpow_const (.inr hγ)).hasDerivWithinAt) (fun q hq => ?_) hs hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hq.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.1 hq.2 (by linarith)) (by linarith)
  refine IsLipschitzRule.exists_isRevisionPath (K := γ * R ^ (γ - 1) * (2 * K))
    (fun x y b a => ?_) (fun x b a => Real.rpow_nonneg (le_max_left _ _) _) p
  have hR₀ : 0 ≤ R := (le_max_left _ _).trans (hR p b a)
  refine (hpow ⟨le_max_left _ _, hR x b a⟩ ⟨le_max_left _ _, hR y b a⟩).trans ?_
  rw [mul_assoc (γ * R ^ (γ - 1))]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_le _ _ _).trans ?_)
    (mul_nonneg (by linarith) (Real.rpow_nonneg hR₀ _))
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith [hK x y a, hK x y b]

end

end GameTheoryLib.PopulationGame
