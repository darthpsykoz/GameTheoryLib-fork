module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GameTheoryLib.MathlibExtras.GlobalSolution
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differential equations on a product of simplices

A state consists of a distribution on a finite set `A θ` for each `θ`. Let `D x θ a` be the rate at
which the weight of `a` changes in the state `x`. If `D` is Lipschitz, the rates for each `θ` add up
to zero, and the rate of a weight that is zero is not negative, then a path starts at each state.
It exists for all nonnegative times (`exists_simplexPath`).

The proof extends the rates to all vectors. The extended equation has a solution. For each `θ`, its
coordinates add up to one, and no coordinate becomes negative.

The predicate `IsLipschitzOnStates` says that a function of the state is Lipschitz. It is closed
under sums, products and some other operations.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Set
open scoped NNReal

/-! ### Lipschitz functions of the state -/

section Lipschitz

variable {Θ : Type*} [Fintype Θ] {A : Θ → Type*} [∀ θ, Fintype (A θ)]
  {f g : (∀ θ, StdSimplex ℝ (A θ)) → ℝ}

/-- The function `f` changes by at most a constant times the sum of the `ℓ¹` distances. -/
@[expose] def IsLipschitzOnStates (f : (∀ θ, StdSimplex ℝ (A θ)) → ℝ) : Prop :=
  ∃ K, ∀ x y, |f x - f y| ≤ K * ∑ θ, l1Dist (x θ) (y θ)

namespace IsLipschitzOnStates

private theorem dist_nonneg (x y : ∀ θ, StdSimplex ℝ (A θ)) : 0 ≤ ∑ θ, l1Dist (x θ) (y θ) :=
  Finset.sum_nonneg fun _ _ => l1Dist_nonneg _ _

/-- A constant is Lipschitz. -/
theorem const (c : ℝ) : IsLipschitzOnStates fun _ : ∀ θ, StdSimplex ℝ (A θ) => c :=
  ⟨0, fun _ _ => by simp⟩

/-- A function with the same values is also Lipschitz. -/
theorem congr (hf : IsLipschitzOnStates f) (h : ∀ x, f x = g x) : IsLipschitzOnStates g :=
  funext h ▸ hf

/-- Each weight is Lipschitz. -/
theorem weights (θ : Θ) (a : A θ) :
    IsLipschitzOnStates fun x : ∀ θ, StdSimplex ℝ (A θ) => (x θ).weights a := by
  refine ⟨1, fun x y => ?_⟩
  rw [one_mul]
  exact (Finset.single_le_sum (f := fun a => |(x θ).weights a - (y θ).weights a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun θ => l1Dist (x θ) (y θ)) (fun _ _ => l1Dist_nonneg _ _)
        (Finset.mem_univ θ))

/-- A Lipschitz function is bounded. -/
theorem exists_bound (hf : IsLipschitzOnStates f) : ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨K, hK⟩ := hf
  rcases isEmpty_or_nonempty (∀ θ, StdSimplex ℝ (A θ)) with _ | ⟨⟨p⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  refine ⟨|K| * ∑ _θ : Θ, 2 + |f p|, fun x => ?_⟩
  have h₁ := (hK x p).trans (mul_le_mul (le_abs_self K)
    (Finset.sum_le_sum fun θ _ => l1Dist_le_two (x θ) (p θ)) (dist_nonneg _ _) (abs_nonneg K))
  linarith [abs_sub_abs_le_abs_sub (f x) (f p)]

/-- Apply a function that is Lipschitz on the values of `f`. -/
theorem comp (hf : IsLipschitzOnStates f) {h : ℝ → ℝ} {C : ℝ}
    (hh : ∀ x y, |h (f x) - h (f y)| ≤ C * |f x - f y|) : IsLipschitzOnStates fun x => h (f x) := by
  obtain ⟨K, hK⟩ := hf
  refine ⟨|C| * K, fun x y => (hh x y).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self C) (hK x y) (abs_nonneg _) (abs_nonneg C)

/-- Sums are Lipschitz. -/
theorem add (hf : IsLipschitzOnStates f) (hg : IsLipschitzOnStates g) :
    IsLipschitzOnStates fun x => f x + g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K + L, fun x y => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hK x y) (hL x y))

/-- Differences are Lipschitz. -/
theorem sub (hf : IsLipschitzOnStates f) (hg : IsLipschitzOnStates g) :
    IsLipschitzOnStates fun x => f x - g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K + L, fun x y => ?_⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hK x y) (hL x y))

/-- Products are Lipschitz, since both factors are bounded. -/
theorem mul (hf : IsLipschitzOnStates f) (hg : IsLipschitzOnStates g) :
    IsLipschitzOnStates fun x => f x * g x := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  obtain ⟨N, hN⟩ := hg.exists_bound
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨M * L + N * K, fun x y => ?_⟩
  have h : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [h, add_mul, mul_assoc, mul_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul (hM x) (hL x y) (abs_nonneg _) ((abs_nonneg _).trans (hM x))
  · exact mul_le_mul (hN y) (hK x y) (abs_nonneg _) ((abs_nonneg _).trans (hN y))

/-- Finite sums are Lipschitz. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → (∀ θ, StdSimplex ℝ (A θ)) → ℝ}
    (hf : ∀ i ∈ s, IsLipschitzOnStates (f i)) : IsLipschitzOnStates fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Finite products are Lipschitz. -/
theorem prod {ι : Type*} (s : Finset ι) {f : ι → (∀ θ, StdSimplex ℝ (A θ)) → ℝ}
    (hf : ∀ i ∈ s, IsLipschitzOnStates (f i)) : IsLipschitzOnStates fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The positive part is Lipschitz. -/
theorem max_zero (hf : IsLipschitzOnStates f) : IsLipschitzOnStates fun x => max 0 (f x) :=
  hf.comp (h := max 0) (C := 1) fun x y => by
    rw [one_mul, max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _

/-- A power of a nonnegative Lipschitz function is Lipschitz, if the exponent is at least `1`. -/
theorem rpow (hf : IsLipschitzOnStates f) (hf₀ : ∀ x, 0 ≤ f x) {γ : ℝ} (hγ : 1 ≤ γ) :
    IsLipschitzOnStates fun x => f x ^ γ := by
  obtain ⟨R, hR⟩ := hf.exists_bound
  have hmem (x : ∀ θ, StdSimplex ℝ (A θ)) : f x ∈ Icc 0 R := ⟨hf₀ x, (le_abs_self _).trans (hR x)⟩
  refine hf.comp (h := fun r : ℝ => r ^ γ) (C := γ * R ^ (γ - 1)) fun x y => ?_
  refine (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => r ^ γ) (f' := fun r => γ * r ^ (γ - 1))
    (fun q _ => (Real.hasDerivAt_rpow_const (.inr hγ)).hasDerivWithinAt) (fun q hq => ?_)
    (hmem y) (hmem x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hq.1 _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.1 hq.2 (by linarith)) (by linarith)

/-- Along a path that is Lipschitz in time, a Lipschitz function of the state is Lipschitz in
time. -/
theorem exists_lipschitzOnWith_comp (hf : IsLipschitzOnStates f)
    {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} {C : ℝ} {S : Set ℝ}
    (hy : ∀ s ∈ S, ∀ t ∈ S, ∀ θ a, |(y s θ).weights a - (y t θ).weights a| ≤ C * |s - t|) :
    ∃ L, LipschitzOnWith L (fun t => f (y t)) S := by
  obtain ⟨K, hK⟩ := hf
  let N : ℝ := ∑ θ, (Fintype.card (A θ) : ℝ)
  refine ⟨(|K| * (N * |C|)).toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht =>
    (hK _ _).trans ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), mul_assoc]
  refine mul_le_mul (le_abs_self K) ?_ (dist_nonneg _ _) (abs_nonneg K)
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun θ _ => (Finset.sum_le_sum fun a _ =>
    (hy s hs t ht θ a).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (abs_nonneg _))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

/-- A Lipschitz function is continuous. -/
theorem continuous (hf : IsLipschitzOnStates f) : Continuous f := by
  obtain ⟨K, hK⟩ := hf
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : Continuous fun x : ∀ θ, StdSimplex ℝ (A θ) => K * ∑ θ, l1Dist (x θ) (p θ) :=
    continuous_const.mul (continuous_finsetSum _ fun θ _ =>
      continuous_l1Dist.comp (f := fun x : ∀ θ, StdSimplex ℝ (A θ) => (x θ, p θ))
        ((continuous_apply θ).prodMk continuous_const))
  have h₀ := h.tendsto p
  simp only [l1Dist, sub_self, abs_zero, Finset.sum_const_zero, mul_zero] at h₀
  exact squeeze_zero (fun _ => _root_.dist_nonneg) (fun x => hK x p) h₀

end IsLipschitzOnStates

end Lipschitz

/-! ### A map to the simplex -/

section Simplex

variable {A : Type*} [Fintype A]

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

end Simplex

/-- **Existence of paths.** Let the rates `D x θ a` be Lipschitz in the state `x`. Let them add up
to zero for each `θ`, and let the rate of a weight that is zero never be negative. Then a path with
these rates starts at each state, and it exists for all nonnegative times. -/
theorem exists_simplexPath {Θ : Type*} [Fintype Θ] {A : Θ → Type*} [∀ θ, Fintype (A θ)]
    {D : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → ℝ}
    (hD : ∀ θ a, IsLipschitzOnStates fun x => D x θ a) (hsum : ∀ x θ, ∑ a, D x θ a = 0)
    (h₀ : ∀ x θ a, (x θ).weights a = 0 → 0 ≤ D x θ a) (p : ∀ θ, StdSimplex ℝ (A θ)) :
    ∃ y : ℝ → ∀ θ, StdSimplex ℝ (A θ), y 0 = p ∧ ∀ t, 0 ≤ t → ∀ θ a,
      HasDerivWithinAt (fun s => (y s θ).weights a) (D (y t) θ a) (Ici 0) t := by
  have hne (θ : Θ) : Nonempty (A θ) := by
    by_contra hA
    have := not_nonempty_iff.1 hA
    simpa using (p θ).total_of_fintype
  -- One bound and one Lipschitz constant for all rates.
  choose K hK using fun q : Σ θ, A θ => hD q.1 q.2
  choose C hC using fun q : Σ θ, A θ => (hD q.1 q.2).exists_bound
  let L : ℝ≥0 := ⟨∑ q, |K q|, by positivity⟩
  let M : ℝ≥0 := ⟨∑ q, |C q|, by positivity⟩
  have hL (x y : ∀ θ, StdSimplex ℝ (A θ)) (q : Σ θ, A θ) :
      |D x q.1 q.2 - D y q.1 q.2| ≤ L * ∑ θ, l1Dist (x θ) (y θ) :=
    (hK q x y).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun q => |K q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)))
        (Finset.sum_nonneg fun θ _ => l1Dist_nonneg _ _))
  have hM (x : ∀ θ, StdSimplex ℝ (A θ)) (q : Σ θ, A θ) : |D x q.1 q.2| ≤ M :=
    (hC q x).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun q => |C q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q)))
  let z (w : (Σ θ, A θ) → ℝ) (θ : Θ) : StdSimplex ℝ (A θ) := toSimplex fun a => w ⟨θ, a⟩
  let n (θ : Θ) : ℝ≥0 := Fintype.card (A θ)
  let S : ℝ≥0 := ∑ θ, n θ * (3 + n θ)
  have hlip : LipschitzWith (L * S) fun (w : (Σ θ, A θ) → ℝ) (q : Σ θ, A θ) =>
      D (z w) q.1 q.2 := by
    refine LipschitzWith.of_dist_le_mul fun w v => ?_
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro q
    refine (hL _ _ q).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
    rw [NNReal.coe_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun θ _ => (l1Dist_toSimplex_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
      (by positivity)
    exact norm_le_pi_norm (w - v) ⟨θ, a⟩
  obtain ⟨w, hw₀, hw⟩ := exists_forall_hasDerivWithinAt_Ici hlip (L := M)
    (fun w => (pi_norm_le_iff_of_nonneg M.coe_nonneg).2 fun q => hM _ q)
    fun q => (p q.1).weights q.2
  have hwa (θ : Θ) (a : A θ) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => w s ⟨θ, a⟩) (D (z (w t)) θ a) (Ici 0) t :=
    hasDerivWithinAt_pi.1 (hw t ht) ⟨θ, a⟩
  -- For each `θ`, the coordinates add up to one.
  have hone (θ : Θ) (t : ℝ) (ht : 0 ≤ t) : ∑ a, w t ⟨θ, a⟩ = 1 := by
    have h₁ := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun s => ∑ a, w s ⟨θ, a⟩) (f' := fun _ => 0) (fun s hs => by
        have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ => hwa θ a s hs
        rwa [hsum] at this) (fun _ _ => by simp) self_mem_Ici ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hw₀, (p θ).total_of_fintype] at h₁
    exact h₁
  have hge (θ : Θ) (t : ℝ) (ht : 0 ≤ t) : 1 ≤ pos fun a => w t ⟨θ, a⟩ :=
    (hone θ t ht).symm.le.trans (Finset.sum_le_sum fun a _ => le_max_right _ _)
  have hweights (θ : Θ) (t : ℝ) (ht : 0 ≤ t) (a : A θ) :
      (z (w t) θ).weights a = max 0 (w t ⟨θ, a⟩) / pos fun a => w t ⟨θ, a⟩ := by
    rw [toSimplex_weights, numer, scale, max_eq_right (hge θ t ht), sub_self, zero_div, add_zero]
  have hnonneg (θ : Θ) (a : A θ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t ⟨θ, a⟩ := by
    refine nonneg_of_deriv (hwa θ a) (by rw [hw₀]; exact (p θ).weights_nonneg a)
      (fun s hs hle => h₀ _ θ a ?_) ht
    rw [hweights θ s hs a, max_eq_left hle, zero_div]
  have hx (θ : Θ) (t : ℝ) (ht : 0 ≤ t) (a : A θ) : (z (w t) θ).weights a = w t ⟨θ, a⟩ := by
    have h₁ : (pos fun a => w t ⟨θ, a⟩) = 1 := by
      rw [← hone θ t ht]
      exact Finset.sum_congr rfl fun b _ => max_eq_right (hnonneg θ b t ht)
    rw [hweights θ t ht, h₁, div_one, max_eq_right (hnonneg θ a t ht)]
  refine ⟨fun t => z (w t), funext fun θ => ?_, fun t ht θ a => ?_⟩
  · exact StdSimplex.weights_inj.1 (Finsupp.ext fun a => by rw [hx θ 0 le_rfl a, hw₀])
  · exact (hwa θ a t ht).congr (fun s hs => hx θ s hs a) (hx θ t ht a)

end

end GameTheoryLib.MathlibExtras
