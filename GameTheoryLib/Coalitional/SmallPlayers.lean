module

public import GameTheoryLib.Coalitional.ShapleyValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GameTheoryLib.Coalitional.MultilinearExtension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Games with many small players

Each player brings a small part of some resources. The worth of a coalition is a smooth function `f`
of its resources (`resourceGame`). What is the Shapley value of a player?

In a random order, the players before a given player are a good sample of all players. So their
resources are close to the same share `t` of each resource, where `t` is between zero and one. At
this point, the marginal contribution of the player is the derivative of `f` in the direction of the
player's resources. The mean over `t` is the diagonal formula (`diagonalValue`).

If all players are small, then the Shapley value is close to the diagonal formula. This is true for
each player, in proportion to the player's resources (`exists_forall_abs_shapleyValue_sub_le`), and
for each coalition (`exists_forall_abs_sum_shapleyValue_sub_le`). The distance does not depend on
the number of players. With only one resource, a player gets the share of the total worth that is
equal to the player's share of the resource (`exists_forall_abs_shapleyValue_sub_mul_le`).

Reference: Neyman, *Values of games with infinitely many players*, in: *Handbook of Game Theory* 3
(2002), ch. 56, §2, Proposition 1. The chapter refers to Kannai (1966) and Dubey (1980) for the
proof. The proof here is our own. It uses Owen's formula.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N ι : Type*}

/-- Player `i` has the amount `w i k` of each resource `k`. The worth of a coalition is the function
`f` of its resources.

Reference: Neyman, *Values of games with infinitely many players* (2002), §2. -/
@[expose] def resourceGame (f : (ι → ℝ) → ℝ) (hf : f 0 = 0) (w : N → ι → ℝ) :
    CoalitionalGame N ℝ where
  worth S := f (∑ i ∈ S, w i)
  worth_empty := by simpa using hf

/-- The diagonal formula for the resources `a`. Here `f'` is the derivative of `f`. We take the
derivative in the direction `a` at the points with the same share `t` of all resources, and the mean
over `t`.

Reference: Neyman, *Values of games with infinitely many players* (2002), §2, Proposition 1. -/
@[expose] noncomputable def diagonalValue (f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (a : ι → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f' (fun _ => t) a

/-! ### A random coalition -/

/-- The mean squared distance of a random sum from `c`. Each `j` in `A` takes part with the
probability `q`. -/
private theorem sum_sq_distance [DecidableEq N] (A : Finset N) (a : N → ℝ) (q c : ℝ) :
    ∑ S ∈ A.powerset, (∏ _j ∈ S, q) * (∏ _j ∈ A \ S, (1 - q)) * (∑ j ∈ S, a j - c) ^ 2 =
      q * (1 - q) * ∑ j ∈ A, a j ^ 2 + (q * ∑ j ∈ A, a j - c) ^ 2 := by
  induction A using Finset.induction_on generalizing c with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.sum_powerset_insert hi]
    have h₁ : ∑ S ∈ A.powerset, (∏ _j ∈ S, q) * (∏ _j ∈ insert i A \ S, (1 - q)) *
        (∑ j ∈ S, a j - c) ^ 2 = (1 - q) * ∑ S ∈ A.powerset, (∏ _j ∈ S, q) *
          (∏ _j ∈ A \ S, (1 - q)) * (∑ j ∈ S, a j - c) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
      rw [Finset.insert_sdiff_of_notMem _ hiS, Finset.prod_insert (by simp [hi])]
      ring
    have h₂ : ∑ S ∈ A.powerset, (∏ _j ∈ insert i S, q) * (∏ _j ∈ insert i A \ insert i S, (1 - q)) *
        (∑ j ∈ insert i S, a j - c) ^ 2 = q * ∑ S ∈ A.powerset, (∏ _j ∈ S, q) *
          (∏ _j ∈ A \ S, (1 - q)) * (∑ j ∈ S, a j - (c - a i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
      have hd : insert i A \ insert i S = A \ S := by
        ext j
        by_cases hj : j = i <;> simp [hj, hi]
      rw [hd, Finset.prod_insert hiS, Finset.sum_insert hiS]
      ring
    rw [h₁, h₂, ih, ih, Finset.sum_insert hi, Finset.sum_insert hi]
    ring

private theorem sum_probability [DecidableEq N] (A : Finset N) (q : ℝ) :
    ∑ S ∈ A.powerset, (∏ _j ∈ S, q) * ∏ _j ∈ A \ S, (1 - q) = 1 := by
  rw [← Finset.prod_add (fun _ => q) (fun _ => 1 - q) A]
  simp

/-! ### The Shapley value of small players -/

variable {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}

private theorem diagonal_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fun _ => t : ι → ℝ) ∈ Set.Icc (0 : ι → ℝ) 1 :=
  ⟨fun _ => ht.1, fun _ => ht.2⟩

private theorem continuousOn_diagonal [Finite ι] (hf' : ContinuousOn f' (Set.Icc 0 1))
    (a : ι → ℝ) : ContinuousOn (fun t : ℝ => f' (fun _ => t) a) (Set.Icc 0 1) :=
  have := Fintype.ofFinite ι
  (hf'.comp (by fun_prop) fun _ ht => diagonal_mem ht).clm_apply continuousOn_const

/-- The error for one value of `t`. -/
private theorem exists_abs_expectedMarginal_sub_le [Fintype ι] (hf : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, HasFDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hf' : ContinuousOn f' (Set.Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {N : Type*} [Fintype N] [DecidableEq N] (w : N → ι → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ i k, w i k ≤ δ) → ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(resourceGame f hf w).expectedMarginal (fun _ => t) i - f' (fun _ => t) (w i)| ≤
          ε * ‖w i‖ := by
  have hcompact : IsCompact (Set.Icc (0 : ι → ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hf'
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hcompact.uniformContinuousOn_of_continuous hf') (ε / 2) (by positivity)
  -- The constant for the coalitions which are far from the diagonal.
  set C : ℝ := 2 * M * (4 / η ^ 2) with hC
  have hC₀ : 0 ≤ C := by positivity
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨min (min 1 (η / 4)) (ε / (4 * (C * m + 1))), by positivity,
    fun {N} _ _ w hw hsum hsmall i t ht => ?_⟩
  set δ : ℝ := min (min 1 (η / 4)) (ε / (4 * (C * m + 1))) with hδ
  have hδ₀ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : C * (m * (2 * δ)) ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C * m + 1))).1
      (min_le_right (min 1 (η / 4)) (ε / (4 * (C * m + 1))))
    nlinarith [mul_nonneg hC₀ hm]
  have hnorm : ‖w i‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ₀.le).2 fun k => by
    rw [Real.norm_of_nonneg (hw i k)]
    exact hsmall i k
  have hmem (S : Finset N) : ∑ j ∈ S, w j ∈ Set.Icc (0 : ι → ℝ) 1 :=
    ⟨fun k => by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun j _ => hw j k, fun k => by
      rw [← hsum, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hw j k⟩
  have hdiag := diagonal_mem (ι := ι) ht
  set A := Finset.univ.erase i with hA
  let p (S : Finset N) : ℝ := (∏ _j ∈ S, t) * ∏ _j ∈ A \ S, (1 - t)
  have hp (S : Finset N) : 0 ≤ p S := mul_nonneg (Finset.prod_nonneg fun _ _ => ht.1)
    (Finset.prod_nonneg fun _ _ => sub_nonneg.2 ht.2)
  let D (S : Finset N) : ℝ := ∑ k, (∑ j ∈ S, w j k - t) ^ 2
  have hD (S : Finset N) : 0 ≤ D S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- The error for one coalition.
  have hone (S : Finset N) (hS : S ∈ A.powerset) :
      |f (∑ j ∈ insert i S, w j) - f (∑ j ∈ S, w j) - f' (fun _ => t) (w i)| ≤
        (ε / 2 + C * D S) * ‖w i‖ := by
    have hiS : i ∉ S := fun h => Finset.notMem_erase i _ (Finset.mem_powerset.1 hS h)
    have hdiff : ∑ j ∈ insert i S, w j - ∑ j ∈ S, w j = w i := by
      rw [Finset.sum_insert hiS, add_sub_cancel_right]
    have hseg : segment ℝ (∑ j ∈ S, w j) (∑ j ∈ insert i S, w j) ⊆ Set.Icc (0 : ι → ℝ) 1 :=
      (convex_Icc _ _).segment_subset (hmem _) (hmem _)
    have hbound : ∀ y ∈ segment ℝ (∑ j ∈ S, w j) (∑ j ∈ insert i S, w j),
        ‖f' y - f' (fun _ => t)‖ ≤ ε / 2 + C * D S := by
      intro y hy
      by_cases hfar : D S * (4 / η ^ 2) < 1
      · have hdist : dist y (fun _ => t) < η := by
          have h₁ : dist (∑ j ∈ S, w j) (fun _ => t) ≤ η / 2 := by
            refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
            have h₂ : (∑ j ∈ S, w j k - t) ^ 2 ≤ D S :=
              Finset.single_le_sum (f := fun k => (∑ j ∈ S, w j k - t) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
            have h₃ : D S < (η / 2) ^ 2 := by
              rw [mul_div_assoc', div_lt_one (by positivity)] at hfar
              linarith
            rw [Finset.sum_apply, Real.dist_eq]
            exact abs_le_of_sq_le_sq (h₂.trans h₃.le) (by positivity)
          have h₄ : dist y (∑ j ∈ S, w j) ≤ δ := by
            have := norm_sub_le_of_mem_segment hy
            rw [dist_eq_norm]
            exact (this.trans_eq (by rw [hdiff])).trans hnorm
          linarith [dist_triangle y (∑ j ∈ S, w j) fun _ => t]
        have := hunif y (hseg hy) _ hdiag hdist
        rw [dist_eq_norm] at this
        linarith [mul_nonneg hC₀ (hD S)]
      · have h₁ := norm_sub_le (f' y) (f' fun _ => t)
        have h₂ := hM y (hseg hy)
        have h₃ := hM _ hdiag
        have h₄ : 2 * M * 1 ≤ 2 * M * (D S * (4 / η ^ 2)) :=
          mul_le_mul_of_nonneg_left (not_lt.1 hfar) (by positivity)
        have h₅ : C * D S = 2 * M * (D S * (4 / η ^ 2)) := by
          rw [hC]
          ring
        linarith
    have h := (convex_segment _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y hy => (hderiv y (hseg hy)).mono hseg) hbound (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _)
    rwa [hdiff, Real.norm_eq_abs] at h
  -- The mean error.
  have hmean : ∑ S ∈ A.powerset, p S * D S ≤ m * (2 * δ) := by
    have hswap : ∑ S ∈ A.powerset, p S * D S =
        ∑ k, ∑ S ∈ A.powerset, p S * (∑ j ∈ S, w j k - t) ^ 2 := by
      simp only [D, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hk (k : ι) : ∑ S ∈ A.powerset, p S * (∑ j ∈ S, w j k - t) ^ 2 ≤ 2 * δ := by
      have hsumk : ∑ j, w j k = 1 := by simpa using congrFun hsum k
      have hAk : ∑ j ∈ A, w j k = 1 - w i k := by
        rw [← hsumk, hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
      rw [sum_sq_distance A (fun j => w j k) t t, hAk]
      have h₁ : ∑ j ∈ A, w j k ^ 2 ≤ δ := by
        calc ∑ j ∈ A, w j k ^ 2 ≤ ∑ j ∈ A, δ * w j k := Finset.sum_le_sum fun j _ => by
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hsmall j k) (hw j k)
          _ = δ * (1 - w i k) := by rw [← Finset.mul_sum, hAk]
          _ ≤ δ := mul_le_of_le_one_right hδ₀.le (sub_le_self 1 (hw i k))
      have h₂ : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
      have h₃ : t * (1 - t) * ∑ j ∈ A, w j k ^ 2 ≤ 1 * δ :=
        mul_le_mul h₂ h₁ (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      have h₄ : (t * (1 - w i k) - t) ^ 2 ≤ δ := by
        have h₅ : (t * (1 - w i k) - t) ^ 2 = t ^ 2 * (w i k * w i k) := by ring
        have h₆ : w i k * w i k ≤ δ * 1 :=
          mul_le_mul (hsmall i k) ((hsmall i k).trans hδ₁) (hw i k) hδ₀.le
        have h₇ : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
        rw [h₅]
        nlinarith [mul_nonneg (hw i k) (hw i k)]
      linarith
    refine (Finset.sum_le_sum fun k _ => hk k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have heq : (resourceGame f hf w).expectedMarginal (fun _ => t) i - f' (fun _ => t) (w i) =
      ∑ S ∈ A.powerset, p S *
        (f (∑ j ∈ insert i S, w j) - f (∑ j ∈ S, w j) - f' (fun _ => t) (w i)) := by
    have h := sum_probability A t
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ S ∈ A.powerset, p S = 1 from h, one_mul, expectedMarginal]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rfl
  rw [heq]
  calc |∑ S ∈ A.powerset, p S *
        (f (∑ j ∈ insert i S, w j) - f (∑ j ∈ S, w j) - f' (fun _ => t) (w i))|
      ≤ ∑ S ∈ A.powerset, p S * ((ε / 2 + C * D S) * ‖w i‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
        rw [abs_mul, abs_of_nonneg (hp S)]
        exact mul_le_mul_of_nonneg_left (hone S hS) (hp S)
    _ = (ε / 2 * ∑ S ∈ A.powerset, p S + C * ∑ S ∈ A.powerset, p S * D S) * ‖w i‖ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ε * ‖w i‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [show ∑ S ∈ A.powerset, p S = 1 from sum_probability A t]
        linarith [mul_le_mul_of_nonneg_left hmean hC₀]

/-- **The Shapley value of small players.** Let `f` be continuously differentiable on the cube. If
no player has more than the share `δ` of a resource, then the Shapley value of each player is close
to the diagonal formula, in proportion to the resources of the player.

Reference: Neyman, *Values of games with infinitely many players* (2002), Proposition 1. -/
theorem exists_forall_abs_shapleyValue_sub_le [Fintype ι] (hf : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, HasFDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hf' : ContinuousOn f' (Set.Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {N : Type*} [Fintype N] [DecidableEq N] (w : N → ι → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ i k, w i k ≤ δ) → ∀ i,
        |(resourceGame f hf w).shapleyValue i - diagonalValue f' (w i)| ≤ ε * ‖w i‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_abs_expectedMarginal_sub_le hf hderiv hf' hε
  refine ⟨δ, hδ, fun {N} _ _ w hw hsum hsmall i => ?_⟩
  have h₁ : IntervalIntegrable (fun t => (resourceGame f hf w).expectedMarginal (fun _ => t) i)
      MeasureTheory.volume 0 1 := by
    simp only [expectedMarginal_eq_sum_dividend]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : IntervalIntegrable (fun t : ℝ => f' (fun _ => t) (w i)) MeasureTheory.volume 0 1 :=
    (continuousOn_diagonal hf' (w i)).intervalIntegrable_of_Icc zero_le_one
  rw [shapleyValue_eq_integral, diagonalValue, ← intervalIntegral.integral_sub h₁ h₂]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => (resourceGame f hf w).expectedMarginal (fun _ => t) i - f' (fun _ => t) (w i))
    (C := ε * ‖w i‖) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact h w hw hsum hsmall i t ⟨ht.1.le, ht.2⟩
  simpa using this

/-- The diagonal formula is additive. -/
theorem diagonalValue_sum [Finite ι] (hf' : ContinuousOn f' (Set.Icc 0 1)) (S : Finset N)
    (w : N → ι → ℝ) :
    diagonalValue f' (∑ i ∈ S, w i) = ∑ i ∈ S, diagonalValue f' (w i) := by
  simp only [diagonalValue, map_sum]
  exact intervalIntegral.integral_finsetSum fun i _ =>
    (continuousOn_diagonal hf' (w i)).intervalIntegrable_of_Icc zero_le_one

/-- **The Shapley value of a coalition of small players.** If no player has more than the share `δ`
of a resource, then the values of the members of each coalition add up to almost the diagonal
formula for all resources of the coalition.

Reference: Neyman, *Values of games with infinitely many players* (2002), Proposition 1. -/
theorem exists_forall_abs_sum_shapleyValue_sub_le [Finite ι] (hf : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, HasFDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hf' : ContinuousOn f' (Set.Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {N : Type*} [Fintype N] [DecidableEq N] (w : N → ι → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ i k, w i k ≤ δ) → ∀ S : Finset N,
        |∑ i ∈ S, (resourceGame f hf w).shapleyValue i - diagonalValue f' (∑ i ∈ S, w i)| ≤ ε := by
  have := Fintype.ofFinite ι
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_shapleyValue_sub_le hf hderiv hf'
    (ε := ε / (m + 1)) (by positivity)
  refine ⟨δ, hδ, fun {N} _ _ w hw hsum hsmall S => ?_⟩
  have hnorm (i : N) : ‖w i‖ ≤ ∑ k, w i k :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => hw i k)).2 fun k => by
      rw [Real.norm_of_nonneg (hw i k)]
      exact Finset.single_le_sum (f := w i) (fun k _ => hw i k) (Finset.mem_univ k)
  have htotal : ∑ i, ‖w i‖ ≤ m := by
    refine (Finset.sum_le_sum fun i _ => hnorm i).trans_eq ?_
    rw [Finset.sum_comm]
    have hk (k : ι) : ∑ i, w i k = 1 := by simpa using congrFun hsum k
    simp [hk, m]
  rw [diagonalValue_sum hf', ← Finset.sum_sub_distrib]
  calc |∑ i ∈ S, ((resourceGame f hf w).shapleyValue i - diagonalValue f' (w i))|
      ≤ ∑ i ∈ S, ε / (m + 1) * ‖w i‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => h w hw hsum hsmall i)
    _ ≤ ∑ i, ε / (m + 1) * ‖w i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => by positivity
    _ ≤ ε / (m + 1) * (m + 1) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε := by field_simp

/-- The diagonal formula divides the whole worth: for all resources together, it gives `f 1`. -/
theorem diagonalValue_one [Finite ι] (hf : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, HasFDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hf' : ContinuousOn f' (Set.Icc 0 1)) : diagonalValue f' 1 = f 1 := by
  have := Fintype.ofFinite ι
  have hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => f fun _ => t)
      (f' (fun _ => t) 1) (Set.Icc 0 1) t := fun t ht =>
    (hderiv _ (diagonal_mem ht)).comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.2 fun _ => hasDerivWithinAt_id t _) fun _ hs => diagonal_mem hs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht => (hpath t ht).continuousWithinAt)
    (fun t ht => (hpath t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((continuousOn_diagonal hf' 1).intervalIntegrable_of_Icc zero_le_one)
  rw [diagonalValue, h]
  change f 1 - f 0 = f 1
  rw [hf, sub_zero]

/-- **One resource.** If the worth only depends on one resource, then a small player gets about the
same share of the total worth as of the resource.

Reference: Neyman, *Values of games with infinitely many players* (2002), Proposition 1, for one
resource. -/
theorem exists_forall_abs_shapleyValue_sub_mul_le {f f' : ℝ → ℝ} (hf : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hf' : ContinuousOn f' (Set.Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {N : Type*} [Fintype N] [DecidableEq N] (w : N → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ i, w i ≤ δ) → ∀ i,
        |(resourceGame (ι := Unit) (fun x => f (x ())) hf fun i _ => w i).shapleyValue i -
          w i * f 1| ≤ ε * w i := by
  let F' (x : Unit → ℝ) : (Unit → ℝ) →L[ℝ] ℝ :=
    f' (x ()) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()
  have hmem {x : Unit → ℝ} (hx : x ∈ Set.Icc (0 : Unit → ℝ) 1) : x () ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx.1 (), hx.2 ()⟩
  have hF (x : Unit → ℝ) (hx : x ∈ Set.Icc (0 : Unit → ℝ) 1) :
      HasFDerivWithinAt (fun x : Unit → ℝ => f (x ())) (F' x) (Set.Icc 0 1) x :=
    (hderiv _ (hmem hx)).comp_hasFDerivWithinAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivWithinAt
      fun _ hy => hmem hy
  have hF' : ContinuousOn F' (Set.Icc 0 1) :=
    (hf'.comp (continuous_apply ()).continuousOn fun _ hx => hmem hx).smul continuousOn_const
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_shapleyValue_sub_le
    (f := fun x : Unit → ℝ => f (x ())) hf hF hF' hε
  refine ⟨δ, hδ, fun {N} _ _ w hw hsum hsmall i => ?_⟩
  have h₁ := h (fun i _ => w i) (fun i _ => hw i) (by ext; simpa using hsum)
    (fun i _ => hsmall i) i
  have h₂ : diagonalValue F' (fun _ => w i) = w i * f 1 := by
    have h₃ := diagonalValue_one (f := fun x : Unit → ℝ => f (x ())) hf hF hF'
    have h₄ : (fun _ => w i : Unit → ℝ) = w i • 1 := by
      ext
      simp
    have h₅ : diagonalValue F' (w i • 1) = w i * diagonalValue F' 1 := by
      simp only [diagonalValue, map_smul, smul_eq_mul]
      exact intervalIntegral.integral_const_mul _ _
    rw [h₄, h₅, h₃]
    rfl
  have h₃ : ‖(fun _ => w i : Unit → ℝ)‖ = w i := by
    rw [pi_norm_const, Real.norm_of_nonneg (hw i)]
  rwa [h₂, h₃] at h₁

end

end GameTheoryLib.CoalitionalGame
