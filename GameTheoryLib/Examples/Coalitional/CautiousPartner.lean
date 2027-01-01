module

public import GameTheoryLib.Coalitional.Bargaining.RiskAversion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A cautious partner

Two partners bargain with a seller about one unit. If the partners get the share `a`, then both of
them use it, and the seller gets `1 - a`. All payoffs are amounts. At the Nash solution, the
partners get `2 / 3` (`nashSolution_before`).

Now the first partner becomes more cautious, and the new utility of the share `a` is `√a`. Then the
partners only get `3 / 5` (`nashSolution_after`). This is good for the seller. But the second
partner also loses, and did not change at all. So with three players, it can be bad for another
player if somebody becomes more cautious. At the Kalai–Smorodinsky solution, this cannot happen
(`kalaiSmorodinsky_before_le`).

Reference: Thomson, *Cooperative Models of Bargaining*, in: *Handbook of Game Theory* 2 (1994),
ch. 35, §5.3, Theorem 15, which says that such examples exist. The example is our own.
-/

namespace GameTheoryLib.Examples.CautiousPartner

open Finset BargainingGame

public section

/-- The agreements. Player `0` and player `2` are the partners, and player `1` is the seller. The
payoffs can also be smaller than the possible amounts. -/
private noncomputable def deal (n : ℕ) (hn : n ≠ 0) : BargainingGame (Fin 3) where
  alternatives := {x | (∀ i, 0 ≤ x i) ∧ x 0 ^ n + x 1 ≤ 1 ∧ x 2 + x 1 ≤ 1}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop)))
    · rintro x ⟨h, h₀, h₁⟩
      have hp : x 0 ^ n ≤ 1 := by linarith [h 1]
      refine ⟨h, fun i => ?_⟩
      fin_cases i
      · exact (pow_le_one_iff_of_nonneg (h 0) hn).1 hp
      · change x 1 ≤ 1
        linarith [pow_nonneg (h 0) n]
      · change x 2 ≤ 1
        linarith [h 1]
  convex := by
    rintro x ⟨h, h₀, h₁⟩ y ⟨h', h₀', h₁'⟩ s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (h i)) (mul_nonneg ht (h' i)), ?_, ?_⟩
    · have h₂ := (convexOn_pow n).2 (Set.mem_Ici.2 (h 0)) (Set.mem_Ici.2 (h' 0)) hs ht hst
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₂ ⊢
      linarith [mul_le_mul_of_nonneg_left h₀ hs, mul_le_mul_of_nonneg_left h₀' ht]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₁' ht]
  disagreement_mem := by simp [hn]
  exists_lt := by
    refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, ?_, by norm_num⟩, fun _ => by norm_num⟩
    have h : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hn
    linarith

/-- All payoffs are amounts. -/
noncomputable def before : BargainingGame (Fin 3) := deal 1 one_ne_zero

/-- The first partner is cautious. The payoff `x 0` comes from the share `x 0 ^ 2`. -/
noncomputable def after : BargainingGame (Fin 3) := deal 2 two_ne_zero

/-- The payoffs from the shares `a` for the partners and `1 - a` for the seller. -/
@[expose] def shares : Set (Fin 3 → ℝ) := (fun a => ![a, 1 - a, a]) '' Set.Icc 0 1

/-- Each agreement can be replaced by shares without a loss. -/
theorem isBasic_before : before.IsBasic shares := by
  constructor
  · rintro _ ⟨a, ⟨h₀, h₁⟩, rfl⟩
    refine ⟨fun i => ?_, by simp, by simp⟩
    fin_cases i
    exacts [h₀, sub_nonneg.2 h₁, h₀]
  · rintro x ⟨h, h₀, h₁⟩
    rw [pow_one] at h₀
    refine ⟨_, ⟨1 - x 1, ⟨by linarith [h 0], by linarith [h 1]⟩, rfl⟩, fun i => ?_⟩
    fin_cases i
    · change x 0 ≤ 1 - x 1
      linarith
    · change x 1 ≤ 1 - (1 - x 1)
      linarith
    · change x 2 ≤ 1 - x 1
      linarith

/-- The first partner becomes more cautious. -/
theorem isMoreCautious : IsMoreCautious before after shares 0 Real.sqrt := by
  have hsub : (fun x : Fin 3 → ℝ => x 0) '' before.alternatives ⊆ Set.Ici 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1 0
  refine ⟨Real.strictConcaveOn_sqrt.concaveOn.subset hsub
    (before.convex.linear_image (LinearMap.proj 0)), fun a ha b _ hab =>
      Real.sqrt_lt_sqrt (hsub ha) hab, ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> simp [changeUtility, before, after, deal]
  · rintro _ ⟨a, ⟨h₀, h₁⟩, rfl⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · exact Real.sqrt_nonneg a
      · exact sub_nonneg.2 h₁
      · exact h₀
    · change √a ^ 2 + (1 - a) ≤ 1
      rw [Real.sq_sqrt h₀]
      linarith
    · change a + (1 - a) ≤ 1
      linarith
  · rintro x ⟨h, h₀, h₁⟩
    have h₂ : 0 ≤ 1 - x 1 := by linarith [h 2]
    refine ⟨_, subset_convexHull ℝ _ ⟨_, ⟨1 - x 1, ⟨h₂, by linarith [h 1]⟩, rfl⟩, rfl⟩,
      fun i => ?_⟩
    fin_cases i
    · change x 0 ≤ √(1 - x 1)
      exact Real.le_sqrt_of_sq_le (by linarith)
    · change x 1 ≤ 1 - (1 - x 1)
      linarith
    · change x 2 ≤ 1 - x 1
      linarith

/-- At the Nash solution, the partners get `2 / 3`. -/
theorem nashSolution_before : before.nashSolution = ![2 / 3, 1 / 3, 2 / 3] := by
  symm
  rw [← isNashSolution_iff_eq]
  refine ⟨⟨fun i => ?_, ?_, ?_⟩, fun i => ?_, fun y hy _ => ?_⟩
  · fin_cases i <;> norm_num
  · norm_num
  · norm_num
  · fin_cases i <;> norm_num [before, deal]
  · obtain ⟨h, h₀, h₁⟩ := hy
    rw [pow_one] at h₀
    have h₂ : y 0 * y 2 ≤ (1 - y 1) * (1 - y 1) :=
      mul_le_mul (by linarith) (by linarith) (h 2) (by linarith [h 0])
    have h₃ := mul_le_mul_of_nonneg_right h₂ (h 1)
    have h₄ : 0 ≤ (y 1 - 1 / 3) ^ 2 * (4 / 3 - y 1) :=
      mul_nonneg (sq_nonneg _) (by linarith [h 0])
    simp only [nashProduct, before, deal, Fin.prod_univ_three, Pi.zero_apply, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith

/-- If the first partner is cautious, then the partners only get the share `3 / 5`. The utility of
the first partner is the square root of the share. -/
theorem nashSolution_after : after.nashSolution = ![√(3 / 5), 2 / 5, 3 / 5] := by
  have hs : √(3 / 5 : ℝ) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  symm
  rw [← isNashSolution_iff_eq]
  refine ⟨⟨fun i => ?_, ?_, ?_⟩, fun i => ?_, fun y hy _ => ?_⟩
  · fin_cases i
    · exact Real.sqrt_nonneg _
    · norm_num
    · norm_num
  · change √(3 / 5 : ℝ) ^ 2 + 2 / 5 ≤ 1
    rw [hs]
    norm_num
  · norm_num
  · fin_cases i
    · exact Real.sqrt_nonneg _
    · norm_num [after, deal]
    · norm_num [after, deal]
  · obtain ⟨h, h₀, h₁⟩ := hy
    simp only [nashProduct, after, deal, Fin.prod_univ_three, Pi.zero_apply, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hb := h 1
    have hb' : y 1 ≤ 1 := by linarith [h 2]
    -- Compare the squares.
    refine (sq_le_sq₀ (mul_nonneg (mul_nonneg (h 0) hb) (h 2)) (by positivity)).1 ?_
    have h₂ : y 0 ^ 2 * y 2 ^ 2 ≤ (1 - y 1) * (1 - y 1) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (h 2) (by linarith) 2) (sq_nonneg _)
        (by linarith)
    have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (y 1))
    have h₄ : 0 ≤ y 1 ^ 3 - 11 / 5 * y 1 ^ 2 + 27 / 25 * y 1 + 27 / 125 := by
      have h₅ := mul_nonneg (mul_nonneg hb (sub_nonneg.2 hb')) (by linarith : 0 ≤ 6 / 5 - y 1)
      linarith
    have h₅ := mul_nonneg (sq_nonneg (y 1 - 2 / 5)) h₄
    calc (y 0 * y 1 * y 2) ^ 2 = y 0 ^ 2 * y 2 ^ 2 * y 1 ^ 2 := by ring
      _ ≤ √(3 / 5 : ℝ) ^ 2 * (2 / 5) ^ 2 * (3 / 5) ^ 2 := by
          rw [hs]
          linarith
      _ = _ := by ring

/-- The second partner loses at the Nash solution, although only the first partner changed. -/
theorem nashSolution_after_lt : after.nashSolution 2 < before.nashSolution 2 := by
  rw [nashSolution_before, nashSolution_after]
  norm_num

/-- At the Kalai–Smorodinsky solution, the seller and the second partner do not lose. -/
theorem kalaiSmorodinsky_before_le {j : Fin 3} (hj : j ≠ 0) :
    before.kalaiSmorodinsky j ≤ after.kalaiSmorodinsky j := by
  refine isMoreCautious.kalaiSmorodinsky_le isBasic_before (fun x hx => ⟨hx.1, fun y hy hyx => ?_⟩)
    hj
  obtain ⟨h, h₀, h₁⟩ := hx
  refine ⟨hy, ?_, ?_⟩
  · linarith [pow_le_pow_left₀ (hy 0) (hyx 0) 2, hyx 1]
  · linarith [hyx 1, hyx 2]

end

end GameTheoryLib.Examples.CautiousPartner
