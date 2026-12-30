module

public import GameTheoryLib.Coalitional.Bargaining.WeightedNash

import GameTheoryLib.Coalitional.Bargaining.KalaiSmorodinsky
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# No axiom of Nash can be left out

The Nash solution is the only solution concept for bargaining games with four properties. For each
property, there is another solution concept that has the other three. The four solution concepts
differ from the Nash solution in one game, in which player `0` can get at most `1`:

* Without efficiency: nobody ever gains.
* Without symmetry: the Nash solution with unequal weights.
* Without covariance: the largest sum of the square roots of the gains.
* Without independence of irrelevant alternatives: the Nash solution for the games that are
  symmetric in some units, and the weighted Nash solution for all other games.
-/

open Set

namespace GameTheoryLib.Examples.NashAxioms

open BargainingGame

public section

/-- Player `0` gets at most `1`, and each unit of player `0` costs four units of player `1`. -/
@[expose]
noncomputable def game : BargainingGame (Fin 2) where
  alternatives := {x | (∀ i, 0 ≤ x i) ∧ x 0 ≤ 1 ∧ 4 * x 0 + x 1 ≤ 8}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := fun _ => 8)).of_isClosed_subset ?_ ?_
    · simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop)))
    · rintro x ⟨h, h₀, h₁⟩
      refine ⟨h, fun i => ?_⟩
      have := h 0
      fin_cases i
      · change x 0 ≤ 8
        linarith
      · change x 1 ≤ 8
        linarith
  convex := by
    rintro x ⟨h, h₀, h₁⟩ y ⟨h', h₀', h₁'⟩ s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (h i)) (mul_nonneg ht (h' i)), ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · linarith [mul_le_mul_of_nonneg_left h₀ hs, mul_le_mul_of_nonneg_left h₀' ht]
    · linarith [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₁' ht]
  disagreement_mem := ⟨fun _ => le_rfl, by norm_num, by norm_num⟩
  exists_lt := ⟨fun _ => 1, ⟨fun _ => by norm_num, by norm_num, by norm_num⟩, fun _ => by
    norm_num⟩

private theorem mem_game {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h₀ : a ≤ 1) (h₁ : 4 * a + b ≤ 8) :
    ![a, b] ∈ game.alternatives :=
  ⟨fun i => by fin_cases i <;> simpa, by simpa, by simpa⟩

/-- The Nash solution of the game. -/
theorem nashSolution_eq : game.nashSolution = ![1, 4] := by
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le (G := game)
    (mem_game (by norm_num) (by norm_num) (by norm_num) (by norm_num)) fun i => ?_).2
      fun y hy => ?_)).symm
  · fin_cases i <;> simp [game]
  · have := hy.2.2
    simp only [game, Pi.zero_apply, sub_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.card_fin]
    push_cast
    linarith

/-- Without efficiency: the disagreement point has the three other properties. -/
theorem without_efficiency :
    (∀ G : BargainingGame (Fin 2), G.disagreement ∈ G.alternatives) ∧
    (∀ G : BargainingGame (Fin 2), G.IsSymmetric → ∀ i j, G.disagreement i = G.disagreement j) ∧
    (∀ (G : BargainingGame (Fin 2)) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i),
      (G.rescale a b ha).disagreement = a * G.disagreement + b) ∧
    (∀ G H : BargainingGame (Fin 2), G.disagreement = H.disagreement →
      G.alternatives ⊆ H.alternatives → H.disagreement ∈ G.alternatives →
        G.disagreement = H.disagreement) ∧
    ¬ game.IsEfficient game.disagreement := by
  refine ⟨disagreement_mem, fun G h => h.1, fun _ _ _ _ => rfl, fun _ _ h _ _ => h, fun h => ?_⟩
  have := congrFun (h _ (mem_game (a := 1) (b := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) fun i => by fin_cases i <;> simp [game]) 0
  simp [game] at this

private theorem weights_pos (i : Fin 2) : (0 : ℝ) < ![1, 2] i := by
  fin_cases i <;> simp

private theorem weightedNashSolution_ne :
    game.weightedNashSolution ![1, 2] ≠ game.nashSolution := by
  intro h
  have hle := (isWelfare_weightedProduct weights_pos).isWelfareSolution_welfareSolution game
  rw [show game.welfareSolution (weightedProduct ![1, 2]) = ![1, 4] from
    h.trans nashSolution_eq] at hle
  have := hle.2.2 _ (mem_game (a := 1 / 2) (b := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) fun i => by fin_cases i <;> simp [game]
  simp only [weightedProduct, game, sub_zero, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.rpow_one, Real.rpow_two] at this
  norm_num at this

/-- Without symmetry: the Nash solution with the weights `1` and `2` has the three other properties.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 16.24, uses the best
efficient agreement for player `0`. -/
theorem without_symmetry : SatisfiesNashAxiomsWithoutSymmetry
      (weightedNashSolution (![1, 2] : Fin 2 → ℝ)) ∧
    ¬ ∀ G : BargainingGame (Fin 2), G.IsSymmetric → ∀ i j,
      G.weightedNashSolution ![1, 2] i = G.weightedNashSolution ![1, 2] j := by
  have h := satisfiesNashAxiomsWithoutSymmetry_weightedNashSolution weights_pos
  refine ⟨h, fun hsymm => weightedNashSolution_ne ?_⟩
  exact congrFun (satisfiesNashAxioms_iff.1
    ⟨h.mem, hsymm, h.efficient, h.covariant, h.independent⟩) game

/-- The sum of the square roots of the gains. -/
@[expose]
noncomputable def rootSum (g : Fin 2 → ℝ) : ℝ := ∑ i, √(g i)

theorem isWelfare_rootSum : IsWelfare rootSum where
  continuousOn := by
    unfold rootSum
    fun_prop
  pos g hg := Finset.sum_pos (fun i _ => Real.sqrt_pos.2 (hg i)) Finset.univ_nonempty
  lt_of_le g h hg hgh hne _ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact Finset.sum_lt_sum (fun i _ => Real.sqrt_le_sqrt (hgh i))
      ⟨i, Finset.mem_univ i, Real.sqrt_lt_sqrt (hg i) (lt_of_le_of_ne (hgh i) hi)⟩
  lt_midpoint g h hg hh hne _ heq := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hlt : ∑ i, (1 / 2 * √(g i) + 1 / 2 * √(h i)) <
        rootSum ((1 / 2 : ℝ) • g + (1 / 2 : ℝ) • h) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · exact Real.strictConcaveOn_sqrt.concaveOn.2 (hg i) (hh i) (by norm_num) (by norm_num)
          (by norm_num)
      · exact Real.strictConcaveOn_sqrt.2 (hg i) (hh i) hi (by norm_num) (by norm_num)
          (by norm_num)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hlt
    change 1 / 2 * rootSum g + 1 / 2 * rootSum h < _ at hlt
    linarith

private theorem rootSum_ne : game.welfareSolution rootSum ≠ game.nashSolution := by
  intro h
  have hle := isWelfare_rootSum.isWelfareSolution_welfareSolution game
  rw [h, nashSolution_eq] at hle
  have := hle.2.2 _ (mem_game (a := (7 / 10) ^ 2) (b := (12 / 5) ^ 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) fun i => by fin_cases i <;> norm_num [game]
  simp only [rootSum, game, sub_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at this
  rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_one,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  norm_num at this

/-- Without covariance: the largest sum of the square roots of the gains has the three other
properties. -/
theorem without_covariance :
    (∀ G : BargainingGame (Fin 2), G.welfareSolution rootSum ∈ G.alternatives) ∧
    (∀ G : BargainingGame (Fin 2), G.IsSymmetric →
      ∀ i j, G.welfareSolution rootSum i = G.welfareSolution rootSum j) ∧
    (∀ G : BargainingGame (Fin 2), G.IsEfficient (G.welfareSolution rootSum)) ∧
    (∀ G H : BargainingGame (Fin 2), G.disagreement = H.disagreement →
      G.alternatives ⊆ H.alternatives → H.welfareSolution rootSum ∈ G.alternatives →
        G.welfareSolution rootSum = H.welfareSolution rootSum) ∧
    ¬ ∀ (G : BargainingGame (Fin 2)) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i),
      (G.rescale a b ha).welfareSolution rootSum = a * G.welfareSolution rootSum + b := by
  have hmem (G : BargainingGame (Fin 2)) :=
    (isWelfare_rootSum.isWelfareSolution_welfareSolution G).1
  have hsymm (G : BargainingGame (Fin 2)) (hG : G.IsSymmetric) :=
    isWelfare_rootSum.welfareSolution_apply_eq
      (fun g π => Equiv.sum_comp π fun i => √(g i)) hG
  have hind (G H : BargainingGame (Fin 2)) (hd : G.disagreement = H.disagreement)
      (hsub : G.alternatives ⊆ H.alternatives) :=
    isWelfare_rootSum.welfareSolution_eq_of_subset hd hsub
  refine ⟨hmem, hsymm, isWelfare_rootSum.isEfficient, hind, fun hcov => rootSum_ne ?_⟩
  exact congrFun (satisfiesNashAxioms_iff.1
    ⟨hmem, hsymm, isWelfare_rootSum.isEfficient, hcov, hind⟩) game

/-- In some units, exchanging the roles of the players does not change the game. -/
@[expose]
def IsSymmetrizable (G : BargainingGame (Fin 2)) : Prop :=
  ∃ (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i), (G.rescale a b ha).IsSymmetric

private theorem ext_game {G H : BargainingGame (Fin 2)} (h₁ : G.alternatives = H.alternatives)
    (h₂ : G.disagreement = H.disagreement) : G = H := by
  cases G
  cases H
  cases h₁
  cases h₂
  rfl

private theorem rescale_rescale (G : BargainingGame (Fin 2)) (a b a' b' : Fin 2 → ℝ)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i) : (G.rescale a b ha).rescale a' b' ha' =
      G.rescale (a' * a) (a' * b + b') fun i => mul_pos (ha' i) (ha i) := by
  have h (x : Fin 2 → ℝ) : a' * (a * x + b) + b' = a' * a * x + (a' * b + b') := by ring
  refine ext_game ?_ (h _)
  simp only [rescale, image_image, h]

/-- The change of units does not matter for this property. -/
theorem isSymmetrizable_rescale (G : BargainingGame (Fin 2)) (a b : Fin 2 → ℝ)
    (ha : ∀ i, 0 < a i) : IsSymmetrizable (G.rescale a b ha) ↔ IsSymmetrizable G := by
  constructor
  · rintro ⟨a', b', ha', h⟩
    exact ⟨_, _, _, rescale_rescale G a b a' b' ha ha' ▸ h⟩
  · rintro ⟨a', b', ha', h⟩
    refine ⟨fun i => a' i / a i, fun i => b' i - a' i / a i * b i,
      fun i => div_pos (ha' i) (ha i), ?_⟩
    rw [rescale_rescale]
    convert h using 2
    · funext i
      exact div_mul_cancel₀ _ (ha i).ne'
    · funext i
      simp

theorem not_isSymmetrizable_game : ¬ IsSymmetrizable game := by
  rintro ⟨a, b, ha, h⟩
  have hu : game.utopia = ![1, 8] := by
    funext i
    fin_cases i
    · exact utopia_eq (fun x hx => hx.2.1) ⟨_, mem_game (a := 1) (b := 4) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), rfl⟩
    · refine utopia_eq (fun x hx => ?_) ⟨_, mem_game (a := 0) (b := 8) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), rfl⟩
      have := hx.1 0
      have := hx.2.2
      change x 1 ≤ 8
      linarith
  have hshare (t : ℝ) : game.shareOfUtopia t = ![t, 8 * t] := by
    funext i
    rw [shareOfUtopia_apply, hu]
    fin_cases i
    · simp [game]
    · simp [game, mul_comm]
  have hks : game.kalaiSmorodinsky = ![2 / 3, 16 / 3] := by
    have : game.maxShare = 2 / 3 := by
      refine maxShare_eq ?_ fun s hs => ?_
      · rw [hshare]
        exact mem_game (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · rw [hshare] at hs
        have : 4 * s + 8 * s ≤ 8 := hs.2.2
        linarith
    rw [kalaiSmorodinsky, this, hshare]
    norm_num
  -- The Nash solution and the Kalai–Smorodinsky solution would need different units.
  have h₀ := h.1 0 1
  have h₁ := nashSolution_apply_eq h 0 1
  have h₂ := kalaiSmorodinsky_apply_eq h 0 1
  rw [nashSolution_rescale, nashSolution_eq] at h₁
  rw [kalaiSmorodinsky_rescale, hks] at h₂
  simp only [rescale, game, Pi.add_apply, Pi.mul_apply, mul_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁ h₂
  have := ha 1
  linarith

open Classical in
/-- The Nash solution if the game is symmetric in some units, and a weighted Nash solution
otherwise. -/
@[expose]
noncomputable def mixed (G : BargainingGame (Fin 2)) : Fin 2 → ℝ :=
  if IsSymmetrizable G then G.nashSolution else G.weightedNashSolution ![1, 2]

/-- Without independence of irrelevant alternatives: the solution `mixed` has the three other
properties.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 16.26, with a different
solution for the games that are not symmetric in any units. -/
theorem without_independence :
    (∀ G, mixed G ∈ G.alternatives) ∧
    (∀ G : BargainingGame (Fin 2), G.IsSymmetric → ∀ i j, mixed G i = mixed G j) ∧
    (∀ G : BargainingGame (Fin 2), G.IsEfficient (mixed G)) ∧
    (∀ (G : BargainingGame (Fin 2)) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i),
      mixed (G.rescale a b ha) = a * mixed G + b) ∧
    ¬ ∀ G H : BargainingGame (Fin 2), G.disagreement = H.disagreement →
      G.alternatives ⊆ H.alternatives → mixed H ∈ G.alternatives → mixed G = mixed H := by
  have h := satisfiesNashAxiomsWithoutSymmetry_weightedNashSolution weights_pos
  have hmem (G : BargainingGame (Fin 2)) : mixed G ∈ G.alternatives := by
    unfold mixed
    split
    exacts [G.isNashSolution_nashSolution.1, h.mem G]
  have hsymm (G : BargainingGame (Fin 2)) (hG : G.IsSymmetric) (i j : Fin 2) :
      mixed G i = mixed G j := by
    have : IsSymmetrizable G := by
      refine ⟨1, 0, fun _ => one_pos, ?_⟩
      rwa [show G.rescale 1 0 (fun _ => one_pos) = G from
        ext_game (by simp [rescale]) (by simp [rescale])]
    rw [mixed, ite_eq_left this]
    exact nashSolution_apply_eq hG i j
  have heff (G : BargainingGame (Fin 2)) : G.IsEfficient (mixed G) := by
    unfold mixed
    split
    exacts [G.isEfficient_nashSolution, h.efficient G]
  have hcov (G : BargainingGame (Fin 2)) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) :
      mixed (G.rescale a b ha) = a * mixed G + b := by
    have hiff := isSymmetrizable_rescale G a b ha
    by_cases hG : IsSymmetrizable G
    · rw [mixed, mixed, ite_eq_left hG, ite_eq_left (hiff.2 hG)]
      exact G.nashSolution_rescale a b ha
    · rw [mixed, mixed, ite_eq_right hG, ite_eq_right (mt hiff.1 hG)]
      exact h.covariant G a b ha
  refine ⟨hmem, hsymm, heff, hcov, fun hind => weightedNashSolution_ne ?_⟩
  have := congrFun (satisfiesNashAxioms_iff.1 ⟨hmem, hsymm, heff, hcov, hind⟩) game
  rwa [mixed, ite_eq_right not_isSymmetrizable_game] at this

end

end GameTheoryLib.Examples.NashAxioms
