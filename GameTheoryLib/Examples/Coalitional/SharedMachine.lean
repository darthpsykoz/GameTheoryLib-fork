module

public import GameTheoryLib.Coalitional.Bargaining.Nash
public import GameTheoryLib.Coalitional.Bargaining.RelativeGuarantees

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A new player shares a machine

Player 0 and player 1 each work with a machine of their own, and both get `1`. Then player 2
arrives and needs the machine of player 0. Together, players 0 and 2 can use it for one unit of
time.

* At the Nash solution, player 0 loses half of the payoff, and player 1 loses nothing. So no
  relative guarantee above one half is possible (`le_half_of_nash`).
* At the Kalai–Smorodinsky solution, both lose half (`kalaiSmorodinsky_shop`). This is an equal
  loss, but the loss of player 1 does not help anybody.
-/

open Set

namespace GameTheoryLib.Examples.SharedMachine

open BargainingGame

public section

/-- Players 0 and 2 share one unit, and player 1 gets at most one unit. -/
@[expose] def shop : BargainingGame (Fin 3) where
  alternatives := {x | 0 ≤ x ∧ x 0 + x 2 ≤ 1 ∧ x 1 ≤ 1}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_Ici.inter ((isClosed_le (f := fun x : Fin 3 → ℝ => x 0 + x 2) (g := fun _ => 1)
        (by fun_prop) (by fun_prop)).inter (isClosed_le (f := fun x : Fin 3 → ℝ => x 1)
          (g := fun _ => 1) (by fun_prop) (by fun_prop)))) ?_
    rintro x ⟨h, h₁, h₂⟩
    have h0 := h 0
    have h2 := h 2
    simp only [Pi.zero_apply] at h0 h2
    refine ⟨h, fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  convex := by
    rintro x ⟨h, h₁, h₂⟩ y ⟨h', h₁', h₂'⟩ s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (h i)) (mul_nonneg ht (h' i)), ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · linarith [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₁' ht]
    · linarith [mul_le_mul_of_nonneg_left h₂ hs, mul_le_mul_of_nonneg_left h₂' ht]
  disagreement_mem := by simp
  exists_lt := ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num, by norm_num⟩,
    fun _ => by norm_num⟩

theorem isComprehensive_shop : shop.IsComprehensive := fun _ hx => ⟨hx.1, fun _ hy hyx =>
  ⟨hy, (add_le_add (hyx 0) (hyx 2)).trans hx.2.1, (hyx 1).trans hx.2.2⟩⟩

/-- Before the new player arrives. -/
abbrev before : BargainingGame (Fin 2) := shop.among Fin.castSuccEmb

/-- At first, both players get `1`. -/
theorem nashSolution_before : before.nashSolution = fun _ => 1 := by
  have hmem : (fun _ => 1 : Fin 2 → ℝ) ∈ before.alternatives := by
    refine ⟨![1, 1, 0], ⟨fun i => ?_, by norm_num [Matrix.cons_val_two], by norm_num⟩, ?_⟩
    · fin_cases i <;> norm_num
    · funext i
      fin_cases i <;> rfl
  have hd (i : Fin 2) : before.disagreement i = 0 := rfl
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem fun i => ?_).2 ?_)).symm
  · rw [hd]
    norm_num
  · rintro _ ⟨x, ⟨h, h₁, h₂⟩, rfl⟩
    have h2 : 0 ≤ x 2 := h 2
    simp only [hd, Fin.sum_univ_two, Fintype.card_fin, sub_zero, div_one]
    change x 0 + x 1 ≤ ((2 : ℕ) : ℝ)
    push_cast
    linarith

/-- Only player 0 loses at the Nash solution. -/
theorem nashSolution_shop : shop.nashSolution = ![1 / 2, 1, 1 / 2] := by
  have hmem : (![1 / 2, 1, 1 / 2] : Fin 3 → ℝ) ∈ shop.alternatives := by
    refine ⟨fun i => ?_, by norm_num [Matrix.cons_val_two], by norm_num⟩
    fin_cases i <;> norm_num
  have hd (i : Fin 3) : shop.disagreement i = 0 := rfl
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem fun i => ?_).2 ?_)).symm
  · rw [hd]
    fin_cases i <;> norm_num
  · rintro x ⟨_, h₁, h₂⟩
    simp only [hd, Fin.sum_univ_three, Fintype.card_fin, sub_zero]
    change x 0 / (1 / 2) + x 1 / 1 + x 2 / (1 / 2) ≤ ((3 : ℕ) : ℝ)
    push_cast
    linarith

/-- **The Nash solution does not treat the losses equally.** If a family of solutions agrees with
the Nash solution in these two games, then its relative guarantee is at most one half. -/
theorem le_half_of_nash {φ : ∀ N : Type, BargainingGame N → N → ℝ} {c : ℝ}
    (h : HasRelativeGuarantee φ c) (h₁ : φ _ shop = shop.nashSolution)
    (h₂ : φ _ before = before.nashSolution) : c ≤ 1 / 2 := by
  have := h isComprehensive_shop rfl Fin.castSuccEmb 0 1
  rw [h₁, h₂, nashSolution_shop, nashSolution_before] at this
  simpa using this

/-- At the Kalai–Smorodinsky solution, both players lose half of their payoff. -/
theorem kalaiSmorodinsky_shop : before.kalaiSmorodinsky = (fun _ => 1) ∧
    shop.kalaiSmorodinsky = fun _ => 1 / 2 := by
  have hu : shop.utopia = 1 := funext fun i => by
    refine utopia_eq (fun x hx => ?_) ⟨Pi.single i 1, ⟨fun j => ?_, ?_, ?_⟩, by simp⟩
    · obtain ⟨h, h₁, h₂⟩ := hx
      have h0 := h 0
      have h2 := h 2
      simp only [Pi.zero_apply] at h0 h2
      fin_cases i <;> simp <;> linarith
    · by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    all_goals fin_cases i <;> simp
  have hshare (t : ℝ) : shop.shareOfUtopia t = fun _ => t := funext fun i => by
    rw [shareOfUtopia_apply, hu]
    simp [shop]
  have hshare' (t : ℝ) : before.shareOfUtopia t = fun _ => t := funext fun i => by
    rw [shareOfUtopia_apply, utopia_among, hu]
    simp [shop, among]
  constructor
  · rw [kalaiSmorodinsky, maxShare_eq (t := 1), hshare']
    · rw [hshare', ← nashSolution_before]
      exact before.isNashSolution_nashSolution.1
    · intro s hs
      rw [hshare'] at hs
      obtain ⟨x, ⟨-, -, h⟩, hx⟩ := hs
      have : x 1 = s := congrFun hx 1
      exact this.symm.trans_le h
  · rw [kalaiSmorodinsky, maxShare_eq (t := 1 / 2), hshare]
    · rw [hshare]
      exact ⟨fun _ => by norm_num, by norm_num, by norm_num⟩
    · intro s hs
      rw [hshare] at hs
      linarith [hs.2.1]

end

end GameTheoryLib.Examples.SharedMachine
