module

public import GameTheoryLib.Coalitional.Egalitarian

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The banker

The first two of three players can earn one unit together, and the first player receives it. To pay
the second player is expensive: for each unit that arrives, four units are spent. The third player
is a banker, who can move the money without a loss. All other coalitions earn nothing.

* With equal weights, the egalitarian value gives `2 / 5` to each of the first two players, and
  `1 / 5` to the banker (`egalitarianValue_eq`). Without the banker, each of the two would only get
  `1 / 5` (`pair_eq`).
* If each coalition could move the money without a loss, then the banker would be useless and would
  get nothing (`egalitarianValue_free_eq`).

Reference: McLean, *Values of Non-Transferable Utility Games*, Handbook of Game Theory 3 (2002),
ch. 55, Example 5.3.1, after Owen (1972).
-/

namespace GameTheoryLib.Examples.Banker

public section

open Finset

/-- What the coalitions can reach. -/
@[expose]
def game : NTUGame (Fin 3) where
  feasible S :=
    if S = univ then {x | x 0 + x 1 + x 2 ≤ 1 ∧ (∀ i, x i ≤ 1) ∧ ∀ i j, i ≠ j → x i + x j ≤ 1}
    else if S = {0, 1} then {x | x 0 + 4 * x 1 ≤ 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 / 4}
    else {x | ∀ i ∈ S, x i ≤ 0}
  isClosed_feasible S := by
    split_ifs
    · simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
          continuous_const).inter
        ((isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const).inter
          (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le ((continuous_apply i).add (continuous_apply j)) continuous_const))
    · exact (isClosed_le ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1)))
          continuous_const).inter
        ((isClosed_le (continuous_apply _) continuous_const).inter
          (isClosed_le (continuous_apply _) continuous_const))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) continuous_const
  mem_of_le S x hx y h := by
    split_ifs at hx ⊢ with h₁ h₂
    · subst h₁
      have h' (i : Fin 3) : y i ≤ x i := h i (mem_univ i)
      exact ⟨by linarith [h' 0, h' 1, h' 2, hx.1], fun i => (h' i).trans (hx.2.1 i),
        fun i j hij => (add_le_add (h' i) (h' j)).trans (hx.2.2 i j hij)⟩
    · subst h₂
      have h₀ := h 0 (by simp)
      have h₁ := h 1 (by simp)
      exact ⟨by linarith [hx.1], h₀.trans hx.2.1, h₁.trans hx.2.2⟩
    · exact fun i hi => (h i hi).trans (hx i hi)

/-- No coalition can give more and more to all of its members. -/
theorem hasLimits : game.HasLimits := by
  intro S hS
  simp only [game]
  split_ifs with h₁ h₂
  · exact ⟨⟨0, by simp⟩, fun x => ⟨2 - x 0, fun h => by linarith [h.2.1 0]⟩⟩
  · exact ⟨⟨0, by simp⟩, fun x => ⟨2 - x 0, fun h => by linarith [h.2.1]⟩⟩
  · obtain ⟨i, hi⟩ := hS
    exact ⟨⟨0, by simp⟩, fun x => ⟨1 - x i, fun h => by linarith [h i hi]⟩⟩

/-- The potential of the game. -/
private noncomputable def pot (S : Finset (Fin 3)) : ℝ :=
  if S = univ then 2 / 5 else if S = {0, 1} then 1 / 5 else 0

private theorem pot_univ : pot univ = 2 / 5 := ite_eq_left rfl

private theorem pot_pair : pot {0, 1} = 1 / 5 := by
  rw [pot, ite_eq_right (by decide), ite_eq_left rfl]

private theorem pot_other {S : Finset (Fin 3)} (h₁ : S ≠ univ) (h₂ : S ≠ {0, 1}) : pot S = 0 := by
  rw [pot, ite_eq_right h₁, ite_eq_right h₂]

private theorem univ_gain (i : Fin 3) :
    (1 : ℝ) * (pot univ - pot (univ.erase i)) = ![2 / 5, 2 / 5, 1 / 5] i := by
  rw [pot_univ]
  fin_cases i
  · change 1 * (2 / 5 - pot (univ.erase 0)) = 2 / 5
    rw [pot_other (by decide) (by decide)]
    norm_num
  · change 1 * (2 / 5 - pot (univ.erase 1)) = 2 / 5
    rw [pot_other (by decide) (by decide)]
    norm_num
  · change 1 * (2 / 5 - pot (univ.erase 2)) = 1 / 5
    rw [show (univ : Finset (Fin 3)).erase 2 = {0, 1} by decide, pot_pair]
    norm_num

private theorem isPotential : game.IsPotential (fun _ => 1) pot := by
  refine ⟨pot_other (by decide) (by decide), fun S hS => ?_⟩
  by_cases h₁ : S = univ
  · subst h₁
    refine (NTUGame.isBoundaryPayoff_congr fun i _ => univ_gain i).2 ?_
    simp only [NTUGame.IsBoundaryPayoff, game, ite_eq_left]
    refine ⟨⟨by norm_num, fun i => ?_, fun i j _ => ?_⟩, fun y hy => ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> fin_cases j <;> norm_num
    · by_contra! h
      have a₀ := h 0 (mem_univ _)
      have a₁ := h 1 (mem_univ _)
      have a₂ := h 2 (mem_univ _)
      norm_num at a₀ a₁ a₂
      linarith [hy.1]
  by_cases h₂ : S = {0, 1}
  · subst h₂
    have e : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3)).erase i ≠ univ ∧
        ({0, 1} : Finset (Fin 3)).erase i ≠ {0, 1} := by decide
    refine (NTUGame.isBoundaryPayoff_congr (y := fun _ => 1 / 5) fun i hi => ?_).2 ?_
    · rw [pot_pair, pot_other (e i hi).1 (e i hi).2, sub_zero, one_mul]
    · simp only [NTUGame.IsBoundaryPayoff, game, ite_eq_right h₁, ite_eq_left]
      refine ⟨by norm_num, fun y hy => ?_⟩
      by_contra! h
      linarith [hy.1, h 0 (by simp), h 1 (by simp)]
  · have e : ∀ i ∈ S, S.erase i ≠ univ ∧ S.erase i ≠ {0, 1} := by
      revert S
      decide
    refine (NTUGame.isBoundaryPayoff_congr (y := 0) fun i hi => ?_).2 ?_
    · rw [pot_other h₁ h₂, pot_other (e i hi).1 (e i hi).2, sub_zero, mul_zero, Pi.zero_apply]
    · simp only [NTUGame.IsBoundaryPayoff, game, ite_eq_right h₁, ite_eq_right h₂]
      obtain ⟨i, hi⟩ := hS
      exact ⟨fun _ _ => le_rfl, fun y hy => ⟨i, hi, hy i hi⟩⟩

/-- **The banker gets one fifth.** -/
theorem egalitarianValue_eq : game.egalitarianValue (fun _ => 1) = ![2 / 5, 2 / 5, 1 / 5] := by
  ext i
  rw [NTUGame.egalitarianValue, ← isPotential.eq_potential hasLimits fun _ => one_pos]
  exact univ_gain i

/-- Without the banker, each of the first two players gets one fifth. -/
theorem pair_eq {x : Finset (Fin 3) → Fin 3 → ℝ} (h : game.IsEgalitarianSolution (fun _ => 1) x)
    {i : Fin 3} (hi : i ∈ ({0, 1} : Finset (Fin 3))) : x {0, 1} i = 1 / 5 := by
  have e : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3)).erase i ≠ univ ∧
      ({0, 1} : Finset (Fin 3)).erase i ≠ {0, 1} := by decide
  rw [(NTUGame.isEgalitarianSolution_iff hasLimits fun _ => one_pos).1 h _ i hi,
    ← isPotential.eq_potential hasLimits fun _ => one_pos, pot_pair,
    pot_other (e i hi).1 (e i hi).2, sub_zero, one_mul]

/-- If each coalition can move money without a loss, then the banker gets nothing. -/
theorem egalitarianValue_free_eq :
    (CoalitionalGame.unanimityGame {0, 1} : CoalitionalGame (Fin 3) ℝ).toNTUGame.egalitarianValue
      (fun _ => 1) = ![1 / 2, 1 / 2, 0] := by
  rw [NTUGame.egalitarianValue_toNTUGame _ fun _ => one_pos]
  ext i
  rw [CoalitionalGame.weightedShapleyValue_unanimityGame]
  fin_cases i <;> norm_num

end

end GameTheoryLib.Examples.Banker
