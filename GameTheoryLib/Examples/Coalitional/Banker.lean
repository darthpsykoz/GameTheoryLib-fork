module

public import GameTheoryLib.Coalitional.ShapleyNTU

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
* The only Shapley payoff is `(1 / 2, 1 / 2, 0)` (`isShapleyPayoff_iff`). It supposes that each
  coalition can move the money without a loss. So the banker gets nothing, although the other two
  need the banker for these payoffs.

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

/-- The Shapley value if only the first two players and all players together can earn something. -/
private theorem shapleyValue_eq {G : CoalitionalGame (Fin 3) ℝ}
    (hG : ∀ S, S ≠ univ → S ≠ {0, 1} → G.worth S = 0) :
    G.shapleyValue = fun i =>
      G.worth {0, 1} * (if i ∈ ({0, 1} : Finset (Fin 3)) then 1 / 2 else 0) +
        (G.worth univ - G.worth {0, 1}) * (1 / 3) := by
  let u (T : Finset (Fin 3)) : CoalitionalGame (Fin 3) ℝ := CoalitionalGame.unanimityGame T
  have h : G = G.worth {0, 1} • u {0, 1} + (G.worth univ - G.worth {0, 1}) • u univ := by
    refine CoalitionalGame.ext fun S => ?_
    change _ = G.worth {0, 1} * (if _ then 1 else 0) +
      (G.worth univ - G.worth {0, 1}) * (if _ then 1 else 0)
    by_cases h₁ : S = univ
    · subst h₁
      simp
    by_cases h₂ : S = {0, 1}
    · subst h₂
      rw [ite_eq_left (by decide), ite_eq_right (by decide)]
      ring
    · have e : ¬ ({0, 1} : Finset (Fin 3)) ⊆ S := by
        revert S
        decide
      rw [hG S h₁ h₂, ite_eq_right fun h => e h.2,
        ite_eq_right fun h => h₁ (univ_subset_iff.1 h.2)]
      ring
  funext i
  conv_lhs => rw [h]
  rw [CoalitionalGame.shapleyValue, CoalitionalGame.shapleyValueOn_add]
  congr 1
  · refine (CoalitionalGame.shapleyValue_of_mul (G := u {0, 1}) (fun _ => rfl) i).trans ?_
    rw [CoalitionalGame.shapleyValue_unanimityGame (by decide)]
    norm_num
  · refine (CoalitionalGame.shapleyValue_of_mul (G := u univ) (fun _ => rfl) i).trans ?_
    rw [CoalitionalGame.shapleyValue_unanimityGame (by decide)]
    norm_num

private theorem feasible_univ : game.feasible univ =
    {x | x 0 + x 1 + x 2 ≤ 1 ∧ (∀ i, x i ≤ 1) ∧ ∀ i j, i ≠ j → x i + x j ≤ 1} := by
  simp only [game, ite_true]

private theorem feasible_pair : game.feasible {0, 1} =
    {x | x 0 + 4 * x 1 ≤ 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 / 4} := by
  simp only [game, ite_eq_right (show ({0, 1} : Finset (Fin 3)) ≠ univ by decide), ite_true]

private theorem worth_other {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) {S : Finset (Fin 3)}
    (h₁ : S ≠ univ) (h₂ : S ≠ {0, 1}) : (game.weightedGame w).worth S = 0 := by
  have hS : game.feasible S = {x | ∀ i ∈ S, x i ≤ 0} := by
    simp only [game, ite_eq_right h₁, ite_eq_right h₂]
  refine (NTUGame.worth_weightedGame_eq (x := 0) (by rw [hS]; exact fun _ _ => le_rfl)
    fun y hy => ?_).trans (by simp)
  rw [hS] at hy
  simpa using sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i).le (hy i hi)

/-- **The banker gets nothing at the only Shapley payoff.** -/
theorem isShapleyPayoff_iff {x : Fin 3 → ℝ} :
    game.IsShapleyPayoff x ↔ x = ![1 / 2, 1 / 2, 0] := by
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨m, -, hm⟩ := (univ : Finset (Fin 3)).exists_max_image w univ_nonempty
    have hm (i : Fin 3) : w i ≤ w m := hm i (mem_univ i)
    have hw := h.pos
    have hx := h.mem
    rw [feasible_univ] at hx
    -- The best player alone could get one unit.
    have hN : w m ≤ (game.weightedGame w).worth univ := by
      have : (Pi.single m 1 : Fin 3 → ℝ) ∈ game.feasible univ := by
        rw [feasible_univ]
        refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
        · fin_cases m <;> simp
        · fin_cases m <;> fin_cases i <;> simp
        · fin_cases m <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢
      simpa [Pi.single_apply] using h.bounded.le_worth univ_nonempty this
    have hp₀ : 0 ≤ (game.weightedGame w).worth {0, 1} := by
      have := h.bounded.le_worth (S := {0, 1}) (x := 0) (by decide) (by
        rw [feasible_pair]
        norm_num)
      simpa using this
    have hp : (game.weightedGame w).worth {0, 1} ≤ w m := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, by rw [feasible_pair]; norm_num⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [feasible_pair] at hy
      obtain ⟨h₁, h₂, h₃⟩ := hy
      change ∑ i ∈ {0, 1}, w i * y i ≤ w m
      rw [sum_pair (by decide)]
      rcases le_total (w 1 / 4) (w 0) with hle | hle
      · nlinarith [hm 0, hw 1, mul_le_mul_of_nonneg_left h₁ (hw 1).le,
          mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 hle)]
      · nlinarith [hm 1, hw 0, hw 1, mul_le_mul_of_nonneg_left h₁ (hw 0).le,
          mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 hle)]
    have heq := h.eq
    rw [shapleyValue_eq fun S h₁ h₂ => worth_other hw h₁ h₂] at heq
    set M := (game.weightedGame w).worth univ
    set v := (game.weightedGame w).worth {0, 1}
    have h0 : w 0 * x 0 = v * (1 / 2) + (M - v) * (1 / 3) := by simpa using heq 0
    have h1 : w 1 * x 1 = v * (1 / 2) + (M - v) * (1 / 3) := by simpa using heq 1
    have h2 : w 2 * x 2 = (M - v) * (1 / 3) := by simpa using heq 2
    have hM : 0 < M := (hw m).trans_le hN
    have hx0 : 0 < x 0 := pos_of_mul_pos_right (a := w 0) (by rw [h0]; linarith) (hw 0).le
    have hx1 : 0 < x 1 := pos_of_mul_pos_right (a := w 1) (by rw [h1]; linarith) (hw 1).le
    have hx2 : 0 ≤ x 2 := nonneg_of_mul_nonneg_right (by rw [h2]; linarith) (hw 2)
    have e0 := mul_nonneg (sub_nonneg.2 (hm 0)) hx0.le
    have e1 := mul_nonneg (sub_nonneg.2 (hm 1)) hx1.le
    have e2 := mul_nonneg (sub_nonneg.2 (hm 2)) hx2
    have e3 := mul_le_mul_of_nonneg_left hx.1 (hw m).le
    -- So each player with a positive payoff has the largest weight.
    have w0 : w 0 = w m := by
      have : (w m - w 0) * x 0 = 0 := by nlinarith
      linarith [(mul_eq_zero.1 this).resolve_right hx0.ne']
    have w1 : w 1 = w m := by
      have : (w m - w 1) * x 1 = 0 := by nlinarith
      linarith [(mul_eq_zero.1 this).resolve_right hx1.ne']
    have hMm : M = w m := by nlinarith
    have hv : M ≤ v := by
      have := h.bounded.le_worth (S := {0, 1}) (x := ![1, 0, 0]) (by decide) (by
        rw [feasible_pair]
        norm_num)
      rw [sum_pair (by decide)] at this
      simpa [w0, hMm] using this
    have hvM : v = M := le_antisymm (hp.trans hN) hv
    rw [w0, hvM, hMm] at h0
    rw [w1, hvM, hMm] at h1
    rw [hvM, sub_self, zero_mul] at h2
    have hm₀ := (hw m).ne'
    funext i
    fin_cases i
    · exact mul_left_cancel₀ hm₀ (by simpa using h0)
    · exact mul_left_cancel₀ hm₀ (by simpa using h1)
    · exact (mul_eq_zero.1 h2).resolve_left (hw 2).ne'
  · rintro rfl
    have hN : (game.weightedGame fun _ => 1).worth univ = 1 := by
      refine (NTUGame.worth_weightedGame_eq (x := ![1 / 2, 1 / 2, 0]) ?_ fun y hy => ?_).trans ?_
      · rw [feasible_univ]
        refine ⟨by norm_num, fun i => ?_, fun i j _ => ?_⟩
        · fin_cases i <;> norm_num
        · fin_cases i <;> fin_cases j <;> norm_num
      · rw [feasible_univ] at hy
        have := hy.1
        simp only [Fin.sum_univ_three, one_mul]
        norm_num
        exact this
      · simp only [Fin.sum_univ_three, one_mul]
        norm_num
    have hp : (game.weightedGame fun _ => 1).worth {0, 1} = 1 := by
      refine (NTUGame.worth_weightedGame_eq (x := ![1, 0, 0]) ?_ fun y hy => ?_).trans ?_
      · rw [feasible_pair]
        norm_num
      · rw [feasible_pair] at hy
        rw [sum_pair (by decide), sum_pair (by decide)]
        have h₁ := hy.1
        have h₂ := hy.2.1
        norm_num
        linarith
      · rw [sum_pair (by decide)]
        norm_num
    refine ⟨fun _ => 1, fun _ => one_pos, ?_, fun S hS => ?_, fun i => ?_⟩
    · rw [feasible_univ]
      refine ⟨by norm_num, fun i => ?_, fun i j _ => ?_⟩
      · fin_cases i <;> norm_num
      · fin_cases i <;> fin_cases j <;> norm_num
    · refine ⟨3, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy₁ : ∀ i ∈ S, 1 * y i ≤ 1 := by
        intro i hi
        rw [one_mul]
        by_cases h₁ : S = univ
        · subst h₁
          rw [feasible_univ] at hy
          exact hy.2.1 i
        by_cases h₂ : S = {0, 1}
        · subst h₂
          rw [feasible_pair] at hy
          rcases mem_insert.1 hi with rfl | hi
          · exact hy.2.1
          · rw [mem_singleton.1 hi]
            linarith [hy.2.2]
        · have : game.feasible S = {x | ∀ i ∈ S, x i ≤ 0} := by
            simp only [game, ite_eq_right h₁, ite_eq_right h₂]
          rw [this] at hy
          exact (hy i hi).trans zero_le_one
      refine (sum_le_card_nsmul S _ _ hy₁).trans ?_
      have : (S.card : ℝ) ≤ 3 := by exact_mod_cast (card_le_univ S).trans_eq (by simp)
      simpa using this
    · rw [shapleyValue_eq fun S h₁ h₂ => worth_other (fun _ => one_pos) h₁ h₂, hN, hp]
      fin_cases i <;> norm_num

end

end GameTheoryLib.Examples.Banker
