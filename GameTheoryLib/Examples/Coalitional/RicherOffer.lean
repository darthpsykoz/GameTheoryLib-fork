module

public import GameTheoryLib.Coalitional.Bargaining.KalaiSmorodinsky
public import GameTheoryLib.Coalitional.Bargaining.Nash

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# More to share, but less for one player

In the first bargaining game, both players get `3 / 4` at the Nash solution. In the second game all
these agreements are still possible, and there are new ones, but the second player only gets
`7 / 10`. The largest payoff that each player can get is `1` in both games, so the
Kalai–Smorodinsky solution cannot hurt the second player: it moves from `3 / 4` to `10 / 13` for
both players.
-/

open Set

namespace GameTheoryLib

namespace Examples

open BargainingGame

public section

/-- Agreements with nonnegative payoffs below two lines. -/
private noncomputable def twoLines (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) : BargainingGame (Fin 2) where
  alternatives := {y | (∀ i, 0 ≤ y i) ∧ y 0 + a * y 1 ≤ 1 ∧ b * y 0 + y 1 ≤ 1}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop)))
    · rintro y ⟨h, h₀, h₁⟩
      have := mul_nonneg ha (h 1)
      have := mul_nonneg hb (h 0)
      refine ⟨h, fun i => ?_⟩
      fin_cases i
      · change y 0 ≤ 1
        linarith
      · change y 1 ≤ 1
        linarith
  convex := by
    rintro y ⟨h, h₀, h₁⟩ z ⟨h', h₀', h₁'⟩ s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (h i)) (mul_nonneg ht (h' i)), ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · linarith [mul_le_mul_of_nonneg_left h₀ hs, mul_le_mul_of_nonneg_left h₀' ht]
    · linarith [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₁' ht]
  disagreement_mem := by simp
  exists_lt := ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by linarith, by linarith⟩,
    fun _ => by norm_num⟩

private theorem twoLines_utopia {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) : (twoLines a b ha ha' hb hb').utopia = 1 := by
  funext i
  refine utopia_eq ?_ ⟨Pi.single i 1, ⟨fun j => ?_, ?_⟩, by simp⟩
  · rintro y ⟨h, h₀, h₁⟩
    have := mul_nonneg ha (h 1)
    have := mul_nonneg hb (h 0)
    fin_cases i
    · change y 0 ≤ 1
      linarith
    · change y 1 ≤ 1
      linarith
  · rw [Pi.single_apply]
    split <;> norm_num
  · fin_cases i <;> simp <;> linarith

/-- The first game: the convex hull of `(0, 0)`, `(0, 1)`, `(1, 0)`, and `(3 / 4, 3 / 4)`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §16.7, Figure 16.16. -/
noncomputable def smallOffer : BargainingGame (Fin 2) :=
  twoLines (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The second game: the convex hull of `(0, 0)`, `(0, 1)`, `(1, 0)`, and `(1, 7 / 10)`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §16.7, Figure 16.16. -/
noncomputable def richerOffer : BargainingGame (Fin 2) :=
  twoLines 0 (3 / 10) le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- All agreements of the first game are possible in the second one. -/
theorem smallOffer_subset : smallOffer.alternatives ⊆ richerOffer.alternatives := by
  rintro y ⟨h, h₀, h₁⟩
  exact ⟨h, by linarith [h 1], by linarith [h 0]⟩

/-- The largest payoffs are the same in both games. -/
theorem utopia_offers : smallOffer.utopia = 1 ∧ richerOffer.utopia = 1 :=
  ⟨twoLines_utopia _ _ _ _, twoLines_utopia _ _ _ _⟩

/-- Both players get `3 / 4` at the Nash solution of the first game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §16.7. -/
theorem nashSolution_smallOffer : smallOffer.nashSolution = ![3 / 4, 3 / 4] := by
  have hmem : ![3 / 4, 3 / 4] ∈ smallOffer.alternatives := by
    refine ⟨fun i => ?_, by norm_num, by norm_num⟩
    fin_cases i <;> norm_num
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem ?_).2 ?_)).symm
  · intro i
    change (0 : ℝ) < _
    fin_cases i <;> norm_num
  · rintro y ⟨h, h₀, h₁⟩
    change ∑ i, (y i - 0) / (![3 / 4, 3 / 4] i - (0 : ℝ)) ≤ _
    norm_num [Fin.sum_univ_two]
    linarith

/-- The second player gets less at the Nash solution of the second game than in the first game,
although there is more to share.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §16.7. -/
theorem nashSolution_richerOffer : richerOffer.nashSolution = ![1, 7 / 10] := by
  have hmem : ![1, 7 / 10] ∈ richerOffer.alternatives := by
    refine ⟨fun i => ?_, by norm_num, by norm_num⟩
    fin_cases i <;> norm_num
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hmem ?_).2 ?_)).symm
  · intro i
    change (0 : ℝ) < _
    fin_cases i <;> norm_num
  · rintro y ⟨h, h₀, h₁⟩
    change ∑ i, (y i - 0) / (![1, 7 / 10] i - (0 : ℝ)) ≤ _
    norm_num [Fin.sum_univ_two]
    linarith

private theorem share (G : BargainingGame (Fin 2)) (hd : G.disagreement = 0) (hu : G.utopia = 1)
    (t : ℝ) : G.shareOfUtopia t = fun _ => t := by
  funext i
  simp [shareOfUtopia_apply, hd, hu]

/-- Both players get `3 / 4` at the Kalai–Smorodinsky solution of the first game. -/
theorem kalaiSmorodinsky_smallOffer : smallOffer.kalaiSmorodinsky = fun _ => 3 / 4 := by
  have h := share smallOffer rfl utopia_offers.1
  rw [kalaiSmorodinsky, h, maxShare_eq (t := 3 / 4)]
  · rw [h]
    exact ⟨fun _ => by norm_num, by norm_num, by norm_num⟩
  · intro s hs
    rw [h] at hs
    have : s + 1 / 3 * s ≤ 1 := hs.2.1
    linarith

/-- With more to share, both players get more at the Kalai–Smorodinsky solution. -/
theorem kalaiSmorodinsky_richerOffer :
    richerOffer.kalaiSmorodinsky = fun _ => 10 / 13 := by
  have h := share richerOffer rfl utopia_offers.2
  rw [kalaiSmorodinsky, h, maxShare_eq (t := 10 / 13)]
  · rw [h]
    exact ⟨fun _ => by norm_num, by norm_num, by norm_num⟩
  · intro s hs
    rw [h] at hs
    have : 3 / 10 * s + s ≤ 1 := hs.2.2
    linarith

end

end Examples

end GameTheoryLib
