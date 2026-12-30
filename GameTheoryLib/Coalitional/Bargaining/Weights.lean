module

public import GameTheoryLib.Coalitional.Bargaining.Nash

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weights for the comparison of utilities

Utilities of different players have no common unit. Suppose that weights translate them into one.
Then two principles make sense: all players should gain the same, and the sum of the gains should be
as large as possible. In general, no agreement satisfies both.

With the right weights, one agreement does, and this agreement is the Nash solution. So the Nash
solution is the only agreement that is both egalitarian and utilitarian for some weights.
-/

namespace GameTheoryLib

namespace BargainingGame

variable {N : Type*} [Fintype N]

@[expose] public section

/-- For some positive weights, everybody has the same weighted gain at `x`, and `x` maximizes the
sum of the weighted payoffs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.21 (two
players). -/
def IsEgalitarianUtilitarian (G : BargainingGame N) (x : N → ℝ) : Prop :=
  x ∈ G.alternatives ∧ ∃ w : N → ℝ, (∀ i, 0 < w i) ∧
    (∀ i j, w i * (x i - G.disagreement i) = w j * (x j - G.disagreement j)) ∧
    ∀ y ∈ G.alternatives, ∑ i, w i * y i ≤ ∑ i, w i * x i

/-- **Shapley's characterization of the Nash solution.** It is the only agreement at which, for some
weights, all players gain the same and the sum of the payoffs is as large as possible.

The textbook has two players and assumes that the set of alternatives has only one tangent at every
efficient agreement that is better than the disagreement point. This is not needed.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.22. -/
theorem isEgalitarianUtilitarian_iff {G : BargainingGame N} {x : N → ℝ} :
    G.IsEgalitarianUtilitarian x ↔ x = G.nashSolution := by
  rw [← isNashSolution_iff_eq]
  constructor
  · rintro ⟨hx, w, hw, heq, hmax⟩
    have hgain (y : N → ℝ) : ∑ i, w i * (y i - G.disagreement i) =
        ∑ i, w i * y i - ∑ i, w i * G.disagreement i := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hmax' (y : N → ℝ) (hy : y ∈ G.alternatives) :
        ∑ i, w i * (y i - G.disagreement i) ≤ ∑ i, w i * (x i - G.disagreement i) := by
      rw [hgain, hgain]
      linarith [hmax y hy]
    have hlt (i : N) : G.disagreement i < x i := by
      obtain ⟨y, hy, hyd⟩ := G.exists_lt
      have hpos : 0 < ∑ j, w j * (y j - G.disagreement j) :=
        Finset.sum_pos (fun j _ => mul_pos (hw j) (sub_pos.2 (hyd j))) ⟨i, Finset.mem_univ i⟩
      have := hpos.trans_le (hmax' y hy)
      simp only [heq _ i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      exact sub_pos.1 (pos_of_mul_pos_right (pos_of_mul_pos_right this (Nat.cast_nonneg _))
        (hw i).le)
    refine (isNashSolution_iff_sum_div_le hx hlt).2 fun y hy => ?_
    rcases isEmpty_or_nonempty N with _ | ⟨⟨k⟩⟩
    · simp
    have hk : 0 < w k * (x k - G.disagreement k) := mul_pos (hw k) (sub_pos.2 (hlt k))
    have hterm (i : N) : (y i - G.disagreement i) / (x i - G.disagreement i) =
        w i * (y i - G.disagreement i) / (w k * (x k - G.disagreement k)) := by
      rw [← heq i k, mul_div_mul_left _ _ (hw i).ne']
    simp only [hterm]
    rw [← Finset.sum_div, div_le_iff₀ hk]
    refine (hmax' y hy).trans_eq ?_
    simp [heq _ k]
  · intro h
    have hpos (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (h.lt i)
    refine ⟨h.1, fun i => (x i - G.disagreement i)⁻¹, fun i => inv_pos.2 (hpos i), fun i j => ?_,
      fun y hy => ?_⟩
    · rw [inv_mul_cancel₀ (hpos i).ne', inv_mul_cancel₀ (hpos j).ne']
    · have h₁ := h.sum_div_le hy
      have h₂ : ∑ i, (x i - G.disagreement i) / (x i - G.disagreement i) = Fintype.card N := by
        simp [div_self (hpos _).ne']
      rw [← h₂] at h₁
      simp only [sub_div, Finset.sum_sub_distrib] at h₁
      simp only [inv_mul_eq_div]
      linarith

end

end BargainingGame

end GameTheoryLib
