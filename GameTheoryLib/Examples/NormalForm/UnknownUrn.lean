module

public import GameTheoryLib.NormalForm.SubjectiveProbability
public import GameTheoryLib.NormalForm.StochasticDominance
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An urn with unknown colors, and a safe amount

**An urn with unknown colors.** An urn contains `90` balls. `30` of them are red. The other `60` are
black or yellow, and nobody knows how many are black. A player wins a prize if a ball has one of the
colors of the bet. Many people like the bet on red better than the bet on black, but the bet on
black and yellow better than the bet on red and yellow. No probabilities explain both choices
(`not_isSubjectiveUtility_of_urn`). So these players violate one of the conditions of Anscombe and
Aumann (`not_isSubjectivePreference_of_urn`). But the choices are natural for a player who only
looks at the worst case (`worstCase_lt_worstCase`).

**A safe amount.** A player gets `5` dollars for sure, or a fair coin decides between `0` and `10`
dollars. All players who like money and avoid risk find the safe amount at least as good
(`coin_le_safe`). But this is not true for all players who like money
(`exists_monotone_safe_lt_coin`).

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §8, for the first example, after Ellsberg (1961).
-/

namespace GameTheoryLib.Examples.UnknownUrn

public section

/-! ### An urn with unknown colors -/

/-- The bet on some colors. The colors are red, black and yellow. The player gets `w` if the ball
has one of these colors, and `l` otherwise. -/
@[expose] def bet {E : Type*} (w l : E) (colors : Finset (Fin 3)) : Fin 3 → E :=
  fun s => if s ∈ colors then w else l

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
  {R : (Fin 3 → E) → (Fin 3 → E) → Prop} {w l : E}

/-- No probabilities and no utility function explain both choices.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §8. -/
theorem not_isSubjectiveUtility_of_urn (hw : w ∈ C) (hl : l ∈ C)
    (h₁ : ¬ R (bet w l {1}) (bet w l {0})) (h₂ : ¬ R (bet w l {0, 2}) (bet w l {1, 2}))
    (π : Fin 3 → ℝ) (u : E → ℝ) : ¬ IsSubjectiveUtility C R π u := by
  intro h
  have hmem (T : Finset (Fin 3)) : bet w l T ∈ acts (Fin 3) C := fun s => by
    unfold bet
    split_ifs
    exacts [hw, hl]
  rw [h.iff_le _ (hmem _) _ (hmem _), not_le] at h₁ h₂
  simp [bet, Fin.sum_univ_three] at h₁ h₂
  linarith

/-- So the preference does not satisfy the conditions of Anscombe and Aumann. -/
theorem not_isSubjectivePreference_of_urn (hC : Convex ℝ C) (hw : w ∈ C) (hl : l ∈ C)
    (h₁ : ¬ R (bet w l {1}) (bet w l {0})) (h₂ : ¬ R (bet w l {0, 2}) (bet w l {1, 2})) :
    ¬ IsSubjectivePreference C R := by
  rw [isSubjectivePreference_iff hC]
  rintro ⟨π, u, h⟩
  exact not_isSubjectiveUtility_of_urn hw hl h₁ h₂ π u h

/-- The number of balls of each color if `b` balls are black. -/
@[expose] def balls (b : ℕ) : Fin 3 → ℕ := ![30, b, 60 - b]

/-- The smallest possible number of balls with the colors of the bet. -/
@[expose] def worstCase (colors : Finset (Fin 3)) : ℕ :=
  (Finset.range 61).inf' ⟨0, by decide⟩ fun b => ∑ s ∈ colors, balls b s

/-- A player who only looks at the worst case makes both choices. -/
theorem worstCase_lt_worstCase :
    worstCase {1} < worstCase {0} ∧ worstCase {0, 2} < worstCase {1, 2} := by
  decide +kernel

/-! ### A safe amount -/

/-- The amounts are `0`, `5` and `10` dollars. -/
@[expose] noncomputable def amount : Fin 3 → ℝ := ![0, 5, 10]

/-- `5` dollars for sure. -/
@[expose] noncomputable def safe : Fin 3 → ℝ := ![0, 1, 0]

/-- A fair coin decides between `0` and `10` dollars. -/
@[expose] noncomputable def coin : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]

/-- The safe amount is a lottery. -/
theorem safe_mem_lotteries : safe ∈ lotteries (Fin 3) :=
  ⟨fun o => by fin_cases o <;> simp [safe], by simp [safe, Fin.sum_univ_three]⟩

/-- The coin is a lottery. -/
theorem coin_mem_lotteries : coin ∈ lotteries (Fin 3) :=
  ⟨fun o => by fin_cases o <;> norm_num [coin], by norm_num [coin, Fin.sum_univ_three]⟩

/-- All players who like money and avoid risk find the safe amount at least as good. -/
theorem coin_le_safe {U : ℝ → ℝ} (hU : Monotone U) (hU' : ConcaveOn ℝ Set.univ U) :
    ∑ o, coin o * U (amount o) ≤ ∑ o, safe o * U (amount o) := by
  refine (forall_monotone_concave_iff safe_mem_lotteries coin_mem_lotteries amount).2
    (fun t => ?_) U hU hU'
  simp only [safe, coin, amount, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h₁ := le_max_left (t - 0) 0
  have h₂ := le_max_right (t - 0) 0
  have h₃ := le_max_left (t - 10) 0
  have h₄ := le_max_right (t - 10) 0
  rcases max_cases (t - 5) 0 with h | h <;> linarith

/-- Some player likes money, but likes the coin better. -/
theorem exists_monotone_safe_lt_coin : ∃ U : ℝ → ℝ, Monotone U ∧
    ∑ o, safe o * U (amount o) < ∑ o, coin o * U (amount o) := by
  by_contra! h
  have h₁ := (forall_monotone_iff safe_mem_lotteries coin_mem_lotteries amount).1 h 5
  rw [Finset.sum_filter, Finset.sum_filter] at h₁
  norm_num [Fin.sum_univ_three, safe, coin, amount] at h₁

end

end GameTheoryLib.Examples.UnknownUrn
