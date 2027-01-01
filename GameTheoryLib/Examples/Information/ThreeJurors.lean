module

public import GameTheoryLib.Information.Bayesian.JuryUnanimity
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three jurors

Three jurors get signals that are right with the probability `4 / 5`.

* **The majority decides.** All jurors vote as their signals say. Each of the two errors has the
  probability `13 / 125` (`errors_majority`).
* **All must agree.** Now these votes are not an equilibrium (`not_isNashEquilibrium_sincere`). In
  the equilibrium, a juror with a signal for innocence votes for conviction with the probability
  `2 / 7` (`vote_eq`). An innocent defendant is convicted with the probability `27 / 343`, and a
  guilty one is acquitted with the probability `127 / 343` (`errors_unanimity`).

So three jurors convict fewer innocent defendants if they must agree. In a large jury this is not
true: under unanimity, more than one of seven innocent defendants is convicted
(`eventually_lt_conviction`). With the majority rule, this error vanishes.
-/

open Filter Topology

namespace GameTheoryLib.Examples.ThreeJurors

open Jury

public section

/-- With the majority rule, both errors have the probability `13 / 125`. -/
theorem errors_majority : (game (Fin 3) (4 / 5) 2).IsNashEquilibrium (fun _ => sincere) ∧
    convictionProb (4 / 5) 2 (fun _ : Fin 3 => sincere) false = 13 / 125 ∧
      1 - convictionProb (4 / 5) 2 (fun _ : Fin 3 => sincere) true = 13 / 125 := by
  refine ⟨isNashEquilibrium_sincere (m := 1) (by norm_num) (by norm_num) (by simp), ?_, ?_⟩
  · rw [convictionProb_eq]
    simp only [voteProb_sincere, Fin.prod_univ_three]
    rw [show (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp
    norm_num
  · rw [convictionProb_eq]
    simp only [voteProb_sincere, Fin.prod_univ_three]
    rw [show (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp
    norm_num

private theorem evidenceRatio_eq : evidenceRatio (4 / 5) 2 = 2 := by
  have h := evidenceRatio_pow (q := 4 / 5) (m := 2) (by norm_num) (by norm_num) two_ne_zero
  have h₁ := one_lt_evidenceRatio (q := 4 / 5) (m := 2) (by norm_num) (by norm_num) two_ne_zero
  norm_num at h
  nlinarith

/-- A signal for innocence is ignored with the probability `2 / 7`. -/
theorem vote_eq : unanimityVote (4 / 5) 2 = 2 / 7 := by
  rw [unanimityVote, evidenceRatio_eq]
  norm_num

/-- If all jurors must agree, then it is not an equilibrium that they vote as their signals say. -/
theorem not_isNashEquilibrium_sincere :
    ¬ (game (Fin 3) (4 / 5) 3).IsNashEquilibrium (fun _ => sincere) := by
  intro h
  have := ((isNashEquilibrium_unanimity_iff (m := 2) (by norm_num) (by norm_num) two_ne_zero
    (by simp)).1 ⟨h, by simp [sincere]⟩).2
  rw [vote_eq] at this
  norm_num [sincere] at this

/-- The errors under unanimity. -/
theorem errors_unanimity {x : Bool → unitInterval}
    (h : (game (Fin 3) (4 / 5) 3).IsNashEquilibrium (fun _ => x)) (hx : x true ≠ x false) :
    convictionProb (4 / 5) 3 (fun _ : Fin 3 => x) false = 27 / 343 ∧
      1 - convictionProb (4 / 5) 3 (fun _ : Fin 3 => x) true = 127 / 343 := by
  obtain ⟨h₁, h₂⟩ := (isNashEquilibrium_unanimity_iff (m := 2) (by norm_num) (by norm_num)
    two_ne_zero (by simp)).1 ⟨h, hx⟩
  rw [vote_eq] at h₂
  have hc (s : Bool) : convictionProb (4 / 5) 3 (fun _ : Fin 3 => x) s =
      ∏ _ : Fin 3, voteProb (4 / 5) x s := by
    simpa using convictionProb_card (N := Fin 3) (4 / 5) (fun _ => x) s
  rw [hc, hc, voteProb_eq, voteProb_eq]
  simp only [Bool.not_false, Bool.not_true, h₁, h₂, Fin.prod_univ_three, Set.Icc.coe_one]
  norm_num

/-- **A large jury.** Under unanimity, an innocent defendant is convicted with a probability of more
than `1 / 7`. -/
theorem eventually_lt_conviction {x : ℕ → Bool → unitInterval}
    (h : ∀ m ≠ 0, (game (Fin (m + 1)) (4 / 5) (m + 1)).IsNashEquilibrium (fun _ => x m) ∧
      x m true ≠ x m false) :
    ∀ᶠ m in atTop, 1 / 7 < convictionProb (4 / 5) (m + 1) (fun _ : Fin (m + 1) => x m) false := by
  refine (tendsto_errors_unanimity (by norm_num) (by norm_num) h).2.1.eventually
    (lt_mem_nhds ?_)
  -- The limit is `(1 / 4) ^ (4 / 3)`.
  refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg (by norm_num) _) ?_
  rw [← Real.rpow_natCast (((1 - 4 / 5) / (4 / 5) : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    show (4 / 5 / (2 * (4 / 5) - 1) * ((3 : ℕ) : ℝ) : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

end

end GameTheoryLib.Examples.ThreeJurors
