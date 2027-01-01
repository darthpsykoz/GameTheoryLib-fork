module

public import GameTheoryLib.Information.Bayesian.JuryThreshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Six jurors

Six jurors get signals that are right with the probability `4 / 5`.

* **Five votes are needed for a conviction.** In the equilibrium, a juror with a signal for
  innocence votes for conviction with the probability `2 / 7` (`five_votes`).
* **Two votes are enough.** Now a juror with a signal for guilt votes for an acquittal with the
  probability `2 / 7` (`two_votes`).

So the jurors work against a rule that is too strict, and also against one that is too weak. If two
thirds of the votes are needed, then a large jury is almost always right (`two_thirds`).
-/

open Filter Topology

namespace GameTheoryLib.Examples.SixJurors

open Jury

public section

private theorem voteAgainst_eq : voteAgainst (4 / 5) (1 / 2) = 2 / 7 := by
  have h : ((4 / 5 : ℝ) / (1 - 4 / 5)) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 / 5 : ℝ) / (1 - 4 / 5) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    norm_num
  rw [voteAgainst, h]
  norm_num

/-- If five of six votes are needed, then a juror sometimes votes for conviction against the own
signal. -/
theorem five_votes {x : Bool → unitInterval} :
    (game (Fin 6) (4 / 5) 5).IsNashEquilibrium (fun _ => x) ∧ x true ≠ x false ↔
      (x false : ℝ) = 2 / 7 ∧ (x true : ℝ) = 1 := by
  refine (isNashEquilibrium_threshold_iff (a := 4) (b := 1) (by norm_num) (by norm_num)
    (by simp)).trans ?_
  rw [innocentVote, guiltyVote, ite_eq_left (by norm_num), ite_eq_right (by norm_num),
    show (((1 : ℕ) : ℝ) + 1) / (4 : ℕ) = 1 / 2 by norm_num, voteAgainst_eq]

/-- If two of six votes are enough, then a juror sometimes votes for an acquittal against the own
signal. -/
theorem two_votes {x : Bool → unitInterval} :
    (game (Fin 6) (4 / 5) 2).IsNashEquilibrium (fun _ => x) ∧ x true ≠ x false ↔
      (x false : ℝ) = 0 ∧ 1 - (x true : ℝ) = 2 / 7 := by
  refine (isNashEquilibrium_threshold_iff (a := 1) (b := 4) (by norm_num) (by norm_num)
    (by simp)).trans ?_
  rw [innocentVote, guiltyVote, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    show (((1 : ℕ) : ℝ) + 1) / (4 : ℕ) = 1 / 2 by norm_num, voteAgainst_eq]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

/-- **Two thirds of the votes.** In the equilibria `x`, both errors vanish in a large jury. -/
theorem two_thirds {x : ℕ → Bool → unitInterval}
    (h : ∀ n ≠ 0, (game (Fin n) (4 / 5) ⌈(2 / 3 : ℝ) * n⌉₊).IsNashEquilibrium (fun _ => x n) ∧
      x n true ≠ x n false) :
    Tendsto (fun n : ℕ => convictionProb (4 / 5) ⌈(2 / 3 : ℝ) * n⌉₊ (fun _ : Fin n => x n) false)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ => 1 - convictionProb (4 / 5) ⌈(2 / 3 : ℝ) * n⌉₊ (fun _ : Fin n => x n) true)
        atTop (𝓝 0) := by
  obtain ⟨y, hy, h₁, h₂⟩ := exists_tendsto_errors_ceil (q := 4 / 5) (c := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hxy : ∀ᶠ n in atTop, x n = y n :=
    (eventually_ne_atTop 0).mono fun n hn => (hy n hn (x n)).1 (h n hn)
  exact ⟨h₁.congr' (hxy.mono fun n hn => by simp only [hn]),
    h₂.congr' (hxy.mono fun n hn => by simp only [hn])⟩

end

end GameTheoryLib.Examples.SixJurors
