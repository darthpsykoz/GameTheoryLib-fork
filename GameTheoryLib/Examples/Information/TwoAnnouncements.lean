module

public import GameTheoryLib.Information.Knowledge.Agreement

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two rounds of announcements

There are four states, and the second and the third one belong to an event. The first player learns
whether the state is one of the first two. The second player learns whether it is the last one. In
the third state, they first believe in the event with the probabilities `1 / 3` and `1 / 2`. After
two rounds of announcements, both are certain. From the first round, only the first player learns
something, and the second player hears this in the second round.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 9.33, where the players
take turns.
-/

namespace GameTheoryLib.Examples.TwoAnnouncements

public section

open Convexity MathlibExtras

/-- The common prior. -/
@[expose]
noncomputable def prior : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 3, 1 / 6, 1 / 6, 1 / 3]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    norm_num [Fin.sum_univ_four]

/-- What the two players observe. -/
@[expose]
def signal : Fin 2 → Fin 4 → ℕ := ![![0, 0, 1, 1], ![0, 0, 0, 1]]

/-- The information of the players before the announcements. -/
@[expose]
def info (i : Fin 2) : Setoid (Fin 4) := Setoid.ker (signal i)

/-- The indicator function of the event. -/
@[expose]
noncomputable def event : Fin 4 → ℝ := ![0, 1, 1, 0]

private theorem posterior_ker (g : Fin 4 → ℕ) (ω : Fin 4) (q : ℝ)
    (h : (∑ x, if g ω = g x then prior.weights x * event x else 0) =
      (∑ x, if g ω = g x then prior.weights x else 0) * q) :
    posteriorMean prior (Setoid.ker g) event ω = q := by
  classical
  refine (posteriorMean_eq_iff ?_).mpr ?_
  · fin_cases ω <;> norm_num [prior]
  · rw [eventWeight, iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum]
    simp only [Set.indicator_apply, mul_ite, mul_zero, mul_one, Set.mem_ofPred_eq, Setoid.ker_def]
    convert h

private theorem posterior_info (i : Fin 2) : posteriorMean prior (info i) event =
    ![![1 / 3, 1 / 3, 1 / 3, 1 / 3], ![1 / 2, 1 / 2, 1 / 2, 0]] i := by
  funext ω
  refine posterior_ker _ _ _ ?_
  fin_cases i <;> fin_cases ω <;> norm_num [Fin.sum_univ_four, signal, prior, event]

/-- In the third state, the players first disagree. -/
theorem posteriorMean_info :
    posteriorMean prior (info 0) event 2 = 1 / 3 ∧
      posteriorMean prior (info 1) event 2 = 1 / 2 := by
  rw [posterior_info, posterior_info]
  exact ⟨rfl, rfl⟩

private theorem announce_info : announce prior event info = fun i : Fin 2 =>
    Setoid.ker (![![0, 0, 1, 2], ![0, 0, 0, 1]] i : Fin 4 → ℕ) := by
  refine funext fun i => Setoid.ext fun a b => ?_
  rw [announce_iff, show info i a b ↔ signal i a = signal i b from .rfl, Setoid.ker_def]
  simp only [posterior_info, Fin.forall_fin_two, signal]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num

private theorem posterior_first (i : Fin 2) :
    posteriorMean prior (announce prior event info i) event =
      ![![1 / 3, 1 / 3, 1, 0], ![1 / 2, 1 / 2, 1 / 2, 0]] i := by
  rw [announce_info]
  funext ω
  refine posterior_ker _ _ _ ?_
  fin_cases i <;> fin_cases ω <;> norm_num [Fin.sum_univ_four, prior, event]

private theorem announce_second :
    announce prior event (announce prior event info) =
      fun _ : Fin 2 => Setoid.ker (![0, 0, 1, 2] : Fin 4 → ℕ) := by
  refine funext fun i => Setoid.ext fun a b => ?_
  have h : announce prior event info i a b ↔
      (![![0, 0, 1, 2], ![0, 0, 0, 1]] i : Fin 4 → ℕ) a =
        (![![0, 0, 1, 2], ![0, 0, 0, 1]] i : Fin 4 → ℕ) b := by
    rw [announce_info]
    rfl
  rw [announce_iff, h, Setoid.ker_def]
  simp only [posterior_first, Fin.forall_fin_two]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num

/-- After two rounds, the players agree. In the third state they are certain, and in the first two
states they believe in the event with probability `1 / 3`. -/
theorem posteriorMean_second (i : Fin 2) :
    posteriorMean prior ((announce prior event)^[2] info i) event = ![1 / 3, 1 / 3, 1, 0] := by
  rw [Function.iterate_succ_apply, Function.iterate_one, announce_second]
  funext ω
  refine posterior_ker _ _ _ ?_
  fin_cases ω <;> norm_num [Fin.sum_univ_four, prior, event]

end

end GameTheoryLib.Examples.TwoAnnouncements
