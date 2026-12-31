module

public import GameTheoryLib.Information.Communication.ByzantineAgreement

import Mathlib.Data.Fin.VecNotation

/-!
# Four sensors, and one of them can be broken

Four sensors want to agree if there is an alarm. One of them can be broken and can send wrong
messages. The input of a sensor is `true` if it sees a danger.

- One vote is not enough. Let each sensor tell all others its input, and let it report an alarm if
  at least three of the four votes are `true`. If two good sensors see a danger and the third one
  does not, then the broken sensor can vote differently for different receivers. Then the good
  sensors do not agree.
- With two rounds of messages, the four sensors can agree. The second round is about what the others
  said in the first round.
- Three sensors cannot agree if one of them can be broken, with any number of rounds.
-/

namespace GameTheoryLib.Examples.LyingSensor

public section

/-- One vote. Each sensor sends its input to all others. A sensor reports an alarm if at least three
of the four votes are `true`. -/
@[expose]
def oneVote : RoundProtocol (Fin 4) Bool where
  State := Bool
  Message := Bool
  init _ a := a
  send _ s _ := s
  step _ _ m := Decidable.decide (3 ≤ (Finset.univ.filter fun j => m j = true).card)
  rounds := 1
  decide _ s := s

/-- The decision after one vote. -/
theorem run_oneVote (F : Finset (Fin 4)) (x : Fin 4 → Bool) (b : ℕ → Fin 4 → Fin 4 → Bool)
    (i : Fin 4) : oneVote.run F x b 1 i = Decidable.decide
      (3 ≤ (Finset.univ.filter fun j => (if j ∈ F then b 0 j i else x j) = true).card) :=
  RoundProtocol.run_succ_eq_step (P := oneVote) 0 i

/-- If no sensor is broken, then one vote is enough. -/
theorem reachesAgreement_oneVote_zero : oneVote.ReachesAgreement 0 := by
  intro F x b hF
  obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hF)
  have h (i : Fin 4) := run_oneVote ∅ x b i
  simp only [Finset.notMem_empty] at h
  refine ⟨fun i _ j _ => (h i).trans (h j).symm, fun a hx i _ => (h i).trans ?_⟩
  simp only [hx]
  cases a <;> rfl

/-- **One vote is not enough.** Sensor `3` is broken. It tells sensor `0` that there is a danger,
and it tells sensor `2` that there is none. -/
theorem not_reachesAgreement_oneVote : ¬ oneVote.ReachesAgreement 1 := by
  intro h
  let x : Fin 4 → Bool := ![true, true, false, false]
  let b : ℕ → Fin 4 → Fin 4 → Bool := fun _ _ i => Decidable.decide (i = 0)
  have h1 : oneVote.run {3} x b 1 0 = oneVote.run {3} x b 1 2 :=
    (h {3} x b (by simp)).1 0 (by decide) 2 (by decide)
  have h2 : oneVote.run {3} x b 1 0 = true :=
    (run_oneVote {3} x b 0).trans (decide_eq_true (by decide))
  have h3 : oneVote.run {3} x b 1 2 = false :=
    (run_oneVote {3} x b 2).trans (decide_eq_false (by decide))
  exact Bool.false_ne_true (h3.symm.trans (h1.symm.trans h2))

/-- **Two rounds are enough** for four sensors. -/
theorem reachesAgreement_four :
    (reportProtocol (Fin 4) false 1).ReachesAgreement 1 ∧
      (reportProtocol (Fin 4) false 1).rounds = 2 :=
  ⟨reachesAgreement_reportProtocol (by simp) false, rfl⟩

/-- **Three sensors are not enough.** -/
theorem not_reachesAgreement_three (P : RoundProtocol (Fin 3) Bool) : ¬ P.ReachesAgreement 1 :=
  P.not_reachesAgreement (by simp) (by simp)

end

end GameTheoryLib.Examples.LyingSensor
