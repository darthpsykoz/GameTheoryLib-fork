module

public import GameTheoryLib.NormalForm.Implementation

import Mathlib.Tactic.FinCases

/-!
# King Solomon and the two mothers

Two women say that they are the mother of a child. The king wants to give the child to the true
mother. Each woman wants the child for herself. The true mother would rather give the child away
than have it divided, and the other woman would not. The women know who the mother is, and the king
does not.

The goal of the king is not monotonic. So no rules of a game lead to this goal in every Nash
equilibrium. For example, let both women name the mother, and let nobody survive if their answers
are different. Then the truth is an equilibrium, but the same lie of both women is also one.
-/

namespace GameTheoryLib.Examples.TwoMothers

public section

/-- What the king can do. -/
inductive Decision
  /-- Give the child to a woman. -/
  | give (i : Fin 2)
  /-- Divide the child. -/
  | divide
  /-- Kill the child and both women. -/
  | killAll

open Decision

/-- How much woman `i` likes each decision if `θ` is the true mother. Only the order matters.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.1.3. -/
@[expose]
def value (θ i : Fin 2) : Decision → ℕ
  | give j => if j = i then 3 else if i = θ then 2 else 1
  | divide => if i = θ then 1 else 2
  | killAll => 0

/-- The king wants to give the child to the true mother. -/
@[expose]
def goal (θ : Fin 2) : Set Decision := {give θ}

/-- The goal of the king is not monotonic. If the other woman is the mother, then nobody likes the
old decision less than before. -/
theorem not_isMaskinMonotonic : ¬ IsMaskinMonotonic value goal := by
  intro h
  have := h 0 1 (give 0) rfl fun i b => by
    fin_cases i <;> rcases b with j | _ | _ <;> try fin_cases j
    all_goals simp [value]
  simp [goal] at this

/-- No rules lead to the goal of the king in every equilibrium. -/
theorem not_implements (M : Mechanism (Fin 2) Decision) : ¬ M.Implements value goal :=
  fun h => not_isMaskinMonotonic h.isMaskinMonotonic

/-- Both women name the mother. If they agree, then she receives the child. Otherwise nobody
survives. -/
@[expose]
def nameTheMother : Mechanism (Fin 2) Decision where
  message _ := Fin 2
  outcome m := if m 0 = m 1 then give (m 0) else killAll

/-- If both women name the same woman, this is an equilibrium, no matter who the mother is. So the
truth is an equilibrium, but the lie is also one. -/
theorem isNashEquilibrium_const (θ k : Fin 2) :
    (nameTheMother.game (value θ)).IsNashEquilibrium fun _ => k := by
  intro i (a : Fin 2)
  change value θ i (if Function.update (fun _ => k) i a 0 = Function.update (fun _ => k) i a 1 then
      give (Function.update (fun _ => k) i a 0) else killAll) ≤
    value θ i (if k = k then give k else killAll)
  fin_cases θ <;> fin_cases k <;> fin_cases i <;> fin_cases a <;> decide

end

end GameTheoryLib.Examples.TwoMothers
