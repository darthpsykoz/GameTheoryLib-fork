module

public import GameTheoryLib.ExtensiveForm.Implementation

import Mathlib.Tactic.FinCases

/-!
# A committee that decides in two steps

Three members choose between the options `a`, `b` and `c`. The first member likes them in the order
`a`, `b`, `c`, and the second member in the order `b`, `c`, `a`. The third member has the order
`c`, `a`, `b` in the first state and `a`, `c`, `b` in the second state. The goal is `b` in the first
state and `a` in the second state. In the second state, `a` wins each vote against another option.
In the first state, each option loses some vote, so no option is a clear winner.

The goal is not monotonic, so no rules with simultaneous messages lead to it in all Nash equilibria.
But two steps are enough. The first member can choose `b`. Otherwise the third member chooses
between `a` and `c`.
-/

namespace GameTheoryLib.Examples.Committee

public section

open SequentialRules

/-- The options. -/
inductive Option3
  /-- The first option. -/
  | a
  /-- The second option. -/
  | b
  /-- The third option. -/
  | c

open Option3

/-- How much each member likes the options. Only the order matters. The state `false` is the first
one.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.2.2. -/
@[expose]
def value (θ : Bool) (i : Fin 3) : Option3 → ℕ
  | a => if i = 0 then 2 else if i = 1 then 0 else if θ then 2 else 1
  | b => if i = 0 then 1 else if i = 1 then 2 else 0
  | c => if i = 0 then 0 else if i = 1 then 1 else if θ then 1 else 2

/-- The goal is `b` in the first state and `a` in the second state. -/
@[expose]
def goal (θ : Bool) : Set Option3 := {if θ then a else b}

/-- In the second state, two of the three members like `a` better than each other option. -/
theorem goal_wins (y : Option3) (hy : y ≠ a) :
    2 ≤ (Finset.univ.filter fun i => value true i y < value true i a).card := by
  cases y <;> simp at hy <;> decide

/-- In the first state, two of the three members like some other option better than `x`. -/
theorem exists_wins (x : Option3) :
    ∃ y, 2 ≤ (Finset.univ.filter fun i => value false i x < value false i y).card := by
  cases x
  · exact ⟨c, by decide⟩
  · exact ⟨a, by decide⟩
  · exact ⟨b, by decide⟩

/-- The goal is not monotonic: nobody likes `b` less in the second state. -/
theorem not_isMaskinMonotonic : ¬ IsMaskinMonotonic value goal := by
  intro h
  have := h false true b rfl fun i x => by
    fin_cases i <;> cases x <;> simp [value]
  simp [goal] at this

/-- No rules with simultaneous messages lead to the goal in all Nash equilibria. -/
theorem not_implements (M : Mechanism (Fin 3) Option3) : ¬ M.Implements value goal :=
  fun h => not_isMaskinMonotonic h.isMaskinMonotonic

/-- The first member can choose `b`. Otherwise the third member chooses between `a` and `c`. -/
@[expose]
def twoSteps : SequentialRules (Fin 3) Option3 :=
  .ask 0 Bool fun pass => if pass then .ask 2 Bool fun x => if x then .result a else .result c
    else .result b

/-- **Two steps lead to the goal.** -/
theorem implements_twoSteps : twoSteps.Implements value goal := by
  intro θ x
  let r : Option3 := if θ then a else c
  have hsecond (y : Option3) :
      (SequentialRules.ask (2 : Fin 3) Bool fun x => if x then .result a
        else .result c).IsResult (value θ) y ↔ y = r := by
    constructor
    · rintro ⟨q, hq, m, hm, rfl⟩
      have h1 : q true = a := hq true
      have h2 : q false = c := hq false
      have h3 := hm true
      have h4 := hm false
      rw [h1] at h3
      rw [h2] at h4
      cases θ <;> cases m <;> simp [value, h1, h2, r] at h3 h4 ⊢
    · rintro rfl
      refine ⟨fun m => if m then a else c, fun m => by cases m <;> rfl, θ, fun m => ?_, rfl⟩
      cases θ <;> cases m <;> simp [value]
  constructor
  · rintro rfl
    refine ⟨fun m => if m then r else b, fun m => ?_, θ, fun m => ?_, ?_⟩
    · cases m
      · rfl
      · exact (hsecond r).2 rfl
    · cases θ <;> cases m <;> simp [value, r]
    · cases θ <;> rfl
  · rintro ⟨q, hq, m, hm, rfl⟩
    have h1 : q true = r := (hsecond _).1 (hq true)
    have h2 : q false = b := hq false
    have h3 := hm true
    have h4 := hm false
    rw [h1] at h3
    rw [h2] at h4
    change q m = if θ then a else b
    cases θ <;> cases m <;> simp [value, h1, h2, r] at h3 h4 ⊢

end

end GameTheoryLib.Examples.Committee
