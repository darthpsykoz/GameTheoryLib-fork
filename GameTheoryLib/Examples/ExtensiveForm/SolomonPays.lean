module

public import GameTheoryLib.Examples.NormalForm.TwoMothers
public import GameTheoryLib.ExtensiveForm.Implementation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# King Solomon asks one woman after the other

This continues `GameTheoryLib.Examples.TwoMothers`. The king wants to give the child to the true
mother, and he does not know who she is. Now he asks the women one after the other.

- If he can only give the child away, divide it or kill, then this does not help. No rules in
  several steps lead to the goal.
- If the women can also pay, then there are simple rules. The first woman says if the child is hers.
  If she says no, the other woman gets it. If she says yes, the other woman can accept this, or she
  can pay a price for the child. In the second case, the first woman pays a small fine. The price is
  more than the child is worth to the wrong woman, and less than it is worth to the mother. Then the
  mother gets the child, and nobody pays.
-/

namespace GameTheoryLib.Examples.TwoMothers

public section

open Decision SequentialRules

universe w

/-- **Several steps without payments are not enough.** Let the king ask one woman at a time, with
any number of steps and answers. Then he cannot reach his goal. Each woman likes to have the child
best, no matter who the mother is. So the first answer that separates the two states would be a bad
answer for the woman who gives it. -/
theorem not_implements_sequentialRules (t : SequentialRules.{0, 0, w} (Fin 2) Decision) :
    ¬ t.Implements value goal := by
  intro h
  have h0 := (h 0 (give 0)).1 rfl
  have h1 := (h 1 (give 1)).1 rfl
  -- No rules have these three pairs of results in the two states.
  have key : ∀ (t : SequentialRules.{0, 0, w} (Fin 2) Decision) (x y : Decision),
      t.IsResult (value 0) x → t.IsResult (value 1) y →
        ¬ ((x = give 0 ∧ y = give 1) ∨ (x = give 0 ∧ y = killAll) ∨
          (x = killAll ∧ y = give 1)) := by
    intro t
    induction t with
    | result a =>
      rintro x y rfl rfl (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> rw [h] at h' <;> simp at h'
    | ask i M next ih =>
      rintro x y ⟨r, hr, m, hm, rfl⟩ ⟨r', hr', m', hm', rfl⟩ hxy
      -- Look at the answer in the first state and at the answer in the second state.
      have h1 := ih m _ _ (hr m) (hr' m)
      have h2 := ih m' _ _ (hr m') (hr' m')
      have h3 := hm m'
      have h4 := hm' m
      generalize r m' = u at h2 h3
      generalize r' m = v at h1 h4
      rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at h1 h3 <;> rw [h'] at h2 h4 <;>
        fin_cases i <;> rcases u with j | _ | _ <;> rcases v with j' | _ | _ <;>
        (try fin_cases j) <;> (try fin_cases j') <;> simp [value] at h1 h2 h3 h4
  exact key t _ _ h0 h1 (Or.inl ⟨rfl, rfl⟩)

/-- The woman `x.1` gets the child, and woman `i` pays `x.2 i`. The child is worth `h` to the mother
and `l` to the other woman. -/
@[expose]
def moneyValue (h l : ℝ) (θ i : Fin 2) (x : Fin 2 × (Fin 2 → ℝ)) : ℝ :=
  (if x.1 = i then if i = θ then h else l else 0) - x.2 i

/-- The mother gets the child, and nobody pays. -/
@[expose]
def moneyGoal (θ : Fin 2) : Set (Fin 2 × (Fin 2 → ℝ)) := {(θ, 0)}

/-- The first woman says if the child is hers. Then the second woman can accept this, or take the
child for the price `p`. In the last case, the first woman pays the fine `e`. -/
@[expose]
def solomonRules (p e : ℝ) : SequentialRules (Fin 2) (Fin 2 × (Fin 2 → ℝ)) :=
  .ask 0 Bool fun mine => if mine then
    .ask 1 Bool fun accept => if accept then .result (0, 0) else .result (1, ![e, p])
  else .result (1, 0)

/-- **Solomon's rules with payments.** Let the price be between the two values of the child, and let
the fine be positive. Then the mother gets the child, and nobody pays, no matter who the mother is.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.2.4, which
refers to Glazer and Ma. -/
theorem implements_solomonRules {h l p e : ℝ} (hl : 0 < l) (hlp : l < p) (hph : p < h)
    (he : 0 < e) : (solomonRules p e).Implements (moneyValue h l) moneyGoal := by
  intro θ a
  -- The second woman pays only if she is the mother.
  let r : Fin 2 × (Fin 2 → ℝ) := if θ = 0 then (0, 0) else (1, ![e, p])
  have hsecond (b : Fin 2 × (Fin 2 → ℝ)) :
      (SequentialRules.ask 1 Bool fun accept => if accept then .result (0, 0)
        else .result (1, ![e, p])).IsResult (moneyValue h l θ) b ↔ b = r := by
    constructor
    · rintro ⟨q, hq, m, hm, rfl⟩
      have h1 : q true = (0, 0) := hq true
      have h2 : q false = (1, ![e, p]) := hq false
      have h3 := hm true
      have h4 := hm false
      rw [h1] at h3
      rw [h2] at h4
      fin_cases θ <;> cases m <;> simp only [h1, h2, r] <;>
        simp [moneyValue, h1, h2] at h3 h4 ⊢ <;> linarith
    · rintro rfl
      refine ⟨fun m => if m then (0, 0) else (1, ![e, p]), fun m => by cases m <;> rfl,
        decide (θ = 0), fun m => ?_, ?_⟩
      · fin_cases θ <;> cases m <;> simp [moneyValue] <;> linarith
      · fin_cases θ <;> simp [r]
  constructor
  · rintro rfl
    refine ⟨fun m => if m then r else (1, 0), fun m => ?_, decide (θ = 0), fun m => ?_, ?_⟩
    · cases m
      · rfl
      · exact (hsecond r).2 rfl
    · fin_cases θ <;> cases m <;> simp [moneyValue, r] <;> linarith
    · fin_cases θ <;> simp [r]
  · rintro ⟨q, hq, m, hm, rfl⟩
    have h1 : q true = r := (hsecond _).1 (hq true)
    have h2 : q false = (1, 0) := hq false
    have h3 := hm true
    have h4 := hm false
    rw [h1] at h3
    rw [h2] at h4
    change q m = (θ, 0)
    fin_cases θ <;> cases m <;> simp [moneyValue, h1, h2, r] at h3 h4 ⊢ <;> linarith

end

end GameTheoryLib.Examples.TwoMothers
