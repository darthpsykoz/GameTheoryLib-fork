module

public import GameTheoryLib.Information.Communication.PrivateComputation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime

/-!
# A veto without a name

Three providers may use a common frequency band, but only if all three agree. Provider `i` has the
number `1` for yes and `0` for no. They want to know the product of the three numbers, which is `1`
if and only if all agree. If somebody says no, then nobody should know who it was.

The providers compute the product in private, with numbers modulo `5`. They all follow the rules,
but each one is curious.

- All three learn the result (`result`).
- A provider who says yes and sees the result `0` cannot find out who said no. It could be one of
  the other two, or both (`veto_hidden`).
- A provider who says no learns nothing about the others (`nothing_after_no`).
-/

namespace GameTheoryLib.Examples.SecretVeto

public section

open Finset Formula

/-- The numbers modulo `5` are a field. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The points of the three providers. -/
@[expose]
def point : Fin 3 → ZMod 5 := ![1, 2, 3]

/-- The points are different. -/
theorem point_injective : Function.Injective point := by decide

/-- No provider has the point zero. -/
theorem point_ne_zero (i : Fin 3) : point i ≠ 0 := by
  revert i
  decide

/-- The product of the three numbers. -/
@[expose]
def allAgree : Formula (Fin 3) (ZMod 5) :=
  mul (mul (input 0) (input 1)) (input 2)

/-- For example, the shares of the secret `4` are `1`, `3` and `0`, if the dealer chooses `2`. -/
theorem shares_four : secretShare point 4 (fun _ : Fin 1 => 2) = ![1, 3, 0] := by
  decide

/-- Each provider learns the product. -/
theorem result (x : Fin 3 → ZMod 5) (r : ∀ _ : Fin 3, allAgree.Choices 1) (i : Fin 3) :
    ∑ j, revealWeight point univ j * (finalView point (fun _ => allAgree) x r i).2.2 j =
      x 0 * x 1 * x 2 :=
  sum_revealWeight_mul_finalView point_injective (by decide) (fun _ => allAgree) x r i

/-- **Nobody knows who said no.** Provider `0` says yes. Let `a, b` and `a', b'` be the numbers of
the other two, with `a * b = 0` and `a' * b' = 0`. Then provider `0` sees the same in both cases,
after a one-to-one change of the random choices. -/
theorem veto_hidden {a b a' b' : ZMod 5} (h : a * b = 0) (h' : a' * b' = 0) :
    ∃ φ : (∀ _ : Fin 3, allAgree.Choices 1) ≃ (∀ _ : Fin 3, allAgree.Choices 1),
      ∀ r, finalView point (fun _ => allAgree) ![1, a', b'] (φ r) 0 =
        finalView point (fun _ => allAgree) ![1, a, b] r 0 := by
  obtain ⟨φ, hφ⟩ := exists_equiv_finalView_eq point_injective point_ne_zero (t := 1) (by decide)
    (fun _ => allAgree) (T := {0}) (by simp) (x := ![1, a, b]) (x' := ![1, a', b'])
    (by simp) (by simp [allAgree, eval, h, h'])
  exact ⟨φ, fun r => hφ r 0 (mem_singleton_self 0)⟩

/-- **No information after a no.** Provider `0` says no. Then it sees the same for all numbers of
the other two, after a one-to-one change of the random choices. -/
theorem nothing_after_no (a b a' b' : ZMod 5) :
    ∃ φ : (∀ _ : Fin 3, allAgree.Choices 1) ≃ (∀ _ : Fin 3, allAgree.Choices 1),
      ∀ r, finalView point (fun _ => allAgree) ![0, a', b'] (φ r) 0 =
        finalView point (fun _ => allAgree) ![0, a, b] r 0 := by
  obtain ⟨φ, hφ⟩ := exists_equiv_finalView_eq point_injective point_ne_zero (t := 1) (by decide)
    (fun _ => allAgree) (T := {0}) (by simp) (x := ![0, a, b]) (x' := ![0, a', b'])
    (by simp) (by simp [allAgree, eval])
  exact ⟨φ, fun r => hφ r 0 (mem_singleton_self 0)⟩

end

end GameTheoryLib.Examples.SecretVeto
