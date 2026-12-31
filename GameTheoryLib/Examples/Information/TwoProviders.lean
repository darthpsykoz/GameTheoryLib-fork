module

public import GameTheoryLib.Information.Communication.PrivacyLimit

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Two providers without secrets

In `SecretVeto`, three providers find out if all of them agree, and nobody knows who said no. Two
providers cannot do this. If a provider says no and the result is no, then this provider should not
know what the other one said. But each protocol tells one of them more (`no_private_veto`).

Other questions are easy for two providers. Do they give the same answer? Here each one can just
tell the own answer, because the result and the own answer show the other answer anyway
(`computes_differ`, `isPrivate_differ`).
-/

namespace GameTheoryLib.Examples.TwoProviders

public section

/-- **No protocol works.** Let two providers find out if both say yes. Then one of them learns more
than the result. -/
theorem no_private_veto (P : RandomProtocol (Fin 2) Bool Prop)
    (hP : P.Computes fun _ x => ∀ i, x i = true) : ¬P.IsPrivate (fun _ x => ∀ i, x i = true) 1 :=
  P.not_isPrivate_and (by simp) hP

/-- Both providers tell their answers and compare them. -/
@[expose] def tellAll : RandomProtocol (Fin 2) Bool Bool where
  Choice _ := Unit
  nonempty _ := ⟨()⟩
  Message := Bool
  send _ x _ _ _ := x
  rounds := 1
  result _ _ _ l := l.any fun m => m 0 != m 1

/-- Both learn if their answers are different. -/
theorem computes_differ : tellAll.Computes fun _ x => x 0 != x 1 := fun x r i => by
  simp [tellAll, RandomProtocol.received]

/-- They learn nothing else. -/
theorem isPrivate_differ (t : ℕ) : tellAll.IsPrivate (fun _ x => x 0 != x 1) t := by
  intro T _ x x' hx hf r
  refine ⟨r, fun i hi => ⟨rfl, ?_⟩⟩
  have h : x' = x := by
    have h₁ := hx i hi
    have h₂ := hf i hi
    funext j
    fin_cases i <;> fin_cases j <;> simp_all
  rw [h]

end

end GameTheoryLib.Examples.TwoProviders
