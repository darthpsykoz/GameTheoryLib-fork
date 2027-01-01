module

public import GameTheoryLib.NormalForm.LawMaking
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# A law about clean air

A policy is a number that says how much pollution is allowed. Now it is `10`. The President wants
`0`. The House has five members with the ideal points `0, 1, 6, 7, 8`, and the Senate has five
members with the ideal points `2, 3, 9, 9, 9`. So everybody wants less pollution than now.

* If the House and the Senate make a law, then the policy is `8` (`legislation`).
* If they leave the decision to an agency of the President, then the policy is `1` (`delegation`).
* If both houses together can reject the decision of the agency, or the House alone, then the policy
  is `2`. If the Senate alone can reject it, then the policy is `8` (`vetoes`).

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions*, in:
*Handbook of Game Theory* 3 (2002), ch. 60, §4. The numbers are our own, in the order of
Diagram 1.
-/

namespace GameTheoryLib.Examples.CleanAirAct

@[expose] public section

/-- The ideal points of all persons. -/
def lawmakers : Lawmakers (Fin 5) (Fin 5) where
  president := 0
  house := 6
  senate := 9
  houseMember := ![0, 1, 6, 7, 8]
  senateMember := ![2, 3, 9, 9, 9]

private theorem card_subtype (p : Fin 5 → Prop) [DecidablePred p] :
    Nat.card {v // p v} = ∑ v, if p v then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- The second member of the House decides if two thirds of the House agree. -/
theorem isPivot : lawmakers.IsPivot 1 where
  president_le := by norm_num [lawmakers]
  lt_house := by norm_num [lawmakers]
  house_le_senate := by norm_num [lawmakers]
  house_right := by
    classical
    rw [TwoThirds, card_subtype, Nat.card_fin]
    norm_num [Fin.sum_univ_five, lawmakers, -Finset.sum_boole]
  house_left := by
    classical
    rw [card_subtype, Nat.card_fin]
    norm_num [Fin.sum_univ_five, lawmakers, -Finset.sum_boole]
  senate_right := by
    classical
    rw [TwoThirds, card_subtype, Nat.card_fin]
    norm_num [Fin.sum_univ_five, lawmakers, -Finset.sum_boole]

/-- A law of both houses allows the pollution `8`. -/
theorem legislation : (∃ σ, lawmakers.IsLegislation 10 σ) ∧
    ∀ σ, lawmakers.IsLegislation 10 σ → σ.law 10 σ.propose = 8 := by
  refine ⟨lawmakers.exists_isLegislation 10, fun σ hσ => ?_⟩
  rw [hσ.law_propose_eq] <;> norm_num [lawmakers]

/-- The agency allows the pollution `1`, and no law changes this. -/
theorem delegation : (∃ y σ, lawmakers.IsDelegation y σ) ∧
    ∀ y σ, lawmakers.IsDelegation y σ → (σ y).law y (σ y).propose = 1 :=
  ⟨⟨1, isPivot.exists_isDelegation⟩, fun _ _ hσ => (hσ.result_eq isPivot).2⟩

/-- The results with a veto of both houses, of the House and of the Senate. -/
theorem vetoes :
    (∀ y house senate, IsTwoHouseVeto 0 6 9 10 y house senate →
      adopted 10 (fun x => house x ∨ senate x) y = 2) ∧
    (∀ y accept, IsVetoGame 0 6 10 y accept → adopted 10 accept y = 2) ∧
    ∀ y accept, IsVetoGame 0 9 10 y accept → adopted 10 accept y = 8 := by
  refine ⟨fun y house senate h => ?_, fun y accept h => ?_, fun y accept h => ?_⟩ <;>
    rw [h.result_eq] <;> norm_num

end

end GameTheoryLib.Examples.CleanAirAct
