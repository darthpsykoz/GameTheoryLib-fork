module

public import GameTheoryLib.Information.Knowledge.CommonPBelief
public import Mathlib.Data.Fin.VecNotation

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One message that can get lost

Two friends want to go to the beach together, but only on a sunny day. Half of the days are sunny,
and only the first friend sees the weather. On a sunny day, a message goes to the second friend, and
one of ten messages is lost. Nobody confirms the message.

If the message arrives, then it is not common knowledge that the day is sunny. But it is a common
`9 / 10`-belief that the message arrived. And this is enough: they go to the beach in an
equilibrium if it is bad to go there alone, but not too bad. In the electronic mail game, all
messages are confirmed, and then the players never do this.

A second example shows that the word "common" is important. A game is played in two of three states.
In the first state, this is even common knowledge. But in the second state, the player thinks that
another game is possible, and then the equilibrium of the first game is not good enough.
-/

namespace GameTheoryLib.Examples.OneMessage

open Convexity Function MathlibExtras

public section

/-- In the state `0`, it rains. In the state `1`, the message is lost. In the state `2`, it
arrives. -/
@[expose] noncomputable def prior : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 20, 9 / 20]
  nonneg := fun ω => by fin_cases ω <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    norm_num

/-- The first friend `true` knows if it rains. The second friend only knows if a message arrives. -/
@[expose] def info (i : Bool) : Setoid (Fin 3) :=
  Setoid.ker fun ω => if i then decide (ω = 0) else decide (ω = 2)

/-- To go to the beach is the action `true`. If both friends go on a sunny day, each of them gets
`1`. A friend who goes alone or in the rain loses `L`. -/
@[expose] def payoff (L : ℝ) (i : Bool) (a : Bool → Bool) (ω : Fin 3) : ℝ :=
  if a i then if a (!i) && decide (ω ≠ 0) then 1 else -L else 0

private theorem info_true (ω ω' : Fin 3) : info true ω ω' ↔ (ω = 0 ↔ ω' = 0) := by
  change decide (ω = 0) = decide (ω' = 0) ↔ _
  simp

private theorem info_false (ω ω' : Fin 3) : info false ω ω' ↔ (ω = 2 ↔ ω' = 2) := by
  change decide (ω = 2) = decide (ω' = 2) ↔ _
  simp

private theorem iConvexComb_prior (f : Fin 3 → ℝ) :
    prior.iConvexComb f = f 0 / 2 + f 1 / 20 + 9 * f 2 / 20 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [prior]
  ring

/-- If the message arrives, then it is still not common knowledge that the day is sunny. -/
theorem not_isCommonKnowledge : ¬ IsCommonKnowledge info {ω | ω ≠ 0} 2 := by
  rw [isCommonKnowledge_iff]
  intro h
  have h₁ : (⨆ i, info i) 2 1 := le_iSup info true ((info_true 2 1).2 (by decide))
  have h₂ : (⨆ i, info i) 1 0 := le_iSup info false ((info_false 1 0).2 (by decide))
  exact h 0 ((⨆ i, info i).trans h₁ h₂) rfl

/-- **One message is almost common knowledge.** If the message arrives, then it is a common
`q`-belief that it arrived exactly if `q` is at most `9 / 10`. -/
theorem isCommonPBelief_iff {q : ℝ} :
    IsCommonPBelief q (fun _ => prior) info {2} 2 ↔ q ≤ 9 / 10 := by
  have hb (i : Bool) : (2 : Fin 3) ∈ pBelief q prior (info i) {2} ↔
      q * (if i then 1 / 2 else 9 / 20) ≤ 9 / 20 := by
    change q * _ ≤ eventWeight prior (_ ∩ {2}) ↔ _
    rw [eventWeight, eventWeight, iConvexComb_prior, iConvexComb_prior]
    cases i <;> simp [info_true, info_false]
    norm_num
  constructor
  · rintro ⟨E, hE, h⟩
    have h' := (hb true).1 ((h true).2 hE)
    norm_num at h'
    linarith
  · intro h
    refine ⟨{2}, rfl, fun i => ?_⟩
    rw [and_self, Set.singleton_subset_iff, hb]
    cases i <;> norm_num <;> linarith

/-- **The friends meet at the beach.** The first friend goes if the day is sunny, and the second one
goes if the message arrives. This is an equilibrium exactly if the loss `L` is between `1 / 10`
and `9`. -/
theorem isInformationEquilibrium_iff {L : ℝ} :
    IsInformationEquilibrium (fun i ω => {ω' | info i ω ω'}) (fun _ => prior) (payoff L)
      (fun ω i => if i then decide (ω ≠ 0) else decide (ω = 2)) ↔ L ∈ Set.Icc (1 / 10) 9 := by
  constructor
  · intro h
    have h₁ := (h false).2 0 true
    have h₂ := (h true).2 2 false
    rw [iConvexComb_prior, iConvexComb_prior] at h₁ h₂
    simp [info_true, info_false, payoff] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hL, hL'⟩ i
    refine ⟨fun ω ω' h => ?_, fun ω a => ?_⟩
    · have h' : info i ω ω' := (Set.ext_iff.1 h ω').2 ((info i).refl ω')
      revert h'
      cases i <;> fin_cases ω <;> fin_cases ω' <;> simp [info_true, info_false]
    · rw [iConvexComb_prior, iConvexComb_prior]
      cases i <;> cases a <;> fin_cases ω <;>
        simp [info_true, info_false, payoff] <;> linarith

/-! ### The event has to be evident itself -/

/-- All three states have the same probability. -/
@[expose] noncomputable def uniform : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 3, 1 / 3, 1 / 3]
  nonneg := fun ω => by fin_cases ω <;> simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    norm_num

/-- The single player only recognizes the state `0`. -/
@[expose] def partialInfo : Setoid (Fin 3) := Setoid.ker fun ω => decide (ω = 0)

private theorem partialInfo_iff (ω ω' : Fin 3) : partialInfo ω ω' ↔ (ω = 0 ↔ ω' = 0) := by
  change decide (ω = 0) = decide (ω' = 0) ↔ _
  simp

/-- In the states `0` and `1`, the action `b` costs `b`. In the state `2`, it gives `3 * b`. -/
@[expose] def gain (b : ℝ) (ω : Fin 3) : ℝ := if ω = 2 then 3 * b else -b

private theorem iConvexComb_uniform (f : Fin 3 → ℝ) :
    uniform.iConvexComb f = (f 0 + f 1 + f 2) / 3 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [uniform]
  ring

/-- **Common knowledge in one state is not enough.** In the states `0` and `1`, the action `0` is
the best one in the interval from `0` to `1`. This event is common knowledge in the state `0`. But
if the player takes the action `0` in both states, then the player expects to gain from the action
`1` in the state `1`.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 14, where the last theorem only assumes
that the event is common `p`-belief in one state. -/
theorem commonKnowledge_not_enough :
    (∀ ω ∈ ({0, 1} : Set (Fin 3)), ∀ b ∈ Set.Icc (0 : ℝ) 1, gain b ω ≤ gain 0 ω) ∧
      IsCommonKnowledge (fun _ : Unit => partialInfo) {0, 1} 0 ∧
      ∀ s : Fin 3 → ℝ, (∀ x y, partialInfo x y → s x = s y) → (∀ ω ∈ ({0, 1} : Set (Fin 3)),
        s ω = 0) → 0 < uniform.iConvexComb ({y | partialInfo 1 y}.indicator fun y =>
          gain 1 y - gain (s y) y) := by
  refine ⟨?_, ?_, fun s hs h => ?_⟩
  · rintro ω hω b hb
    have : ω ≠ 2 := by rintro rfl; simp at hω
    simpa [gain, this] using hb.1
  · rw [isCommonKnowledge_iff]
    intro x hx
    rw [iSup_const] at hx
    exact .inl (((partialInfo_iff 0 x).1 hx).1 rfl)
  · have h₁ : s 1 = 0 := h 1 (by simp)
    have h₂ : s 2 = 0 := (hs 1 2 ((partialInfo_iff 1 2).2 (by decide))).symm.trans h₁
    rw [iConvexComb_uniform]
    simp [partialInfo_iff, gain, h₁, h₂]

end

end GameTheoryLib.Examples.OneMessage
