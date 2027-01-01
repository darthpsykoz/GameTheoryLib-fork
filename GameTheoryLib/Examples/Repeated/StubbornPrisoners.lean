module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.Repeated.Finite.TriggerTypes

import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stubborn prisoners

Two players play the prisoners' dilemma a fixed number of times. They get `5` each if both
cooperate, and `1` each if both defect. If only one of them defects, this player gets `6`, and the
other one gets `0`.

If both are rational, and this is common knowledge, then nobody cooperates in any round (see
`FixedHorizon`). Now each player is stubborn with the probability `ε`, independently of the other. A
stubborn player cooperates until somebody defects.

If `1 / 5 ≤ ε`, then there is an equilibrium in which both players cooperate in all rounds before
the last one (`cooperation`). For smaller `ε`, the same plan is not an equilibrium
(`isBayesianEquilibrium_iff`), however many rounds there are.

Reference: Geanakoplos, *Common Knowledge* (1994), §12, after Kreps, Milgrom, Roberts and Wilson
(1982).
-/

open Convexity

namespace GameTheoryLib.Examples.StubbornPrisoners

public section

open BayesianGame FinitelyRepeated MathlibExtras PotentialPrisonersDilemma Set StrategicGame

private theorem sum_types (F : Bool → Bool → ℝ) :
    ∑ c : Bool → Bool, F (c false) (c true) =
      F true true + F true false + (F false true + F false false) := by
  rw [Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) (fun c => F (c false) (c true))
    (fun z => F z.1 z.2) fun _ => rfl, Fintype.sum_prod_type]
  simp

/-- Each player is stubborn with the probability `ε`, independently of the other. -/
@[expose] noncomputable def prior (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    StdSimplex ℝ (Bool → Bool) where
  weights := Finsupp.equivFunOnFinite.symm fun c =>
    (if c false then ε else 1 - ε) * if c true then ε else 1 - ε
  nonneg c := by
    have := sub_nonneg.2 h₁
    change 0 ≤ (if c false then ε else 1 - ε) * if c true then ε else 1 - ε
    split_ifs <;> positivity
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    refine (sum_types fun a b => (if a then ε else 1 - ε) * if b then ε else 1 - ε).trans ?_
    simp
    ring

private theorem average (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (F : Bool → Bool → ℝ) :
    ((prior ε h₀ h₁).iConvexComb fun c => F (c false) (c true)) =
      ε * ε * F true true + ε * (1 - ε) * F true false +
        ((1 - ε) * ε * F false true + (1 - ε) * (1 - ε) * F false false) := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  refine (sum_types fun a b =>
    ((if a then ε else 1 - ε) * if b then ε else 1 - ε) • F a b).trans ?_
  simp

/-- The prisoners' dilemma. The action `true` is to defect. -/
abbrev dilemma : StrategicGame Bool ℝ := game 6 5 1 0

private theorem payoff_pair (a : Bool → Bool) (i : Bool) :
    dilemma.payoff a i = pairPayoff 6 5 1 0 (a i) (a (!i)) := by
  cases i <;> rfl

private theorem payoff_leave (i : Bool) :
    dilemma.payoff (deviate (G := dilemma) (fun _ => false) i true) i = 6 := by
  cases i <;> rfl

private theorem payoff_cooperate (i : Bool) : dilemma.payoff (fun _ => false) i = 5 := by
  cases i <;> rfl

private theorem payoff_defect (i : Bool) : dilemma.payoff (fun _ => true) i = 1 := by
  cases i <;> rfl

private theorem weight_rational {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (i : Bool) :
    eventWeight (prior ε h₀ h₁) {c | c i = false} = 1 - ε := by
  have h (F : Bool → Bool → ℝ) (hF : ∀ c : Bool → Bool,
      ({c | c i = false} : Set (Bool → Bool)).indicator (fun _ => (1 : ℝ)) c =
        F (c false) (c true)) :=
    (congrArg (prior ε h₀ h₁).iConvexComb (funext hF)).trans (average ε h₀ h₁ F)
  cases i
  · refine (h (fun a _ => if a then 0 else 1) fun c => ?_).trans ?_
    · cases hc : c false <;> simp [indicator, hc]
    · simp
      ring
  · refine (h (fun _ b => if b then 0 else 1) fun c => ?_).trans ?_
    · cases hc : c true <;> simp [indicator, hc]
    · simp
      ring

private theorem payoff_last (c : Bool → Bool) (i : Bool) :
    dilemma.payoff (lastRound (S := dilemma) (fun _ => false) (fun _ => true) c) i =
      pairPayoff 6 5 1 0 (!(c i)) (!(c (!i))) := by
  refine (payoff_pair _ i).trans ?_
  cases h : c i <;> cases h' : c (!i) <;> simp [lastRound, h, h']

private theorem last_eq {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε < 1) (i : Bool) :
    lastPayoff dilemma (fun _ => false) (fun _ => true) (prior ε h₀ h₁.le) i = 1 + 5 * ε := by
  refine mul_left_cancel₀ (sub_pos.2 h₁).ne' ?_
  have h := eventWeight_mul_iConvexComb_condOn (prior ε h₀ h₁.le) {c | c i = false} fun c =>
    dilemma.payoff (lastRound (S := dilemma) (fun _ => false) (fun _ => true) c) i
  rw [weight_rational h₀ h₁.le] at h
  refine h.trans ?_
  have h' (F : Bool → Bool → ℝ) (hF : ∀ c : Bool → Bool,
      ({c | c i = false} : Set (Bool → Bool)).indicator (fun c => dilemma.payoff
        (lastRound (S := dilemma) (fun _ => false) (fun _ => true) c) i) c =
          F (c false) (c true)) :=
    (congrArg (prior ε h₀ h₁.le).iConvexComb (funext hF)).trans (average ε h₀ h₁.le F)
  cases i
  · refine (h' (fun a b => if a then 0 else if b then 6 else 1) fun c => ?_).trans ?_
    · cases ha : c false <;> cases hb : c true <;>
        simp [indicator, payoff_last, pairPayoff, ha, hb]
    · simp
      ring
  · refine (h' (fun a b => if b then 0 else if a then 6 else 1) fun c => ?_).trans ?_
    · cases ha : c false <;> cases hb : c true <;>
        simp [indicator, payoff_last, pairPayoff, ha, hb]
    · simp
      ring

/-- **When is it an equilibrium to cooperate until the last round?** The stubborn players must be
likely enough. The number of rounds does not matter. -/
theorem isBayesianEquilibrium_iff {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε < 1) {n : ℕ} (hn : 1 ≤ n) :
    (stubbornGame dilemma (fun _ => false) (fun _ => true) (n + 1)
      (prior ε h₀ h₁.le)).IsBayesianEquilibrium
        ((stubbornGame dilemma (fun _ => false) (fun _ => true) (n + 1) (prior ε h₀ h₁.le)).pure
          (plans (S := dilemma) (fun _ => false) (fun _ => true) (n + 1))) ↔ 1 / 5 ≤ ε := by
  have hpos := sub_pos.2 h₁
  have hw := weight_rational h₀ h₁.le
  have hlast := last_eq h₀ h₁
  refine (isBayesianEquilibrium_imitation_iff (S := dilemma) hn (fun i a => ?_)
    (fun i => ?_)).trans ⟨fun h => ?_, fun h i _ b hb => ?_⟩
  · have h : dilemma.payoff (deviate (G := dilemma) a i true) i =
        pairPayoff 6 5 1 0 true (a (!i)) := by
      cases i <;> rfl
    refine (payoff_pair a i).trans_le (le_trans ?_ h.ge)
    generalize a i = y, a (!i) = z
    change Bool at y z
    cases y <;> cases z <;> norm_num [pairPayoff]
  · rw [payoff_defect, payoff_cooperate]
    norm_num
  · have h₂ := h false ((hw false).trans_ne hpos.ne') true fun h => by
      have h' : (true : Bool) = false :=
        (deviate_self (G := dilemma) (fun _ => false) false true).symm.trans (congrFun h false)
      exact Bool.noConfusion h'
    rw [hlast, payoff_leave, payoff_cooperate, payoff_defect] at h₂
    linarith
  · change Bool at b
    cases b
    · exact absurd (deviate_eq_self (G := dilemma) (fun _ => false) i) hb
    · rw [hlast, payoff_leave, payoff_cooperate, payoff_defect]
      linarith

/-- **Cooperation until the last round.** If both players are stubborn with the probability `1 / 5`,
then there is an equilibrium in which both cooperate in all rounds before the last one, whoever is
stubborn. In particular, this happens if both are rational.

Reference: Geanakoplos, *Common Knowledge* (1994), §12. -/
theorem cooperation (T : ℕ) (hT : 2 ≤ T) :
    (stubbornGame dilemma (fun _ => false) (fun _ => true) T
      (prior (1 / 5) (by norm_num) (by norm_num))).IsBayesianEquilibrium
        ((stubbornGame dilemma (fun _ => false) (fun _ => true) T
          (prior (1 / 5) (by norm_num) (by norm_num))).pure
            (plans (S := dilemma) (fun _ => false) (fun _ => true) T)) ∧
      ∀ (c : Bool → Bool) (t : ℕ), t + 1 < T → dilemma.play (T := T)
        (fun i => plans (S := dilemma) (fun _ => false) (fun _ => true) T i (c i)) t =
          fun _ => false := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  exact ⟨(isBayesianEquilibrium_iff (by norm_num) (by norm_num) (by omega)).2 le_rfl,
    fun c t ht => play_plans c ht⟩

end

end GameTheoryLib.Examples.StubbornPrisoners
