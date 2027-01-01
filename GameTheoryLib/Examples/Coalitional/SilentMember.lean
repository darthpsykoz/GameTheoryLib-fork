module

public import GameTheoryLib.Coalitional.PatientProposers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Strict
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A parliament with a silent member

Three members choose a number between `-1` and `1`. Their ideal numbers are `0`, `1` and `-1`, and
the utility is `10 - (x - p) ^ 2` for the ideal number `p`. All members are patient. Member `0`
never makes a proposal. Each of the other two members is chosen with probability `1 / 2`.

We look at two rules. Two votes are needed (`majority`), or two votes with the vote of member `0`
(`veto`). For both rules, `0` is the only outcome in the core (`isCoreOutcome_iff`). But there is an
equilibrium in which the result is `1 / 2` or `-1 / 2`, both with probability `1 / 2`
(`isNoDelayEquilibrium`).

So Proposition 10 (b) in the source needs the additional assumption that the members can propose.
For the rule with a veto, it is enough that member `0` has a positive chance. See
`RandomProposer.isNoDelayEquilibrium_iff_of_hasVeto`.

Reference: Banks, *Strategic Aspects of Political Systems*, in *Handbook of Game Theory* 3 (2002),
ch. 59, §4, Proposition 10 (b). The counterexample is our own.
-/

namespace GameTheoryLib.Examples.SilentMember

public section

open MeasureTheory Set RandomProposer

/-- The ideal numbers of the three members. -/
@[expose]
def ideal : Fin 3 → ℝ := ![0, 1, -1]

/-- A number is better if it is closer to the ideal number. -/
@[expose]
def utility (i : Fin 3) (x : ℝ) : ℝ := 10 - (x - ideal i) ^ 2

/-- Member `0` never makes a proposal. -/
@[expose]
noncomputable def chance : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]

/-- Two votes are needed. -/
@[expose]
def majority : CoalitionalGame (Fin 3) ℝ where
  worth S := if 2 ≤ S.card then 1 else 0
  worth_empty := by simp

/-- Two votes are needed, and one of them is the vote of member `0`. -/
@[expose]
def veto : CoalitionalGame (Fin 3) ℝ where
  worth S := if 0 ∈ S ∧ 2 ≤ S.card then 1 else 0
  worth_empty := by simp

/-- What we use about the two rules. -/
@[expose]
def IsRule (G : CoalitionalGame (Fin 3) ℝ) : Prop :=
  G.worth {0, 1} = 1 ∧ G.worth {0, 2} = 1 ∧ ∀ S, G.worth S = 1 → 2 ≤ S.card

theorem isRule_majority : IsRule majority := by
  refine ⟨by simp [majority], by simp [majority], fun S hS => ?_⟩
  by_contra h
  simp [majority, h] at hS

theorem isRule_veto : IsRule veto := by
  refine ⟨by simp [veto], by simp [veto], fun S hS => ?_⟩
  by_contra h
  simp [veto, h] at hS

/-- Member `0` has a veto for the second rule. -/
theorem hasVeto : veto.HasVeto 0 := fun S hS => by simp [veto, hS]

/-- The chances are a probability distribution. -/
theorem chance_nonneg_and_sum : (∀ i, 0 ≤ chance i) ∧ ∑ i, chance i = 1 := by
  refine ⟨fun i => ?_, by norm_num [chance, Fin.sum_univ_succ]⟩
  fin_cases i <;> norm_num [chance]

/-- All utilities are positive, continuous and strictly concave. -/
theorem utility_regular (i : Fin 3) : (∀ x ∈ Icc (-1 : ℝ) 1, 0 < utility i x) ∧
    Continuous (utility i) ∧ StrictConcaveOn ℝ (Icc (-1) 1) (utility i) := by
  refine ⟨fun x hx => ?_, by unfold utility; fun_prop, convex_Icc _ _, ?_⟩
  · have hi : -1 ≤ ideal i ∧ ideal i ≤ 1 := by fin_cases i <;> norm_num [ideal]
    unfold utility
    nlinarith [hx.1, hx.2, hi.1, hi.2]
  · intro x _ y _ hne a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have h := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hne))
    simp only [utility, smul_eq_mul]
    nlinarith

/-- Two different members are in each winning coalition. So one of them is not member `2`, and one
of them is not member `1`. -/
private theorem exists_mem {S : Finset (Fin 3)} (hS : 2 ≤ S.card) :
    (0 ∈ S ∨ 1 ∈ S) ∧ (0 ∈ S ∨ 2 ∈ S) := by
  revert S
  decide

/-- The only outcome in the core is the ideal number of member `0`. -/
theorem isCoreOutcome_iff {G : CoalitionalGame (Fin 3) ℝ} (hG : IsRule G) (x : ℝ) :
    IsCoreOutcome G (Icc (-1) 1) utility x ↔ x = 0 := by
  constructor
  · rintro ⟨hx, h⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h₀ | h₀
    · refine h 0 (by norm_num) ⟨{0, 1}, hG.1, fun i hi => ?_⟩
      have : i = 0 ∨ i = 1 := by simpa using hi
      rcases this with rfl | rfl <;> norm_num [utility, ideal] <;> nlinarith
    · refine h 0 (by norm_num) ⟨{0, 2}, hG.2.1, fun i hi => ?_⟩
      have : i = 0 ∨ i = 2 := by simpa using hi
      rcases this with rfl | rfl <;> norm_num [utility, ideal] <;> nlinarith
  · rintro rfl
    refine ⟨by norm_num, fun y _ => ?_⟩
    rintro ⟨S, hS, h⟩
    have h₀ : 0 ∉ S := fun h₀ => by
      have := h 0 h₀
      norm_num [utility, ideal] at this
      nlinarith [sq_nonneg y]
    obtain ⟨h₁, h₂⟩ := exists_mem (hG.2.2 S hS)
    have h₃ := h 1 (h₁.resolve_left h₀)
    have h₄ := h 2 (h₂.resolve_left h₀)
    norm_num [utility, ideal] at h₃ h₄
    nlinarith [sq_nonneg y]

/-- The proposals: member `1` proposes `1 / 2`, and member `2` proposes `-1 / 2`. -/
@[expose]
noncomputable def proposal : Fin 3 → ℝ := ![0, 1 / 2, -1 / 2]

/-- The values of a new period. -/
theorem expectedUtility_eq (i : Fin 3) :
    expectedUtility utility chance (fun j => Measure.dirac (proposal j)) i =
      ![39 / 4, 35 / 4, 35 / 4] i := by
  simp only [expectedUtility, integral_dirac]
  fin_cases i <;> norm_num [chance, proposal, utility, ideal, Fin.sum_univ_succ]

/-- The accepted proposals are the numbers between `-1 / 2` and `1 / 2`. -/
theorem mem_acceptable_iff {G : CoalitionalGame (Fin 3) ℝ} (hG : IsRule G) (x : ℝ) :
    x ∈ acceptable G (Icc (-1) 1) utility (![39 / 4, 35 / 4, 35 / 4]) ↔
      x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  constructor
  · rintro ⟨-, S, hS, h⟩
    obtain ⟨h₁, h₂⟩ := exists_mem (hG.2.2 S hS)
    by_cases h₀ : 0 ∈ S
    · have := h 0 h₀
      norm_num [utility, ideal] at this
      constructor <;> nlinarith
    · have h₃ := h 1 (h₁.resolve_left h₀)
      have h₄ := h 2 (h₂.resolve_left h₀)
      norm_num [utility, ideal] at h₃ h₄
      constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases le_total 0 x with h₀ | h₀
    · refine ⟨{0, 1}, hG.1, fun i hi => ?_⟩
      have : i = 0 ∨ i = 1 := by simpa using hi
      rcases this with rfl | rfl <;> norm_num [utility, ideal] <;> nlinarith
    · refine ⟨{0, 2}, hG.2.1, fun i hi => ?_⟩
      have : i = 0 ∨ i = 2 := by simpa using hi
      rcases this with rfl | rfl <;> norm_num [utility, ideal] <;> nlinarith

/-- **An equilibrium outside the core.** The two members who can propose use different proposals,
and both are accepted. -/
theorem isNoDelayEquilibrium {G : CoalitionalGame (Fin 3) ℝ} (hG : IsRule G) :
    IsNoDelayEquilibrium G (Icc (-1) 1) utility (fun _ => 1) chance
      fun j => Measure.dirac (proposal j) := by
  have hval := funext expectedUtility_eq
  refine ⟨fun i => inferInstance, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp only [hval, one_mul, ae_dirac_eq, Filter.eventually_pure]
  · refine (mem_acceptable_iff hG _).2 ?_
    fin_cases i <;> norm_num [proposal]
  · intro y hy
    obtain ⟨h₁, h₂⟩ := (mem_acceptable_iff hG y).1 hy
    fin_cases i <;> norm_num [proposal, utility, ideal] <;> nlinarith [sq_nonneg y]
  · fin_cases i <;> norm_num [proposal, utility, ideal]

/-- The result is not certain. -/
theorem not_exists_eq_dirac :
    ¬ ∃ x : ℝ, ∀ i, (Measure.dirac (proposal i) : Measure ℝ) = Measure.dirac x := by
  rintro ⟨x, hx⟩
  have h (i : Fin 3) : proposal i = x := by
    have := congrArg (fun ν : Measure ℝ => ∫ y, y ∂ν) (hx i)
    simpa using this
  have h₁ := (h 1).trans (h 2).symm
  norm_num [proposal] at h₁

end

end GameTheoryLib.Examples.SilentMember
