module

public import GameTheoryLib.NormalForm.ApprovalElection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three voters and two voting systems

Three voters choose between the candidates `x`, `a` and `b`. The first voter likes `x` best, then
`a`, and then `b`. The second voter likes `x` and `a`, but not `b`. The third voter likes `x` and
`b`, but not `a`. So `x` wins each direct vote: two voters like `x` better, and nobody likes the
other candidate better.

Under approval voting, `x` always wins alone if the ballots are admissible. Under plurality voting,
the three voters can name three different candidates. All these ballots are admissible and sincere.
But then all candidates have one vote, and a tie decides.
-/

namespace GameTheoryLib.Examples.HonestBallots

public section

/-- The three candidates. -/
inductive Candidate
  /-- The candidate that all voters like. -/
  | x
  /-- The candidate that the second voter also likes. -/
  | a
  /-- The candidate that the third voter also likes. -/
  | b

open Candidate

instance : DecidableEq Candidate := fun c d =>
  match c, d with
  | x, x | a, a | b, b => isTrue rfl
  | x, a | x, b | a, x | a, b | b, x | b, a => isFalse (by simp)

instance : Fintype Candidate where
  elems := {x, a, b}
  complete c := by cases c <;> simp

/-- How much each voter likes the candidates. Only the order matters.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), §4.3. -/
@[expose]
def value (i : Fin 3) : Candidate → ℝ
  | x => 2
  | a => if i = 0 then 1 else if i = 1 then 2 else 0
  | b => if i = 2 then 2 else 0

theorem exists_value_lt (i : Fin 3) : ∃ c d, value i c < value i d := by
  fin_cases i
  · exact ⟨a, x, by simp [value]⟩
  · exact ⟨b, x, by simp [value]⟩
  · exact ⟨a, x, by simp [value]⟩

/-- All voters like `x` best. -/
theorem x_mem_bestCandidates (i : Fin 3) : x ∈ bestCandidates (value i) := by
  rw [mem_bestCandidates]
  intro c
  cases c <;> fin_cases i <;> norm_num [value]

/-- The second voter likes `b` least. -/
theorem b_mem_worstCandidates : b ∈ worstCandidates (value 1) := by
  rw [mem_worstCandidates]
  intro c
  cases c <;> norm_num [value]

/-- The third voter likes `a` least. -/
theorem a_mem_worstCandidates : a ∈ worstCandidates (value 2) := by
  rw [mem_worstCandidates]
  intro c
  cases c <;> norm_num [value]

variable {R P : Fin 3 → Finset Candidate → Finset Candidate → Prop}

/-- **Approval voting elects `x`.** This is true for all admissible ballots.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), §4.3. -/
theorem electionWinners_approval (h : ∀ i, IsOutcomePreference (value i) (R i) (P i))
    {S : Fin 3 → Finset Candidate}
    (hS : ∀ i, IsAdmissibleBallot (R i) (P i) (approvalSystem Candidate) (S i)) :
    electionWinners S = {x} := by
  have hS' i := (isAdmissibleBallot_approvalSystem_iff (h i) (exists_value_lt i)).1 (hS i)
  have hx i : x ∈ S i := (hS' i).1 (x_mem_bestCandidates i)
  have hb : b ∉ S 1 := Finset.disjoint_left.1 (hS' 1).2 b_mem_worstCandidates
  have ha : a ∉ S 2 := Finset.disjoint_left.1 (hS' 2).2 a_mem_worstCandidates
  have hall : ({i | x ∈ S i} : Finset (Fin 3)).card = 3 := by simp [hx]
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_electionWinners.2 fun c => ?_, fun c hc => ?_⟩
  · rw [hall]
    exact (Finset.card_le_univ _).trans (by simp)
  · have hc' := mem_electionWinners.1 hc x
    rw [hall] at hc'
    have huniv := (Finset.card_eq_iff_eq_univ _).1
      ((Finset.card_le_univ ({i | c ∈ S i} : Finset (Fin 3))).antisymm (by simpa using hc'))
    have hmem i : c ∈ S i := by
      have hi := Finset.mem_univ i
      rw [← huniv] at hi
      exact (Finset.mem_filter.1 hi).2
    cases c
    · rfl
    · exact absurd (hmem 2) ha
    · exact absurd (hmem 1) hb

/-- Each voter names one of the candidates that this voter likes best. -/
@[expose]
def split (i : Fin 3) : Finset Candidate := {if i = 0 then x else if i = 1 then a else b}

/-- **Plurality voting can split the votes.** The three ballots are admissible and sincere, but all
candidates win.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), §4.3. -/
theorem electionWinners_split (h : ∀ i, IsOutcomePreference (value i) (R i) (P i)) :
    (∀ i, IsAdmissibleBallot (R i) (P i) {1} (split i) ∧ IsHigh (value i) (split i)) ∧
      electionWinners split = Finset.univ := by
  refine ⟨fun i => ⟨(isAdmissibleBallot_plurality_iff (h i) (exists_value_lt i)).2
    ⟨_, fun hw => ?_, rfl⟩, ?_⟩, by decide⟩
  · obtain ⟨c, hc⟩ : ∃ c, value i c < 2 := by
      fin_cases i
      · exact ⟨a, by norm_num [value]⟩
      · exact ⟨b, by norm_num [value]⟩
      · exact ⟨a, by norm_num [value]⟩
    refine (mem_worstCandidates.1 hw c).not_gt (hc.trans_eq ?_)
    fin_cases i <;> simp [value]
  · intro c hc d _
    rw [split, Finset.mem_singleton] at hc
    subst hc
    fin_cases i <;> cases d <;> norm_num [value]

end

end GameTheoryLib.Examples.HonestBallots
