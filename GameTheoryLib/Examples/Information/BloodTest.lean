module

public import GameTheoryLib.Information.Knowledge.InformationErrors
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import Mathlib.Tactic.NormNum

/-!
# A doctor who reads only good news

The blood of a patient has two antibodies, one of them, or none. All four states have the same
probability. An operation is worth `3` with both antibodies. In all other states it is worth `-2`.

A laboratory reports the antibodies that it finds. If an antibody is missing, then it reports
nothing, and the doctor does not notice this. With one report, the doctor thinks that there is an
equal chance of one or two antibodies, and operates. On average, this is worse than to do no tests.
The doctor and a colleague can even publicly agree on a bet that both of them expect to win.

Another doctor only learns about the first antibody, and learns nothing if both antibodies are
present or both are missing. This doctor does not know what they know, and is also worse off.

In the last example there is one fact, and a scientist only notices it if it is true. This is a
mistake, but more information is never harmful for this scientist.
-/

namespace GameTheoryLib.Examples.BloodTest

open Convexity MathlibExtras

@[expose] public section

/-- The state says for each antibody if it is in the blood. -/
abbrev Blood := Bool × Bool

/-- All four states have the same probability. -/
noncomputable def prior : StdSimplex ℝ Blood := .barycenter

/-- The value of the operation. Without the operation the value is `0`. -/
noncomputable def value (operate : Bool) (ω : Blood) : ℝ :=
  if operate then (if ω = (true, true) then 3 else -2) else 0

/-- The doctor only notices the antibodies that are found.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17, Diagram 2a. -/
def goodNews (ω : Blood) : Set Blood := {ω' | ω.1 ≤ ω'.1 ∧ ω.2 ≤ ω'.2}

/-- The doctor learns if the first antibody is in the blood, but only if exactly one of the two
antibodies is in the blood.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17, Diagram 2c. -/
def firstOnly (ω : Blood) : Set Blood := {ω' | ω.1 = ω.2 ∨ ω'.1 = ω.1}

/-- The colleague only learns if at least one antibody is in the blood.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17, Diagram 2b. -/
def anyNews (ω : Blood) : Set Blood := {ω' | (ω' = (false, false)) ↔ ω = (false, false)}

private theorem iConvexComb_prior (f : Blood → ℝ) : prior.iConvexComb f =
    (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp only [prior, StdSimplex.weights_barycenter_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, smul_eq_mul]
  push_cast
  ring

/-- The first doctor never excludes the true state and knows what they know. But the information is
not nested. -/
theorem goodNews_conditions :
    IsNondeluded goodNews ∧ KnowsThatKnows goodNews ∧ ¬ IsNested goodNews := by
  refine ⟨fun ω => ⟨le_rfl, le_rfl⟩, fun ω ω' h x hx => ⟨h.1.trans hx.1, h.2.trans hx.2⟩,
    fun h => ?_⟩
  rcases h (true, false) (false, true) ⟨(true, true), by simp [goodNews]⟩ with h | h
  · exact absurd (h (⟨le_rfl, le_rfl⟩ : (true, false) ∈ goodNews (true, false))).2 (by decide)
  · exact absurd (h (⟨le_rfl, le_rfl⟩ : (false, true) ∈ goodNews (false, true))).1 (by decide)

/-- It is best for the first doctor to operate after each report. -/
theorem isOptimalRule_goodNews :
    IsOptimalRule goodNews prior value fun ω => ω.1 || ω.2 := by
  refine ⟨?_, ?_⟩
  · have h0 := goodNews_conditions.1
    intro ω ω' h
    have h₁ : ω' ∈ goodNews ω := h ▸ h0 ω'
    have h₂ : ω ∈ goodNews ω' := h ▸ h0 ω
    rw [show ω = ω' from Prod.ext (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)]
  · rintro ⟨a, b⟩ c
    rw [iConvexComb_prior, iConvexComb_prior]
    cases a <;> cases b <;> cases c <;>
      norm_num [goodNews, value, Set.indicator_apply]

/-- **More information is harmful for this doctor.** On average the decisions are worth `-1 / 4`.
Without tests, the doctor does not operate, and this is worth `0`. -/
theorem iConvexComb_goodNews :
    (prior.iConvexComb fun ω => value (ω.1 || ω.2) ω) = -1 / 4 := by
  rw [iConvexComb_prior]
  norm_num [value]

/-- Without tests it is best not to operate. -/
theorem isOptimalRule_noTest :
    IsOptimalRule (fun _ => Set.univ) prior value fun _ => false := by
  refine ⟨fun _ _ _ => rfl, fun ω c => ?_⟩
  rw [iConvexComb_prior, iConvexComb_prior]
  cases c <;> norm_num [value]

/-- **A public bet.** It is public that there is at least one antibody. The colleague pays the
doctor the value of the operation. In all these states both expect to win. So nested information is
necessary for the theorem on bets. -/
theorem public_bet :
    IsSelfEvident goodNews {ω | ω ≠ (false, false)} ∧
      IsSelfEvident anyNews {ω | ω ≠ (false, false)} ∧
      ∀ ω ≠ (false, false), 0 < prior.iConvexComb ((goodNews ω).indicator (value true)) ∧
        0 < prior.iConvexComb ((anyNews ω).indicator fun ω' => -value true ω') := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h'
    revert h h'
    cases a <;> cases b <;> cases c <;> cases d <;> simp [goodNews]
  · rintro ω h ω' h'
    exact fun h'' => h (h'.1 h'')
  · rintro ⟨a, b⟩ h
    rw [iConvexComb_prior, iConvexComb_prior]
    revert h
    cases a <;> cases b <;>
      norm_num [goodNews, anyNews, value, Set.indicator_apply]

/-- The second doctor never excludes the true state and has nested information. But they do not
always know what they know. -/
theorem firstOnly_conditions :
    IsNondeluded firstOnly ∧ ¬ KnowsThatKnows firstOnly ∧ IsNested firstOnly := by
  refine ⟨fun ω => .inr rfl, fun h => ?_, ?_⟩
  · have := @h (true, false) (true, true) (by simp [firstOnly]) (false, false)
      (by simp [firstOnly])
    simp [firstOnly] at this
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨x, hx, hx'⟩
    by_cases h : a = b
    · exact .inr fun _ _ => .inl h
    by_cases h' : c = d
    · exact .inl fun _ _ => .inl h'
    have h₁ : x.1 = a := hx.resolve_left h
    have h₂ : x.1 = c := hx'.resolve_left h'
    exact .inl fun y hy => .inr ((hy.resolve_left h).trans (h₁.symm.trans h₂))

/-- The second doctor operates if only the first antibody is present. -/
theorem isOptimalRule_firstOnly :
    IsOptimalRule firstOnly prior value fun ω => ω.1 && !ω.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h₁ (x : Blood) : x ∈ firstOnly (a, b) ↔ x ∈ firstOnly (c, d) := h ▸ Iff.rfl
    have h₂ := h₁ (true, true)
    have h₃ := h₁ (false, false)
    revert h₂ h₃
    cases a <;> cases b <;> cases c <;> cases d <;> simp [firstOnly]
  · rintro ⟨a, b⟩ c
    rw [iConvexComb_prior, iConvexComb_prior]
    cases a <;> cases b <;> cases c <;>
      norm_num [firstOnly, value, Set.indicator_apply]

/-- On average the decisions of the second doctor are worth `-1 / 2`. -/
theorem iConvexComb_firstOnly :
    (prior.iConvexComb fun ω => value (ω.1 && !ω.2) ω) = -1 / 2 := by
  rw [iConvexComb_prior]
  norm_num [value]

/-- The scientist notices a fact if it is true. If it is false, they do not notice that they saw
nothing.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
def noticed (ω : Bool) : Set Bool := {ω' | ω ≤ ω'}

/-- The scientist satisfies all three conditions, so more information is never harmful for them.
But the information is not a partition. -/
theorem noticed_conditions : IsNondeluded noticed ∧ KnowsThatKnows noticed ∧ IsNested noticed ∧
    ¬ ∃ r : Setoid Bool, noticed = fun ω => {ω' | r ω ω'} := by
  refine ⟨fun ω => le_refl ω, fun ω ω' h x h' => show ω ≤ x from
    le_trans h h', fun ω ω' _ => ?_, fun ⟨r, hr⟩ => ?_⟩
  · rcases le_total ω ω' with h | h
    · exact .inr fun x h' => show ω ≤ x from le_trans h h'
    · exact .inl fun x h' => show ω' ≤ x from le_trans h h'
  · have h₁ : r false true := (congrFun hr false).subset (show false ≤ true by decide)
    have h₂ : false ∈ noticed true := (congrFun hr true).superset (r.symm h₁)
    exact absurd h₂ (by simp [noticed])

end

end GameTheoryLib.Examples.BloodTest
