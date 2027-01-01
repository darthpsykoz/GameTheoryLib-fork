module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Who makes the law?

A policy is a point on a line. Each person has an ideal point and wants a policy close to it. There
is a President with the ideal point `P`, a House and a Senate. `H` and `S` are the ideal points of
the median members. Without a new law, the policy is the status quo `q`.

* In the **legislation game**, the House proposes a policy, the Senate approves or rejects it, and
  the President signs or vetoes it. Two thirds of both houses can overrule a veto.
* In the **delegation game**, an agency of the President first chooses a policy. This is the new
  status quo for the legislation game.
* In the **veto games**, the agency proposes a policy, and one house alone or both houses together
  can reject it.

Let `P ≤ H ≤ S ≤ q`. Legislation leads to the policy `2 S - q`, or to `H` if this is larger
(`IsLegislation.law_propose_eq`). Delegation leads to the ideal point `h` of the member of the House
whose vote decides if two thirds agree (`IsDelegation.result_eq`). This can be very close to the
President. A veto of one house or of both houses moves the policy back (`IsVetoGame.result_eq`,
`IsTwoHouseVeto.result_eq`).

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions*, in:
*Handbook of Game Theory* 3 (2002), ch. 60, §4, after Eskridge and Ferejohn (1992). The source gives
the results for one picture of the ideal points. The assumptions and the proofs here are our own.
-/

namespace GameTheoryLib

@[expose] public section

open Set

/-! ### Votes -/

section Votes

variable {V : Type*} [Finite V]

/-- At least two thirds of the members of `V` have the property `p`. -/
def TwoThirds (p : V → Prop) : Prop := 2 * Nat.card V ≤ 3 * Nat.card {v // p v}

theorem TwoThirds.mono {p p' : V → Prop} (h : TwoThirds p) (hp : ∀ v, p v → p' v) :
    TwoThirds p' :=
  le_trans h (Nat.mul_le_mul_left 3 (Nat.card_le_card_of_injective _
    (Subtype.map_injective hp Function.injective_id)))

/-- If more than a third has the property `p'`, then it meets every group of two thirds. -/
theorem TwoThirds.exists_and {p p' : V → Prop} (h : TwoThirds p)
    (h' : Nat.card V < 3 * Nat.card {v // p' v}) : ∃ v, p v ∧ p' v := by
  by_contra! hno
  have hle : Nat.card {v // p' v} ≤ Nat.card {v // ¬ p v} :=
    Nat.card_le_card_of_injective _
      (Subtype.map_injective (fun v hv hp => hno v hp hv) Function.injective_id)
  have hsum : Nat.card {v // p v} + Nat.card {v // ¬ p v} = Nat.card V := by
    classical
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl p)
  unfold TwoThirds at h
  omega

/-- **The median decides.** Let more than half of the members have an ideal point `≤ m`, and let
more than half have an ideal point `≥ m`. If a person with the ideal point `m` prefers `x` to `y`,
then so does a majority. -/
theorem majority_of_median {ideal : V → ℝ} {m x y : ℝ}
    (hl : Nat.card V < 2 * Nat.card {v // ideal v ≤ m})
    (hr : Nat.card V < 2 * Nat.card {v // m ≤ ideal v}) (h : |x - m| < |y - m|) :
    Nat.card V < 2 * Nat.card {v // |x - ideal v| < |y - ideal v|} := by
  rw [← sq_lt_sq] at h
  rcases le_total y x with hyx | hxy
  · refine hr.trans_le (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective _
      (Subtype.map_injective (fun v hv => ?_) Function.injective_id)))
    rw [← sq_lt_sq, id]
    nlinarith [mul_nonneg (sub_nonneg.2 hyx) (sub_nonneg.2 hv)]
  · refine hl.trans_le (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective _
      (Subtype.map_injective (fun v hv => ?_) Function.injective_id)))
    rw [← sq_lt_sq, id]
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hv)]

end Votes

/-! ### The legislation game -/

/-- The ideal points of the persons who make the law. -/
structure Lawmakers (V W : Type*) where
  /-- The ideal point of the President. -/
  president : ℝ
  /-- The ideal point of the median member of the House. -/
  house : ℝ
  /-- The ideal point of the median member of the Senate. -/
  senate : ℝ
  /-- The ideal points of all members of the House. -/
  houseMember : V → ℝ
  /-- The ideal points of all members of the Senate. -/
  senateMember : W → ℝ

/-- What everybody does in the legislation game. -/
structure LawPlan where
  /-- The proposal of the House. -/
  propose : ℝ
  /-- Does the Senate approve this proposal? -/
  approve : ℝ → Prop
  /-- Does the President sign this proposal? -/
  sign : ℝ → Prop
  /-- Do two thirds of both houses overrule a veto? -/
  overrule : ℝ → Prop

namespace LawPlan

open scoped Classical in
/-- The policy after a veto against `x`, if `q` is the status quo. -/
noncomputable def afterVeto (σ : LawPlan) (q x : ℝ) : ℝ := if σ.overrule x then x else q

open scoped Classical in
/-- The policy after the Senate has approved `x`. -/
noncomputable def afterSenate (σ : LawPlan) (q x : ℝ) : ℝ :=
  if σ.sign x then x else σ.afterVeto q x

open scoped Classical in
/-- The policy after the proposal `x`. -/
noncomputable def law (σ : LawPlan) (q x : ℝ) : ℝ := if σ.approve x then σ.afterSenate q x else q

end LawPlan

variable {V W : Type*}

/-- An equilibrium of the **legislation game** with the status quo `q`. Each decision is a best one,
also after proposals that nobody makes. After a veto, a proposal passes if two thirds of both houses
prefer it, and it only passes if nobody in these two groups prefers the status quo. -/
structure Lawmakers.IsLegislation (L : Lawmakers V W) (q : ℝ) (σ : LawPlan) : Prop where
  /-- Two thirds can overrule a veto if they want. -/
  overrule_of : ∀ x, TwoThirds (fun v => |x - L.houseMember v| < |q - L.houseMember v|) →
    TwoThirds (fun w => |x - L.senateMember w| < |q - L.senateMember w|) → σ.overrule x
  /-- Nobody votes against the own interest. -/
  of_overrule : ∀ x, σ.overrule x →
    TwoThirds (fun v => |x - L.houseMember v| ≤ |q - L.houseMember v|) ∧
      TwoThirds (fun w => |x - L.senateMember w| ≤ |q - L.senateMember w|)
  /-- The President signs or vetoes. -/
  sign : ∀ x, |σ.afterSenate q x - L.president| ≤ |x - L.president| ∧
    |σ.afterSenate q x - L.president| ≤ |σ.afterVeto q x - L.president|
  /-- The Senate approves or rejects. -/
  approve : ∀ x, |σ.law q x - L.senate| ≤ |σ.afterSenate q x - L.senate| ∧
    |σ.law q x - L.senate| ≤ |q - L.senate|
  /-- The House makes a best proposal. The proposal `q` keeps the status quo. -/
  propose : ∀ x, |σ.law q σ.propose - L.house| ≤ |σ.law q x - L.house|

namespace LawPlan

variable {σ : LawPlan} {q x : ℝ}

theorem afterVeto_eq_or : σ.afterVeto q x = x ∨ σ.afterVeto q x = q := by
  unfold afterVeto
  split_ifs <;> simp

theorem afterSenate_eq_or : σ.afterSenate q x = x ∨ σ.afterSenate q x = q := by
  unfold afterSenate
  split_ifs
  exacts [Or.inl rfl, afterVeto_eq_or]

theorem law_eq_or : σ.law q x = x ∨ σ.law q x = q := by
  unfold law
  split_ifs
  exacts [afterSenate_eq_or, Or.inr rfl]

end LawPlan

namespace Lawmakers

variable {L : Lawmakers V W} {q : ℝ} {σ : LawPlan}

/-- A proposal becomes law if the Senate prefers it, and the President or two thirds of both houses
prefer it too. -/
theorem IsLegislation.law_eq_self (h : L.IsLegislation q σ) {x : ℝ}
    (hS : |x - L.senate| < |q - L.senate|) (hP : |x - L.president| < |q - L.president| ∨
      TwoThirds (fun v => |x - L.houseMember v| < |q - L.houseMember v|) ∧
        TwoThirds (fun w => |x - L.senateMember w| < |q - L.senateMember w|)) :
    σ.law q x = x := by
  have h₁ : σ.afterSenate q x = x := by
    obtain hP | ⟨hH, hS'⟩ := hP
    · refine LawPlan.afterSenate_eq_or.resolve_right fun h₂ => ?_
      have := (h.sign x).1
      rw [h₂] at this
      exact this.not_gt hP
    · have h₂ : σ.afterVeto q x = x := ite_eq_left (h.overrule_of x hH hS')
      unfold LawPlan.afterSenate
      rw [h₂, ite_self]
  refine LawPlan.law_eq_or.resolve_right fun h₂ => ?_
  have := (h.approve x).1
  rw [h₁, h₂] at this
  exact this.not_gt hS

/-- A new law is not worse than the status quo for the Senate. And it is not worse for the
President, or for two thirds of both houses. -/
theorem IsLegislation.of_law_ne (h : L.IsLegislation q σ) {x : ℝ} (hx : σ.law q x ≠ q) :
    |σ.law q x - L.senate| ≤ |q - L.senate| ∧ (|σ.law q x - L.president| ≤ |q - L.president| ∨
      TwoThirds (fun v => |σ.law q x - L.houseMember v| ≤ |q - L.houseMember v|) ∧
        TwoThirds (fun w => |σ.law q x - L.senateMember w| ≤ |q - L.senateMember w|)) := by
  refine ⟨(h.approve x).2, ?_⟩
  have h₁ : σ.law q x = x := LawPlan.law_eq_or.resolve_right hx
  have h₂ : σ.afterSenate q x = x := by
    refine LawPlan.afterSenate_eq_or.resolve_right fun h₂ => hx ?_
    unfold LawPlan.law
    rw [h₂, ite_self]
  rw [h₁]
  by_cases ho : σ.overrule x
  · exact Or.inr (h.of_overrule x ho)
  · refine Or.inl ?_
    have h₃ := (h.sign x).2
    rwa [h₂, LawPlan.afterVeto, ite_eq_right ho] at h₃

private theorem isClosed_weaklyBetter (q c : ℝ) : IsClosed {x : ℝ | |x - c| ≤ |q - c|} :=
  isClosed_le (continuous_id.sub continuous_const).abs continuous_const

/-- The set of the policies that two thirds accept is closed. -/
private theorem isClosed_twoThirds {U : Type*} [Finite U] (q : ℝ) (c : U → ℝ) :
    IsClosed {x : ℝ | TwoThirds fun v => |x - c v| ≤ |q - c v|} := by
  have : {x : ℝ | TwoThirds fun v => |x - c v| ≤ |q - c v|} =
      ⋃ B ∈ {B : Set U | TwoThirds (· ∈ B)}, ⋂ v ∈ B, {x | |x - c v| ≤ |q - c v|} := by
    ext x
    simp only [mem_iUnion, mem_iInter, exists_prop]
    exact ⟨fun h => ⟨{v | |x - c v| ≤ |q - c v|}, h, fun v hv => hv⟩,
      fun ⟨B, hB, hx⟩ => TwoThirds.mono hB hx⟩
  rw [this]
  exact (Set.toFinite _).isClosed_biUnion fun B _ =>
    isClosed_biInter fun v _ => isClosed_weaklyBetter q _

/-- **The legislation game has an equilibrium,** for all ideal points. If somebody is indifferent,
then the person agrees to the proposal. -/
theorem exists_isLegislation [Finite V] [Finite W] (L : Lawmakers V W) (q : ℝ) :
    ∃ σ, L.IsLegislation q σ := by
  classical
  let O : Set ℝ := {x | TwoThirds (fun v => |x - L.houseMember v| ≤ |q - L.houseMember v|) ∧
    TwoThirds (fun w => |x - L.senateMember w| ≤ |q - L.senateMember w|)}
  let A : Set ℝ := {x | |x - L.senate| ≤ |q - L.senate|} ∩
    ({x | |x - L.president| ≤ |q - L.president|} ∪ O)
  have hA : IsCompact A := by
    refine (isCompact_closedBall L.senate |q - L.senate|).of_isClosed_subset
      ((isClosed_weaklyBetter q _).inter ((isClosed_weaklyBetter q _).union
        ((isClosed_twoThirds q _).inter (isClosed_twoThirds q _)))) fun x hx => ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hx.1
  have hq : q ∈ A := ⟨le_refl |q - L.senate|, Or.inl (le_refl |q - L.president|)⟩
  obtain ⟨z, hz, hmin⟩ := hA.exists_isMinOn ⟨q, hq⟩
    (continuous_id.sub continuous_const).abs.continuousOn (f := fun x => |x - L.house|)
  let σ : LawPlan := ⟨z, fun x => |x - L.senate| ≤ |q - L.senate|,
    fun x => |x - L.president| ≤ |q - L.president|, (· ∈ O)⟩
  have hlaw (x) : σ.law q x = if x ∈ A then x else q := by
    have hx : x ∈ A ↔ σ.approve x ∧ (σ.sign x ∨ σ.overrule x) := Iff.rfl
    unfold LawPlan.law LawPlan.afterSenate LawPlan.afterVeto
    by_cases h₁ : σ.approve x <;> by_cases h₂ : σ.sign x <;> by_cases h₃ : σ.overrule x <;>
      simp [hx, h₁, h₂, h₃]
  refine ⟨σ, fun x hH hS => ⟨hH.mono fun _ => le_of_lt, hS.mono fun _ => le_of_lt⟩, fun x hx => hx,
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · unfold LawPlan.afterSenate
    split_ifs with h
    · refine ⟨le_rfl, ?_⟩
      obtain h' | h' := LawPlan.afterVeto_eq_or (σ := σ) (q := q) (x := x) <;> rw [h']
      exact h
    · refine ⟨?_, le_rfl⟩
      obtain h' | h' := LawPlan.afterVeto_eq_or (σ := σ) (q := q) (x := x) <;> rw [h']
      exact (not_le.1 h).le
  · unfold LawPlan.law
    obtain h' | h' := LawPlan.afterSenate_eq_or (σ := σ) (q := q) (x := x) <;> rw [h'] <;>
      split_ifs with h
    exacts [⟨le_rfl, h⟩, ⟨(not_le.1 h).le, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩]
  · rw [hlaw, hlaw]
    change |(if z ∈ A then z else q) - _| ≤ _
    rw [ite_eq_left hz]
    split_ifs with hx
    exacts [hmin hx, hmin hq]

/-- **The result of legislation.** Let the ideal points of the President, the House and the Senate
be in this order, and let the status quo be to the right of them. Then the House gets its ideal
point, if the Senate accepts it. Otherwise, the policy is `2 S - q`, for which the Senate is
indifferent. -/
theorem IsLegislation.law_propose_eq (h : L.IsLegislation q σ) (hPH : L.president ≤ L.house)
    (hHS : L.house ≤ L.senate) (hSq : L.senate ≤ q) :
    σ.law q σ.propose = max L.house (2 * L.senate - q) := by
  set z := σ.law q σ.propose with hz
  have hS : |z - L.senate| ≤ |q - L.senate| := (h.approve _).2
  rw [abs_of_nonneg (sub_nonneg.2 hSq), abs_le] at hS
  -- All policies between the result and the status quo would pass.
  have hx (x : ℝ) (h₁ : max L.house (2 * L.senate - q) < x) (h₂ : x < q) :
      |z - L.house| ≤ x - L.house := by
    obtain ⟨h₃, h₄⟩ := max_lt_iff.1 h₁
    have hlaw : σ.law q x = x := by
      refine h.law_eq_self ?_ (Or.inl ?_)
      · rw [abs_of_nonneg (sub_nonneg.2 hSq), abs_lt]
        constructor <;> linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    have := h.propose x
    rwa [hlaw, abs_of_pos (sub_pos.2 h₃)] at this
  have hle : max L.house (2 * L.senate - q) ≤ q := max_le (hHS.trans hSq) (by linarith)
  have hmax : |z - L.house| ≤ max L.house (2 * L.senate - q) - L.house := by
    obtain hlt | heq := hle.lt_or_eq
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨x, h₁, h₂⟩ := exists_between (lt_min hlt (lt_add_of_pos_right _ hε))
      have := hx x h₁ (h₂.trans_le (min_le_left _ _))
      have := h₂.trans_le (min_le_right _ _)
      linarith
    · have hq : σ.law q q = q := LawPlan.law_eq_or.elim id id
      have := h.propose q
      rw [hq, abs_of_nonneg (sub_nonneg.2 (hHS.trans hSq))] at this
      rwa [heq]
  rw [abs_le] at hmax
  refine le_antisymm (by linarith) ?_
  obtain h' | h' := le_total L.house (2 * L.senate - q)
  · rw [max_eq_right h']
    linarith
  · rw [max_eq_left h'] at hmax ⊢
    linarith

/-! ### The delegation game -/

/-- An equilibrium of the **delegation game.** The agency has the ideal point of the President. It
chooses the policy `y`, and the plan `σ y` is then an equilibrium of the legislation game with the
status quo `y`. -/
structure IsDelegation (L : Lawmakers V W) (y : ℝ) (σ : ℝ → LawPlan) : Prop where
  /-- After each policy of the agency, there is an equilibrium. -/
  legislation : ∀ q, L.IsLegislation q (σ q)
  /-- No other policy is better for the agency. -/
  best : ∀ q, |(σ y).law y (σ y).propose - L.president| ≤
    |(σ q).law q (σ q).propose - L.president|

/-- The assumptions on the ideal points for the delegation game. The number `h` is the ideal point
of the member of the House who decides if there are two thirds: this member and all members to the
right are two thirds, but without this member, they are not. The corresponding member of the Senate
is not to the left of `h`. -/
structure IsPivot (L : Lawmakers V W) (h : ℝ) : Prop where
  /-- The member is to the right of the President. -/
  president_le : L.president ≤ h
  /-- The member is to the left of the median of the House. -/
  lt_house : h < L.house
  /-- The Senate is to the right of the House. -/
  house_le_senate : L.house ≤ L.senate
  /-- Two thirds of the House are at `h` or to the right. -/
  house_right : TwoThirds fun v => h ≤ L.houseMember v
  /-- More than a third of the House is at `h` or to the left. -/
  house_left : Nat.card V < 3 * Nat.card {v // L.houseMember v ≤ h}
  /-- Two thirds of the Senate are at `h` or to the right. -/
  senate_right : TwoThirds fun w => h ≤ L.senateMember w

/-- If the agency chooses `h`, then no law changes this. -/
theorem IsPivot.law_propose_eq_self [Finite V] {h : ℝ} (hh : L.IsPivot h)
    (hσ : L.IsLegislation h σ) : σ.law h σ.propose = h := by
  by_contra hne
  have h₀ : |σ.law h σ.propose - L.house| ≤ |h - L.house| := by
    have := hσ.propose h
    rwa [LawPlan.law_eq_or.elim id id] at this
  have h₁ : h < σ.law h σ.propose := by
    rw [abs_of_neg (sub_neg.2 hh.lt_house), abs_le] at h₀
    exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
  obtain hP | ⟨hH, -⟩ := (hσ.of_law_ne hne).2
  · rw [abs_of_nonneg (sub_nonneg.2 (hh.president_le.trans h₁.le)),
      abs_of_nonneg (sub_nonneg.2 hh.president_le)] at hP
    linarith
  · obtain ⟨v, hv, hv'⟩ := hH.exists_and hh.house_left
    rw [abs_of_nonneg (sub_nonneg.2 (hv'.trans h₁.le)), abs_of_nonneg (sub_nonneg.2 hv')] at hv
    linarith

/-- If the agency chooses another policy than `h`, then the result is to the right of `h`. -/
theorem IsPivot.lt_law_propose [Finite V] [Finite W] {h : ℝ} (hh : L.IsPivot h) (hq : q ≠ h)
    (hσ : L.IsLegislation q σ) : h < σ.law q σ.propose := by
  have hP := hh.president_le
  have hH := hh.lt_house
  have hS := hh.house_le_senate
  by_contra! hle
  have hdist : L.house - h ≤ |σ.law q σ.propose - L.house| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  obtain hq | hq := hq.lt_or_gt
  · -- Two thirds would accept a policy that is a bit to the right of `h`.
    obtain ⟨x, h₁, h₂⟩ := exists_between (lt_min hH (show h < 2 * h - q by linarith))
    obtain ⟨h₂, h₃⟩ := lt_min_iff.1 h₂
    have hpref (c : ℝ) (hc : h ≤ c) : |x - c| < |q - c| := by
      rw [abs_of_neg (show q - c < 0 by linarith), abs_lt]
      constructor <;> linarith
    have hx := hσ.propose x
    rw [hσ.law_eq_self (hpref _ (hH.le.trans hS)) (Or.inr
      ⟨hh.house_right.mono fun v hv => hpref _ hv, hh.senate_right.mono fun w hw => hpref _ hw⟩),
      abs_of_neg (sub_neg.2 h₂)] at hx
    linarith
  · -- The House would prefer the status quo or its own ideal point.
    have h₀ := hσ.propose q
    rw [LawPlan.law_eq_or.elim id id] at h₀
    have hq' : L.house < q := by
      by_contra! hq'
      rw [abs_of_nonpos (sub_nonpos.2 hq')] at h₀
      linarith
    have hne : σ.law q σ.propose ≠ q := by linarith
    have h₁ := (hσ.of_law_ne hne).1
    have h₂ : |L.house - L.senate| < |q - L.senate| := by
      refine lt_of_lt_of_le ?_ h₁
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    have hx := hσ.propose L.house
    rw [hσ.law_eq_self h₂ (Or.inl ?_), sub_self, abs_zero] at hx
    · linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- **The result of delegation.** The agency chooses the ideal point `h` of the member of the House
who decides if two thirds agree, and no new law follows. The old status quo does not matter. -/
theorem IsDelegation.result_eq [Finite V] [Finite W] {h y : ℝ} {σ : ℝ → LawPlan}
    (hσ : L.IsDelegation y σ) (hh : L.IsPivot h) : y = h ∧ (σ y).law y (σ y).propose = h := by
  have hy : y = h := by
    by_contra hy
    have h₁ := hh.lt_law_propose hy (hσ.legislation y)
    have h₂ := hσ.best h
    rw [hh.law_propose_eq_self (hσ.legislation h), abs_of_nonneg (sub_nonneg.2 hh.president_le),
      abs_of_nonneg (by linarith [hh.president_le])] at h₂
    linarith
  subst hy
  exact ⟨rfl, hh.law_propose_eq_self (hσ.legislation _)⟩

/-- The delegation game has an equilibrium. -/
theorem IsPivot.exists_isDelegation [Finite V] [Finite W] {h : ℝ} (hh : L.IsPivot h) :
    ∃ σ, L.IsDelegation h σ := by
  choose σ hσ using L.exists_isLegislation
  refine ⟨σ, hσ, fun q => ?_⟩
  have hP := hh.president_le
  rw [hh.law_propose_eq_self (hσ h), abs_of_nonneg (sub_nonneg.2 hP)]
  by_cases hq : q = h
  · rw [hq, hh.law_propose_eq_self (hσ h), abs_of_nonneg (sub_nonneg.2 hP)]
  · have := hh.lt_law_propose hq (hσ q)
    rw [abs_of_nonneg (by linarith)]
    linarith

end Lawmakers

/-! ### The veto games -/

open scoped Classical in
/-- The policy after the proposal `y` of the agency: it is adopted or the status quo `q` stays. -/
noncomputable def adopted (q : ℝ) (accept : ℝ → Prop) (y : ℝ) : ℝ := if accept y then y else q

theorem adopted_eq_or {q : ℝ} {accept : ℝ → Prop} {y : ℝ} :
    adopted q accept y = y ∨ adopted q accept y = q := by
  unfold adopted
  split_ifs <;> simp

/-- An equilibrium of the **game with a veto of one house.** An agency with the ideal point `P`
proposes `y`. A house with the ideal point `c` accepts it, or keeps the status quo `q`. -/
structure IsVetoGame (P c q y : ℝ) (accept : ℝ → Prop) : Prop where
  /-- The house makes a best decision after each proposal. -/
  reply : ∀ x, |adopted q accept x - c| ≤ |x - c| ∧ |adopted q accept x - c| ≤ |q - c|
  /-- The agency makes a best proposal. -/
  propose : ∀ x, |adopted q accept y - P| ≤ |adopted q accept x - P|

/-- An equilibrium of the **game with a veto of both houses.** An agency with the ideal point `P`
proposes `y`. If the House, with the ideal point `H`, does not accept it, then the Senate decides,
with the ideal point `S`. -/
structure IsTwoHouseVeto (P H S q y : ℝ) (house senate : ℝ → Prop) : Prop where
  /-- The Senate makes a best decision after each proposal that the House rejects. -/
  senate_best : ∀ x, |adopted q senate x - S| ≤ |x - S| ∧ |adopted q senate x - S| ≤ |q - S|
  /-- The House makes a best decision after each proposal. -/
  house_best : ∀ x, |adopted q (fun x => house x ∨ senate x) x - H| ≤ |x - H| ∧
    |adopted q (fun x => house x ∨ senate x) x - H| ≤ |adopted q senate x - H|
  /-- The agency makes a best proposal. -/
  propose : ∀ x, |adopted q (fun x => house x ∨ senate x) y - P| ≤
    |adopted q (fun x => house x ∨ senate x) x - P|

/-- If the agency can get exactly the policies from `2 c - q` to `q`, up to the left end, then it
gets the best one of them. -/
private theorem eq_max_of_forall {P c q z : ℝ} {f : ℝ → ℝ} (hP : P ≤ q) (hc : c ≤ q)
    (hz : 2 * c - q ≤ z) (hf : ∀ x, 2 * c - q < x → x < q → f x = x) (hq : f q = q)
    (hbest : ∀ x, |z - P| ≤ |f x - P|) : z = max P (2 * c - q) := by
  have hmax : |z - P| ≤ max P (2 * c - q) - P := by
    obtain hlt | heq := (max_le hP (show 2 * c - q ≤ q by linarith)).lt_or_eq
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨x, h₁, h₂⟩ := exists_between (lt_min hlt (lt_add_of_pos_right _ hε))
      obtain ⟨h₃, h₄⟩ := max_lt_iff.1 h₁
      have := hbest x
      rw [hf x h₄ (h₂.trans_le (min_le_left _ _)), abs_of_pos (sub_pos.2 h₃)] at this
      have := h₂.trans_le (min_le_right _ _)
      linarith
    · have := hbest q
      rwa [hq, abs_of_nonneg (sub_nonneg.2 hP), ← heq] at this
  rw [abs_le] at hmax
  refine le_antisymm (by linarith) ?_
  obtain h' | h' := le_total P (2 * c - q)
  · rwa [max_eq_right h']
  · rw [max_eq_left h'] at hmax ⊢
    linarith

/-- **The result with a veto of one house.** The agency gets its ideal point, if the house accepts
it. Otherwise, the house is indifferent between the policy and the status quo. -/
theorem IsVetoGame.result_eq {P c q y : ℝ} {accept : ℝ → Prop} (h : IsVetoGame P c q y accept)
    (hP : P ≤ q) (hc : c ≤ q) : adopted q accept y = max P (2 * c - q) := by
  refine eq_max_of_forall hP hc ?_ (fun x h₁ h₂ => ?_) ((or_self_iff).1 adopted_eq_or) h.propose
  · have := (h.reply y).2
    rw [abs_of_nonneg (sub_nonneg.2 hc), abs_le] at this
    linarith
  · refine adopted_eq_or.resolve_right fun h₃ => ?_
    have := (h.reply x).1
    rw [h₃, abs_of_nonneg (sub_nonneg.2 hc), le_abs] at this
    obtain _ | _ := this <;> linarith

/-- **The result with a veto of both houses.** It is the same as if only the House had a veto,
because the House is closer to the President than the Senate. -/
theorem IsTwoHouseVeto.result_eq {P H S q y : ℝ} {house senate : ℝ → Prop}
    (h : IsTwoHouseVeto P H S q y house senate) (hP : P ≤ q) (hHS : H ≤ S) (hS : S ≤ q) :
    adopted q (fun x => house x ∨ senate x) y = max P (2 * H - q) := by
  have hH := hHS.trans hS
  refine eq_max_of_forall hP hH ?_ (fun x h₁ h₂ => ?_) ((or_self_iff).1 adopted_eq_or) h.propose
  · -- The result of the vote in the Senate is not to the left of `2 S - q`.
    have h₁ := (h.senate_best y).2
    have h₂ := (h.house_best y).2
    rw [abs_of_nonneg (sub_nonneg.2 hS), abs_le] at h₁
    have h₃ : |adopted q senate y - H| ≤ q - H := by
      rw [abs_le]
      constructor <;> linarith
    have := (abs_le.1 (h₂.trans h₃)).1
    linarith
  · refine adopted_eq_or.resolve_right fun h₃ => ?_
    have := (h.house_best x).1
    rw [h₃, abs_of_nonneg (sub_nonneg.2 hH), le_abs] at this
    obtain _ | _ := this <;> linarith

/-- No policy to the right of `2 c - q` is better for the agency than the larger one of `P` and
`2 c - q`. -/
private theorem abs_max_sub_le {P c q z : ℝ} (hz : 2 * c - q ≤ z) :
    |max P (2 * c - q) - P| ≤ |z - P| := by
  obtain h | h := le_total P (2 * c - q)
  · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left h, sub_self, abs_zero]
    exact abs_nonneg _

private theorem abs_max_sub_le_abs {P c q : ℝ} (hP : P ≤ q) (hc : c ≤ q) :
    |max P (2 * c - q) - c| ≤ |q - c| := by
  have hq : max P (2 * c - q) ≤ q := max_le hP (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 hc), abs_le]
  constructor <;> linarith [le_max_right P (2 * c - q)]

/-- The game with a veto of one house has an equilibrium. -/
theorem exists_isVetoGame {P c q : ℝ} (hP : P ≤ q) (hc : c ≤ q) :
    ∃ accept, IsVetoGame P c q (max P (2 * c - q)) accept := by
  refine ⟨fun x => |x - c| ≤ |q - c|, fun x => ?_, fun x => ?_⟩
  · unfold adopted
    split_ifs with h
    exacts [⟨le_rfl, h⟩, ⟨(not_le.1 h).le, le_rfl⟩]
  · rw [show adopted q (fun x => |x - c| ≤ |q - c|) (max P (2 * c - q)) = _ from
      ite_eq_left (abs_max_sub_le_abs hP hc)]
    refine abs_max_sub_le ?_
    unfold adopted
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.2 hc), abs_le] at h
      linarith
    · linarith

/-- The game with a veto of both houses has an equilibrium. -/
theorem exists_isTwoHouseVeto {P H S q : ℝ} (hP : P ≤ q) (hHS : H ≤ S) (hS : S ≤ q) :
    ∃ house senate, IsTwoHouseVeto P H S q (max P (2 * H - q)) house senate := by
  have hH := hHS.trans hS
  refine ⟨fun x => |x - H| ≤ |q - H|, fun x => |x - S| ≤ |q - S|, fun x => ?_, fun x => ?_,
    fun x => ?_⟩
  · unfold adopted
    split_ifs with h
    exacts [⟨le_rfl, h⟩, ⟨(not_le.1 h).le, le_rfl⟩]
  · by_cases h : |x - H| ≤ |q - H|
    · rw [show adopted q (fun x => |x - H| ≤ |q - H| ∨ |x - S| ≤ |q - S|) x = x from
        ite_eq_left (Or.inl h)]
      refine ⟨le_rfl, ?_⟩
      obtain h' | h' := adopted_eq_or (q := q) (accept := fun x => |x - S| ≤ |q - S|) (y := x) <;>
        rw [h']
      exact h
    · rw [show adopted q (fun x => |x - H| ≤ |q - H| ∨ |x - S| ≤ |q - S|) x =
        adopted q (fun x => |x - S| ≤ |q - S|) x by simp only [adopted, h, false_or]]
      refine ⟨?_, le_rfl⟩
      obtain h' | h' := adopted_eq_or (q := q) (accept := fun x => |x - S| ≤ |q - S|) (y := x) <;>
        rw [h']
      exact (not_le.1 h).le
  · rw [show adopted q (fun x => |x - H| ≤ |q - H| ∨ |x - S| ≤ |q - S|) (max P (2 * H - q)) = _ from
      ite_eq_left (Or.inl (abs_max_sub_le_abs hP hH))]
    refine abs_max_sub_le ?_
    unfold adopted
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.2 hH), abs_of_nonneg (sub_nonneg.2 hS), abs_le, abs_le] at h
      obtain h | h := h <;> linarith
    · linarith

end

end GameTheoryLib
