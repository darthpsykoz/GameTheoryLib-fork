module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Tactic.Linarith

/-!
# Mistakes with information

In each state, a person thinks that certain states are possible. If they make no mistakes, then
these sets form a partition. But people forget, or they do not notice what they do not know. Then
the sets can overlap.

There are three conditions on the sets. The true state is always possible. A person who knows
something knows that they know it. And of two sets that overlap, one contains the other. More
information is never harmful for the decisions of a person exactly if all three conditions are true.

With several persons, fewer conditions are enough. For persons with the same prior, it cannot be
public that all of them expect to win a bet, if the first and the third condition are true. They
cannot agree to disagree, if the first and the second condition are true.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras

variable {N Ω : Type*} {P : Ω → Set Ω} {p : StdSimplex ℝ Ω} {E : Set Ω}

/-- The person never excludes the true state.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
@[expose] def IsNondeluded (P : Ω → Set Ω) : Prop := ∀ ω, ω ∈ P ω

/-- If the person knows something, then they know that they know it.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
@[expose] def KnowsThatKnows (P : Ω → Set Ω) : Prop := ∀ ω, ∀ ω' ∈ P ω, P ω' ⊆ P ω

/-- If two information sets have a common state, then one of them contains the other.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
@[expose] def IsNested (P : Ω → Set Ω) : Prop :=
  ∀ ω ω', (P ω ∩ P ω').Nonempty → P ω ⊆ P ω' ∨ P ω' ⊆ P ω

/-- Whenever the event `E` occurs, the person knows it. An event that is self-evident for all
persons is public.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 5. -/
@[expose] def IsSelfEvident (P : Ω → Set Ω) (E : Set Ω) : Prop := ∀ ω ∈ E, P ω ⊆ E

/-- The decision rule `f` only depends on the information, and the action is best given the
information in each state. The person takes the information at face value: they use the prior `p`
on the set `P ω`.

Reference: Geanakoplos, *Common Knowledge* (1994), Sections 9 and 17. -/
@[expose] def IsOptimalRule {A : Type*} (P : Ω → Set Ω) (p : StdSimplex ℝ Ω) (u : A → Ω → ℝ)
    (f : Ω → A) : Prop :=
  (∀ ω ω', P ω = P ω' → f ω = f ω') ∧
    ∀ ω a, p.iConvexComb ((P ω).indicator (u a)) ≤ p.iConvexComb ((P ω).indicator (u (f ω)))

/-- A partition satisfies all three conditions. -/
theorem isNondeluded_setoid (r : Setoid Ω) : IsNondeluded fun ω => {ω' | r ω ω'} := r.refl

/-- A partition satisfies all three conditions. -/
theorem knowsThatKnows_setoid (r : Setoid Ω) : KnowsThatKnows fun ω => {ω' | r ω ω'} :=
  fun _ _ h _ h' => r.trans h h'

/-- A partition satisfies all three conditions. -/
theorem isNested_setoid (r : Setoid Ω) : IsNested fun ω => {ω' | r ω ω'} :=
  fun _ _ ⟨_, h, h'⟩ => .inl fun _ hx => r.trans h' (r.trans (r.symm h) hx)

/-- In a nonempty set, some state has an information set that is not inside a larger one. -/
private theorem exists_maximal [Finite Ω] (hE : E.Nonempty) :
    ∃ ω ∈ E, ∀ ω' ∈ E, P ω ⊆ P ω' → P ω' = P ω := by
  obtain ⟨ω, hω, h⟩ := E.toFinite.exists_maximalFor P E hE
  exact ⟨ω, hω, fun ω' hω' h' => (h hω' h').antisymm h'⟩

/-- Without a largest information set, the rest of a self-evident event is self-evident. -/
private theorem IsNested.isSelfEvident_diff (hN : IsNested P) (h0 : IsNondeluded P)
    (hE : IsSelfEvident P E) {ω : Ω} (hmax : ∀ ω' ∈ E, P ω ⊆ P ω' → P ω' = P ω) :
    IsSelfEvident P (E \ P ω) := by
  refine fun ω' hω' x hx => ⟨hE ω' hω'.1 hx, fun hx' => hω'.2 ?_⟩
  rcases hN ω' ω ⟨x, hx, hx'⟩ with h | h
  · exact h (h0 ω')
  · exact hmax ω' hω'.1 h ▸ h0 ω'

/-- The same is true without the states that have this largest information set. -/
private theorem KnowsThatKnows.isSelfEvident_diff (hK : KnowsThatKnows P) (hE : IsSelfEvident P E)
    {ω : Ω} (hmax : ∀ ω' ∈ E, P ω ⊆ P ω' → P ω' = P ω) :
    IsSelfEvident P (E \ {ω' | P ω' = P ω}) := by
  refine fun ω' hω' x hx => ⟨hE ω' hω'.1 hx, fun hx' : P x = P ω => hω'.2 ?_⟩
  exact hmax ω' hω'.1 (hx' ▸ hK ω' x hx)

section Sums

variable [Fintype Ω]

open Classical in
private theorem iConvexComb_indicator_eq_sum (p : StdSimplex ℝ Ω) (S : Set Ω) (f : Ω → ℝ) :
    p.iConvexComb (S.indicator f) = ∑ ω with ω ∈ S, p.weights ω * f ω := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp), Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ S <;> simp [h]

private theorem iConvexComb_indicator_eq_sum_indicator (p : StdSimplex ℝ Ω) (S : Set Ω)
    (f : Ω → ℝ) :
    p.iConvexComb (S.indicator f) = ∑ ω, S.indicator (fun ω => p.weights ω * f ω) ω := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ S <;> simp [h]

private theorem sum_diff (S T : Set Ω) (h : T ⊆ S) (x : Ω → ℝ) :
    ∑ ω, S.indicator x ω = ∑ ω, T.indicator x ω + ∑ ω, (S \ T).indicator x ω := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hT : ω ∈ T
  · simp [hT, h hT]
  · by_cases hS : ω ∈ S <;> simp [hT, hS]

private theorem sum_nonneg_of_isSelfEvident (h0 : IsNondeluded P) (hN : IsNested P) {x : Ω → ℝ}
    (E : Set Ω) (hE : IsSelfEvident P E) (hx : ∀ ω ∈ E, 0 ≤ ∑ ω', (P ω).indicator x ω') :
    0 ≤ ∑ ω, E.indicator x ω := by
  induction E using WellFoundedLT.induction with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨ω, hω, hmax⟩ := exists_maximal (P := P) hne
    rw [sum_diff E (P ω) (hE ω hω)]
    exact add_nonneg (hx ω hω) (ih _ (Set.sdiff_ssubset_left_iff.2 ⟨ω, hω, h0 ω⟩)
      (hN.isSelfEvident_diff h0 hE hmax) fun ω' h => hx ω' h.1)

private theorem sum_eq_zero_of_isSelfEvident (h0 : IsNondeluded P) (hK : KnowsThatKnows P)
    {x : Ω → ℝ} (E : Set Ω) (hE : IsSelfEvident P E)
    (hx : ∀ ω ∈ E, ∑ ω', (P ω).indicator x ω' = 0) : ∑ ω, E.indicator x ω = 0 := by
  induction E using WellFoundedLT.induction with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨ω, hω, hmax⟩ := exists_maximal (P := P) hne
    have hT : {ω' | P ω' = P ω} ⊆ P ω := fun ω' (h : P ω' = P ω) => h ▸ h0 ω'
    have hPE := hE ω hω
    have h₁ := ih _ (Set.sdiff_ssubset_left_iff.2 ⟨ω, hω, rfl⟩)
      (hK.isSelfEvident_diff hE hmax) (fun ω' h => hx ω' h.1)
    have h₂ := ih _ ((Set.sdiff_ssubset_left_iff.2
      ⟨ω, h0 ω, rfl⟩ : P ω \ {ω' | P ω' = P ω} ⊂ P ω).trans_subset hPE)
      (hK.isSelfEvident_diff (hK ω) fun ω' h => hmax ω' (hPE h))
      (fun ω' h => hx ω' (hPE h.1))
    have h₃ := sum_diff (P ω) _ hT x
    rw [hx ω hω, h₂] at h₃
    rw [sum_diff E _ (hT.trans hPE), h₁, ← h₃]

private theorem sum_le_sum_rule {A : Type*} (h0 : IsNondeluded P) (hK : KnowsThatKnows P)
    (hN : IsNested P) {v : A → Ω → ℝ} {f : Ω → A} (hf : ∀ ω ω', P ω = P ω' → f ω = f ω')
    (hopt : ∀ ω a, ∑ ω', (P ω).indicator (v a) ω' ≤ ∑ ω', (P ω).indicator (v (f ω)) ω')
    (E : Set Ω) (hE : IsSelfEvident P E) (a : A) :
    ∑ ω, E.indicator (v a) ω ≤ ∑ ω, E.indicator (fun ω => v (f ω) ω) ω := by
  induction E using WellFoundedLT.induction generalizing a with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨ω, hω, hmax⟩ := exists_maximal (P := P) hne
    have hT : {ω' | P ω' = P ω} ⊆ P ω := fun ω' (h : P ω' = P ω) => h ▸ h0 ω'
    have hPE := hE ω hω
    -- Outside the largest set
    have h₁ := ih _ (Set.sdiff_ssubset_left_iff.2 ⟨ω, hω, h0 ω⟩)
      (hN.isSelfEvident_diff h0 hE hmax) a
    -- Inside this set, but with better information
    have h₂ := ih _ ((Set.sdiff_ssubset_left_iff.2
      ⟨ω, h0 ω, rfl⟩ : P ω \ {ω' | P ω' = P ω} ⊂ P ω).trans_subset hPE)
      (hK.isSelfEvident_diff (hK ω) fun ω' h => hmax ω' (hPE h)) (f ω)
    have h₃ : ∑ ω', {ω' | P ω' = P ω}.indicator (fun ω' => v (f ω') ω') ω' =
        ∑ ω', {ω' | P ω' = P ω}.indicator (v (f ω)) ω' := by
      refine congrArg (Finset.univ.sum ·) (Set.indicator_congr fun ω' h => ?_)
      rw [hf ω' ω h]
    have h₄ := sum_diff (P ω) _ hT (v (f ω))
    have h₅ := sum_diff (P ω) _ hT fun ω' => v (f ω') ω'
    rw [sum_diff E _ hPE, sum_diff E _ hPE]
    linarith [hopt ω a]

end Sums

section Decisions

variable {A : Type*} {u : A → Ω → ℝ} {f : Ω → A}

/-- Let the three conditions hold. In a self-evident event, the decisions with the information are
on average at least as good as any single action.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
theorem IsOptimalRule.iConvexComb_indicator_le [Finite Ω] (hf : IsOptimalRule P p u f)
    (h0 : IsNondeluded P) (hK : KnowsThatKnows P) (hN : IsNested P) (hE : IsSelfEvident P E)
    (a : A) :
    p.iConvexComb (E.indicator (u a)) ≤ p.iConvexComb (E.indicator fun ω => u (f ω) ω) := by
  classical
  have := Fintype.ofFinite Ω
  rw [iConvexComb_indicator_eq_sum_indicator, iConvexComb_indicator_eq_sum_indicator]
  refine sum_le_sum_rule (v := fun a ω => p.weights ω * u a ω) h0 hK hN hf.1 (fun ω a => ?_) E hE a
  rw [← iConvexComb_indicator_eq_sum_indicator, ← iConvexComb_indicator_eq_sum_indicator]
  exact hf.2 ω a

/-- **More information is not harmful**, if the three conditions hold. Let `r` be a partition that
is coarser than the information `P`. Then the best decisions with `P` are on average at least as
good as any decisions `g` that only depend on `r`.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
theorem IsOptimalRule.iConvexComb_le [Finite Ω] (hf : IsOptimalRule P p u f)
    (h0 : IsNondeluded P) (hK : KnowsThatKnows P) (hN : IsNested P) {r : Setoid Ω}
    (hr : ∀ ω, ∀ ω' ∈ P ω, r ω ω') {g : Ω → A} (hg : ∀ ω ω', r ω ω' → g ω = g ω') :
    (p.iConvexComb fun ω => u (g ω) ω) ≤ p.iConvexComb fun ω => u (f ω) ω := by
  classical
  have := Fintype.ofFinite Ω
  -- Add up over the cells of `r`.
  have key (y : Ω → ℝ) : p.iConvexComb y =
      ∑ c : Quotient r, p.iConvexComb ({ω | Quotient.mk r ω = c}.indicator y) := by
    simp only [iConvexComb_indicator_eq_sum_indicator]
    rw [Finset.sum_comm, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [Set.indicator_apply]
  rw [key, key fun ω => u (f ω) ω]
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨ω₀, rfl⟩ := Quotient.exists_rep c
  refine le_of_eq_of_le ?_ (hf.iConvexComb_indicator_le h0 hK hN
    (fun ω hω ω' hω' => (Quotient.sound (r.symm (hr ω ω' hω'))).trans hω) (g ω₀))
  refine congrArg p.iConvexComb (Set.indicator_congr fun ω hω => ?_)
  rw [hg ω ω₀ (Quotient.exact hω)]

end Decisions

section Converse

open Classical in
/-- The bet `x` is bad on average, but the person accepts it in some states. -/
private theorem exists_bad_bet [Fintype Ω] {x : Ω → ℝ} {b : Ω → Bool}
    (hb : ∀ ω ω', P ω = P ω' → b ω = b ω')
    (h₁ : ∀ ω, b ω = true → 0 ≤ ∑ ω' with ω' ∈ P ω, x ω')
    (h₂ : ∀ ω, b ω = false → ∑ ω' with ω' ∈ P ω, x ω' ≤ 0)
    (hneg : ∑ ω, (if b ω then x ω else 0) < 0) {r : Setoid Ω}
    (hr : ∀ ω, ∑ ω' with r ω ω', x ω' ≤ 0) :
    ∃ p : StdSimplex ℝ Ω, (∀ ω, 0 < p.weights ω) ∧ ∃ (u : Bool → Ω → ℝ) (f g : Ω → Bool),
      IsOptimalRule P p u f ∧ IsOptimalRule (fun ω => {ω' | r ω ω'}) p u g ∧
      (p.iConvexComb fun ω => u (f ω) ω) < p.iConvexComb fun ω => u (g ω) ω := by
  have : Nonempty Ω := by
    by_contra h
    have := not_nonempty_iff.1 h
    simp at hneg
  have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  let p : StdSimplex ℝ Ω := .barycenter
  have hp (ω : Ω) : p.weights ω = (Fintype.card Ω : ℝ)⁻¹ :=
    StdSimplex.weights_barycenter_apply ω
  have hsum (S : Set Ω) (y : Ω → ℝ) : p.iConvexComb (S.indicator y) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω with ω ∈ S, y ω := by
    rw [iConvexComb_indicator_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by rw [hp]
  have hc' : (0 : ℝ) < (Fintype.card Ω : ℝ)⁻¹ := inv_pos.2 hc
  refine ⟨p, fun ω => hp ω ▸ hc', fun a ω => if a then x ω else 0, b, fun _ => false,
    ⟨hb, fun ω a => ?_⟩, ⟨fun _ _ _ => rfl, fun ω a => ?_⟩, ?_⟩
  · rw [hsum, hsum]
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    cases a <;> cases h : b ω <;> simp [h₁, h₂, h]
  · rw [hsum, hsum]
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    cases a <;> simp [hr ω]
  · rw [iConvexComb_eq_sum, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul, hp, ← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left (by simpa using hneg) hc'

/-- **If one of the three conditions fails, then more information can be harmful.** There is a
prior with a positive probability of each state, and a decision between two actions, such that the
best decisions with the information `P` are on average worse than the best decisions with the
coarser partition `r`.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
theorem exists_isOptimalRule_lt [Finite Ω] {r : Setoid Ω} (hr : ∀ ω, ∀ ω' ∈ P ω, r ω ω')
    (h : ¬ (IsNondeluded P ∧ KnowsThatKnows P ∧ IsNested P)) :
    ∃ p : StdSimplex ℝ Ω, (∀ ω, 0 < p.weights ω) ∧ ∃ (u : Bool → Ω → ℝ) (f g : Ω → Bool),
      IsOptimalRule P p u f ∧ IsOptimalRule (fun ω => {ω' | r ω ω'}) p u g ∧
      (p.iConvexComb fun ω => u (f ω) ω) < p.iConvexComb fun ω => u (g ω) ω := by
  classical
  have := Fintype.ofFinite Ω
  by_cases h0 : IsNondeluded P
  swap
  · -- The person accepts a loss in a state that they exclude.
    obtain ⟨a, ha⟩ := not_forall.1 h0
    refine exists_bad_bet (x := fun ω => if ω = a then -1 else 0) (b := fun ω => P ω = P a)
      (fun ω ω' h => by simp [h]) (fun ω hω => ?_) (fun ω _ => ?_) ?_ fun ω => ?_
    · have hω : P ω = P a := by simpa using hω
      simp [Finset.sum_ite_eq', hω, ha]
    · rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    · rw [Finset.sum_eq_single a (by simp +contextual) (by simp)]
      simp
    · rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
  by_cases hK : KnowsThatKnows P
  swap
  · -- The state `b` would be good, but there the person thinks of the bad state `c`.
    simp only [KnowsThatKnows, not_forall, Set.not_subset] at hK
    obtain ⟨a, b, hb, c, hc, hc'⟩ := hK
    have hab : a ≠ b := fun h => hc' (h ▸ hc)
    have hac : a ≠ c := fun h => hc' (h ▸ h0 a)
    have hbc : b ≠ c := fun h => hc' (h ▸ hb)
    have hsum (S : Finset Ω) : ∑ ω ∈ S, ((if ω = b then (1 : ℝ) else 0) -
        (if ω = a then 1 else 0) - if ω = c then 1 else 0) =
        (if b ∈ S then 1 else 0) - (if a ∈ S then 1 else 0) - if c ∈ S then 1 else 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    refine exists_bad_bet (x := fun ω => (if ω = b then (1 : ℝ) else 0) -
      (if ω = a then 1 else 0) - if ω = c then 1 else 0)
      (b := fun ω => (P ω = P a) ∨ (0 ≤ ∑ ω' with ω' ∈ P ω, ((if ω' = b then (1 : ℝ) else 0) -
        (if ω' = a then 1 else 0) - if ω' = c then 1 else 0)) ∧ P ω ≠ P b ∧ P ω ≠ P c)
      (fun ω ω' h => by simp [h]) (fun ω hω => ?_) (fun ω hω => ?_) ?_ fun ω => ?_
    · rcases (by simpa only [decide_eq_true_eq] using hω) with h | h
      · rw [hsum]
        simp [h, hb, h0 a, hc']
      · exact h.1
    · have hω := (by simpa only [decide_eq_false_iff_not] using hω)
      push Not at hω
      by_contra! h
      by_cases hPb : P ω = P b
      · rw [hsum] at h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPb, h0 b, hc, ite_true] at h
        split_ifs at h <;> linarith
      · have hPc := hω.2 h.le hPb
        rw [hsum] at h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPc, h0 c, ite_true] at h
        split_ifs at h <;> linarith
    · have hPb : P b ≠ P a := fun h => hc' (h ▸ hc)
      have hPc : P c ≠ P a := fun h => hc' (h ▸ h0 c)
      rw [Finset.sum_eq_single a]
      · simp [hab, hac]
      · intro ω _ hω
        by_cases h₁ : ω = b
        · simp [h₁, hPb]
        by_cases h₂ : ω = c
        · simp [h₂, hPc]
        simp [h₁, h₂, hω]
      · simp
    · rw [hsum]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h₁ : r ω b
      · simp [h₁, r.trans h₁ (r.symm (hr a b hb)), r.trans h₁ (hr b c hc)]
      · simp only [h₁, ite_false]
        split_ifs <;> norm_num
  · -- The state `c` is good. In `a` and in `b` the person does not exclude it.
    have hN : ¬ IsNested P := fun hN => h ⟨h0, hK, hN⟩
    simp only [IsNested, not_forall, not_or] at hN
    obtain ⟨a, b, ⟨c, hca, hcb⟩, hab, hba⟩ := hN
    have ha : a ∉ P b := fun h => hab (hK b a h)
    have hb : b ∉ P a := fun h => hba (hK a b h)
    have hac : a ≠ c := fun h => ha (h ▸ hcb)
    have hbc : b ≠ c := fun h => hb (h ▸ hca)
    have hne : a ≠ b := fun h => ha (h ▸ h0 a)
    have hac' : a ∉ P c := fun h => ha (hK b c hcb h)
    have hbc' : b ∉ P c := fun h => hb (hK a c hca h)
    have hsum (S : Finset Ω) : ∑ ω ∈ S, ((if ω = c then (1 : ℝ) else 0) -
        (if ω = a then 1 else 0) - if ω = b then 1 else 0) =
        (if c ∈ S then 1 else 0) - (if a ∈ S then 1 else 0) - if b ∈ S then 1 else 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    refine exists_bad_bet (x := fun ω => (if ω = c then (1 : ℝ) else 0) -
      (if ω = a then 1 else 0) - if ω = b then 1 else 0)
      (b := fun ω => 0 ≤ ∑ ω' with ω' ∈ P ω, ((if ω' = c then (1 : ℝ) else 0) -
        (if ω' = a then 1 else 0) - if ω' = b then 1 else 0))
      (fun ω ω' h => by simp [h]) (fun ω hω => by simpa using hω)
      (fun ω hω => (by simpa using hω : _ < _).le) ?_ fun ω => ?_
    · have hval (ω : Ω) : (if decide (0 ≤ ∑ ω' with ω' ∈ P ω, ((if ω' = c then (1 : ℝ) else 0) -
          (if ω' = a then 1 else 0) - if ω' = b then 1 else 0)) then
          ((if ω = c then (1 : ℝ) else 0) - (if ω = a then 1 else 0) - if ω = b then 1 else 0)
          else 0) =
          (if ω = c then (1 : ℝ) else 0) - (if ω = a then 1 else 0) - if ω = b then 1 else 0 := by
        rw [hsum]
        by_cases h₁ : ω = c
        · subst h₁
          simp [h0 ω, hac', hbc']
        by_cases h₂ : ω = a
        · subst h₂
          simp [h0 ω, hca, hb]
        by_cases h₃ : ω = b
        · subst h₃
          simp [h0 ω, hcb, ha]
        simp [h₁, h₂, h₃]
      rw [Finset.sum_congr rfl fun ω _ => hval ω, hsum]
      simp
    · rw [hsum]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h₁ : r ω c
      · simp [h₁, r.trans h₁ (r.symm (hr a c hca)), r.trans h₁ (r.symm (hr b c hcb))]
      · simp only [h₁, ite_false]
        split_ifs <;> norm_num

/-- **When is more information never harmful?** Exactly if the person never excludes the true
state, knows what they know, and has nested information.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
theorem forall_isOptimalRule_le_iff [Finite Ω] {r : Setoid Ω} (hr : ∀ ω, ∀ ω' ∈ P ω, r ω ω') :
    (∀ p : StdSimplex ℝ Ω, (∀ ω, 0 < p.weights ω) → ∀ (u : Bool → Ω → ℝ) (f g : Ω → Bool),
      IsOptimalRule P p u f → IsOptimalRule (fun ω => {ω' | r ω ω'}) p u g →
      (p.iConvexComb fun ω => u (g ω) ω) ≤ p.iConvexComb fun ω => u (f ω) ω) ↔
    IsNondeluded P ∧ KnowsThatKnows P ∧ IsNested P := by
  refine ⟨fun h => by_contra fun h' => ?_, fun ⟨h0, hK, hN⟩ p _ u f g hf hg => ?_⟩
  · obtain ⟨p, hp, u, f, g, hf, hg, hlt⟩ := exists_isOptimalRule_lt hr h'
    exact (h p hp u f g hf hg).not_gt hlt
  · exact hf.iConvexComb_le h0 hK hN hr fun ω ω' h => hg.1 ω ω' <| Set.ext fun _ =>
      ⟨fun h' => r.trans (r.symm h) h', fun h' => r.trans h h'⟩

end Converse

section Groups

variable {P : N → Ω → Set Ω}

/-- **No bets.** The persons have the same prior. Each of them never excludes the true state and has
nested information. Then no public event has a state, if all persons expect to win a bet in all its
states. It is not necessary that the persons know what they know.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
theorem exists_iConvexComb_indicator_nonpos [Finite Ω] [Fintype N] [Nonempty N]
    (h0 : ∀ i, IsNondeluded (P i)) (hN : ∀ i, IsNested (P i)) (hE : ∀ i, IsSelfEvident (P i) E)
    (hne : E.Nonempty) {x : N → Ω → ℝ} (hx : ∀ ω, ∑ i, x i ω ≤ 0) :
    ∃ i, ∃ ω ∈ E, p.iConvexComb ((P i ω).indicator (x i)) ≤ 0 := by
  classical
  have := Fintype.ofFinite Ω
  by_contra! h
  simp only [iConvexComb_indicator_eq_sum_indicator] at h
  have hpos (i : N) : 0 < ∑ ω, E.indicator (fun ω => p.weights ω * x i ω) ω := by
    obtain ⟨ω, hω, hmax⟩ := exists_maximal (P := P i) hne
    rw [sum_diff E (P i ω) (hE i ω hω)]
    exact add_pos_of_pos_of_nonneg (h i ω hω) (sum_nonneg_of_isSelfEvident (h0 i) (hN i) _
      ((hN i).isSelfEvident_diff (h0 i) (hE i) hmax) fun ω' h' => (h i ω' h'.1).le)
  have h₁ := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  rw [Finset.sum_comm] at h₁
  refine h₁.not_ge (Finset.sum_nonpos fun ω _ => ?_)
  by_cases hω : ω ∈ E
  · simpa [hω, ← Finset.mul_sum] using mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg ω) (hx ω)
  · simp [hω]

/-- If the expectation of `x` is `q` for the information in each state of a self-evident event,
then it is also `q` for the whole event. The person never excludes the true state and knows what
they know.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
theorem IsSelfEvident.iConvexComb_indicator_eq [Finite Ω] {P : Ω → Set Ω} (hE : IsSelfEvident P E)
    (h0 : IsNondeluded P) (hK : KnowsThatKnows P) {x : Ω → ℝ} {q : ℝ}
    (hx : ∀ ω ∈ E, p.iConvexComb ((P ω).indicator x) = eventWeight p (P ω) * q) :
    p.iConvexComb (E.indicator x) = eventWeight p E * q := by
  classical
  have := Fintype.ofFinite Ω
  have hsum (S : Set Ω) : ∑ ω, S.indicator (fun ω => p.weights ω * (x ω - q)) ω =
      p.iConvexComb (S.indicator x) - eventWeight p S * q := by
    rw [iConvexComb_indicator_eq_sum_indicator, eventWeight,
      iConvexComb_indicator_eq_sum_indicator, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω ∈ S <;> simp [h, mul_sub]
  have h := sum_eq_zero_of_isSelfEvident h0 hK (x := fun ω => p.weights ω * (x ω - q)) E hE
    fun ω hω => by rw [hsum, hx ω hω, sub_self]
  exact sub_eq_zero.1 ((hsum E).symm.trans h)

/-- **No disagreement.** Two persons have the same prior, never exclude the true state and know
what they know. Let the expectation of `x` be `q` for the first and `q'` for the second person in
all states of a public event with positive probability. Then `q = q'`. It is not necessary that the
information is nested.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 17. -/
theorem eq_of_isSelfEvident [Finite Ω] {i j : N} (h0 : ∀ i, IsNondeluded (P i))
    (hK : ∀ i, KnowsThatKnows (P i)) (hE : ∀ i, IsSelfEvident (P i) E) (hpos : 0 < eventWeight p E)
    {x : Ω → ℝ} {q q' : ℝ}
    (hi : ∀ ω ∈ E, p.iConvexComb ((P i ω).indicator x) = eventWeight p (P i ω) * q)
    (hj : ∀ ω ∈ E, p.iConvexComb ((P j ω).indicator x) = eventWeight p (P j ω) * q') : q = q' :=
  mul_left_cancel₀ hpos.ne' (((hE i).iConvexComb_indicator_eq (h0 i) (hK i) hi).symm.trans
    ((hE j).iConvexComb_indicator_eq (h0 j) (hK j) hj))

end Groups

end

end GameTheoryLib
