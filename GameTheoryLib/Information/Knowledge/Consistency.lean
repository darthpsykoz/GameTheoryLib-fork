module

public import GameTheoryLib.Information.Knowledge.BeliefSpace

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Beliefs that come from a common prior

A distribution over the states is consistent if, for every player, it is its own average belief.
Equivalently, in each state of positive probability, all beliefs are its conditional distributions
given what the player knows. So the players behave as if the state was drawn from a common prior.

A state is consistent if a consistent distribution gives it a positive probability. Then it is
common belief that the true state is consistent. In an inconsistent state, the players can be
wrong about this.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Relation

section Conditioning

variable {Y : Type*} (p : StdSimplex ℝ Y)

/-- The weights of a conditional law, without a division. -/
private theorem eventWeight_mul_weights (s : Set Y) (ω : Y) :
    eventWeight p s * (condOn p s).weights ω = s.indicator p.weights ω := by
  classical
  have h := eventWeight_mul_iConvexComb_condOn p s
    fun j => (StdSimplex.single (R := ℝ) j).weights ω
  rw [iConvexComb_weights_single] at h
  rw [h, iConvexComb_indicator]
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω]
    refine (Finset.sum_eq_single ω (fun x _ hx => ?_) fun h => ?_).trans (by simp)
    · simp [hx]
    · rw [Finset.mem_filter, not_and'] at h
      simp [Finsupp.notMem_support_iff.mp (h hω)]
  · rw [Set.indicator_of_notMem hω]
    refine Finset.sum_eq_zero fun x hx => ?_
    have : x ≠ ω := fun h => hω (h ▸ (Finset.mem_filter.mp hx).2)
    simp [this]

private theorem eventWeight_ne_zero {s : Set Y} {ω : Y} (hs : ω ∈ s) (h : p.weights ω ≠ 0) :
    eventWeight p s ≠ 0 := fun h' => by
  have := eventWeight_mul_weights p s ω
  rw [h', zero_mul, Set.indicator_of_mem hs] at this
  exact h this.symm

/-- First draw a state, and then draw again among the states with the same information. The law of
the second state is the law of the first one. -/
theorem iConvexComb_condOn_class (r : Setoid Y) :
    (p.iConvexComb fun ω => condOn p {ω' | r ω ω'}) = p := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun ω' => ?_)
  rw [weights_iConvexComb_apply]
  by_cases hω' : p.weights ω' = 0
  · rw [hω']
    refine (iConvexComb_congr (g := fun _ => 0) fun ω hω => ?_).trans (iConvexComb_const _ _)
    have h := eventWeight_mul_weights p {ω' | r ω ω'} ω'
    have h₀ : ({ω' | r ω ω'} : Set Y).indicator p.weights ω' = 0 := by
      by_cases h' : ω' ∈ {ω' | r ω ω'} <;> simp [Set.indicator, hω']
    rw [h₀] at h
    exact (mul_eq_zero.mp h).resolve_left (eventWeight_ne_zero p (r.refl ω) hω)
  · have hC := eventWeight_ne_zero p (s := {ω | r ω' ω}) (r.refl ω') hω'
    have h (ω : Y) (hω : p.weights ω ≠ 0) : (condOn p {ω' | r ω ω'}).weights ω' =
        p.weights ω' / eventWeight p {ω | r ω' ω} * ({ω | r ω' ω} : Set Y).indicator 1 ω := by
      have h₁ := eventWeight_mul_weights p {ω' | r ω ω'} ω'
      by_cases hr : r ω' ω
      · have hs : {x | r ω x} = {x | r ω' x} :=
          Set.ext fun x => ⟨r.trans hr, r.trans (r.symm hr)⟩
        rw [hs] at h₁ ⊢
        rw [Set.indicator_of_mem (show ω' ∈ {x | r ω' x} from r.refl ω')] at h₁
        rw [Set.indicator_of_mem (show ω ∈ {x | r ω' x} from hr), ← h₁]
        simp only [Pi.one_apply, mul_one]
        rw [mul_div_cancel_left₀ _ hC]
      · rw [Set.indicator_of_notMem (show ω' ∉ {x | r ω x} from fun h => hr (r.symm h))] at h₁
        rw [Set.indicator_of_notMem (show ω ∉ {x | r ω' x} from hr), mul_zero]
        exact (mul_eq_zero.mp h₁).resolve_left (eventWeight_ne_zero p (r.refl ω) hω)
    rw [iConvexComb_congr h, iConvexComb_const_mul]
    exact div_mul_cancel₀ _ hC

end Conditioning

namespace BeliefSpace

variable {N Y : Type*} (M : BeliefSpace N Y) {i : N} {p q : StdSimplex ℝ Y} {Z : Set Y} {ω ω' : Y}

/-- The states in which player `i` has the same belief as in `ω`. -/
@[expose]
def cell (i : N) (ω : Y) : Set Y := {ω' | M.belief i ω = M.belief i ω'}

/-- A consistent distribution is the average belief of every player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.49. -/
@[expose]
def IsConsistent (p : StdSimplex ℝ Y) : Prop := ∀ i, p.iConvexComb (M.belief i) = p

/-- Some consistent distribution gives a positive probability to the state.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 10.6. -/
@[expose]
def consistentStates : Set Y := {ω | ∃ p, M.IsConsistent p ∧ p.weights ω ≠ 0}

variable {M}

private theorem IsConsistent.eventWeight_cell_mul (h : M.IsConsistent p) (i : N) (ω ω' : Y) :
    eventWeight p (M.cell i ω) * (M.belief i ω).weights ω' =
      (M.cell i ω).indicator p.weights ω' := by
  by_cases hω' : ω' ∈ M.cell i ω
  · rw [Set.indicator_of_mem hω', mul_comm, eventWeight, ← iConvexComb_const_mul]
    conv_rhs => rw [← h i, weights_iConvexComb_apply]
    refine iConvexComb_congr fun x _ => ?_
    by_cases hx : x ∈ M.cell i ω
    · rw [Set.indicator_of_mem hx, mul_one, show M.belief i ω = M.belief i x from hx]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      by_contra h'
      exact hx (Eq.trans hω' (M.coherent i x ω' (Ne.symm h')))
  · rw [Set.indicator_of_notMem hω']
    refine mul_eq_zero_of_right _ (by_contra fun h' => hω' (M.coherent i ω ω' h').symm)

/-- A distribution is consistent if and only if, in every state of positive probability, all beliefs
are conditional distributions given the own belief.

The printed Definition 10.46 conditions on the states that the player considers possible, not on the
states with the same belief. That condition is weaker: in the book's Example 10.48, it holds for a
distribution that is not consistent. The theorem uses the corrected condition.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.46 (corrected) and
Exercises 10.65 and 10.67. -/
theorem isConsistent_iff : M.IsConsistent p ↔
    ∀ i ω, p.weights ω ≠ 0 → M.belief i ω = condOn p (M.cell i ω) := by
  constructor
  · intro h i ω hω
    refine StdSimplex.weights_inj.mp (Finsupp.ext fun ω' => ?_)
    refine mul_left_cancel₀ (eventWeight_ne_zero p (s := M.cell i ω) rfl hω) ?_
    rw [h.eventWeight_cell_mul, eventWeight_mul_weights]
  · intro h i
    refine Eq.trans ?_ (iConvexComb_condOn_class p (Setoid.ker (M.belief i)))
    exact iConvexComb_congr fun ω hω => h i ω hω

/-- In a state of positive probability, every player considers the true state possible. -/
theorem IsConsistent.mem_possible (h : M.IsConsistent p) (hω : p.weights ω ≠ 0) (i : N) :
    ω ∈ M.possible i ω := fun h' => by
  have := h.eventWeight_cell_mul i ω ω
  rw [h', mul_zero, Set.indicator_of_mem (show ω ∈ M.cell i ω from rfl)] at this
  exact hω this.symm

/-- If a nonnegative vector is its own average belief, then its support is a belief subspace. -/
private theorem pos_of_average {F : Finset Y} {f : Y → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    (hF : ∀ ω, f ω ≠ 0 → ω ∈ F) (h : ∀ ω', ∑ ω ∈ F, f ω * (M.belief i ω).weights ω' = f ω')
    (hω : f ω ≠ 0) (hω' : ω' ∈ M.possible i ω) : f ω' ≠ 0 := by
  rw [← h ω']
  refine (Finset.sum_pos' (fun x _ => mul_nonneg (hf x) ((M.belief i x).weights_nonneg ω'))
    ⟨ω, hF ω hω, mul_pos ((hf ω).lt_of_ne' hω) ?_⟩).ne'
  exact ((M.belief i ω).weights_nonneg ω').lt_of_ne' hω'

private theorem IsConsistent.sum_eq (h : M.IsConsistent p) (i : N) (ω' : Y) :
    ∑ ω ∈ p.weights.support, p.weights ω * (M.belief i ω).weights ω' = p.weights ω' := by
  conv_rhs => rw [← h i, weights_iConvexComb_apply, iConvexComb_eq_sum]
  rfl

/-- The support of a consistent distribution is a belief subspace.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.50. -/
theorem IsConsistent.isSubspace (h : M.IsConsistent p) :
    M.IsSubspace {ω | p.weights ω ≠ 0} := fun _ hω i _ hω' =>
  pos_of_average p.weights_nonneg (fun _ => Finsupp.mem_support_iff.mpr) (h.sum_eq i) hω hω'

/-- **Uniqueness of the common prior.** A belief subspace without smaller nonempty subspaces has at
most one consistent distribution.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.52. -/
theorem IsConsistent.eq_of_minimal (hp : M.IsConsistent p) (hq : M.IsConsistent q)
    (hZ : ∀ Z' ⊆ Z, Z'.Nonempty → M.IsSubspace Z' → Z' = Z)
    (hpZ : ∀ ω, p.weights ω ≠ 0 → ω ∈ Z) (hqZ : ∀ ω, q.weights ω ≠ 0 → ω ∈ Z) : p = q := by
  have hsupp {r : StdSimplex ℝ Y} (hr : M.IsConsistent r) (hrZ : ∀ ω, r.weights ω ≠ 0 → ω ∈ Z) :
      {ω | r.weights ω ≠ 0} = Z := by
    obtain ⟨x, hx⟩ := r.support_weights_nonempty
    exact hZ _ hrZ ⟨x, Finsupp.mem_support_iff.mp hx⟩ hr.isSubspace
  have hpq (ω : Y) : p.weights ω ≠ 0 ↔ q.weights ω ≠ 0 :=
    Set.ext_iff.mp ((hsupp hp hpZ).trans (hsupp hq hqZ).symm) ω
  have hF : p.weights.support = q.weights.support := Finset.ext fun ω => by
    simpa only [Finsupp.mem_support_iff] using hpq ω
  -- Subtract the largest multiple of `q` that is below `p`.
  obtain ⟨x, hx, hmin⟩ := q.weights.support.exists_min_image (fun ω => p.weights ω / q.weights ω)
    q.support_weights_nonempty
  let t := p.weights x / q.weights x
  let f (ω : Y) : ℝ := p.weights ω - t * q.weights ω
  have hf (ω : Y) : 0 ≤ f ω := by
    by_cases hω : q.weights ω = 0
    · simp [f, hω, p.weights_nonneg]
    · have hpos := (q.weights_nonneg ω).lt_of_ne' hω
      exact sub_nonneg.mpr ((le_div_iff₀ hpos).mp (hmin ω (Finsupp.mem_support_iff.mpr hω)))
  have hfx : f x = 0 := by
    have : q.weights x ≠ 0 := Finsupp.mem_support_iff.mp hx
    simp [f, t, div_mul_cancel₀ _ this]
  have hf₀ : ∀ ω, f ω = 0 := by
    by_contra! hne
    have hsub : M.IsSubspace {ω | f ω ≠ 0} := fun ω hω i ω' hω' => by
      refine pos_of_average (F := p.weights.support) hf (fun y hy => ?_) (fun y => ?_) hω hω'
      · by_contra h
        have h' := h
        rw [hF] at h'
        exact hy (by simp [f, Finsupp.notMem_support_iff.mp h, Finsupp.notMem_support_iff.mp h'])
      · have h₁ := hp.sum_eq i y
        have h₂ := hq.sum_eq i y
        rw [← hF] at h₂
        simp only [f, sub_mul, Finset.sum_sub_distrib, h₁, mul_assoc, ← Finset.mul_sum, h₂]
    have hZ' := hZ {ω | f ω ≠ 0} (fun ω hω => ?_) hne hsub
    · have : x ∈ Z := hqZ x (Finsupp.mem_support_iff.mp hx)
      rw [← hZ'] at this
      exact this hfx
    · by_contra h
      have h₁ : p.weights ω = 0 := by_contra fun h' => h (hpZ ω h')
      have h₂ : q.weights ω = 0 := by_contra fun h' => h (hqZ ω h')
      exact hω (by simp [f, h₁, h₂])
  have ht : t = 1 := by
    have h₁ : ∑ ω ∈ p.weights.support, p.weights ω = 1 := p.total
    have h₂ : ∑ ω ∈ p.weights.support, q.weights ω = 1 := by
      rw [hF]
      exact q.total
    have h₃ : ∑ ω ∈ p.weights.support, f ω = 0 := Finset.sum_eq_zero fun ω _ => hf₀ ω
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, h₂] at h₃
    linarith
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun ω => ?_)
  have := hf₀ ω
  simp only [f, ht, one_mul] at this
  linarith

/-- In a consistent state, it is common belief that the state is consistent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.54. -/
theorem isCommonBelief_consistentStates (hω : ω ∈ M.consistentStates) :
    M.IsCommonBelief M.consistentStates ω := by
  obtain ⟨p, hp, hω⟩ := hω
  refine M.isCommonBelief_iff.mpr fun ω' hω' => ⟨p, hp, ?_⟩
  exact M.isCommonBelief_iff.mp (hp.isSubspace.isCommonBelief hω) ω' hω'

/-- If a player considers the true state possible, and it is inconsistent, then they believe that
the state is inconsistent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.55. -/
theorem mem_believes_compl_consistentStates (hω : ω ∉ M.consistentStates)
    (h : ω ∈ M.possible i ω) : ω ∈ M.believes i M.consistentStatesᶜ := by
  rintro ω' hω' ⟨p, hp, h'⟩
  refine hω ⟨p, hp, hp.isSubspace ω' h' i ?_⟩
  rwa [possible_eq hω']

/-- Let the state be inconsistent. If players always consider the true state possible in the states
that can be reached, then it is common belief that the state is inconsistent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.56. -/
theorem isCommonBelief_compl_consistentStates (hω : ω ∉ M.consistentStates)
    (h : ∀ ω' ∈ M.minimal ω, ∀ i, ω' ∈ M.possible i ω') :
    M.IsCommonBelief M.consistentStatesᶜ ω := by
  have key {ω'} (hω' : ReflTransGen M.Links ω ω') : ω' ∉ M.consistentStates := by
    induction hω' with
    | refl => exact hω
    | tail h₁ h₂ ih =>
      obtain ⟨i, hi⟩ := h₂
      exact mem_believes_compl_consistentStates ih (h _ h₁ i) hi
  exact M.isCommonBelief_iff.mpr fun ω' hω' => key hω'.to_reflTransGen

section Prior

variable (P : StdSimplex ℝ Y) (F : N → Setoid Y) (hP : ∀ ω, P.weights ω ≠ 0)

include hP in
private theorem weights_condOn_ne_zero_iff (r : Setoid Y) :
    (condOn P {ω' | r ω ω'}).weights ω' ≠ 0 ↔ r ω ω' := by
  have h := eventWeight_mul_weights P {ω' | r ω ω'} ω'
  have h₀ := eventWeight_ne_zero P (s := {ω' | r ω ω'}) (r.refl ω) (hP ω)
  by_cases hr : r ω ω'
  · rw [Set.indicator_of_mem (show ω' ∈ {ω' | r ω ω'} from hr)] at h
    exact iff_of_true (fun h' => hP ω' (by rw [← h, h', mul_zero])) hr
  · rw [Set.indicator_of_notMem (show ω' ∉ {ω' | r ω ω'} from hr)] at h
    exact iff_of_false (fun h' => h' ((mul_eq_zero.mp h).resolve_left h₀)) hr

/-- The belief space of players with a common prior `P`. Player `i` learns the class of the true
state for the relation `F i`, and all states have positive probability.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 10.1. -/
@[expose]
noncomputable def ofPrior : BeliefSpace N Y where
  belief i ω := condOn P {ω' | F i ω ω'}
  coherent i ω ω' h := by
    have hr := (weights_condOn_ne_zero_iff P hP (F i)).mp h
    exact congrArg (condOn P) (Set.ext fun x => ⟨(F i).trans hr, (F i).trans ((F i).symm hr)⟩)

/-- The common prior is consistent. -/
theorem isConsistent_ofPrior : (ofPrior P F hP).IsConsistent P :=
  fun i => iConvexComb_condOn_class P (F i)

/-- With a common prior that gives all states a positive probability, belief is knowledge.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.11. -/
theorem believes_ofPrior (i : N) (A : Set Y) :
    (ofPrior P F hP).believes i A = knowledge (F i) A :=
  Set.ext fun _ => forall_congr' fun _ =>
    imp_congr_left (weights_condOn_ne_zero_iff P hP (F i))

end Prior

end BeliefSpace

end

end GameTheoryLib
