module

public import GameTheoryLib.NormalForm.Implementation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The veto power of groups

A group chooses one option together. Some coalitions can force the outcome to be in a set `B` of
options, so they can veto all other options. We write `E T B` if the coalition `T` can do this. Such
a relation is called an effectivity function.

An option is stable if no coalition can force the outcome to be in the set of options that all its
members like better. The stable options form the core. It can be empty, for example if each majority
can force each option.

- If the veto power is *convex*, then there is always a stable option (Peleg's theorem). The
  proof removes one option after another. In each step, the members who like
  an option least veto it.
- For example, let each member have a weight, and let each option have a price. A coalition can veto
  the options that it can pay for. This veto power is convex.
- So there is always an option that respects small groups: a share `s` of the members never agrees
  that more than a share `1 - s` of the options is better.
- The rules of a game give veto power to coalitions. The outcome of a strong equilibrium is always
  stable. If the rules have a strong equilibrium for all preferences, then either a coalition can
  force the outcome to be in `B`, or the other players can keep it out of `B`.
-/

namespace GameTheoryLib

public section

variable {N A U K : Type*}

/-! ### Stable options -/

/-- The options that all members of `T` like better than `a`. Member `i` values `b` at `u i b`. -/
@[expose]
def commonlyBetter [LT U] (u : N → A → U) (T : Set N) (a : A) : Set A :=
  {b | ∀ i ∈ T, u i a < u i b}

/-- The stable options. No coalition can force the outcome to be in the set of options that all its
members like better.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Definition 10. -/
@[expose]
def effectivityCore [LT U] (E : Set N → Set A → Prop) (u : N → A → U) : Set A :=
  {a | ∀ T, ¬ E T (commonlyBetter u T a)}

/-- The veto power is convex. If `T₁` can force `B₁` and `T₂` can force `B₂`, then together they can
force `B₁ ∩ B₂`, or their common members can force `B₁ ∪ B₂`.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Definition 11. -/
@[expose]
def IsConvexEffectivity (E : Set N → Set A → Prop) : Prop :=
  ∀ ⦃T₁ T₂ B₁ B₂⦄, E T₁ B₁ → E T₂ B₂ → E (T₁ ∪ T₂) (B₁ ∩ B₂) ∨ E (T₁ ∩ T₂) (B₁ ∪ B₂)

/-- Convex veto power, but only for the options in `V`. In each step, the members whose worst option
is `x` use their power to veto `x`. -/
private theorem exists_stable [LinearOrder U] (u : N → A → U) (V : Finset A) (hV : V.Nonempty)
    (E : Set N → Set A → Prop) (hT : ∀ B, ¬ E ∅ B) (hB : ∀ T, ¬ E T ∅)
    (hmono : ∀ ⦃T B B'⦄, B ⊆ B' → E T B → E T B') (hE : IsConvexEffectivity E) :
    ∃ a ∈ V, ∀ T, ¬ E T {b | b ∈ V ∧ ∀ i ∈ T, u i a < u i b} := by
  classical
  induction V using Finset.strongInduction generalizing E with
  | H V ih =>
    rcases isEmpty_or_nonempty N with hN | ⟨⟨i₀⟩⟩
    · obtain ⟨a, ha⟩ := hV
      exact ⟨a, ha, fun T => Set.eq_empty_of_isEmpty T ▸ hT _⟩
    choose w hwV hw using fun i => V.exists_min_image (u i) hV
    -- Some option `x` can be vetoed by those who like it least.
    obtain ⟨x, ⟨i₁, hi₁⟩, hx⟩ : ∃ x, (∃ i, w i = x) ∧ ∀ T, (∀ i ∈ T, w i ≠ x) → ¬ E T {x} := by
      by_contra! hno
      have hno' (x : A) : ∃ T, (∃ i, w i = x) → (∀ i ∈ T, w i ≠ x) ∧ E T {x} := by
        by_cases h : ∃ i, w i = x
        · obtain ⟨T, hT⟩ := hno x h
          exact ⟨T, fun _ => hT⟩
        · exact ⟨∅, fun h' => absurd h' h⟩
      choose T hTx using hno'
      have key (X : Finset A) (hX : X.Nonempty) (hXw : ∀ x ∈ X, ∃ i, w i = x) :
          E (⋂ x ∈ X, T x) X := by
        induction hX using Finset.Nonempty.cons_induction with
        | singleton x =>
          have h := (hTx x (hXw x (Finset.mem_singleton_self x))).2
          rwa [Finset.set_biInter_singleton, Finset.coe_singleton]
        | cons x X hx hX ih =>
          have h1 := (hTx x (hXw x (Finset.mem_cons_self x X))).2
          have h2 := ih fun y hy => hXw y (Finset.mem_cons_of_mem hy)
          rcases hE h1 h2 with h | h
          · rw [Set.singleton_inter_eq_empty.2 (by simpa using hx)] at h
            exact absurd h (hB _)
          · rwa [Finset.cons_eq_insert, Finset.set_biInter_insert, Finset.coe_insert,
              Set.insert_eq]
      have hW := key (V.filter fun x => ∃ i, w i = x)
        ⟨w i₀, Finset.mem_filter.2 ⟨hwV i₀, i₀, rfl⟩⟩ fun x hx => (Finset.mem_filter.1 hx).2
      obtain ⟨j, hj⟩ : (⋂ x ∈ V.filter fun x => ∃ i, w i = x, T x).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        exact hT _ (h ▸ hW)
      exact (hTx (w j) ⟨j, rfl⟩).1 j
        (Set.mem_iInter₂.1 hj _ (Finset.mem_filter.2 ⟨hwV j, j, rfl⟩)) rfl
    have hxV : x ∈ V := hi₁ ▸ hwV i₁
    by_cases hV' : (V.erase x).Nonempty
    · -- After the veto, the members who used their power can do less.
      let E' : Set N → Set A → Prop := fun T B =>
        (∃ i ∈ T, w i = x) ∧ E T (B \ {x}) ∨ (∀ i ∈ T, w i ≠ x) ∧ E T (insert x B)
      obtain ⟨a, ha, hstable⟩ := ih (V.erase x) (Finset.erase_ssubset hxV) hV' E'
        (by
          rintro B (⟨⟨i, hi, -⟩, -⟩ | ⟨-, h⟩)
          · exact hi
          · exact hT _ h)
        (by
          rintro T (⟨-, h⟩ | ⟨h, h'⟩)
          · exact hB T (by simpa using h)
          · exact hx T h (by simpa using h'))
        (by
          rintro T B B' hBB (⟨h, h'⟩ | ⟨h, h'⟩)
          · exact Or.inl ⟨h, hmono (Set.sdiff_subset_sdiff_left hBB) h'⟩
          · exact Or.inr ⟨h, hmono (Set.insert_subset_insert hBB) h'⟩)
        (by
          have hdiff (B : Set A) : B \ {x} ⊆ insert x B :=
            Set.sdiff_subset.trans (Set.subset_insert _ _)
          have hinter {T₁ T₂ : Set N} (h : (∀ i ∈ T₁, w i ≠ x) ∨ ∀ i ∈ T₂, w i ≠ x) :
              ∀ i ∈ T₁ ∩ T₂, w i ≠ x := fun i hi => h.elim (· i hi.1) (· i hi.2)
          rintro T₁ T₂ B₁ B₂ (⟨⟨i, hi, hix⟩, h1⟩ | ⟨h1', h1⟩) (⟨⟨j, hj, hjx⟩, h2⟩ | ⟨h2', h2⟩)
          · rcases hE h1 h2 with h | h
            · refine Or.inl (Or.inl ⟨⟨i, Or.inl hi, hix⟩, hmono ?_ h⟩)
              exact fun b hb => ⟨⟨hb.1.1, hb.2.1⟩, hb.1.2⟩
            · rw [← Set.union_sdiff_distrib] at h
              by_cases hmeet : ∃ i ∈ T₁ ∩ T₂, w i = x
              · exact Or.inr (Or.inl ⟨hmeet, h⟩)
              · push Not at hmeet
                exact Or.inr (Or.inr ⟨hmeet, hmono (hdiff _) h⟩)
          · rcases hE h1 h2 with h | h
            · refine Or.inl (Or.inl ⟨⟨i, Or.inl hi, hix⟩, hmono ?_ h⟩)
              exact fun b hb => ⟨⟨hb.1.1, hb.2.resolve_left hb.1.2⟩, hb.1.2⟩
            · refine Or.inr (Or.inr ⟨hinter (Or.inr h2'), hmono ?_ h⟩)
              rw [Set.insert_union_distrib]
              exact Set.union_subset_union_left _ (hdiff _)
          · rcases hE h1 h2 with h | h
            · refine Or.inl (Or.inl ⟨⟨j, Or.inr hj, hjx⟩, hmono ?_ h⟩)
              exact fun b hb => ⟨⟨hb.1.resolve_left hb.2.2, hb.2.1⟩, hb.2.2⟩
            · refine Or.inr (Or.inr ⟨hinter (Or.inl h1'), hmono ?_ h⟩)
              rw [Set.insert_union_distrib]
              exact Set.union_subset_union_right _ (hdiff _)
          · rcases hE h1 h2 with h | h
            · refine Or.inl (Or.inr ⟨fun i hi => hi.elim (h1' i) (h2' i), ?_⟩)
              rwa [Set.insert_inter_distrib]
            · refine Or.inr (Or.inr ⟨hinter (Or.inl h1'), ?_⟩)
              rwa [Set.insert_union_distrib])
      refine ⟨a, Finset.mem_of_mem_erase ha, fun T h => hstable T ?_⟩
      by_cases hmeet : ∃ i ∈ T, w i = x
      · refine Or.inl ⟨hmeet, hmono ?_ h⟩
        obtain ⟨i, hi, hix⟩ := hmeet
        rintro b ⟨hb, hbT⟩
        have hbx : b ≠ x := by
          rintro rfl
          exact ((hix ▸ hw i a (Finset.mem_of_mem_erase ha)).trans_lt (hbT i hi)).false
        exact ⟨⟨Finset.mem_erase.2 ⟨hbx, hb⟩, hbT⟩, hbx⟩
      · push Not at hmeet
        refine Or.inr ⟨hmeet, hmono ?_ h⟩
        rintro b ⟨hb, hbT⟩
        by_cases hbx : b = x
        · exact Or.inl hbx
        · exact Or.inr ⟨Finset.mem_erase.2 ⟨hbx, hb⟩, hbT⟩
    · -- Only one option is left.
      have honly (b : A) (hb : b ∈ V) : b = x := by
        by_contra hbx
        exact hV' ⟨b, Finset.mem_erase.2 ⟨hbx, hb⟩⟩
      refine ⟨x, hxV, fun T h => ?_⟩
      rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact hT _ h
      · refine hB T (hmono ?_ h)
        rintro b ⟨hb, hbT⟩
        exact (honly b hb ▸ hbT i hi).false

/-- **Convex veto power is stable** (Peleg's theorem). Let the set of options be finite. Then there
is a stable option for all preferences. Ties are allowed. The empty coalition can force nothing, and
no coalition can force the empty set. If a coalition can force `B`, then it can also force each
larger set.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 9 (Peleg). -/
theorem IsConvexEffectivity.effectivityCore_nonempty [Finite A] [Nonempty A] [LinearOrder U]
    {E : Set N → Set A → Prop} (hE : IsConvexEffectivity E) (hT : ∀ B, ¬ E ∅ B)
    (hB : ∀ T, ¬ E T ∅) (hmono : ∀ ⦃T B B'⦄, B ⊆ B' → E T B → E T B') (u : N → A → U) :
    (effectivityCore E u).Nonempty := by
  have := Fintype.ofFinite A
  obtain ⟨a, -, ha⟩ := exists_stable u Finset.univ Finset.univ_nonempty E hT hB hmono hE
  exact ⟨a, fun T h => ha T (by simpa [commonlyBetter] using h)⟩

/-! ### Weights and prices -/

section Additive

variable [Fintype N] [Fintype A] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Member `i` has the weight `β i`, and option `a` has the price `α a`. The coalition `T` can force
the set `B` if its weight and the price of `B` are together more than one. If all prices are one
together, then the weight of `T` is more than the price of the options outside of `B`.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §4.4. -/
@[expose]
noncomputable def additiveEffectivity (β : N → K) (α : A → K) (T : Set N) (B : Set A) : Prop :=
  1 < ∑ i, T.indicator β i + ∑ a, B.indicator α a

variable {β : N → K} {α : A → K}

/-- Weights and prices give convex veto power.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §4.4. -/
theorem isConvexEffectivity_additiveEffectivity (β : N → K) (α : A → K) :
    IsConvexEffectivity (additiveEffectivity β α) := by
  intro T₁ T₂ B₁ B₂ h1 h2
  by_contra! hno
  simp only [additiveEffectivity, not_lt] at h1 h2 hno
  have hT : ∑ i, (T₁ ∪ T₂).indicator β i + ∑ i, (T₁ ∩ T₂).indicator β i =
      ∑ i, T₁.indicator β i + ∑ i, T₂.indicator β i := by
    simp only [← Finset.sum_add_distrib, Set.indicator_union_add_inter_apply]
  have hB : ∑ a, (B₁ ∪ B₂).indicator α a + ∑ a, (B₁ ∩ B₂).indicator α a =
      ∑ a, B₁.indicator α a + ∑ a, B₂.indicator α a := by
    simp only [← Finset.sum_add_distrib, Set.indicator_union_add_inter_apply]
  linarith [hno.1, hno.2]

/-- **Weights and prices are stable.** Let the weights and the prices be nonnegative, and let each
of the two sums be at most one. Then there is a stable option for all preferences.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §4.4. -/
theorem effectivityCore_additiveEffectivity_nonempty [Nonempty A] [LinearOrder U]
    (hα : ∀ a, 0 ≤ α a) (hβ1 : ∑ i, β i ≤ 1) (hβ : ∀ i, 0 ≤ β i) (hα1 : ∑ a, α a ≤ 1)
    (u : N → A → U) : (effectivityCore (additiveEffectivity β α) u).Nonempty := by
  refine (isConvexEffectivity_additiveEffectivity β α).effectivityCore_nonempty (fun B h => ?_)
    (fun T h => ?_) (fun T B B' hB h => h.trans_le ?_) u
  · refine h.not_ge ?_
    simp only [Set.indicator_empty, Finset.sum_const_zero, zero_add]
    exact (Finset.sum_le_sum fun a _ => Set.indicator_le_self' (fun a _ => hα a) a).trans hα1
  · refine h.not_ge ?_
    simp only [Set.indicator_empty, Finset.sum_const_zero, add_zero]
    exact (Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun i _ => hβ i) i).trans hβ1
  · exact add_le_add_right (Finset.sum_le_sum fun a _ =>
      Set.indicator_le_indicator_of_subset hB hα a) _

/-- **Small groups keep some power.** Let `n` members choose one of `p` options. Then there is an
option `a` with the following property. If all members of a group `T` like `k` options better than
`a`, then `|T| / n + k / p ≤ 1`. So a small group can like many options better, but a large group
cannot.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §4.1 (the minority
principle). -/
theorem exists_minority_principle [Nonempty A] [LinearOrder U] [DecidableLT U] (u : N → A → U) :
    ∃ a, ∀ T : Finset N, Fintype.card A * T.card +
      Fintype.card N * ({b | ∀ i ∈ T, u i a < u i b} : Finset A).card ≤
        Fintype.card N * Fintype.card A := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨Classical.arbitrary A, fun T => by simp [Finset.eq_empty_of_isEmpty T]⟩
  have hn : (0 : ℚ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have hp : (0 : ℚ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨a, ha⟩ := effectivityCore_additiveEffectivity_nonempty (K := ℚ)
    (β := fun _ : N => (Fintype.card N : ℚ)⁻¹) (α := fun _ : A => (Fintype.card A : ℚ)⁻¹)
    (fun _ => by positivity) (by simp [hn.ne']) (fun _ => by positivity) (by simp [hp.ne']) u
  refine ⟨a, fun T => ?_⟩
  have h := not_lt.1 (ha (T : Set N))
  have h1 : ∑ i, (T : Set N).indicator (fun _ => (Fintype.card N : ℚ)⁻¹) i =
      T.card * (Fintype.card N : ℚ)⁻¹ := by
    simp [Set.indicator_apply, Finset.sum_ite_mem]
  have h2 : ∑ b, (commonlyBetter u (T : Set N) a).indicator (fun _ => (Fintype.card A : ℚ)⁻¹) b =
      (({b | ∀ i ∈ T, u i a < u i b} : Finset A).card : ℚ) * (Fintype.card A : ℚ)⁻¹ := by
    simp [Set.indicator_apply, commonlyBetter, ← Finset.sum_filter]
  rw [h1, h2] at h
  field_simp at h
  rw [mul_comm (Fintype.card A)]
  have h' := by exact_mod_cast h
  convert h'

end Additive

/-! ### The rules of a game -/

namespace Mechanism

/-- Under the rules `M`, the coalition `T` can force the outcome to be in `B`: its members have
messages such that the outcome is in `B` for all messages of the others.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §4.4. -/
@[expose]
def effectivity (M : Mechanism N A) (T : Set N) (B : Set A) : Prop :=
  T.Nonempty ∧ ∃ x : ∀ i, M.message i, ∀ y : ∀ i, M.message i, (∀ i ∈ T, y i = x i) →
    M.outcome y ∈ B

/-- In the profile `x`, no coalition can change its messages so that all its members gain.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Definition 5. -/
@[expose]
def IsStrongEquilibrium [LT U] (M : Mechanism N A) (u : N → A → U) (x : ∀ i, M.message i) :
    Prop :=
  ∀ T : Set N, T.Nonempty → ∀ y : ∀ i, M.message i, (∀ i ∉ T, y i = x i) →
    ¬ ∀ i ∈ T, u i (M.outcome x) < u i (M.outcome y)

variable {M : Mechanism N A}

/-- A strong equilibrium is a Nash equilibrium. -/
theorem IsStrongEquilibrium.isNashEquilibrium [DecidableEq N] [LinearOrder U] {u : N → A → U}
    {x : ∀ i, M.message i} (h : M.IsStrongEquilibrium u x) : (M.game u).IsNashEquilibrium x := by
  intro i s
  by_contra hlt
  refine h {i} (Set.singleton_nonempty i) (Function.update x i s)
    (fun j hj => Function.update_of_ne hj _ _) fun j hj => ?_
  obtain rfl := Set.mem_singleton_iff.1 hj
  exact not_le.1 hlt

/-- **Strong equilibria are stable.** The outcome of a strong equilibrium is in the core of the veto
power that the rules give to the coalitions.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 10 (a) (Moulin
and Peleg). -/
theorem IsStrongEquilibrium.outcome_mem_effectivityCore [LT U] {u : N → A → U}
    {x : ∀ i, M.message i} (h : M.IsStrongEquilibrium u x) :
    M.outcome x ∈ effectivityCore M.effectivity u := by
  classical
  rintro T ⟨hT, y, hy⟩
  exact h T hT (fun i => if i ∈ T then y i else x i)
    (fun i hi => ite_eq_right_of_eq_false _ _ (eq_false hi))
    fun i hi => hy _ (fun j hj => ite_eq_left_of_eq_true _ _ (eq_true hj)) i hi

/-- **Somebody has the power.** Let the rules have a strong equilibrium for all preferences without
ties. Then a coalition `T` can force the outcome to be in `B` if and only if the other players
cannot force it to be outside of `B`.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 10 (a) (Moulin
and Peleg). -/
theorem effectivity_iff_not_compl [Finite A]
    (h : ∀ u : N → A → ℕ, (∀ i, Function.Injective (u i)) → ∃ x, M.IsStrongEquilibrium u x)
    {T : Set N} (hT : T.Nonempty) (hT' : Tᶜ.Nonempty) (B : Set A) :
    M.effectivity T B ↔ ¬ M.effectivity Tᶜ Bᶜ := by
  classical
  have := Fintype.ofFinite A
  constructor
  · rintro ⟨-, x, hx⟩ ⟨-, y, hy⟩
    exact hy (fun i => if i ∈ T then x i else y i)
      (fun i hi => ite_eq_right_of_eq_false _ _ (eq_false hi))
      (hx _ fun i hi => ite_eq_left_of_eq_true _ _ (eq_true hi))
  · intro hno
    let e := Fintype.equivFin A
    -- The players in `T` like the options in `B` better, and the others like them less.
    let r : Set A → A → ℕ := fun C a => if a ∈ C then Fintype.card A + e a else e a
    have hr (C : Set A) : Function.Injective (r C) := by
      intro a b hab
      have ha := (e a).2
      have hb := (e b).2
      refine e.injective (Fin.ext ?_)
      simp only [r] at hab
      split_ifs at hab <;> omega
    have hlt {C : Set A} {a b : A} (ha : a ∉ C) (hb : b ∈ C) : r C a < r C b := by
      have := (e a).2
      simp only [r, ha, hb, ite_true, ite_false]
      omega
    obtain ⟨x, hx⟩ := h (fun i => if i ∈ T then r B else r Bᶜ) fun i => by
      split_ifs <;> exact hr _
    by_cases hxB : M.outcome x ∈ B
    · -- The others would like to leave `B`, but they cannot.
      refine ⟨hT, x, fun y hy => ?_⟩
      by_contra hyB
      refine hx Tᶜ hT' y (fun i hi => hy i (not_not.1 hi)) fun i hi => ?_
      have hi' : i ∉ T := hi
      simpa only [hi', ite_false] using hlt (C := Bᶜ) (fun h => h hxB) hyB
    · refine absurd ⟨hT', x, fun y hy => ?_⟩ hno
      by_contra hyB
      refine hx T hT y hy fun i hi => ?_
      simpa only [hi, ite_true] using hlt hxB (not_not.1 hyB)

end Mechanism

end

end GameTheoryLib
