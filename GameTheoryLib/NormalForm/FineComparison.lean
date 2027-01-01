module

public import Mathlib.Data.Set.Finite.Lattice

import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Tauto

/-!
# Comparisons of events that can be split into small parts

A person says which of two events is more likely. There are no numbers. The comparisons are a weak
order. Something is more likely than nothing, and nothing is never more likely than an event. A
common part of two events does not matter. And if `A` is more likely than `B`, then there are
finitely many events that cover all states, such that `A` is still more likely than `B` together
with any one of them (`IsFineComparison`).

We show that each event has two halves that are equally likely (`IsFineComparison.exists_half`). To
find them, put small parts of the event on one of two sides, and keep the sides balanced. The rest
gets smaller than every event that is more likely than nothing.

This is the first part of the proof of Savage's theorem in
`GameTheoryLib.NormalForm.SavageProbability`.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §6, Theorem 6.1, after Savage (1954).
-/

namespace GameTheoryLib

public section

open Set

variable {S : Type*}

/-- Savage's conditions for comparisons of events. Here `P A B` says that `A` is more likely than
`B`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §6, S1 to S5. In S5, the chapter
asks for a partition. We only ask that the events cover all states. This is the same, because we can
remove the overlaps. -/
structure IsFineComparison (P : Set S → Set S → Prop) : Prop where
  /-- Two events are not both more likely than the other one. -/
  asymm : ∀ {A B}, P A B → ¬ P B A
  /-- If `A` is more likely than `C`, then each event is less likely than `A` or more likely than
  `C`. -/
  negTrans : ∀ {A C} (B), P A C → P A B ∨ P B C
  /-- Something is more likely than nothing. -/
  nontrivial : P univ ∅
  /-- Nothing is not more likely than an event. -/
  nonneg : ∀ A, ¬ P ∅ A
  /-- A common part does not matter. -/
  union_iff : ∀ {A B C}, Disjoint (A ∪ B) C → (P (A ∪ C) (B ∪ C) ↔ P A B)
  /-- Finitely many small events cover all states. -/
  small : ∀ {A B}, P A B → ∃ T : Set (Set S), T.Finite ∧ ⋃₀ T = univ ∧ ∀ C ∈ T, P A (B ∪ C)

namespace IsFineComparison

variable {P : Set S → Set S → Prop} {A A' B B' C : Set S}

/-! ### Simple rules -/

section Rules

variable (h : IsFineComparison P)

include h

/-- Each event is as likely as itself. -/
theorem le_refl (A : Set S) : ¬ P A A := fun h' => h.asymm h' h'

/-- The comparison "not more likely" is transitive. -/
theorem le_trans (h₁ : ¬ P A B) (h₂ : ¬ P B C) : ¬ P A C := fun h' =>
  (h.negTrans B h').elim h₁ h₂

/-- A mixed rule: `C` is at least as likely as `B`, and `B` is more likely than `A`. -/
theorem lt_of_lt_of_le (h₁ : P B A) (h₂ : ¬ P B C) : P C A :=
  (h.negTrans C h₁).resolve_left h₂

/-- A mixed rule: `C` is more likely than `B`, and `B` is at least as likely as `A`. -/
theorem lt_of_le_of_lt (h₁ : ¬ P A B) (h₂ : P C B) : P C A :=
  (h.negTrans A h₂).resolve_right h₁

/-- A larger event is at least as likely. -/
theorem mono (hAB : A ⊆ B) : ¬ P A B := by
  have h₁ := h.nonneg (B \ A)
  rwa [← h.union_iff (C := A) (by rw [empty_union]; exact disjoint_sdiff_left), empty_union,
    sdiff_union_of_subset hAB] at h₁

/-- The rule for two parts, if the parts do not overlap. -/
private theorem union_aux (hAB : Disjoint A B) (hAB' : Disjoint A' B') (hB : ¬ P B B') :
    (¬ P A A' → ¬ P (A ∪ B) (A' ∪ B')) ∧ (P A' A → P (A' ∪ B') (A ∪ B)) := by
  have e₁ : A ∪ B' \ A = B' ∪ A \ B' := by
    ext x; simp only [mem_union, mem_sdiff]; tauto
  have e₂ : (B ∪ A \ B') ∪ A ∩ B' = A ∪ B := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have e₃ : (A' ∪ B' \ A) ∪ A ∩ B' = A' ∪ B' := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have d₁ : Disjoint (A ∪ A') (B' \ A) :=
    disjoint_union_left.2 ⟨disjoint_sdiff_right, hAB'.mono_right sdiff_subset⟩
  have d₂ : Disjoint (B ∪ B') (A \ B') :=
    disjoint_union_left.2 ⟨hAB.symm.mono_right sdiff_subset, disjoint_sdiff_right⟩
  have d₃ : Disjoint ((B ∪ A \ B') ∪ (A' ∪ B' \ A)) (A ∩ B') := by
    rw [Set.disjoint_left] at hAB hAB' ⊢
    simp only [mem_union, mem_sdiff, mem_inter_iff]
    intro x hx hx'
    have := @hAB x
    have := @hAB' x
    tauto
  have h₂ : ¬ P (B ∪ A \ B') (A ∪ B' \ A) := by
    rwa [e₁, h.union_iff d₂]
  constructor
  · intro hA
    have h₁ : ¬ P (A ∪ B' \ A) (A' ∪ B' \ A) := by rwa [h.union_iff d₁]
    have h₃ := h.le_trans h₂ h₁
    rwa [← h.union_iff d₃, e₂, e₃] at h₃
  · intro hA
    have h₁ : P (A' ∪ B' \ A) (A ∪ B' \ A) := by rwa [h.union_iff (by rwa [union_comm A'])]
    have h₃ := h.lt_of_le_of_lt h₂ h₁
    rwa [← h.union_iff (by rwa [union_comm (A' ∪ _)]), e₂, e₃] at h₃

/-- **The rule for two parts.** If `A` is not more likely than `A'`, and `B` is not more likely than
`B'`, then the same holds for the unions, if `A'` and `B'` do not overlap. -/
theorem union_le (hA : ¬ P A A') (hB : ¬ P B B') (hd : Disjoint A' B') :
    ¬ P (A ∪ B) (A' ∪ B') := by
  rw [← union_sdiff_self (s := A)]
  exact (h.union_aux disjoint_sdiff_right hd (h.le_trans (h.mono sdiff_subset) hB)).1 hA

/-- If one of the two comparisons is strict, then the result is strict. -/
theorem union_lt (hA : P A' A) (hB : ¬ P B B') (hd : Disjoint A' B') :
    P (A' ∪ B') (A ∪ B) := by
  rw [← union_sdiff_self (s := A)]
  exact (h.union_aux disjoint_sdiff_right hd (h.le_trans (h.mono sdiff_subset) hB)).2 hA

/-- A finite union of events that are as unlikely as nothing has the same property. -/
private theorem sUnion_null {T : Set (Set S)} (hT : T.Finite) (h₀ : ∀ C ∈ T, ¬ P (A ∩ C) ∅) :
    ¬ P (A ∩ ⋃₀ T) ∅ := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simpa using h.le_refl ∅
  | @insert C T _ _ ih =>
    rw [sUnion_insert, inter_union_distrib_left, ← union_empty ∅]
    exact h.union_le (h₀ C (mem_insert _ _)) (ih fun D hD => h₀ D (mem_insert_of_mem _ hD))
      (disjoint_empty _)

/-- If `A` is more likely than `B`, then this is still true after we add a small event to `B`, which
is more likely than nothing. -/
theorem exists_between (hAB : P A B) : ∃ H, Disjoint B H ∧ P H ∅ ∧ P A (B ∪ H) := by
  obtain ⟨T, hT, hT', hTA⟩ := h.small hAB
  by_contra! hno
  have h₀ : ¬ P (Bᶜ ∩ ⋃₀ T) ∅ := h.sUnion_null hT fun C hC hpos => by
    refine hno (Bᶜ ∩ C) (disjoint_compl_right.mono_right inter_subset_left) hpos
      (h.lt_of_le_of_lt (h.mono ?_) (hTA C hC))
    exact union_subset_union_right _ inter_subset_right
  rw [hT', inter_univ] at h₀
  have h₁ := h.union_le (h.le_refl B) h₀ (disjoint_empty B)
  rw [union_compl_self, union_empty] at h₁
  exact h.le_trans (h.mono (subset_univ A)) h₁ hAB

/-! ### Small events -/

/-- There is a bound for the number of events that do not overlap and are at least as likely as
`C`. -/
theorem exists_bound (hC : P C ∅) :
    ∃ k : ℕ, ∀ E : ℕ → Set S, Pairwise (Function.onFun Disjoint E) → ∃ i ≤ k, P C (E i) := by
  obtain ⟨T, hT, hT', hTC⟩ := h.small hC
  simp only [empty_union] at hTC
  have hcount (E : ℕ → Set S) (hE : Pairwise (Function.onFun Disjoint E)) (R : Set (Set S))
      (hR : R.Finite) : R ⊆ T → (∀ i < R.ncard, ¬ P C (E i)) →
        ¬ P (⋃₀ R) (⋃ i < R.ncard, E i) := by
    induction R, hR using Set.Finite.induction_on with
    | empty => simpa using h.le_refl ∅
    | @insert D R hD hR ih =>
      intro hRT hE'
      rw [ncard_insert_of_notMem hD hR] at hE' ⊢
      rw [sUnion_insert, union_comm, biUnion_lt_succ]
      refine h.union_le
        (ih ((subset_insert _ _).trans hRT) fun i hi => hE' i (Nat.lt_succ_of_lt hi))
        (h.le_trans (h.asymm (hTC D (hRT (mem_insert _ _)))) (hE' _ (Nat.lt_succ_self _))) ?_
      exact disjoint_iUnion₂_left.2 fun i hi => hE hi.ne
  refine ⟨T.ncard, fun E hE => ?_⟩
  by_contra! hno
  have h₁ := hcount E hE T hT Subset.rfl fun i hi => hno i hi.le
  rw [hT'] at h₁
  have h₃ : P (E T.ncard ∪ ⋃ i < T.ncard, E i) (∅ ∪ ⋃ i < T.ncard, E i) :=
    h.union_lt (h.lt_of_lt_of_le hC (hno _ le_rfl)) (h.le_refl _)
      (disjoint_iUnion₂_right.2 fun i hi => hE hi.ne')
  rw [empty_union] at h₃
  exact h.le_trans (h.mono (subset_univ _)) h₁ h₃

/-- An event that is more likely than nothing has a part that is also more likely than nothing, and
that is not more likely than the rest. -/
private theorem exists_smaller (hA : P A ∅) :
    ∃ B ⊆ A, P B ∅ ∧ ¬ P B (A \ B) := by
  obtain ⟨T, hT, hT', hTA⟩ := h.small hA
  simp only [empty_union] at hTA
  obtain ⟨C, hC, hpos⟩ : ∃ C ∈ T, P (A ∩ C) ∅ := by
    by_contra! hno
    have := h.sUnion_null hT hno
    rw [hT', inter_univ] at this
    exact this hA
  have hrest : P (A \ C) ∅ := by
    by_contra hno
    have h₁ := h.union_le (h.mono (inter_subset_right (s := A) (t := C))) hno (disjoint_empty C)
    rw [inter_union_sdiff, union_empty] at h₁
    exact h₁ (hTA C hC)
  by_cases hle : P (A ∩ C) (A \ C)
  · refine ⟨A \ C, sdiff_subset, hrest, ?_⟩
    rw [sdiff_sdiff_right_self]
    exact h.asymm hle
  · refine ⟨A ∩ C, inter_subset_left, hpos, ?_⟩
    rwa [sdiff_self_inter]

/-- There are events that are more likely than nothing, but get smaller than all events with this
property. -/
private theorem exists_vanishing :
    ∃ T : ℕ → Set S, (∀ n, P (T n) ∅) ∧ ∀ H, P H ∅ → ∃ m, ∀ n ≥ m, P H (T n) := by
  choose f hf hpos hle using fun A : {A : Set S // P A ∅} => h.exists_smaller A.2
  let T : ℕ → {A : Set S // P A ∅} := fun n =>
    Nat.rec ⟨univ, h.nontrivial⟩ (fun _ A => ⟨f A, hpos A⟩) n
  have hsucc (n) : (T (n + 1)).1 = f (T n) := rfl
  have hanti : Antitone fun n => (T n).1 := antitone_nat_of_succ_le fun n => hf (T n)
  have hdisj : Pairwise (Function.onFun Disjoint fun n => (T n).1 \ (T (n + 1)).1) := by
    have hlt {m n : ℕ} (hmn : m < n) :
        Disjoint ((T m).1 \ (T (m + 1)).1) ((T n).1 \ (T (n + 1)).1) :=
      disjoint_sdiff_left.mono_right (sdiff_subset.trans (hanti hmn))
    intro m n hmn
    obtain hmn | hmn := hmn.lt_or_gt
    exacts [hlt hmn, (hlt hmn).symm]
  refine ⟨fun n => (T n).1, fun n => (T n).2, fun H hH => ?_⟩
  obtain ⟨k, hk⟩ := h.exists_bound hH
  obtain ⟨i, -, hi⟩ := hk _ hdisj
  exact ⟨i + 1, fun n hn =>
    h.lt_of_le_of_lt (h.le_trans (h.mono (hanti hn)) (hle (T i))) hi⟩

/-! ### Halves -/

/-- Two sides `B` and `C` are balanced with the rest `D`, if neither side is more likely than the
other side with the rest. -/
private structure Balanced (P : Set S → Set S → Prop) (A B C D : Set S) : Prop where
  left : Disjoint B C
  right : Disjoint (B ∪ C) D
  union : B ∪ C ∪ D = A
  le : ¬ P B (C ∪ D)
  ge : ¬ P C (B ∪ D)

/-- If finitely many events cover the rest, then we can put all parts of the rest on the two sides,
except for a part of one of these events. -/
private theorem balanced_exists_next {T : Set (Set S)} (hT : T.Finite) :
    ∀ {B C D : Set S}, Balanced P A B C D → D ⊆ ⋃₀ T →
      ∃ B' C' D', B ⊆ B' ∧ C ⊆ C' ∧ Balanced P A B' C' D' ∧ (D' = ∅ ∨ ∃ F ∈ T, D' ⊆ F) := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro B C D hb hD
    rw [sUnion_empty, subset_empty_iff] at hD
    exact ⟨B, C, D, Subset.rfl, Subset.rfl, hb, Or.inl hD⟩
  | @insert F T _ _ ih =>
    intro B C D hb hD
    have hBD := disjoint_union_left.1 hb.right
    by_cases hle : P (B ∪ D ∩ F) (C ∪ D \ F)
    · refine ⟨B, C ∪ D \ F, D ∩ F, Subset.rfl, subset_union_left, ⟨?_, ?_, ?_, ?_, ?_⟩,
        Or.inr ⟨F, mem_insert _ _, inter_subset_right⟩⟩
      · exact disjoint_union_right.2 ⟨hb.left, hBD.1.mono_right sdiff_subset⟩
      · rw [← union_assoc]
        exact disjoint_union_left.2 ⟨hb.right.mono_right inter_subset_left,
          disjoint_sdiff_left.mono_right inter_subset_right⟩
      · rw [← hb.union, ← union_assoc, union_assoc (B ∪ C), sdiff_union_inter]
      · rw [union_assoc, sdiff_union_inter]
        exact hb.le
      · exact h.asymm hle
    · obtain ⟨B', C', D', h₁, h₂, h₃, h₄⟩ := ih (B := B ∪ D ∩ F) (C := C) (D := D \ F)
        ⟨disjoint_union_left.2 ⟨hb.left, (hBD.2.mono_right inter_subset_left).symm⟩,
          disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hBD.1.mono_right sdiff_subset,
            disjoint_sdiff_right.mono_left inter_subset_right⟩, hBD.2.mono_right sdiff_subset⟩,
          by rw [← hb.union, union_right_comm B, union_assoc (B ∪ C),
            inter_union_sdiff], hle,
          by rw [union_assoc, inter_union_sdiff]; exact hb.ge⟩
        (by
          rw [sUnion_insert] at hD
          exact sdiff_subset_iff.2 hD)
      exact ⟨B', C', D', subset_union_left.trans h₁, h₂, h₃,
        h₄.imp_right fun ⟨G, hG, hG'⟩ => ⟨G, mem_insert_of_mem _ hG, hG'⟩⟩

/-- The limit of two balanced sides. -/
private theorem not_lt_of_approx {X Y : Set S} {X' Y' D : ℕ → Set S} (hX : ∀ n, X' n ⊆ X)
    (hY : ∀ n, Y ⊆ Y' n ∪ D n) (hb : ∀ n, ¬ P (Y' n) (X' n ∪ D n))
    (hD : ∀ H, P H ∅ → ∃ m, ∀ n ≥ m, P H (D n)) : ¬ P Y X := by
  intro hlt
  obtain ⟨H, hdH, hH, h₁⟩ := h.exists_between hlt
  obtain ⟨H', hdH', hH', h₂⟩ := h.exists_between h₁
  obtain ⟨m, hm⟩ := hD H hH
  obtain ⟨m', hm'⟩ := hD H' hH'
  have h₃ : ¬ P (Y' (max m m')) (X ∪ H) := h.le_trans (hb _)
    (h.union_le (h.mono (hX _)) (h.asymm (hm _ (le_max_left _ _))) hdH)
  exact h.le_trans (h.mono (hY (max m m')))
    (h.union_le h₃ (h.asymm (hm' _ (le_max_right _ _))) hdH') h₂

/-- **Each event has two halves** that are equally likely. -/
theorem exists_half (A : Set S) : ∃ B ⊆ A, ¬ P B (A \ B) ∧ ¬ P (A \ B) B := by
  obtain ⟨T, hT, hT'⟩ := h.exists_vanishing
  have hnext (n : ℕ) (x : {x : Set S × Set S × Set S // Balanced P A x.1 x.2.1 x.2.2}) :
      ∃ y : {x : Set S × Set S × Set S // Balanced P A x.1 x.2.1 x.2.2},
        x.1.1 ⊆ y.1.1 ∧ x.1.2.1 ⊆ y.1.2.1 ∧ P (T n) y.1.2.2 := by
    obtain ⟨R, hR, hR', hRT⟩ := h.small (hT n)
    obtain ⟨B, C, D, h₁, h₂, h₃, h₄⟩ := h.balanced_exists_next hR x.2
      (by rw [hR']; exact subset_univ _)
    refine ⟨⟨(B, C, D), h₃⟩, h₁, h₂, ?_⟩
    obtain h₄ | ⟨F, hF, h₄⟩ := h₄
    · change P (T n) D
      rw [h₄]
      exact hT n
    · have := hRT F hF
      rw [empty_union] at this
      exact h.lt_of_le_of_lt (h.mono h₄) this
  choose f hf₁ hf₂ hf₃ using hnext
  have h₀ : Balanced P A ∅ ∅ A := ⟨disjoint_empty _, by simp, by simp, h.nonneg _, h.nonneg _⟩
  let x : ℕ → {x : Set S × Set S × Set S // Balanced P A x.1 x.2.1 x.2.2} := fun n =>
    Nat.rec ⟨(∅, ∅, A), h₀⟩ f n
  have hD (H : Set S) (hH : P H ∅) : ∃ m, ∀ n ≥ m, P H (x n).1.2.2 := by
    obtain ⟨m, hm⟩ := hT' H hH
    refine ⟨m + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
    exact h.lt_of_le_of_lt (h.asymm (hf₃ k (x k))) (hm k (Nat.le_of_succ_le_succ hn))
  have hB : Monotone fun n => (x n).1.1 := monotone_nat_of_le_succ fun n => hf₁ n (x n)
  have hC : Monotone fun n => (x n).1.2.1 := monotone_nat_of_le_succ fun n => hf₂ n (x n)
  have hunion (n) : (x n).1.1 ∪ (x n).1.2.1 ∪ (x n).1.2.2 = A := (x n).2.union
  have hmem (n) (s : S) : s ∈ A ↔ s ∈ (x n).1.1 ∪ (x n).1.2.1 ∪ (x n).1.2.2 :=
    (Set.ext_iff.1 (hunion n) s).symm
  have hBC (m n) : Disjoint (x m).1.1 (x n).1.2.1 :=
    (x (max m n)).2.left.mono (hB (le_max_left m n)) (hC (le_max_right m n))
  have hsub (n) : (⋃ n, (x n).1.1) ⊆ (x n).1.1 ∪ (x n).1.2.2 := by
    refine iUnion_subset fun m s hs => ?_
    obtain (hs' | hs') | hs' := (hmem n s).1 ((hmem m s).2 (Or.inl (Or.inl hs)))
    exacts [Or.inl hs', (Set.disjoint_left.1 (hBC m n) hs hs').elim, Or.inr hs']
  refine ⟨⋃ n, (x n).1.1, iUnion_subset fun n s hs => (hmem n s).2 (Or.inl (Or.inl hs)), ?_, ?_⟩
  · refine h.not_lt_of_approx (X' := fun n => (x n).1.2.1)
      (fun n s hs => ⟨(hmem n s).2 (Or.inl (Or.inr hs)), ?_⟩)
      hsub (fun n => (x n).2.le) hD
    simp only [mem_iUnion, not_exists]
    exact fun m hm => Set.disjoint_left.1 (hBC m n) hm hs
  · refine h.not_lt_of_approx (X' := fun n => (x n).1.1) (Y' := fun n => (x n).1.2.1)
      (fun n => subset_iUnion (fun n => (x n).1.1) n) (fun n s hs => ?_) (fun n => (x n).2.ge) hD
    obtain (hs' | hs') | hs' := (hmem n s).1 hs.1
    exacts [(hs.2 (mem_iUnion.2 ⟨n, hs'⟩)).elim, Or.inl hs', Or.inr hs']

end Rules

end IsFineComparison

end

end GameTheoryLib
