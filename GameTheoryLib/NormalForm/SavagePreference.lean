module

public import GameTheoryLib.NormalForm.SavageProbability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Savage's conditions for choices under uncertainty

A player chooses between **acts.** An act `f` gives the outcome `f s` in the state `s`. The player
does not know the state, and there are no probabilities. The player only compares acts.

Savage's conditions `P1` to `P6` say when such a preference is consistent
(`IsSavagePreference`). In this file, we show that they lead to probabilities. An event `A` is more
likely than `B` if the player prefers to win a prize in `A` instead of `B`. These comparisons are
fine in the sense of `GameTheoryLib.NormalForm.FineComparison`, so Savage's first theorem gives
exactly one probability `π` (`IsSavagePreference.exists_probability`).

We also show how to replace an outcome. Let `z` be between a good outcome `x` and a bad outcome `y`.
Then there is a number `c` such that, in each event `A`, the outcome `z` is as good as `x` in a part
of `A` with the share `c` and `y` in the rest (`IsSavagePreference.exists_share`).

The utility functions are in `GameTheoryLib.NormalForm.SavageUtility`.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §7, after Savage (1954).
-/

namespace GameTheoryLib

public section

open Set

variable {S X : Type*}

open scoped Classical in
/-- The act that is `f` in the event `A` and `g` in all other states. -/
@[expose] noncomputable def splice (A : Set S) (f g : S → X) : S → X :=
  fun s => if s ∈ A then f s else g s

/-- The act that gives `x` in the event `A` and `y` otherwise. -/
@[expose] noncomputable def bet (x : X) (A : Set S) (y : X) : S → X :=
  splice A (fun _ => x) fun _ => y

/-- In the event, the new act is used. -/
theorem splice_of_mem {A : Set S} {f g : S → X} {s : S} (hs : s ∈ A) : splice A f g s = f s :=
  ite_eq_left hs

/-- Outside the event, the old act is used. -/
theorem splice_of_notMem {A : Set S} {f g : S → X} {s : S} (hs : s ∉ A) :
    splice A f g s = g s :=
  ite_eq_right hs

/-- To replace an act by itself changes nothing. -/
theorem splice_self (A : Set S) (f : S → X) : splice A f f = f := by
  ext s
  by_cases hs : s ∈ A
  · rw [splice_of_mem hs]
  · rw [splice_of_notMem hs]

/-- Bets on two events together. -/
theorem splice_bet (x y : X) (A B : Set S) :
    splice A (fun _ => x) (bet x B y) = bet x (A ∪ B) y := by
  ext s
  by_cases hA : s ∈ A
  · rw [splice_of_mem hA, bet, splice_of_mem (show s ∈ A ∪ B from Or.inl hA)]
  · by_cases hB : s ∈ B
    · rw [splice_of_notMem hA, bet, splice_of_mem hB, bet,
        splice_of_mem (show s ∈ A ∪ B from Or.inr hB)]
    · rw [splice_of_notMem hA, bet, splice_of_notMem hB, bet,
        splice_of_notMem (show s ∉ A ∪ B from fun h => h.elim hA hB)]

/-- A bet that is always won. -/
theorem bet_univ (x y : X) : bet x (univ : Set S) y = fun _ => x :=
  funext fun s => splice_of_mem (mem_univ s)

/-- A bet that is never won. -/
theorem bet_empty (x y : X) : bet x (∅ : Set S) y = fun _ => y :=
  funext fun s => splice_of_notMem (notMem_empty s)

/-- To replace the prize by the bad outcome in the event `C` makes the winning event smaller. -/
theorem splice_bet_right (x y : X) (B C : Set S) :
    splice C (fun _ => y) (bet x B y) = bet x (B \ C) y := by
  ext s
  by_cases hC : s ∈ C
  · rw [splice_of_mem hC, bet, splice_of_notMem (show s ∉ B \ C from fun h => h.2 hC)]
  · by_cases hB : s ∈ B
    · rw [splice_of_notMem hC, bet, splice_of_mem hB, bet,
        splice_of_mem (show s ∈ B \ C from ⟨hB, hC⟩)]
    · rw [splice_of_notMem hC, bet, splice_of_notMem hB, bet,
        splice_of_notMem (show s ∉ B \ C from fun h => hB h.1)]

/-- An event is null if the player does not care what happens there. -/
@[expose] def IsNullEvent (P : (S → X) → (S → X) → Prop) (A : Set S) : Prop :=
  ∀ f g, EqOn f g Aᶜ → ¬ P f g

/-- Savage's conditions for a preference over acts. Here `P f g` says that `f` is better than `g`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §7, P1 to P6. -/
structure IsSavagePreference (P : (S → X) → (S → X) → Prop) : Prop where
  /-- P1: two acts are not both better than the other one. -/
  asymm : ∀ {f g}, P f g → ¬ P g f
  /-- P1: if `f` is better than `h`, then each act is worse than `f` or better than `h`. -/
  negTrans : ∀ {f h} (g), P f h → P f g ∨ P g h
  /-- P2: states in which two acts are equal do not matter. -/
  sureThing : ∀ {A : Set S} {f g f' g'}, EqOn f f' A → EqOn g g' A → EqOn f g Aᶜ → EqOn f' g' Aᶜ →
    P f g → P f' g'
  /-- P3: a better outcome in an event makes an act better, if the event is not null. -/
  outcome : ∀ {A : Set S} {x y h}, ¬ IsNullEvent P A →
    (P (splice A (fun _ => x) h) (splice A (fun _ => y) h) ↔ P (fun _ => x) fun _ => y)
  /-- P4: the prizes do not matter for the question which event is more likely. -/
  prize : ∀ {A B : Set S} {x y x' y'}, P (fun _ => x) (fun _ => y) →
    P (fun _ => x') (fun _ => y') → P (bet x A y) (bet x B y) → P (bet x' A y') (bet x' B y')
  /-- P5: the player is not indifferent between all outcomes. -/
  nontrivial : ∃ x y, P (fun _ => x) fun _ => y
  /-- P6: the states can be divided into small events. A change in one of them does not change a
  strict preference. -/
  small : ∀ {f g}, P f g → ∀ x, ∃ T : Set (Set S), T.Finite ∧ T.PairwiseDisjoint id ∧
    ⋃₀ T = univ ∧ ∀ C ∈ T, P (splice C (fun _ => x) f) g ∧ P f (splice C (fun _ => x) g)

namespace IsSavagePreference

variable {P : (S → X) → (S → X) → Prop} {f g k : S → X} {x y z : X} {A B : Set S}

section Rules

variable (h : IsSavagePreference P)

include h

/-- The comparison "not better than" is transitive. -/
theorem le_trans (h₁ : ¬ P f g) (h₂ : ¬ P g k) : ¬ P f k := fun h' =>
  (h.negTrans g h').elim h₁ h₂

/-- A mixed rule: `k` is at least as good as `g`, and `g` is better than `f`. -/
theorem lt_of_lt_of_le (h₁ : P g f) (h₂ : ¬ P g k) : P k f := (h.negTrans k h₁).resolve_left h₂

/-- A mixed rule: `k` is better than `g`, and `g` is at least as good as `f`. -/
theorem lt_of_le_of_lt (h₁ : ¬ P f g) (h₂ : P k g) : P k f := (h.negTrans f h₂).resolve_right h₁

/-- Each act is as good as itself. -/
theorem le_refl (f : S → X) : ¬ P f f := fun h' => h.asymm h' h'

/-- If a change in the event `A` does not help, then it also does not help if the act is different
in the other states. -/
theorem splice_le {k' : S → X} (hfg : ¬ P (splice A f k) (splice A g k)) :
    ¬ P (splice A f k') (splice A g k') := fun h' => hfg <|
  h.sureThing (A := A) (fun s hs => by rw [splice_of_mem hs, splice_of_mem hs])
    (fun s hs => by rw [splice_of_mem hs, splice_of_mem hs])
    (fun s hs => by rw [splice_of_notMem hs, splice_of_notMem hs])
    (fun s hs => by rw [splice_of_notMem hs, splice_of_notMem hs]) h'

/-- If `y` is not better than `x`, then it does not help to replace `x` by `y` in an event. -/
theorem outcome_le (hxy : ¬ P (fun _ => y) fun _ => x) (A : Set S) (k : S → X) :
    ¬ P (splice A (fun _ => y) k) (splice A (fun _ => x) k) := by
  by_cases hA : IsNullEvent P A
  · exact hA _ _ fun s hs => by rw [splice_of_notMem hs, splice_of_notMem hs]
  · rwa [h.outcome hA]

end Rules

/-! ### Probabilities -/

section Probability

variable (h : IsSavagePreference P)

include h

/-- **Comparisons of events from choices.** An event is more likely than another one if it is better
to win a prize there. These comparisons are fine. -/
theorem isFineComparison (hxy : P (fun _ => x) fun _ => y) :
    IsFineComparison fun A B => P (bet x A y) (bet x B y) where
  asymm := h.asymm
  negTrans _ := h.negTrans _
  nontrivial := by rwa [bet_univ, bet_empty]
  nonneg A := by
    have := h.outcome_le (h.asymm hxy) A fun _ => y
    rw [splice_self] at this
    rwa [bet_empty]
  union_iff := by
    intro A B C hd
    have hA (s) (hs : s ∈ Cᶜ) : bet x (A ∪ C) y s = bet x A y s := by
      rw [union_comm, ← splice_bet, splice_of_notMem hs]
    have hB (s) (hs : s ∈ Cᶜ) : bet x (B ∪ C) y s = bet x B y s := by
      rw [union_comm, ← splice_bet, splice_of_notMem hs]
    have hAC (A) (s) (hs : s ∈ C) : bet x (A ∪ C) y s = x := by
      rw [union_comm, ← splice_bet, splice_of_mem hs]
    have hno (s) (hs : s ∈ Cᶜᶜ) : s ∉ A ∪ B := fun h' =>
      Set.disjoint_left.1 hd h' (not_not.1 hs)
    have h₁ : EqOn (bet x (A ∪ C) y) (bet x (B ∪ C) y) Cᶜᶜ := fun s hs => by
      rw [hAC A s (not_not.1 hs), hAC B s (not_not.1 hs)]
    have h₂ : EqOn (bet x A y) (bet x B y) Cᶜᶜ := fun s hs => by
      rw [bet, splice_of_notMem fun h' => hno s hs (Or.inl h'), bet,
        splice_of_notMem fun h' => hno s hs (Or.inr h')]
    exact ⟨h.sureThing hA hB h₁ h₂,
      h.sureThing (fun s hs => (hA s hs).symm) (fun s hs => (hB s hs).symm) h₂ h₁⟩
  small := by
    intro A B hAB
    obtain ⟨T, hT, -, hT', hTC⟩ := h.small hAB x
    refine ⟨T, hT, hT', fun C hC => ?_⟩
    have := (hTC C hC).2
    rwa [splice_bet, union_comm] at this

/-- **The probabilities of the player.** There is exactly one additive probability such that it is
better to win a prize in the event with the larger probability. Each event has parts of all smaller
probabilities.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.1. -/
theorem exists_probability : ∃ π : Set S → ℝ, IsAdditiveProbability π ∧
    (∀ x y, P (fun _ => x) (fun _ => y) → ∀ A B, P (bet x A y) (bet x B y) ↔ π B < π A) ∧
    ∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A := by
  obtain ⟨x, y, hxy⟩ := h.nontrivial
  obtain ⟨π, ⟨hπ, hP⟩, -⟩ := (h.isFineComparison hxy).existsUnique_probability
  refine ⟨π, hπ, fun x' y' hxy' A B => ?_, fun A c h₀ h₁ =>
    (h.isFineComparison hxy).exists_subset_eq_mul hπ hP A h₀ h₁⟩
  rw [← hP]
  exact ⟨h.prize hxy' hxy, h.prize hxy hxy'⟩

end Probability

/-! ### Replace an outcome -/

section Share

variable (h : IsSavagePreference P) {π : Set S → ℝ} (hπ : IsAdditiveProbability π)
  (hP : ∀ x y, P (fun _ => x) (fun _ => y) → ∀ A B, P (bet x A y) (bet x B y) ↔ π B < π A)
  (hdiv : ∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A)

include h hπ hP

/-- An event is null if and only if it has the probability zero. -/
theorem isNullEvent_iff : IsNullEvent P A ↔ π A = 0 := by
  obtain ⟨x, y, hxy⟩ := h.nontrivial
  have h₀ : π ∅ = 0 := hπ.empty
  constructor
  · intro hA
    have h₁ := hA (bet x A y) (bet x ∅ y) fun s hs => by
      rw [bet, splice_of_notMem hs, bet_empty]
    rw [hP x y hxy, h₀, not_lt] at h₁
    exact h₁.antisymm (hπ.nonneg A)
  · intro hA
    by_contra hnull
    have h₁ := (h.outcome (h := fun _ => y) hnull).2 hxy
    have h₂ : splice A (fun _ => y) (fun _ => y) = bet x ∅ y := by
      rw [bet_empty, splice_self]
    rw [h₂] at h₁
    have := (hP x y hxy A ∅).1 h₁
    rw [hA, h₀] at this
    exact this.false

omit h hP in
/-- If finitely many events cover all states, then one of them has a part in `D` with a positive
probability. -/
private theorem exists_pos_inter {T : Set (Set S)} (hT : T.Finite) (hT' : ⋃₀ T = univ) {D : Set S}
    (hD : 0 < π D) : ∃ C ∈ T, 0 < π (D ∩ C) := by
  by_contra! hno
  have hle : ∀ R ⊆ T, π (D ∩ ⋃₀ R) ≤ 0 := fun R hR => by
    induction R, hT.subset hR using Set.Finite.induction_on with
    | empty => rw [sUnion_empty, inter_empty, hπ.empty]
    | @insert C R _ _ ih =>
      rw [sUnion_insert, inter_union_distrib_left]
      linarith [hπ.union_le (D ∩ C) (D ∩ ⋃₀ R), hno C (hR (mem_insert _ _)),
        ih ((subset_insert _ _).trans hR)]
  have := hle T Subset.rfl
  rw [hT', inter_univ] at this
  exact this.not_gt hD

include hdiv

/-- Between two outcomes, there is a bet on the good one that is as good as a given bet on a third
outcome. -/
theorem exists_bet_eq (hxy : P (fun _ => x) fun _ => y) (hzx : ¬ P (fun _ => z) fun _ => x)
    (hyz : ¬ P (fun _ => y) fun _ => z) (A : Set S) :
    ∃ B ⊆ A, ¬ P (bet z A y) (bet x B y) ∧ ¬ P (bet x B y) (bet z A y) := by
  choose! F hF hFA using hdiv A
  have hlt := hP x y hxy
  have hle {B C : Set S} (hBC : π B ≤ π C) : ¬ P (bet x B y) (bet x C y) := by
    rw [hlt, not_lt]
    exact hBC
  have hZA : ¬ P (bet z A y) (bet x A y) := h.outcome_le hzx A _
  have hZ₀ : ¬ P (bet x ∅ y) (bet z A y) := by
    have := h.outcome_le hyz A fun _ => y
    rw [splice_self] at this
    rwa [bet_empty]
  let K : Set ℝ := {c | (0 ≤ c ∧ c ≤ 1) ∧ ¬ P (bet x (F c) y) (bet z A y)}
  have hK₀ : (0 : ℝ) ∈ K := by
    refine ⟨⟨le_rfl, zero_le_one⟩, h.le_trans (hle ?_) hZ₀⟩
    rw [hFA 0 le_rfl zero_le_one, zero_mul, hπ.empty]
  have hKb : BddAbove K := ⟨1, fun c hc => hc.1.2⟩
  have hs₀ : 0 ≤ sSup K := le_csSup hKb hK₀
  have hs₁ : sSup K ≤ 1 := csSup_le ⟨0, hK₀⟩ fun c hc => hc.1.2
  have hFs := hFA _ hs₀ hs₁
  refine ⟨F (sSup K), hF _ hs₀ hs₁, fun hlt' => ?_, fun hlt' => ?_⟩
  · -- The bet on `x` is worse, so its event can be larger.
    have hD : 0 < π (A \ F (sSup K)) := by
      by_contra! hD
      have := hπ.union (F (sSup K)) (A \ F (sSup K)) disjoint_sdiff_right
      rw [union_sdiff_cancel (hF _ hs₀ hs₁)] at this
      exact h.le_trans hZA (hle (by linarith)) hlt'
    obtain ⟨T, hT, -, hT', hTC⟩ := h.small hlt' x
    obtain ⟨C, hC, hpos⟩ := exists_pos_inter hπ hT hT' hD
    have h₁ := (hTC C hC).2
    rw [splice_bet] at h₁
    have hsub : F (sSup K) ∪ (A \ F (sSup K)) ∩ C ⊆ A :=
      union_subset (hF _ hs₀ hs₁) (inter_subset_left.trans sdiff_subset)
    have hsum := hπ.union (F (sSup K)) ((A \ F (sSup K)) ∩ C)
      (disjoint_sdiff_right.mono_right inter_subset_left)
    have hA : 0 < π A := hD.trans_le (hπ.mono sdiff_subset)
    have hle' := hπ.mono hsub
    set c := π (F (sSup K) ∪ (A \ F (sSup K)) ∩ C) / π A with hc
    have hcA : c * π A = π (F (sSup K) ∪ (A \ F (sSup K)) ∩ C) := div_mul_cancel₀ _ hA.ne'
    have hc₀ : 0 ≤ c := div_nonneg (hπ.nonneg _) hA.le
    have hc₁ : c ≤ 1 := div_le_one_of_le₀ hle' hA.le
    have hmem : c ∈ K := by
      refine ⟨⟨hc₀, hc₁⟩, h.le_trans (hle ?_) (h.asymm h₁)⟩
      rw [hFA c hc₀ hc₁, hcA]
      exact hπ.mono (union_subset subset_union_right (inter_subset_right.trans subset_union_left))
    have := mul_le_mul_of_nonneg_right (le_csSup hKb hmem) hA.le
    linarith
  · -- The bet on `x` is better, so its event can be smaller.
    have hD : 0 < π (F (sSup K)) := by
      by_contra! hD
      exact h.le_trans (hle (hD.trans_eq hπ.empty.symm)) hZ₀ hlt'
    obtain ⟨T, hT, -, hT', hTC⟩ := h.small hlt' y
    obtain ⟨C, hC, hpos⟩ := exists_pos_inter hπ hT hT' hD
    have h₁ := (hTC C hC).1
    rw [splice_bet_right] at h₁
    have hsum := hπ.union (F (sSup K) \ C) (F (sSup K) ∩ C)
      (disjoint_sdiff_left.mono_right inter_subset_right)
    rw [sdiff_union_inter] at hsum
    have hA : 0 < π A := hD.trans_le (hπ.mono (hF _ hs₀ hs₁))
    obtain ⟨c, hc, hlt''⟩ := exists_lt_of_lt_csSup ⟨0, hK₀⟩
      (show π (F (sSup K) \ C) / π A < sSup K by rw [div_lt_iff₀ hA]; linarith)
    rw [div_lt_iff₀ hA, ← hFA c hc.1.1 hc.1.2] at hlt''
    exact h.le_trans (hle hlt''.le) hc.2 h₁

/-- **Replace an outcome.** Let `z` be between the good outcome `x` and the bad outcome `y`. Then
there is a number `c`, such that in each event `A`, the outcome `z` can be replaced by `x` in a part
of `A` with the share `c` and by `y` in the rest of `A`. The player is indifferent. -/
theorem exists_share (hxy : P (fun _ => x) fun _ => y) (hzx : ¬ P (fun _ => z) fun _ => x)
    (hyz : ¬ P (fun _ => y) fun _ => z) : ∃ c, ∀ A, ∃ B ⊆ A, π B = c * π A ∧
      ∀ k, ¬ P (splice A (fun _ => z) k) (splice A (bet x B y) k) ∧
        ¬ P (splice A (bet x B y) k) (splice A (fun _ => z) k) := by
  by_cases hzy : P (fun _ => z) fun _ => y
  · choose F hFA hF₁ hF₂ using h.exists_bet_eq hπ hP hdiv hxy hzx hyz
    have hlt := hP x y hxy
    have hbet {A B : Set S} (hBA : B ⊆ A) : splice A (bet x B y) (fun _ => y) = bet x B y := by
      ext s
      by_cases hs : s ∈ A
      · rw [splice_of_mem hs]
      · rw [splice_of_notMem hs, bet, splice_of_notMem fun h' => hs (hBA h')]
    have hcomp (A B : Set S) : P (bet z A y) (bet z B y) ↔ π (F B) < π (F A) := by
      rw [← hlt]
      exact ⟨fun h' => h.lt_of_le_of_lt (hF₂ B) (h.lt_of_lt_of_le h' (hF₁ A)),
        fun h' => h.lt_of_le_of_lt (hF₁ B) (h.lt_of_lt_of_le h' (hF₂ A))⟩
    have hadd (A B : Set S) (hd : Disjoint A B) : π (F (A ∪ B)) = π (F A) + π (F B) := by
      rw [← hπ.union _ _ (hd.mono (hFA A) (hFA B))]
      have e₁ : splice A (fun _ => z) (bet z B y) = bet z (A ∪ B) y := splice_bet _ _ _ _
      have e₂ : splice A (bet x (F A) y) (bet z B y) =
          splice B (fun _ => z) (bet x (F A) y) := by
        ext s
        by_cases hA : s ∈ A
        · rw [splice_of_mem hA, splice_of_notMem (Set.disjoint_left.1 hd hA)]
        · by_cases hB : s ∈ B
          · rw [splice_of_notMem hA, splice_of_mem hB, bet, splice_of_mem hB]
          · rw [splice_of_notMem hA, splice_of_notMem hB, bet, splice_of_notMem hB, bet,
              splice_of_notMem fun h' => hA (hFA A h')]
      have e₃ : splice B (bet x (F B) y) (bet x (F A) y) = bet x (F A ∪ F B) y := by
        rw [union_comm, ← splice_bet]
        ext s
        by_cases hB : s ∈ F B
        · rw [splice_of_mem (hFA B hB), splice_of_mem hB, bet, splice_of_mem hB]
        · by_cases hB' : s ∈ B
          · rw [splice_of_mem hB', splice_of_notMem hB, bet, splice_of_notMem hB, bet,
              splice_of_notMem fun h' => Set.disjoint_left.1 hd (hFA A h') hB']
          · rw [splice_of_notMem hB', splice_of_notMem hB]
      have l₁ (k) : ¬ P (splice A (fun _ => z) k) (splice A (bet x (F A) y) k) :=
        h.splice_le (k := fun _ => y) (by rw [hbet (hFA A)]; exact hF₁ A)
      have l₂ (k) : ¬ P (splice A (bet x (F A) y) k) (splice A (fun _ => z) k) :=
        h.splice_le (k := fun _ => y) (by rw [hbet (hFA A)]; exact hF₂ A)
      have l₃ (k) : ¬ P (splice B (fun _ => z) k) (splice B (bet x (F B) y) k) :=
        h.splice_le (k := fun _ => y) (by rw [hbet (hFA B)]; exact hF₁ B)
      have l₄ (k) : ¬ P (splice B (bet x (F B) y) k) (splice B (fun _ => z) k) :=
        h.splice_le (k := fun _ => y) (by rw [hbet (hFA B)]; exact hF₂ B)
      have up : ¬ P (bet z (A ∪ B) y) (bet x (F A ∪ F B) y) := by
        rw [← e₁, ← e₃]
        refine h.le_trans (l₁ _) ?_
        rw [e₂]
        exact l₃ _
      have down : ¬ P (bet x (F A ∪ F B) y) (bet z (A ∪ B) y) := by
        rw [← e₁, ← e₃]
        refine h.le_trans (l₄ _) ?_
        rw [← e₂]
        exact l₂ _
      refine le_antisymm ?_ ?_
      · rw [← not_lt, ← hlt]
        exact h.le_trans (hF₂ _) up
      · rw [← not_lt, ← hlt]
        exact h.le_trans down (hF₁ _)
    have hpos : 0 < π (F univ) := by
      have : P (bet z univ y) (bet z ∅ y) := by rwa [bet_univ, bet_empty]
      exact (hπ.nonneg _).trans_lt ((hcomp _ _).1 this)
    obtain ⟨_, _, huniq⟩ := (h.isFineComparison hzy).existsUnique_probability
    have heq : π = fun A => π (F A) / π (F univ) := by
      refine (huniq π ⟨hπ, hP z y hzy⟩).trans (huniq _ ⟨⟨fun A => div_nonneg (hπ.nonneg _) hpos.le,
        div_self hpos.ne', fun A B hd => ?_⟩, fun A B => ?_⟩).symm
      · rw [hadd A B hd, add_div]
      · rw [hcomp, div_lt_div_iff_of_pos_right hpos]
    refine ⟨π (F univ), fun A => ⟨F A, hFA A, ?_, fun k => ⟨?_, ?_⟩⟩⟩
    · have := congrFun heq A
      rw [this, mul_div_cancel₀ _ hpos.ne']
    · exact h.splice_le (k := fun _ => y) (by rw [hbet (hFA A)]; exact hF₁ A)
    · exact h.splice_le (k := fun _ => y) (by rw [hbet (hFA A)]; exact hF₂ A)
  · refine ⟨0, fun A => ⟨∅, empty_subset A, by rw [hπ.empty, zero_mul], fun k => ?_⟩⟩
    rw [bet_empty]
    exact ⟨h.outcome_le hzy A k, h.outcome_le hyz A k⟩

end Share

end IsSavagePreference

end

end GameTheoryLib
