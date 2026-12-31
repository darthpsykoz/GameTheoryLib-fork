module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# When is one ballot better than another one?

Each voter names a set of candidates, and each named candidate gets one vote. The candidates with
the most votes win. One ballot dominates another one if and only if it only adds liked candidates
and only leaves out disliked ones, in a precise sense (`ballotDominates_iff`). The answer depends
only on the order of the candidates, and not on the way to break ties.

The file `ApprovalVoting` finds the ballots that are not dominated.
-/

namespace GameTheoryLib

public section

variable {A U : Type*} [DecidableEq A]

section Ballots

variable [Fintype A]

/-- The candidates with the most votes. The other voters give `f a` votes to the candidate `a`, and
one more voter has the ballot `S`.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), §3.2. -/
@[expose]
def voteWinners (f : A → ℕ) (S : Finset A) : Finset A :=
  {a | ∀ b, f b + (if b ∈ S then 1 else 0) ≤ f a + if a ∈ S then 1 else 0}

theorem mem_voteWinners {f : A → ℕ} {S : Finset A} {a : A} :
    a ∈ voteWinners f S ↔ ∀ b, f b + (if b ∈ S then 1 else 0) ≤ f a + if a ∈ S then 1 else 0 := by
  simp [voteWinners]

/-- Some candidate wins. -/
theorem voteWinners_nonempty [Nonempty A] (f : A → ℕ) (S : Finset A) :
    (voteWinners f S).Nonempty := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => f a + if a ∈ S then 1 else 0
  exact ⟨a, mem_voteWinners.2 ha⟩

end Ballots

/-- How a voter compares sets of winners. `R X Y` means that `X` is at least as good as `Y`, and
`P X Y` means that it is better. The voter values the candidate `a` at `u a`. A tie of two
candidates is between them. If the candidates in `X` are at least as good as those in `Y` and `Z`,
and those in `Y` are at least as good as those in `Z`, then `X ∪ Y` is at least as good as `Y ∪ Z`.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), §3.1, Assumptions P
and R. -/
structure IsOutcomePreference [LT U] [LE U] (u : A → U) (R P : Finset A → Finset A → Prop) :
    Prop where
  /-- A set cannot be better and also not better. -/
  not_of_better : ∀ {X Y}, X.Nonempty → Y.Nonempty → P X Y → ¬ R Y X
  /-- The order of single winners is the order of the candidates. -/
  single : ∀ {a b}, u b < u a → P {a} {b}
  /-- The better candidate alone is better than a tie. -/
  better_pair : ∀ {a b}, u b < u a → P {a} {a, b}
  /-- A tie is better than the worse candidate alone. -/
  pair_better : ∀ {a b}, u b < u a → P {a, b} {b}
  /-- The assumption on unions. -/
  union : ∀ {X Y Z}, (X ∪ Y).Nonempty → (Y ∪ Z).Nonempty → (∀ x ∈ X, ∀ y ∈ Y, u y ≤ u x) →
    (∀ y ∈ Y, ∀ z ∈ Z, u z ≤ u y) → (∀ x ∈ X, ∀ z ∈ Z, u z ≤ u x) → R (X ∪ Y) (Y ∪ Z)

/-- The average value of the winners. This is the expected value if a fair lottery breaks ties. -/
@[expose]
noncomputable def averageValue (u : A → ℝ) (X : Finset A) : ℝ := (∑ x ∈ X, u x) / X.card

/-- A set that is made larger by candidates with at least the value `c` has at least the average
`c`, if the old average is at least `c`. -/
private theorem averageValue_le_union {u : A → ℝ} {X Y : Finset A} (hY : Y.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, u y ≤ u x) : averageValue u Y ≤ averageValue u (X ∪ Y) := by
  have hY' : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hle : ∀ x ∈ X \ Y, averageValue u Y ≤ u x := fun x hx => by
    rw [averageValue, div_le_iff₀ hY', mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y hy => h x (Finset.mem_sdiff.1 hx).1 y hy
  have hsum := Finset.card_nsmul_le_sum _ _ _ hle
  rw [nsmul_eq_mul] at hsum
  have hu : X ∪ Y = X \ Y ∪ Y := Finset.sdiff_union_self_eq_union.symm
  have hd : Disjoint (X \ Y) Y := Finset.sdiff_disjoint
  have hsumY : averageValue u Y * Y.card = ∑ y ∈ Y, u y := div_mul_cancel₀ _ hY'.ne'
  rw [show averageValue u (X ∪ Y) = (∑ x ∈ X ∪ Y, u x) / (X ∪ Y).card from rfl, hu,
    Finset.sum_union hd, Finset.card_union_of_disjoint hd,
    le_div_iff₀ (by push_cast; positivity)]
  push_cast
  linarith

omit [DecidableEq A] in
private theorem averageValue_neg (u : A → ℝ) (X : Finset A) :
    averageValue (fun a => -u a) X = -averageValue u X := by
  simp [averageValue, neg_div]

/-- **A fair lottery.** The comparison of the average values satisfies all assumptions. -/
theorem isOutcomePreference_averageValue (u : A → ℝ) :
    IsOutcomePreference u (fun X Y => averageValue u Y ≤ averageValue u X)
      fun X Y => averageValue u Y < averageValue u X where
  not_of_better _ _ h := h.not_ge
  single h := by simpa [averageValue] using h
  better_pair {a b} h := by
    have hab : a ≠ b := by
      rintro rfl
      exact h.false
    simp only [averageValue, Finset.sum_pair hab, Finset.card_pair hab, Finset.sum_singleton,
      Finset.card_singleton, Nat.cast_one, div_one, Nat.cast_ofNat]
    linarith
  pair_better {a b} h := by
    have hab : a ≠ b := by
      rintro rfl
      exact h.false
    simp only [averageValue, Finset.sum_pair hab, Finset.card_pair hab, Finset.sum_singleton,
      Finset.card_singleton, Nat.cast_one, div_one, Nat.cast_ofNat]
    linarith
  union {X Y Z} hXY hYZ h1 h2 h3 := by
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · rw [Finset.union_empty] at hXY ⊢
      rw [Finset.empty_union] at hYZ ⊢
      have hX' : (0 : ℝ) < X.card := by exact_mod_cast hXY.card_pos
      have hZ' : (0 : ℝ) < Z.card := by exact_mod_cast hYZ.card_pos
      obtain ⟨z, hz, hmax⟩ := Z.exists_max_image u hYZ
      refine le_trans (b := u z) ?_ ?_
      · rw [averageValue, div_le_iff₀ hZ', mul_comm, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hmax
      · rw [averageValue, le_div_iff₀ hX', mul_comm, ← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun x hx => h3 x hx z hz
    · refine le_trans (b := averageValue u Y) ?_ (averageValue_le_union hY h1)
      have := averageValue_le_union (u := fun a => -u a) (X := Z) hY fun z hz y hy =>
        neg_le_neg (h2 y hy z hz)
      rw [averageValue_neg, averageValue_neg, Finset.union_comm] at this
      linarith

section Dominance

variable [LinearOrder U]

/-- A set of candidates is high if all other candidates are at most as good as each of its members.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), §3.1. -/
@[expose]
def IsHigh (u : A → U) (S : Finset A) : Prop := ∀ a ∈ S, ∀ b ∉ S, u b ≤ u a

/-- A set of candidates is low if all other candidates are at least as good as each of its members.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), §3.1. -/
@[expose]
def IsLow (u : A → U) (S : Finset A) : Prop := ∀ a ∈ S, ∀ b ∉ S, u a ≤ u b

variable [Fintype A] {u : A → U} {R P : Finset A → Finset A → Prop} {S T : Finset A}

/-- The ballot `S` dominates the ballot `T`: its winners are always at least as good, and sometimes
better.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Definition 2. -/
@[expose]
def BallotDominates (R P : Finset A → Finset A → Prop) (S T : Finset A) : Prop :=
  (∀ f, R (voteWinners f S) (voteWinners f T)) ∧ ∃ f, P (voteWinners f S) (voteWinners f T)

/-- Only `a` and `b` can win, and they have the same number of other votes. -/
private def duel (a b x : A) : ℕ := if x = a ∨ x = b then 2 else 0

private theorem mem_voteWinners_duel {a b x : A} :
    x ∈ voteWinners (duel a b) S ↔ (x = a ∨ x = b) ∧
      (if a ∈ S then 1 else 0) ≤ (if x ∈ S then 1 else 0) ∧
        (if b ∈ S then 1 else 0) ≤ if x ∈ S then 1 else 0 := by
  rw [mem_voteWinners]
  constructor
  · intro h
    have ha := h a
    have hb := h b
    simp only [duel, true_or, or_true, ite_true] at ha hb
    by_cases hx : x = a ∨ x = b
    · simp only [hx, ite_true] at ha hb
      exact ⟨hx, by omega, by omega⟩
    · simp only [hx, ite_false] at ha hb
      split_ifs at ha hb <;> omega
  · rintro ⟨hx, ha, hb⟩ y
    simp only [duel, hx, ite_true]
    by_cases hy : y = a ∨ y = b
    · rcases hy with rfl | rfl <;> simp only [true_or, or_true, ite_true] <;> omega
    · simp only [hy, ite_false]
      split_ifs <;> omega

/-- If the ballot `S` helps the better candidate `a` against `b` more than `T`, then it is better in
a contest of these two. -/
private theorem better_duel (h : IsOutcomePreference u R P) {a b : A} (hab : u b < u a)
    (hST : (if a ∈ T then 1 else 0) + (if b ∈ S then 1 else 0) <
      (if a ∈ S then 1 else 0) + if b ∈ T then 1 else 0) :
    P (voteWinners (duel a b) S) (voteWinners (duel a b) T) := by
  have hne : a ≠ b := by
    rintro rfl
    exact hab.false
  have hset (V : Finset A) : voteWinners (duel a b) V =
      if a ∈ V ↔ b ∈ V then {a, b} else if a ∈ V then {a} else {b} := by
    ext x
    rw [mem_voteWinners_duel]
    by_cases hxa : x = a
    · subst hxa
      by_cases ha : x ∈ V <;> by_cases hb : b ∈ V <;> simp [ha, hb, hne]
    · by_cases hxb : x = b
      · subst hxb
        by_cases ha : a ∈ V <;> by_cases hb : x ∈ V <;> simp [ha, hb, hxa]
      · by_cases ha : a ∈ V <;> by_cases hb : b ∈ V <;> simp [ha, hb, hxa, hxb]
  rw [hset, hset]
  by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> by_cases h3 : a ∈ T <;> by_cases h4 : b ∈ T <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false, iff_self, iff_true, iff_false,
      not_true] at hST ⊢ <;> first
    | omega
    | exact h.single hab
    | exact h.better_pair hab
    | exact h.pair_better hab

private theorem voteWinners_univ (f : A → ℕ) :
    voteWinners f Finset.univ = voteWinners f ∅ := by
  ext a
  simp [mem_voteWinners]

/-- **Which ballots dominate?** Let the voter not be indifferent between all candidates. The ballot
`S` dominates `T` if and only if they are different, the candidates that are only in `S` form a high
set, those that are only in `T` form a low set, and none of these two sets contains all candidates.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 1 (Brams and
Fishburn). -/
theorem ballotDominates_iff (h : IsOutcomePreference u R P) (hu : ∃ a b, u a < u b) :
    BallotDominates R P S T ↔ S ≠ T ∧ IsHigh u (S \ T) ∧ IsLow u (T \ S) ∧
      S \ T ≠ Finset.univ ∧ T \ S ≠ Finset.univ := by
  have : Nonempty A := ⟨hu.choose⟩
  constructor
  · rintro ⟨hR, f, hP⟩
    have hne (g : A → ℕ) : ¬ P (voteWinners g T) (voteWinners g S) := fun hg =>
      h.not_of_better (voteWinners_nonempty _ _) (voteWinners_nonempty _ _) hg (hR g)
    have hself : voteWinners f S ≠ voteWinners f T := by
      intro heq
      have := hR f
      rw [heq] at this hP
      exact h.not_of_better (voteWinners_nonempty _ _) (voteWinners_nonempty _ _) hP this
    refine ⟨fun hST => hself (by rw [hST]), fun a ha b hb => ?_, fun a ha b hb => ?_,
      fun hall => ?_, fun hall => ?_⟩
    · by_contra! hlt
      refine hne _ (better_duel h hlt ?_)
      simp only [Finset.mem_sdiff, not_and, not_not] at ha hb
      by_cases hbS : b ∈ S
      · simp [ha.1, ha.2, hbS, hb hbS]
      · simp [ha.1, ha.2, hbS]
    · by_contra! hlt
      refine hne _ (better_duel h hlt ?_)
      simp only [Finset.mem_sdiff, not_and, not_not] at ha hb
      by_cases hbT : b ∈ T
      · simp [ha.1, ha.2, hbT, hb hbT]
      · by_cases hbS : b ∈ S <;> simp [ha.1, ha.2, hbT, hbS]
    · have hS : S = Finset.univ := Finset.univ_subset_iff.1 (hall ▸ Finset.sdiff_subset)
      have hT : T = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_sdiff.1 (hall ▸ Finset.mem_univ x)).2 hx
      exact hself (by rw [hS, hT, voteWinners_univ])
    · have hT : T = Finset.univ := Finset.univ_subset_iff.1 (hall ▸ Finset.sdiff_subset)
      have hS : S = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_sdiff.1 (hall ▸ Finset.mem_univ x)).2 hx
      exact hself (by rw [hS, hT, voteWinners_univ])
  · rintro ⟨hne, hhigh, hlow, hS, hT⟩
    constructor
    · intro f
      let X := voteWinners f S
      let Y := voteWinners f T
      -- If only one of two winners can win with both ballots, then the ballots explain this.
      have hkey {x y : A} (hx : x ∈ X) (hy : y ∈ Y) (hxy : x ∉ Y ∨ y ∉ X) : u y ≤ u x := by
        have hx' := mem_voteWinners.1 hx
        have hy' := mem_voteWinners.1 hy
        have hcount : (if x ∈ T then 1 else 0) + (if y ∈ S then 1 else 0) <
            (if x ∈ S then 1 else 0) + if y ∈ T then 1 else 0 := by
          have h1 := hx' y
          have h2 := hy' x
          rcases hxy with hxy | hxy
          · rw [mem_voteWinners] at hxy
            push Not at hxy
            obtain ⟨z, hz⟩ := hxy
            have := hy' z
            omega
          · rw [mem_voteWinners] at hxy
            push Not at hxy
            obtain ⟨z, hz⟩ := hxy
            have := hx' z
            omega
        by_cases h1 : x ∈ S \ T ∧ y ∉ S \ T
        · exact hhigh x h1.1 y h1.2
        · refine hlow y ?_ x ?_ <;> simp only [Finset.mem_sdiff] at h1 ⊢ <;>
            by_cases a1 : x ∈ S <;> by_cases a2 : x ∈ T <;> by_cases a3 : y ∈ S <;>
            by_cases a4 : y ∈ T <;> simp [a1, a2, a3, a4] at h1 hcount ⊢
      have hX : X = X \ Y ∪ X ∩ Y := (Finset.sdiff_union_inter X Y).symm
      have hY : Y = X ∩ Y ∪ Y \ X := by
        rw [Finset.union_comm, Finset.inter_comm]
        exact (Finset.sdiff_union_inter Y X).symm
      change R X Y
      have hXn : X.Nonempty := voteWinners_nonempty f S
      have hYn : Y.Nonempty := voteWinners_nonempty f T
      have hR := h.union (X := X \ Y) (Y := X ∩ Y) (Z := Y \ X) (hX ▸ hXn) (hY ▸ hYn)
        (fun x hx y hy => hkey (Finset.mem_sdiff.1 hx).1 (Finset.mem_inter.1 hy).2
          (Or.inl (Finset.mem_sdiff.1 hx).2))
        (fun y hy z hz => hkey (Finset.mem_inter.1 hy).1 (Finset.mem_sdiff.1 hz).1
          (Or.inr (Finset.mem_sdiff.1 hz).2))
        (fun x hx z hz => hkey (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hz).1
          (Or.inl (Finset.mem_sdiff.1 hx).2))
      rwa [← hX, ← hY] at hR
    · -- A set that is not trivial has a strict comparison with the other candidates.
      have hstrict {V : Finset A} (hV : V.Nonempty) (hV' : V ≠ Finset.univ) :
          ∃ a ∈ V, ∃ b ∉ V, u a ≠ u b := by
        by_contra! heq
        obtain ⟨a, ha⟩ := hV
        obtain ⟨b, hb⟩ : ∃ b, b ∉ V := by
          by_contra! hall
          exact hV' (Finset.eq_univ_iff_forall.2 hall)
        have hconst (x : A) : u x = u a := by
          by_cases hx : x ∈ V
          · rw [heq x hx b hb, heq a ha b hb]
          · rw [heq a ha x hx]
        obtain ⟨x, y, hxy⟩ := hu
        rw [hconst x, hconst y] at hxy
        exact hxy.false
      rcases (S \ T).eq_empty_or_nonempty with hD | hD
      · have hE : (T \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hE
          exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hD)
            (Finset.sdiff_eq_empty_iff_subset.1 hE))
        obtain ⟨b, hb, a, ha, hab⟩ := hstrict hE hT
        refine ⟨_, better_duel h ((hlow b hb a ha).lt_of_ne hab) ?_⟩
        simp only [Finset.mem_sdiff, not_and, not_not] at ha hb
        by_cases haT : a ∈ T
        · simp [hb.1, hb.2, haT, ha haT]
        · by_cases haS : a ∈ S <;> simp [hb.1, hb.2, haT, haS]
      · obtain ⟨a, ha, b, hb, hab⟩ := hstrict hD hS
        refine ⟨_, better_duel h ((hhigh a ha b hb).lt_of_ne' hab) ?_⟩
        simp only [Finset.mem_sdiff, not_and, not_not] at ha hb
        by_cases hbS : b ∈ S
        · simp [ha.1, ha.2, hbS, hb hbS]
        · by_cases hbT : b ∈ T <;> simp [ha.1, ha.2, hbS, hbT]

end Dominance

end

end GameTheoryLib
