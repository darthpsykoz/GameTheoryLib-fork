module

public import GameTheoryLib.NormalForm.SinglePeaked
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Max
import Mathlib.Order.WithBot

/-!
# Political parties with free entry

Parties choose positions on a line, and each voter votes for the position that they like best. A
party survives if enough voters like it better than all other positions. In an *entry equilibrium*,
all parties survive, and no new party with another position would survive.

If all voters have single-peaked preferences, then an entry equilibrium exists
(`exists_isEntryEquilibrium`). This is true for each quota of votes, and also for other rules that
say which groups of voters are large enough. No such group can gain with another position
(`IsEntryEquilibrium.exists_le`).

In the proof, a party is added on the left of a position for which we look for an equilibrium. If we
take the rightmost party that can survive there, then the gap after it stays empty.

If the number of parties is fixed instead (`IsSeatEquilibrium`), then an equilibrium may not exist.

Reference: Greenberg, *Coalition Structures*, in: *Handbook of Game Theory* 2 (1994), ch. 37, §7,
after Greenberg and Weber (1985, 1993).
-/

namespace GameTheoryLib

public section

variable {N A U : Type*}

/-- The voters who like `a` better than all other positions in `X`.

Reference: Greenberg, *Coalition Structures* (1994), Definition 7.1. -/
@[expose] def partySupport [LT U] (u : N → A → U) (X : Finset A) (a : A) : Set N :=
  {i | ∀ b ∈ X, b ≠ a → u i b < u i a}

/-- A set of positions such that exactly these positions have enough voters. Here `W S` says that
the group `S` is large enough. So each party survives, and no other party can enter.

Reference: Greenberg, *Coalition Structures* (1994), Definition 7.2, where `W S` says that `S` has
at least `m` members. -/
@[expose] def IsEntryEquilibrium [LT U] (W : Set N → Prop) (u : N → A → U) (X : Finset A) : Prop :=
  ∀ a, W (partySupport u X a) ↔ a ∈ X

/-- A set of `k` positions such that no new position would get more votes than one of them.

Reference: Greenberg, *Coalition Structures* (1994), Definition 7.4. -/
@[expose] def IsSeatEquilibrium [LT U] [DecidableEq A] (k : ℕ) (u : N → A → U) (X : Finset A) :
    Prop :=
  X.card = k ∧ ∀ b ∉ X, ∀ a ∈ X,
    (partySupport u (insert b X) b).ncard ≤ (partySupport u (insert b X) a).ncard

/-- If all voters are enough, then some party enters. -/
theorem IsEntryEquilibrium.nonempty [LT U] [Nonempty A] {W : Set N → Prop} {u : N → A → U}
    {X : Finset A} (h : IsEntryEquilibrium W u X) (hW : W Set.univ) : X.Nonempty := by
  by_contra hX
  rw [Finset.not_nonempty_iff_eq_empty] at hX
  subst hX
  obtain ⟨a⟩ := ‹Nonempty A›
  exact absurd ((h a).1 (by simpa [partySupport] using hW)) (Finset.notMem_empty a)

/-- In an entry equilibrium, no group that is large enough can gain with another position: some
member likes one of the parties at least as much. So the voters are in a stable coalition
structure. -/
theorem IsEntryEquilibrium.exists_le [LinearOrder U] {W : Set N → Prop}
    (hW : ∀ S T, S ⊆ T → W S → W T) {u : N → A → U} {X : Finset A}
    (h : IsEntryEquilibrium W u X) (hne : ¬ W ∅) {S : Set N} (hS : W S) (a : A) :
    ∃ i ∈ S, ∃ b ∈ X, u i a ≤ u i b := by
  by_contra! hlt
  have ha : a ∈ X := (h a).1 (hW S _ (fun i hi b hb _ => hlt i hi b hb) hS)
  have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h₀ => hne (h₀ ▸ hS)
  obtain ⟨i, hi⟩ := hSne
  exact (hlt i hi a ha).false

section Existence

variable [LinearOrder A] [Preorder U] {W : Set N → Prop} {u : N → A → U}

/-- The voters for `a` if there is also a party at `r`. For `r = ⊤`, there is none. -/
private def boundedSupport (u : N → A → U) (X : Finset A) (r : WithTop A) (a : A) : Set N :=
  {i | (∀ b ∈ X, b ≠ a → u i b < u i a) ∧ ∀ b : A, r = b → u i b < u i a}

/-- An equilibrium for the positions on the left of a party at `r`. -/
private def IsLeftEquilibrium (W : Set N → Prop) (u : N → A → U) (r : WithTop A) (X : Finset A) :
    Prop :=
  (∀ a ∈ X, (a : WithTop A) < r) ∧
    ∀ a : A, (a : WithTop A) < r → (W (boundedSupport u X r a) ↔ a ∈ X)

/-- A party that survives on the left of `r`, with an equilibrium on its own left. -/
private def IsGood (W : Set N → Prop) (u : N → A → U) (r : WithTop A) (a : A) : Prop :=
  (a : WithTop A) < r ∧ ∃ X, IsLeftEquilibrium W u a X ∧ W (boundedSupport u X r a)

/-- A party at `c` decides about the positions on its left. Parties after `c` do not matter. -/
private theorem boundedSupport_insert
    (hr : ∀ i a b c, a < b → b < c → u i b < u i a → u i c < u i a)
    {X : Finset A} {c d : A} {r : WithTop A} (hc : (c : WithTop A) < r) (hd : d < c) :
    boundedSupport u (insert c X) r d = boundedSupport u X c d := by
  ext i
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun b hb => h b (Finset.mem_insert_of_mem hb), fun b hb => ?_⟩
    obtain rfl := WithTop.coe_injective hb
    exact h c (Finset.mem_insert_self c X) hd.ne'
  · rintro ⟨h₁, h₂⟩
    have h := h₂ c rfl
    refine ⟨fun b hb hbd => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_insert.1 hb with rfl | hb
      exacts [h, h₁ b hb hbd]
    · subst hb
      exact hr i d c b hd (WithTop.coe_lt_coe.1 hc) h

/-- The last party of an equilibrium on the left of `b` is good for each `r` after `b`. -/
private theorem isGood_max (hW : ∀ S T, S ⊆ T → W S → W T)
    (hr : ∀ i a b c, a < b → b < c → u i b < u i a → u i c < u i a) {b c : A} {r : WithTop A}
    (hb : (b : WithTop A) < r) {Z : Finset A} (hZ : IsLeftEquilibrium W u b Z) (hc : c ∈ Z)
    (hmax : ∀ d ∈ Z, d ≤ c) : IsGood W u r c := by
  have hcb := hZ.1 c hc
  have hins : insert c (Z.erase c) = Z := Finset.insert_erase hc
  refine ⟨hcb.trans hb, Z.erase c, ⟨fun d hd => ?_, fun d hd => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_erase.1 hd
    exact WithTop.coe_lt_coe.2 ((hmax d h₂).lt_of_ne h₁)
  · have hd' := WithTop.coe_lt_coe.1 hd
    rw [← boundedSupport_insert hr hcb hd', hins, hZ.2 d (hd.trans hcb), Finset.mem_erase]
    exact ⟨fun h => ⟨hd'.ne, h⟩, fun h => h.2⟩
  · refine hW _ _ ?_ ((hZ.2 c hcb).2 hc)
    rintro i ⟨h₁, h₂⟩
    refine ⟨fun d hd => h₁ d (Finset.mem_of_mem_erase hd), fun d hd => ?_⟩
    subst hd
    exact hr i c b d (WithTop.coe_lt_coe.1 hcb) (WithTop.coe_lt_coe.1 hb) (h₂ b rfl)

private theorem exists_isLeftEquilibrium [Finite A] (hW : ∀ S T, S ⊆ T → W S → W T)
    (hr : ∀ i a b c, a < b → b < c → u i b < u i a → u i c < u i a)
    (hl : ∀ i a b c, c < b → b < a → u i b < u i a → u i c < u i a) (r : WithTop A) :
    ∃ X, IsLeftEquilibrium W u r X := by
  classical
  have := Fintype.ofFinite A
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    let F : Finset A := {a | IsGood W u r a}
    have hF (a : A) : a ∈ F ↔ IsGood W u r a := by simp [F]
    rcases F.eq_empty_or_nonempty with hF₀ | hF₁
    · -- No party can survive, so an equilibrium has no party.
      refine ⟨∅, by simp, fun a ha => iff_of_false (fun hw => ?_) (Finset.notMem_empty a)⟩
      obtain ⟨Z, hZ⟩ := ih a ha
      rcases Z.eq_empty_or_nonempty with rfl | hne
      · exact Finset.notMem_empty a (hF₀ ▸ (hF a).2 ⟨ha, ∅, hZ, hw⟩)
      · exact Finset.notMem_empty _ (hF₀ ▸ (hF _).2
          (isGood_max hW hr ha hZ (Z.max'_mem hne) fun d hd => Z.le_max' d hd))
    · -- Take the rightmost good party.
      have hgood := (hF _).1 (F.max'_mem hF₁)
      have hmax (b : A) (hb : IsGood W u r b) : b ≤ F.max' hF₁ := F.le_max' b ((hF b).2 hb)
      generalize F.max' hF₁ = a at hgood hmax
      obtain ⟨har, X, hX, hw⟩ := hgood
      refine ⟨insert a X, fun d hd => ?_, fun d hd => ?_⟩
      · rcases Finset.mem_insert.1 hd with rfl | hd
        exacts [har, (hX.1 d hd).trans har]
      rcases lt_trichotomy d a with hda | rfl | had
      · rw [boundedSupport_insert hr har hda, hX.2 d (WithTop.coe_lt_coe.2 hda),
          Finset.mem_insert, or_iff_right hda.ne]
      · refine iff_of_true (hW _ _ ?_ hw) (Finset.mem_insert_self d X)
        rintro i ⟨h₁, h₂⟩
        exact ⟨fun b hb hbd => h₁ b (Finset.mem_of_mem_insert_of_ne hb hbd) hbd, h₂⟩
      · refine iff_of_false (fun hwd => ?_) fun h => ?_
        · -- A new party after `a` would give a good party after `a`.
          obtain ⟨Z, hZ⟩ := ih d hd
          by_cases hZa : ∀ c ∈ Z, c ≤ a
          · refine (hmax d ⟨hd, Z, hZ, hW _ _ ?_ hwd⟩).not_gt had
            rintro i ⟨h₁, h₂⟩
            have h₃ := h₁ a (Finset.mem_insert_self a X) had.ne
            refine ⟨fun c hc _ => ?_, h₂⟩
            rcases (hZa c hc).eq_or_lt with rfl | hca
            exacts [h₃, hl i d a c hca had h₃]
          · push Not at hZa
            obtain ⟨c, hc, hac⟩ := hZa
            have hne : Z.Nonempty := ⟨c, hc⟩
            have hg := isGood_max hW hr hd hZ (Z.max'_mem hne) fun e he => Z.le_max' e he
            exact (hmax _ hg).not_gt (hac.trans_le (Z.le_max' c hc))
        · rcases Finset.mem_insert.1 h with rfl | h
          exacts [had.false, (had.trans (WithTop.coe_lt_coe.1 (hX.1 d h))).false]

/-- **Parties with free entry.** Let the positions lie on a line, and let all voters have
single-peaked preferences. Let a group be large enough if it contains a group that is large enough.
Then there is a set of positions such that exactly these positions have enough voters.

Reference: Greenberg, *Coalition Structures* (1994), Theorem 7.3, and the text after it for other
rules than a quota. -/
theorem exists_isEntryEquilibrium [Finite A] (hW : ∀ S T, S ⊆ T → W S → W T) {p : N → A}
    (hu : ∀ i, IsSinglePeaked (u i) (p i)) : ∃ X, IsEntryEquilibrium W u X := by
  have hr (i : N) (a b c : A) (hab : a < b) (hbc : b < c) (h : u i b < u i a) : u i c < u i a := by
    have hp : p i ≤ b := le_of_not_ge fun hp => ((hu i).lt_of_le_peak hab hp).not_gt h
    exact ((hu i).lt_of_peak_le hp hbc).trans h
  have hl (i : N) (a b c : A) (hcb : c < b) (hba : b < a) (h : u i b < u i a) : u i c < u i a := by
    have hp : b ≤ p i := le_of_not_ge fun hp => ((hu i).lt_of_peak_le hp hba).not_gt h
    exact ((hu i).lt_of_le_peak hcb hp).trans h
  obtain ⟨X, -, hX⟩ := exists_isLeftEquilibrium hW hr hl ⊤
  refine ⟨X, fun a => ?_⟩
  rw [← hX a (WithTop.coe_lt_top a)]
  simp [boundedSupport, partySupport]

/-- For each quota `m`, there is a set of positions such that exactly these positions have at least
`m` voters.

Reference: Greenberg, *Coalition Structures* (1994), Theorem 7.3. -/
theorem exists_forall_le_ncard_partySupport_iff [Finite N] [Finite A] {p : N → A}
    (hu : ∀ i, IsSinglePeaked (u i) (p i)) (m : ℕ) :
    ∃ X : Finset A, ∀ a, m ≤ (partySupport u X a).ncard ↔ a ∈ X :=
  exists_isEntryEquilibrium (W := fun S => m ≤ S.ncard)
    (fun _ _ h hS => hS.trans (Set.ncard_le_ncard h)) hu

end Existence

end

end GameTheoryLib
