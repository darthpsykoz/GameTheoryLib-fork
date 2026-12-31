module

public import GameTheoryLib.NormalForm.BallotDominance
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Lattice

/-!
# Approval voting

Each voter names a set of candidates, and each named candidate gets one vote. The candidates with
the most votes win. Under *approval voting*, a voter can name any number of candidates. Under
*plurality voting*, a voter names only one. Which ballots are good for a voter who does not know the
other votes?

- One ballot dominates another one if and only if it only adds liked candidates and only leaves out
  disliked ones, in a precise sense. The answer depends only on the order of the candidates, and not
  on the way to break ties (see `BallotDominance`).
- Under approval voting, a ballot is not dominated if and only if it names all best candidates and
  no worst one.
- Under plurality voting, a ballot is not dominated if and only if it names one candidate, and this
  is not a worst one.
- For every other system with a fixed set of permitted ballot sizes, there is a similar test.
-/

namespace GameTheoryLib

public section

variable {A U : Type*} [DecidableEq A]

section Admissible

variable [LinearOrder U] [Fintype A]

/-- The best candidates. -/
@[expose]
def bestCandidates (u : A → U) : Finset A := {a | ∀ b, u b ≤ u a}

/-- The worst candidates. -/
@[expose]
def worstCandidates (u : A → U) : Finset A := {a | ∀ b, u a ≤ u b}

/-- A voting system says how many candidates a voter can name. The empty ballot is always possible.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Definition 3. -/
@[expose]
def IsFeasibleBallot (s : Finset ℕ) (S : Finset A) : Prop := S = ∅ ∨ S.card ∈ s

/-- Under approval voting, a voter can name any number of candidates, but not all of them. -/
@[expose]
def approvalSystem (A : Type*) [Fintype A] : Finset ℕ := Finset.Ioo 0 (Fintype.card A)

/-- A ballot is admissible if it is possible and no possible ballot dominates it.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Definition 4. -/
@[expose]
def IsAdmissibleBallot (R P : Finset A → Finset A → Prop) (s : Finset ℕ) (S : Finset A) : Prop :=
  IsFeasibleBallot s S ∧ ∀ T, IsFeasibleBallot s T → ¬ BallotDominates R P T S

variable {u : A → U} {R P : Finset A → Finset A → Prop} {s : Finset ℕ} {S T : Finset A}

omit [DecidableEq A] in
theorem mem_bestCandidates {a : A} : a ∈ bestCandidates u ↔ ∀ b, u b ≤ u a := by
  simp [bestCandidates]

omit [DecidableEq A] in
theorem mem_worstCandidates {a : A} : a ∈ worstCandidates u ↔ ∀ b, u a ≤ u b := by
  simp [worstCandidates]

omit [DecidableEq A] in
/-- Some candidate is best. -/
theorem bestCandidates_nonempty [Nonempty A] : (bestCandidates u).Nonempty := by
  obtain ⟨a, ha⟩ := Finite.exists_max u
  exact ⟨a, mem_bestCandidates.2 ha⟩

omit [DecidableEq A] in
/-- Some candidate is worst. -/
theorem worstCandidates_nonempty [Nonempty A] : (worstCandidates u).Nonempty := by
  obtain ⟨a, ha⟩ := Finite.exists_min u
  exact ⟨a, mem_worstCandidates.2 ha⟩

/-- **The admissible ballots of every system.** Let the voter not be indifferent between all
candidates. A possible ballot `S` is admissible if and only if one of two conditions holds. First,
it names all best candidates, and it is not possible to leave out a low set of named candidates.
Second, it names no worst candidate, and it is not possible to add a high set of candidates.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 2 (Brams and
Fishburn). -/
theorem isAdmissibleBallot_iff (h : IsOutcomePreference u R P) (hu : ∃ a b, u a < u b)
    (hs : s ⊆ approvalSystem A) : IsAdmissibleBallot R P s S ↔ IsFeasibleBallot s S ∧
      ((bestCandidates u ⊆ S ∧ ∀ T ⊆ S, T.Nonempty → (S \ T).Nonempty → IsFeasibleBallot s T →
          ¬ IsLow u (S \ T)) ∨
        (Disjoint (worstCandidates u) S ∧ ∀ T, S ⊆ T → (T \ S).Nonempty → IsFeasibleBallot s T →
          ¬ IsHigh u (T \ S))) := by
  have : Nonempty A := ⟨hu.choose⟩
  refine and_congr_right fun hS => ?_
  simp only [ballotDominates_iff h hu]
  constructor
  · intro hadm
    by_contra! hcon
    obtain ⟨h1, h2⟩ := hcon
    by_cases hbest : bestCandidates u ⊆ S
    · obtain ⟨T, hTS, hT, hST, hf, hl⟩ := h1 hbest
      refine hadm T hf ⟨?_, ?_, hl, ?_, ?_⟩
      · rintro rfl
        simp at hST
      · rw [Finset.sdiff_eq_empty_iff_subset.2 hTS]
        exact fun a ha => absurd ha (Finset.notMem_empty a)
      · rw [Finset.sdiff_eq_empty_iff_subset.2 hTS]
        exact (Finset.univ_nonempty.ne_empty).symm
      · intro hall
        obtain ⟨a, ha⟩ := hT
        exact (Finset.mem_sdiff.1 (hall ▸ Finset.mem_univ a)).2 ha
    by_cases hworst : Disjoint (worstCandidates u) S
    · obtain ⟨T, hTS, hT, hf, hl⟩ := h2 hworst
      refine hadm T hf ⟨?_, hl, ?_, ?_, ?_⟩
      · rintro rfl
        simp at hT
      · rw [Finset.sdiff_eq_empty_iff_subset.2 hTS]
        exact fun a ha => absurd ha (Finset.notMem_empty a)
      · intro hall
        have hTu : T = Finset.univ := Finset.univ_subset_iff.1 (hall ▸ Finset.sdiff_subset)
        rcases hf with rfl | hf
        · simp at hT
        · have := hs hf
          rw [hTu, approvalSystem, Finset.mem_Ioo, Finset.card_univ] at this
          exact this.2.false
      · rw [Finset.sdiff_eq_empty_iff_subset.2 hTS]
        exact (Finset.univ_nonempty.ne_empty).symm
    · -- Exchange a worst candidate for a best one.
      obtain ⟨a, ha, haS⟩ := Finset.not_subset.1 hbest
      obtain ⟨b, hb, hbS⟩ := Finset.not_disjoint_iff.1 hworst
      have hab : a ≠ b := by
        rintro rfl
        exact haS hbS
      let T := insert a (S.erase b)
      have hT1 : T \ S = {a} := by
        ext x
        simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hx, hxS⟩
          · rfl
          · exact absurd hx.2 hxS
        · rintro rfl
          exact ⟨Or.inl rfl, haS⟩
      have hT2 : S \ T = {b} := by
        ext x
        simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
          not_or, not_and]
        constructor
        · rintro ⟨hx, -, hx'⟩
          by_contra hxb
          exact hx' hxb hx
        · rintro rfl
          exact ⟨hbS, hab.symm, fun hx => absurd rfl hx⟩
      have hcard : T.card = S.card := by
        have h3 := Finset.card_pos.2 ⟨b, hbS⟩
        rw [Finset.card_insert_of_notMem (fun hx => haS (Finset.mem_of_mem_erase hx)),
          Finset.card_erase_of_mem hbS]
        omega
      have hf : IsFeasibleBallot s T := by
        rcases hS with rfl | hS
        · simp at hbS
        · exact Or.inr (hcard ▸ hS)
      have hone {x y : A} (hxy : x ≠ y) : ({x} : Finset A) ≠ Finset.univ := fun hall => by
        have := Finset.mem_univ y
        rw [← hall, Finset.mem_singleton] at this
        exact hxy this.symm
      refine hadm T hf ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hTS
        exact haS (hTS ▸ Finset.mem_insert_self _ _)
      · rw [hT1]
        intro x hx y _
        rw [Finset.mem_singleton.1 hx]
        exact mem_bestCandidates.1 ha y
      · rw [hT2]
        intro x hx y _
        rw [Finset.mem_singleton.1 hx]
        exact mem_worstCandidates.1 hb y
      · rw [hT1]
        exact hone hab
      · rw [hT2]
        exact hone hab.symm
  · rintro hC T hT ⟨hne, hhigh, hlow, h1, h2⟩
    rcases hC with ⟨hbest, hC⟩ | ⟨hworst, hC⟩
    · -- A high set outside `S` would contain a best candidate.
      have hTS : T ⊆ S := by
        intro x hx
        by_contra hxS
        obtain ⟨m, hm⟩ := bestCandidates_nonempty (u := u)
        have := hhigh x (Finset.mem_sdiff.2 ⟨hx, hxS⟩) m fun hm' =>
          (Finset.mem_sdiff.1 hm').2 (hbest hm)
        exact hxS (hbest (mem_bestCandidates.2 fun b =>
          (mem_bestCandidates.1 hm b).trans this))
      have hne' : (S \ T).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
        exact fun hST => hne (hTS.antisymm hST)
      refine hC T hTS ?_ hne' hT hlow
      by_contra hT0
      rw [Finset.not_nonempty_iff_eq_empty] at hT0
      subst hT0
      rw [Finset.sdiff_empty] at hlow h2
      obtain ⟨m, hm⟩ := bestCandidates_nonempty (u := u)
      refine h2 (Finset.eq_univ_iff_forall.2 fun x => ?_)
      by_contra hx
      have := hlow m (hbest hm) x hx
      exact hx (hbest (mem_bestCandidates.2 fun b => (mem_bestCandidates.1 hm b).trans this))
    · have hST : S ⊆ T := by
        intro x hx
        by_contra hxT
        obtain ⟨m, hm⟩ := worstCandidates_nonempty (u := u)
        have := hlow x (Finset.mem_sdiff.2 ⟨hx, hxT⟩) m fun hm' =>
          Finset.disjoint_left.1 hworst hm (Finset.mem_sdiff.1 hm').1
        exact Finset.disjoint_left.1 hworst (mem_worstCandidates.2 fun b =>
          this.trans (mem_worstCandidates.1 hm b)) hx
      refine hC T hST ?_ hT hhigh
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      exact fun hTS => hne (hTS.antisymm hST)

omit [DecidableEq A] in
private theorem isFeasibleBallot_approvalSystem_iff [Nonempty A] :
    IsFeasibleBallot (approvalSystem A) S ↔ S ≠ Finset.univ := by
  rw [IsFeasibleBallot, approvalSystem, Finset.mem_Ioo, Finset.card_pos,
    Finset.card_lt_iff_ne_univ]
  constructor
  · rintro (rfl | h)
    · exact (Finset.univ_nonempty.ne_empty).symm
    · exact h.2
  · intro h
    rcases S.eq_empty_or_nonempty with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h⟩

/-- **The admissible ballots under approval voting.** They name all best candidates and no worst
one. All other candidates are free.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Corollary 1. -/
theorem isAdmissibleBallot_approvalSystem_iff (h : IsOutcomePreference u R P)
    (hu : ∃ a b, u a < u b) : IsAdmissibleBallot R P (approvalSystem A) S ↔
      bestCandidates u ⊆ S ∧ Disjoint (worstCandidates u) S := by
  have : Nonempty A := ⟨hu.choose⟩
  obtain ⟨m, hm⟩ := bestCandidates_nonempty (u := u)
  obtain ⟨l, hl⟩ := worstCandidates_nonempty (u := u)
  have hlt : u l < u m := by
    obtain ⟨a, b, hab⟩ := hu
    exact ((mem_worstCandidates.1 hl a).trans_lt hab).trans_le (mem_bestCandidates.1 hm b)
  rw [IsAdmissibleBallot, isFeasibleBallot_approvalSystem_iff]
  simp only [ballotDominates_iff h hu, isFeasibleBallot_approvalSystem_iff]
  have hone (x y : A) (hxy : x ≠ y) : ({x} : Finset A) ≠ Finset.univ := fun hall => by
    have := Finset.mem_univ y
    rw [← hall, Finset.mem_singleton] at this
    exact hxy this.symm
  have hml : m ≠ l := by
    rintro rfl
    exact hlt.false
  constructor
  · rintro ⟨hS, hadm⟩
    have hall : bestCandidates u ⊆ S ∨ Disjoint (worstCandidates u) S := by
      have := (isAdmissibleBallot_iff h hu (Finset.Subset.refl (approvalSystem A)) (S := S)).1
        ⟨isFeasibleBallot_approvalSystem_iff.2 hS, fun T hT => by
          rw [ballotDominates_iff h hu]
          exact hadm T (isFeasibleBallot_approvalSystem_iff.1 hT)⟩
      exact this.2.imp And.left And.left
    have hdrop {b : A} (hb : b ∈ worstCandidates u) (hbS : b ∈ S) : False := by
      refine hadm (S.erase b) (fun hall => ?_) ⟨fun he => ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.notMem_erase b S (hall ▸ Finset.mem_univ b)
      · exact Finset.erase_eq_self.1 he hbS
      · rw [Finset.sdiff_eq_empty_iff_subset.2 (Finset.erase_subset _ _)]
        exact fun a ha => absurd ha (Finset.notMem_empty a)
      · rw [Finset.sdiff_erase_self hbS]
        intro x hx y _
        rw [Finset.mem_singleton.1 hx]
        exact mem_worstCandidates.1 hb y
      · rw [Finset.sdiff_eq_empty_iff_subset.2 (Finset.erase_subset _ _)]
        exact (Finset.univ_nonempty.ne_empty).symm
      · rw [Finset.sdiff_erase_self hbS]
        refine hone b m ?_
        rintro rfl
        exact ((mem_worstCandidates.1 hb l).trans_lt hlt).false
    have hw : Disjoint (worstCandidates u) S := Finset.disjoint_left.2 fun b hb => hdrop hb
    refine ⟨fun a ha => ?_, hw⟩
    by_contra haS
    have hins : insert a S \ S = {a} := by
      rw [Finset.insert_sdiff_of_notMem _ haS, Finset.sdiff_self, insert_empty_eq]
    have hal : a ≠ l := by
      rintro rfl
      exact (hlt.trans_le (mem_bestCandidates.1 ha m)).false
    refine hadm (insert a S) (fun hall => ?_) ⟨fun he => ?_, ?_, ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.1 (hall ▸ Finset.mem_univ l) with h | h
      · exact hal h.symm
      · exact Finset.disjoint_left.1 hw hl h
    · exact haS (he ▸ Finset.mem_insert_self a S)
    · rw [hins]
      intro x hx y _
      rw [Finset.mem_singleton.1 hx]
      exact mem_bestCandidates.1 ha y
    · rw [Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_insert _ _)]
      exact fun a ha => absurd ha (Finset.notMem_empty a)
    · rw [hins]
      exact hone a l hal
    · rw [Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_insert _ _)]
      exact (Finset.univ_nonempty.ne_empty).symm
  · rintro ⟨hb, hw⟩
    refine ⟨fun hall => Finset.disjoint_left.1 hw hl (hall ▸ Finset.mem_univ l), ?_⟩
    rintro T - ⟨hne, hhigh, hlow, -, -⟩
    refine hne (Finset.Subset.antisymm (fun x hx => ?_) fun x hx => ?_)
    · by_contra hxS
      have := hhigh x (Finset.mem_sdiff.2 ⟨hx, hxS⟩) m fun hm' =>
        (Finset.mem_sdiff.1 hm').2 (hb hm)
      exact hxS (hb (mem_bestCandidates.2 fun b => (mem_bestCandidates.1 hm b).trans this))
    · by_contra hxT
      have := hlow x (Finset.mem_sdiff.2 ⟨hx, hxT⟩) l fun hm' =>
        Finset.disjoint_left.1 hw hl (Finset.mem_sdiff.1 hm').1
      exact Finset.disjoint_left.1 hw (mem_worstCandidates.2 fun b =>
        this.trans (mem_worstCandidates.1 hl b)) hx

/-- **The admissible ballots under plurality voting.** They name exactly one candidate, and this is
not a worst one.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Corollary 3. -/
theorem isAdmissibleBallot_plurality_iff (h : IsOutcomePreference u R P)
    (hu : ∃ a b, u a < u b) :
    IsAdmissibleBallot R P {1} S ↔ ∃ a, a ∉ worstCandidates u ∧ S = {a} := by
  have : Nonempty A := ⟨hu.choose⟩
  have hs : {1} ⊆ approvalSystem A := by
    obtain ⟨a, b, hab⟩ := hu
    rw [Finset.singleton_subset_iff, approvalSystem, Finset.mem_Ioo]
    refine ⟨one_pos, Fintype.one_lt_card_iff.2 ⟨a, b, ?_⟩⟩
    rintro rfl
    exact hab.false
  obtain ⟨m, hm⟩ := bestCandidates_nonempty (u := u)
  rw [isAdmissibleBallot_iff h hu hs]
  constructor
  · rintro ⟨hS | hS, hC⟩
    · subst hS
      rcases hC with ⟨hb, -⟩ | ⟨-, hC⟩
      · exact absurd (hb hm) (Finset.notMem_empty m)
      · refine absurd (fun x hx y _ => ?_) (hC {m} (Finset.empty_subset _) (by simp)
          (Or.inr (by simp)))
        rw [Finset.sdiff_empty, Finset.mem_singleton] at hx
        exact hx ▸ mem_bestCandidates.1 hm y
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_singleton.1 hS)
      refine ⟨a, fun ha => ?_, rfl⟩
      rcases hC with ⟨hb, -⟩ | ⟨hw, -⟩
      · obtain ⟨c, d, hcd⟩ := hu
        have hma := Finset.mem_singleton.1 (hb hm)
        exact (((mem_worstCandidates.1 ha c).trans_lt hcd).trans_le
          (hma ▸ mem_bestCandidates.1 hm d)).false
      · exact Finset.disjoint_left.1 hw ha (Finset.mem_singleton_self a)
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Or.inr (by simp), Or.inr ⟨Finset.disjoint_singleton_right.2 ha,
      fun T hT hT' hf => ?_⟩⟩
    have h1 := Finset.card_sdiff_add_card_eq_card hT
    have h2 := Finset.card_pos.2 hT'
    rcases hf with rfl | hf
    · simp at hT
    · rw [Finset.mem_singleton.1 hf, Finset.card_singleton] at h1
      omega

end Admissible

end

end GameTheoryLib
