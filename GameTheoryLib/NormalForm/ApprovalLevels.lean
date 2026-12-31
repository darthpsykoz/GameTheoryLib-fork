module

public import GameTheoryLib.NormalForm.ApprovalVoting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Approval voting and the number of levels

A voter can be indifferent between some candidates. So the candidates are on some number of levels.
This number decides how a voter can use approval voting.

- With at most three levels, all admissible ballots are sincere: a voter who names a candidate also
  names all better ones. With more levels, this fails.
- With at most two levels, exactly one ballot is admissible. With more levels, there are several.
- Every other system with a fixed set of permitted ballot sizes is worse. For some voters with three
  levels, it has an admissible ballot that is not sincere. For some voters with two levels, it has
  two admissible ballots.
-/

namespace GameTheoryLib

public section

variable {A U : Type*} [DecidableEq A] [LinearOrder U] [Fintype A]
variable {u : A → U} {R P : Finset A → Finset A → Prop} {s : Finset ℕ} {S : Finset A}

/-- The number of levels of the candidates. Two candidates are on the same level if the voter is
indifferent between them.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Definition 1. -/
@[expose]
def levelCount (u : A → U) : ℕ := (Finset.univ.image u).card

omit [DecidableEq A] in
/-- The middle levels are those that are not the best and not the worst. -/
private theorem levelCount_middle (hu : ∃ a b, u a < u b) :
    ∃ V : Finset U, V.card + 2 = levelCount u ∧
      ∀ x, x ∈ V ↔ ∃ a, a ∉ bestCandidates u ∧ a ∉ worstCandidates u ∧ u a = x := by
  have : Nonempty A := ⟨hu.choose⟩
  obtain ⟨m, hm⟩ := bestCandidates_nonempty (u := u)
  obtain ⟨l, hl⟩ := worstCandidates_nonempty (u := u)
  have hm' := mem_bestCandidates.1 hm
  have hl' := mem_worstCandidates.1 hl
  have hlt : u l < u m := by
    obtain ⟨a, b, hab⟩ := hu
    exact ((hl' a).trans_lt hab).trans_le (hm' b)
  refine ⟨((Finset.univ.image u).erase (u m)).erase (u l), ?_, fun x => ?_⟩
  · have h1 : u m ∈ Finset.univ.image u := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h2 : u l ∈ (Finset.univ.image u).erase (u m) :=
      Finset.mem_erase.2 ⟨hlt.ne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have := Finset.card_erase_add_one h1
    have := Finset.card_erase_add_one h2
    rw [levelCount]
    omega
  · have hbest (a : A) : a ∈ bestCandidates u ↔ u a = u m :=
      ⟨fun h => (hm' a).antisymm (mem_bestCandidates.1 h m),
        fun h => mem_bestCandidates.2 fun b => h ▸ hm' b⟩
    have hworst (a : A) : a ∈ worstCandidates u ↔ u a = u l :=
      ⟨fun h => (mem_worstCandidates.1 h l).antisymm (hl' a),
        fun h => mem_worstCandidates.2 fun b => h ▸ hl' b⟩
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, hbest, hworst]
    constructor
    · rintro ⟨h1, h2, a, rfl⟩
      exact ⟨a, h2, h1, rfl⟩
    · rintro ⟨a, h2, h1, rfl⟩
      exact ⟨h1, h2, a, rfl⟩

omit [DecidableEq A] in
/-- There are at most two levels if and only if every candidate is best or worst. -/
theorem levelCount_le_two_iff (hu : ∃ a b, u a < u b) :
    levelCount u ≤ 2 ↔ ∀ a, a ∈ bestCandidates u ∨ a ∈ worstCandidates u := by
  obtain ⟨V, hV, hmem⟩ := levelCount_middle hu
  rw [← hV, show V.card + 2 ≤ 2 ↔ V.card = 0 by omega, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  simp only [hmem, not_exists, not_and]
  constructor
  · intro h a
    by_contra! ha
    exact h _ a ha.1 ha.2 rfl
  · intro h x a h1 h2
    exact absurd (h a) (not_or.2 ⟨h1, h2⟩)

omit [DecidableEq A] in
private theorem levelCount_le_three_iff (hu : ∃ a b, u a < u b) :
    levelCount u ≤ 3 ↔ ∀ a b, a ∉ bestCandidates u → a ∉ worstCandidates u →
      b ∉ bestCandidates u → b ∉ worstCandidates u → u a = u b := by
  obtain ⟨V, hV, hmem⟩ := levelCount_middle hu
  rw [← hV, show V.card + 2 ≤ 3 ↔ V.card ≤ 1 by omega, Finset.card_le_one]
  constructor
  · intro h a b h1 h2 h3 h4
    exact h _ ((hmem _).2 ⟨a, h1, h2, rfl⟩) _ ((hmem _).2 ⟨b, h3, h4, rfl⟩)
  · intro h x hx y hy
    obtain ⟨a, h1, h2, rfl⟩ := (hmem x).1 hx
    obtain ⟨b, h3, h4, rfl⟩ := (hmem y).1 hy
    exact h a b h1 h2 h3 h4

/-- **Two levels.** If the voter only divides the candidates into good and bad ones, then all
admissible ballots of every system are sincere: if they name a candidate, then they also name all
better ones.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 3 (Brams and
Fishburn), first claim. -/
theorem IsAdmissibleBallot.isHigh (h : IsOutcomePreference u R P) (hu : ∃ a b, u a < u b)
    (h2 : levelCount u ≤ 2) (hs : s ⊆ approvalSystem A) (hS : IsAdmissibleBallot R P s S) :
    IsHigh u S := by
  rw [levelCount_le_two_iff hu] at h2
  rcases ((isAdmissibleBallot_iff h hu hs).1 hS).2 with ⟨hb, -⟩ | ⟨hw, -⟩
  · intro a _ b hbS
    exact mem_worstCandidates.1 ((h2 b).resolve_left fun h => hbS (hb h)) a
  · intro a ha b _
    exact mem_bestCandidates.1 ((h2 a).resolve_right fun h => Finset.disjoint_left.1 hw h ha) b

/-- **When is approval voting sincere?** All admissible ballots are sincere if and only if the
candidates have at most three levels.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 3 (Brams and
Fishburn), for approval voting. -/
theorem forall_isHigh_approvalSystem_iff (h : IsOutcomePreference u R P)
    (hu : ∃ a b, u a < u b) :
    (∀ S, IsAdmissibleBallot R P (approvalSystem A) S → IsHigh u S) ↔ levelCount u ≤ 3 := by
  simp only [isAdmissibleBallot_approvalSystem_iff h hu]
  rw [levelCount_le_three_iff hu]
  constructor
  · intro hall a b ha ha' hb hb'
    have hle {a b : A} (ha' : a ∉ worstCandidates u) (hb : b ∉ bestCandidates u) :
        u b ≤ u a := by
      by_cases hba : b = a
      · rw [hba]
      refine hall (insert a (bestCandidates u)) ⟨Finset.subset_insert _ _, ?_⟩ a
        (Finset.mem_insert_self _ _) b (by simp [hba, hb])
      rw [Finset.disjoint_insert_right]
      refine ⟨ha', Finset.disjoint_left.2 fun x hx hx' => ?_⟩
      obtain ⟨c, d, hcd⟩ := hu
      exact (((mem_worstCandidates.1 hx c).trans_lt hcd).trans_le
        (mem_bestCandidates.1 hx' d)).false
    exact (hle hb' ha).antisymm (hle ha' hb)
  · rintro h3 S ⟨hbS, hwS⟩ a ha b hb
    have hb' : b ∉ bestCandidates u := fun h => hb (hbS h)
    have ha' : a ∉ worstCandidates u := fun h => Finset.disjoint_left.1 hwS h ha
    by_cases h1 : a ∈ bestCandidates u
    · exact mem_bestCandidates.1 h1 b
    by_cases h2 : b ∈ worstCandidates u
    · exact mem_worstCandidates.1 h2 a
    exact (h3 b a hb' h2 h1 ha').le

/-- **When is there only one good ballot?** Under approval voting, exactly one ballot is admissible
if and only if the candidates have at most two levels.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Corollary 2 (Brams and
Fishburn). -/
theorem existsUnique_isAdmissibleBallot_approvalSystem_iff (h : IsOutcomePreference u R P)
    (hu : ∃ a b, u a < u b) :
    (∃! S, IsAdmissibleBallot R P (approvalSystem A) S) ↔ levelCount u ≤ 2 := by
  simp only [isAdmissibleBallot_approvalSystem_iff h hu]
  rw [levelCount_le_two_iff hu]
  have hdisj : Disjoint (worstCandidates u) (bestCandidates u) :=
    Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨c, d, hcd⟩ := hu
      exact (((mem_worstCandidates.1 hx c).trans_lt hcd).trans_le
        (mem_bestCandidates.1 hx' d)).false
  constructor
  · rintro ⟨S, -, huniq⟩ a
    by_contra! ha
    have h1 := huniq (bestCandidates u) ⟨Finset.Subset.refl _, hdisj⟩
    have h2 := huniq (insert a (bestCandidates u)) ⟨Finset.subset_insert _ _, by
      rw [Finset.disjoint_insert_right]
      exact ⟨ha.2, hdisj⟩⟩
    exact ha.1 (h1.trans h2.symm ▸ Finset.mem_insert_self _ _)
  · intro h2
    refine ⟨bestCandidates u, ⟨Finset.Subset.refl _, hdisj⟩, ?_⟩
    rintro S ⟨hb, hw⟩
    exact Finset.Subset.antisymm (fun x hx => (h2 x).resolve_right fun h =>
      Finset.disjoint_left.1 hw h hx) hb

/-- **The good ballot with two levels.** Under approval voting, the only admissible ballot names all
good candidates. -/
theorem isAdmissibleBallot_approvalSystem_iff_eq (h : IsOutcomePreference u R P)
    (hu : ∃ a b, u a < u b) (h2 : levelCount u ≤ 2) :
    IsAdmissibleBallot R P (approvalSystem A) S ↔ S = bestCandidates u := by
  have hself : IsAdmissibleBallot R P (approvalSystem A) (bestCandidates u) := by
    refine (isAdmissibleBallot_approvalSystem_iff h hu).2 ⟨Finset.Subset.refl _, ?_⟩
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨c, d, hcd⟩ := hu
    exact (((mem_worstCandidates.1 hx c).trans_lt hcd).trans_le
      (mem_bestCandidates.1 hx' d)).false
  refine ⟨fun hS => ?_, fun hS => hS ▸ hself⟩
  exact ((existsUnique_isAdmissibleBallot_approvalSystem_iff h hu).2 h2).unique hS hself

/-! ### Every other system has a gap -/

omit [DecidableEq A] in
/-- A system that is not approval voting has a gap next to a permitted number of votes. -/
theorem exists_gap (hs : s ⊆ approvalSystem A) (hne : s.Nonempty)
    (h : s ≠ approvalSystem A) :
    (∃ k, 0 < k ∧ k ∈ s ∧ k + 1 ∉ s ∧ k + 1 < Fintype.card A) ∨
      ∃ k, 0 < k ∧ k ∉ s ∧ k + 1 ∈ s ∧ k + 1 < Fintype.card A := by
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨k, hk⟩ := hne
  have hk' := Finset.mem_Ioo.1 (hs hk)
  refine h (hs.antisymm fun j hj => ?_)
  have hj' := Finset.mem_Ioo.1 hj
  rcases le_total k j with hkj | hjk
  · induction j, hkj using Nat.le_induction with
    | base => exact hk
    | succ j hkj ih =>
      by_contra hjs
      have := h1 j (by omega) (ih (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
        ⟨by omega, by omega⟩) hjs
      omega
  · induction hjk using Nat.decreasingInduction with
    | self => exact hk
    | of_succ j hjk ih =>
      by_contra hjs
      have := h2 j hj'.1 hjs (ih (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
        ⟨by omega, by omega⟩)
      omega

/-- If one more vote is not permitted, then a voter can leave out one candidate. -/
private theorem isAdmissibleBallot_of_gap_above (h : IsOutcomePreference u R P)
    (hu : ∃ a b, u a < u b) (hs : s ⊆ approvalSystem A) (hS : S.card ∈ s) (hS' : S.card + 1 ∉ s)
    (hw : Disjoint (worstCandidates u) S) (a : A)
    (ha : ∀ x ∉ S, x ≠ a → x ∈ worstCandidates u) : IsAdmissibleBallot R P s S := by
  refine (isAdmissibleBallot_iff h hu hs).2 ⟨Or.inr hS, Or.inr ⟨hw, fun T hST hT hf hhigh => ?_⟩⟩
  have hSn : S.Nonempty := Finset.card_pos.1 (Finset.mem_Ioo.1 (hs hS)).1
  have hTs : T.card ∈ s := hf.resolve_left (hSn.mono hST).ne_empty
  have h1 : S.card + 1 ≠ T.card := fun he => hS' (he ▸ hTs)
  have h2 := Finset.card_sdiff_add_card_eq_card hST
  have h3 := Finset.card_pos.2 hT
  obtain ⟨w, hwT, hwa⟩ := Finset.exists_mem_ne (s := T \ S) (by omega) a
  have hww := ha w (Finset.mem_sdiff.1 hwT).2 hwa
  obtain ⟨x, hx⟩ := hSn
  have := hhigh w hwT x fun hx' => (Finset.mem_sdiff.1 hx').2 hx
  exact Finset.disjoint_left.1 hw (mem_worstCandidates.2 fun b =>
    this.trans (mem_worstCandidates.1 hww b)) hx

/-- If one vote less is not permitted, then a voter can add one candidate. -/
private theorem isAdmissibleBallot_of_gap_below (h : IsOutcomePreference u R P)
    (hu : ∃ a b, u a < u b) (hs : s ⊆ approvalSystem A) {k : ℕ} (hk : k ∉ s) (hS : S.card = k + 1)
    (hS' : k + 1 ∈ s) (hb : bestCandidates u ⊆ S) (b : A)
    (hSb : ∀ x ∈ S, x ≠ b → x ∈ bestCandidates u) : IsAdmissibleBallot R P s S := by
  refine (isAdmissibleBallot_iff h hu hs).2 ⟨Or.inr (hS ▸ hS'), Or.inl
    ⟨hb, fun T hTS hT hST hf hlow => ?_⟩⟩
  have hTs : T.card ∈ s := hf.resolve_left hT.ne_empty
  have h1 : T.card ≠ k := fun he => hk (he ▸ hTs)
  have h2 := Finset.card_sdiff_add_card_eq_card hTS
  have h3 := Finset.card_pos.2 hST
  obtain ⟨m, hmT, hmb⟩ := Finset.exists_mem_ne (s := S \ T) (by omega) b
  have hm := hSb m (Finset.mem_sdiff.1 hmT).1 hmb
  obtain ⟨c, hc⟩ : ∃ c, c ∉ S := by
    by_contra! hall
    have := (Finset.mem_Ioo.1 (hs hS')).2
    rw [← hS, Finset.eq_univ_iff_forall.2 hall, Finset.card_univ] at this
    exact this.false
  have := hlow m hmT c fun hc' => hc (Finset.mem_sdiff.1 hc').1
  exact hc (hb (mem_bestCandidates.2 fun x => (mem_bestCandidates.1 hm x).trans this))

/-- The candidates in `X` are best, those in `Y` are in the middle, and the others are worst. -/
@[expose]
noncomputable def threeLevels (X Y : Finset A) (a : A) : ℝ :=
  if a ∈ X then 2 else if a ∈ Y then 1 else 0

private theorem bestCandidates_threeLevels {X Y : Finset A} (hX : X.Nonempty) :
    bestCandidates (threeLevels X Y) = X := by
  obtain ⟨m, hm⟩ := hX
  ext a
  rw [mem_bestCandidates]
  constructor
  · intro h
    have := h m
    by_contra ha
    simp only [threeLevels, hm, ha, ite_true, ite_false] at this
    split_ifs at this <;> norm_num at this
  · intro ha b
    simp only [threeLevels, ha, ite_true]
    split_ifs <;> norm_num

private theorem worstCandidates_threeLevels {X Y : Finset A} {l : A} (hX : l ∉ X) (hY : l ∉ Y)
    (a : A) : a ∈ worstCandidates (threeLevels X Y) ↔ a ∉ X ∧ a ∉ Y := by
  rw [mem_worstCandidates]
  constructor
  · intro h
    have := h l
    simp only [threeLevels, hX, hY, ite_false] at this
    split_ifs at this with h1 h2 <;> first
      | exact ⟨h1, h2⟩
      | norm_num at this
  · rintro ⟨h1, h2⟩ b
    simp only [threeLevels, h1, h2, ite_false]
    split_ifs <;> norm_num

omit [Fintype A] in
private theorem concerned_threeLevels {X Y : Finset A} {l : A} (hXn : X.Nonempty) (hX : l ∉ X)
    (hY : l ∉ Y) : ∃ a b, threeLevels X Y a < threeLevels X Y b := by
  obtain ⟨m, hm⟩ := hXn
  exact ⟨l, m, by simp [threeLevels, hX, hY, hm]⟩

private theorem levelCount_threeLevels {X Y : Finset A} {l : A} (hXn : X.Nonempty)
    (hYn : Y.Nonempty) (hXY : Disjoint X Y) (hX : l ∉ X) (hY : l ∉ Y) :
    levelCount (threeLevels X Y) = 3 := by
  obtain ⟨m, hm⟩ := hXn
  obtain ⟨c, hc⟩ := hYn
  have hcX : c ∉ X := Finset.disjoint_right.1 hXY hc
  have : Finset.univ.image (threeLevels X Y) = {0, 1, 2} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp only [threeLevels]
      split_ifs <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨l, by simp [threeLevels, hX, hY]⟩
      · exact ⟨c, by simp [threeLevels, hc, hcX]⟩
      · exact ⟨m, by simp [threeLevels, hm]⟩
  rw [levelCount, this]
  norm_num

/-- Good candidates and bad candidates are two levels. -/
theorem levelCount_twoLevels {X : Finset A} {l : A} (hXn : X.Nonempty) (hX : l ∉ X) :
    levelCount (threeLevels X ∅) = 2 := by
  obtain ⟨m, hm⟩ := hXn
  have : Finset.univ.image (threeLevels X ∅) = {0, 2} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp only [threeLevels]
      split_ifs <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨l, by simp [threeLevels, hX]⟩
      · exact ⟨m, by simp [threeLevels, hm]⟩
  rw [levelCount, this]
  norm_num

/-- With two levels, leave out one good candidate. -/
theorem isAdmissibleBallot_erase {X : Finset A} {l a : A}
    {R P : Finset A → Finset A → Prop} (h : IsOutcomePreference (threeLevels X ∅) R P)
    (hs : s ⊆ approvalSystem A) (hl : l ∉ X) (ha : a ∈ X) (hX : (X.erase a).card ∈ s)
    (hX' : X.card ∉ s) : IsAdmissibleBallot R P s (X.erase a) := by
  refine isAdmissibleBallot_of_gap_above h (concerned_threeLevels ⟨a, ha⟩ hl (by simp)) hs hX
    (by rwa [Finset.card_erase_add_one ha]) ?_ a fun x hx hxa => ?_
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    exact ((worstCandidates_threeLevels hl (by simp) x).1 hx).1 (Finset.mem_of_mem_erase hx')
  · exact (worstCandidates_threeLevels hl (by simp) x).2
      ⟨fun hx' => hx (Finset.mem_erase.2 ⟨hxa, hx'⟩), by simp⟩

/-- With two levels, add one bad candidate. -/
theorem isAdmissibleBallot_insert {X : Finset A} {b : A}
    {R P : Finset A → Finset A → Prop} (h : IsOutcomePreference (threeLevels X ∅) R P)
    (hs : s ⊆ approvalSystem A) (hXn : X.Nonempty) (hb : b ∉ X) (hX : X.card + 1 ∈ s)
    (hX' : X.card ∉ s) : IsAdmissibleBallot R P s (insert b X) := by
  refine isAdmissibleBallot_of_gap_below h (concerned_threeLevels hXn hb (by simp)) hs hX'
    (Finset.card_insert_of_notMem hb) hX ?_ b fun x hx hxb => ?_
  · rw [bestCandidates_threeLevels hXn]
    exact Finset.subset_insert _ _
  · rw [bestCandidates_threeLevels hXn]
    exact (Finset.mem_insert.1 hx).resolve_left hxb

/-- **Only approval voting is always sincere with three levels.** For every other system, there are
three levels of candidates and an admissible ballot that is not sincere.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 3 (Brams and
Fishburn), second claim. -/
theorem exists_not_isHigh_of_ne_approvalSystem (hs : s ⊆ approvalSystem A) (hne : s.Nonempty)
    (hs' : s ≠ approvalSystem A) :
    ∃ (u : A → ℝ) (S : Finset A), levelCount u = 3 ∧ ¬ IsHigh u S ∧
      ∀ R P, IsOutcomePreference u R P → IsAdmissibleBallot R P s S := by
  rcases exists_gap hs hne hs' with ⟨k, hk0, hk, hk', hkm⟩ | ⟨k, hk0, hk, hk', hkm⟩
  · -- Name the middle candidates, but not the best one.
    obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A))
      (n := k + 1) (by rw [Finset.card_univ]; omega)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
    obtain ⟨l, hl⟩ : ∃ l, l ∉ Z := by
      by_contra! hall
      rw [Finset.eq_univ_iff_forall.2 hall, Finset.card_univ] at hZ
      omega
    have hS : (Z.erase a).card = k := by
      rw [Finset.card_erase_of_mem ha]
      omega
    have hSn : (Z.erase a).Nonempty := Finset.card_pos.1 (by omega)
    have hl1 : l ∉ ({a} : Finset A) := fun h => hl (Finset.mem_singleton.1 h ▸ ha)
    have hl2 : l ∉ Z.erase a := fun h => hl (Finset.mem_of_mem_erase h)
    refine ⟨threeLevels {a} (Z.erase a), Z.erase a, levelCount_threeLevels
      (Finset.singleton_nonempty a) hSn (by simp) hl1 hl2, fun hhigh => ?_, fun R P h => ?_⟩
    · obtain ⟨x, hx⟩ := hSn
      have := hhigh x hx a (Finset.notMem_erase a Z)
      have hxa := (Finset.mem_erase.1 hx).1
      simp only [threeLevels, Finset.mem_singleton, hxa, hx, ite_true, ite_false] at this
      norm_num at this
    · refine isAdmissibleBallot_of_gap_above h (concerned_threeLevels
        (Finset.singleton_nonempty a) hl1 hl2) hs (hS ▸ hk) (hS ▸ hk') ?_ a fun x hx hxa => ?_
      · exact Finset.disjoint_left.2 fun x hx hx' =>
          ((worstCandidates_threeLevels hl1 hl2 x).1 hx).2 hx'
      · exact (worstCandidates_threeLevels hl1 hl2 x).2 ⟨by simpa using hxa, hx⟩
  · -- Name the best candidates and the worst one, but not the middle ones.
    obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A))
      (n := k + 1) (by rw [Finset.card_univ]; omega)
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
    obtain ⟨c, hc⟩ : ∃ c, c ∉ Z := by
      by_contra! hall
      rw [Finset.eq_univ_iff_forall.2 hall, Finset.card_univ] at hZ
      omega
    have hS : (Z.erase b).card = k := by
      rw [Finset.card_erase_of_mem hb]
      omega
    have hSn : (Z.erase b).Nonempty := Finset.card_pos.1 (by omega)
    have hb1 : b ∉ Z.erase b := Finset.notMem_erase b Z
    have hb2 : b ∉ Zᶜ := by simpa using hb
    refine ⟨threeLevels (Z.erase b) Zᶜ, Z, levelCount_threeLevels hSn
      ⟨c, by simpa using hc⟩ ?_ hb1 hb2, fun hhigh => ?_, fun R P h => ?_⟩
    · exact Finset.disjoint_left.2 fun x hx hx' =>
        (Finset.mem_compl.1 hx') (Finset.mem_of_mem_erase hx)
    · have := hhigh b hb c hc
      have hc1 : c ∉ Z.erase b := fun h => hc (Finset.mem_of_mem_erase h)
      have hc2 : c ∈ Zᶜ := Finset.mem_compl.2 hc
      simp only [threeLevels, hb1, hb2, hc1, hc2, ite_true, ite_false] at this
      norm_num at this
    · refine isAdmissibleBallot_of_gap_below h (concerned_threeLevels hSn hb1 hb2) hs hk hZ hk'
        ?_ b fun x hx hxb => ?_
      · rw [bestCandidates_threeLevels hSn]
        exact Finset.erase_subset _ _
      · rw [bestCandidates_threeLevels hSn]
        exact Finset.mem_erase.2 ⟨hxb, hx⟩

/-- **Only approval voting always gives one good ballot with two levels.** For every other system,
there are two levels of candidates and two different admissible ballots.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 4 (Brams and
Fishburn). -/
theorem exists_two_isAdmissibleBallot_of_ne_approvalSystem (hs : s ⊆ approvalSystem A)
    (hne : s.Nonempty) (hs' : s ≠ approvalSystem A) :
    ∃ (u : A → ℝ) (S T : Finset A), levelCount u = 2 ∧ S ≠ T ∧ ∀ R P, IsOutcomePreference u R P →
      IsAdmissibleBallot R P s S ∧ IsAdmissibleBallot R P s T := by
  rcases exists_gap hs hne hs' with ⟨k, hk0, hk, hk', hkm⟩ | ⟨k, hk0, hk, hk', hkm⟩
  · obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A))
      (n := k + 1) (by rw [Finset.card_univ]; omega)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < X.card)
    obtain ⟨l, hl⟩ : ∃ l, l ∉ X := by
      by_contra! hall
      rw [Finset.eq_univ_iff_forall.2 hall, Finset.card_univ] at hX
      omega
    have hcard {x : A} (hx : x ∈ X) : (X.erase x).card = k := by
      rw [Finset.card_erase_of_mem hx]
      omega
    refine ⟨threeLevels X ∅, X.erase a, X.erase b, levelCount_twoLevels ⟨a, ha⟩ hl, fun he => ?_,
      fun R P h => ⟨isAdmissibleBallot_erase h hs hl ha (hcard ha ▸ hk) (hX ▸ hk'),
        isAdmissibleBallot_erase h hs hl hb (hcard hb ▸ hk) (hX ▸ hk')⟩⟩
    exact Finset.notMem_erase a X (he ▸ Finset.mem_erase.2 ⟨hab, ha⟩)
  · obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A))
      (n := k) (by rw [Finset.card_univ]; omega)
    have hXn : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by
      rw [Finset.card_compl]
      omega : 1 < Xᶜ.card)
    rw [Finset.mem_compl] at ha hb
    refine ⟨threeLevels X ∅, insert a X, insert b X, levelCount_twoLevels hXn ha, fun he => ?_,
      fun R P h => ⟨isAdmissibleBallot_insert h hs hXn ha (hX ▸ hk') (hX ▸ hk),
        isAdmissibleBallot_insert h hs hXn hb (hX ▸ hk') (hX ▸ hk)⟩⟩
    rcases Finset.mem_insert.1 (he ▸ Finset.mem_insert_self a X) with h | h
    · exact hab h
    · exact ha h

end

end GameTheoryLib
