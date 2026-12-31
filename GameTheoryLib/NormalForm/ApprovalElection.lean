module

public import GameTheoryLib.NormalForm.ApprovalLevels
public import GameTheoryLib.NormalForm.SinglePeaked

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Elections with approval voting

Many voters give ballots, and the candidates on the most ballots win.

- If every voter only divides the candidates into good and bad ones, and all ballots are admissible,
  then the winners are exactly the candidates that do not lose a direct vote.
- Every other system with a fixed set of permitted ballot sizes can fail here. One candidate wins
  all direct votes, but it does not win the election.
- For all preferences, a candidate that wins all direct votes can be elected with approval ballots
  that are admissible and sincere.
-/

namespace GameTheoryLib

public section

variable {N A U : Type*} [DecidableEq A]

/-! ### Elections -/

section Election

variable [Fintype A] [Fintype N]

/-- The winners of an election: the candidates that are on the most ballots. -/
@[expose]
def electionWinners (S : N → Finset A) : Finset A :=
  {a | ∀ b, ({i | b ∈ S i} : Finset N).card ≤ ({i | a ∈ S i} : Finset N).card}

theorem mem_electionWinners {S : N → Finset A} {a : A} : a ∈ electionWinners S ↔
    ∀ b, ({i | b ∈ S i} : Finset N).card ≤ ({i | a ∈ S i} : Finset N).card := by
  simp [electionWinners]

/-- One voter in an election faces the votes of the others. -/
theorem electionWinners_eq_voteWinners [DecidableEq N] (S : N → Finset A) (i : N) :
    electionWinners S =
      voteWinners (fun a => ({j | j ≠ i ∧ a ∈ S j} : Finset N).card) (S i) := by
  have hcount (a : A) : ({j | a ∈ S j} : Finset N).card =
      ({j | j ≠ i ∧ a ∈ S j} : Finset N).card + if a ∈ S i then 1 else 0 := by
    have hset : ({j | j ≠ i ∧ a ∈ S j} : Finset N) = ({j | a ∈ S j} : Finset N).erase i := by
      ext j
      simp
    rw [hset]
    split_ifs with h
    · exact (Finset.card_erase_add_one (by simpa using h)).symm
    · rw [Finset.erase_eq_of_notMem (by simpa using h), add_zero]
  ext a
  simp only [mem_electionWinners, mem_voteWinners, hcount]

variable [LinearOrder U]

omit [Fintype A] in
/-- The direct vote between two candidates only depends on the ballots with exactly one of them. -/
private theorem card_ballots_le_iff (S : N → Finset A) (a b : A) :
    ({i | b ∈ S i} : Finset N).card ≤ ({i | a ∈ S i} : Finset N).card ↔
      ({i | b ∈ S i ∧ a ∉ S i} : Finset N).card ≤ ({i | a ∈ S i ∧ b ∉ S i} : Finset N).card := by
  have hsplit (a b : A) : ({i | a ∈ S i} : Finset N).card =
      ({i | a ∈ S i ∧ b ∈ S i} : Finset N).card +
        ({i | a ∈ S i ∧ b ∉ S i} : Finset N).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := ({i | a ∈ S i} : Finset N))
      fun i => b ∈ S i, Finset.filter_filter, Finset.filter_filter]
  have hcomm : ({i | a ∈ S i ∧ b ∈ S i} : Finset N) = ({i | b ∈ S i ∧ a ∈ S i} : Finset N) := by
    ext i
    simp [and_comm]
  rw [hsplit a b, hsplit b a, hcomm]
  omega

/-- If every voter names exactly the good candidates, then the winners are the candidates that do
not lose a direct vote. -/
private theorem electionWinners_bestCandidates {u : N → A → U} (hu : ∀ i, ∃ a b, u i a < u i b)
    (h2 : ∀ i, levelCount (u i) ≤ 2) (a : A) :
    a ∈ electionWinners (fun i => bestCandidates (u i)) ↔ IsWeakCondorcetWinner u a := by
  have hlt (i : N) (a b : A) :
      u i a < u i b ↔ b ∈ bestCandidates (u i) ∧ a ∉ bestCandidates (u i) := by
    constructor
    · intro h
      have ha : a ∉ bestCandidates (u i) := fun ha => (mem_bestCandidates.1 ha b).not_gt h
      refine ⟨((levelCount_le_two_iff (hu i)).1 (h2 i) b).resolve_right fun hb => ?_, ha⟩
      exact (mem_worstCandidates.1 hb a).not_gt h
    · rintro ⟨hb, ha⟩
      refine (mem_bestCandidates.1 hb a).lt_of_ne fun he => ha ?_
      exact mem_bestCandidates.2 fun c => he ▸ mem_bestCandidates.1 hb c
  rw [mem_electionWinners, IsWeakCondorcetWinner]
  refine forall_congr' fun b => ?_
  simp only [hlt]
  exact card_ballots_le_iff _ a b

/-- **Approval voting finds the majority winners.** Let every voter divide the candidates into good
and bad ones. If all ballots are admissible, then the winners are exactly the candidates that do not
lose a direct vote against another candidate.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 5 (Brams and
Fishburn). -/
theorem mem_electionWinners_iff_isWeakCondorcetWinner {u : N → A → U}
    {R P : N → Finset A → Finset A → Prop} (h : ∀ i, IsOutcomePreference (u i) (R i) (P i))
    (hu : ∀ i, ∃ a b, u i a < u i b) (h2 : ∀ i, levelCount (u i) ≤ 2) {S : N → Finset A}
    (hS : ∀ i, IsAdmissibleBallot (R i) (P i) (approvalSystem A) (S i)) (a : A) :
    a ∈ electionWinners S ↔ IsWeakCondorcetWinner u a := by
  have : S = fun i => bestCandidates (u i) := funext fun i =>
    (isAdmissibleBallot_approvalSystem_iff_eq (h i) (hu i) (h2 i)).1 (hS i)
  rw [this, electionWinners_bestCandidates hu h2]

omit [DecidableEq A] in
/-- **No cycles with two levels.** If every voter divides the candidates into good and bad ones,
then some candidate does not lose a direct vote.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), §4.1 (Inada). -/
theorem exists_isWeakCondorcetWinner_of_levelCount [Nonempty A] {u : N → A → U}
    (hu : ∀ i, ∃ a b, u i a < u i b) (h2 : ∀ i, levelCount (u i) ≤ 2) :
    ∃ a, IsWeakCondorcetWinner u a := by
  classical
  obtain ⟨a, ha⟩ := Finite.exists_max fun a =>
    ({i | a ∈ bestCandidates (u i)} : Finset N).card
  exact ⟨a, (electionWinners_bestCandidates hu h2 a).1 (mem_electionWinners.2 ha)⟩

/-- **Honest voters can elect a majority winner.** Let no candidate win a direct vote against `a`.
Then approval voting has ballots that are all admissible and sincere, and that elect `a`. If `a`
wins all direct votes, then `a` is the only winner.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 7, for
approval voting with one ballot. -/
theorem IsWeakCondorcetWinner.exists_isHigh {u : N → A → U} {a : A}
    (ha : IsWeakCondorcetWinner u a) {R P : N → Finset A → Finset A → Prop}
    (h : ∀ i, IsOutcomePreference (u i) (R i) (P i)) (hu : ∀ i, ∃ a b, u i a < u i b) :
    ∃ S : N → Finset A,
      (∀ i, IsAdmissibleBallot (R i) (P i) (approvalSystem A) (S i) ∧ IsHigh (u i) (S i)) ∧
        a ∈ electionWinners S ∧ ((∀ b, b ≠ a → ({i | u i a < u i b} : Finset N).card <
          ({i | u i b < u i a} : Finset N).card) → electionWinners S = {a}) := by
  -- Name all candidates that are at least as good as `a`. If `a` is worst, name only the best.
  let S : N → Finset A := fun i =>
    if a ∈ worstCandidates (u i) then bestCandidates (u i)
    else Finset.univ.filter fun b => u i a ≤ u i b
  have hdisj (i : N) {x : A} (hx : x ∈ worstCandidates (u i)) (hx' : x ∈ bestCandidates (u i)) :
      False := by
    obtain ⟨c, d, hcd⟩ := hu i
    exact (((mem_worstCandidates.1 hx c).trans_lt hcd).trans_le
      (mem_bestCandidates.1 hx' d)).false
  have h1 (i : N) (b : A) (hb : b ∈ S i ∧ a ∉ S i) : u i a < u i b := by
    by_cases hw : a ∈ worstCandidates (u i)
    · simp only [S, hw, ite_true] at hb
      refine (mem_worstCandidates.1 hw b).lt_of_ne fun he => hdisj i (x := b) ?_ hb.1
      exact mem_worstCandidates.2 fun c => he ▸ mem_worstCandidates.1 hw c
    · simp [S, hw] at hb
  have h2 (i : N) (b : A) (hb : u i b < u i a) : a ∈ S i ∧ b ∉ S i := by
    have hw : a ∉ worstCandidates (u i) := fun hw => (mem_worstCandidates.1 hw b).not_gt hb
    simp [S, hw, hb]
  have hcard (b : A) : ({i | b ∈ S i ∧ a ∉ S i} : Finset N).card ≤
      ({i | u i a < u i b} : Finset N).card :=
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact h1 i b hi
  have hcard' (b : A) : ({i | u i b < u i a} : Finset N).card ≤
      ({i | a ∈ S i ∧ b ∉ S i} : Finset N).card :=
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact h2 i b hi
  have hmem : a ∈ electionWinners S := mem_electionWinners.2 fun b =>
    (card_ballots_le_iff S a b).2 (((hcard b).trans (ha b)).trans (hcard' b))
  refine ⟨S, fun i => ⟨(isAdmissibleBallot_approvalSystem_iff (h i) (hu i)).2 ?_, ?_⟩, hmem,
    fun hstrict => ?_⟩
  · by_cases hw : a ∈ worstCandidates (u i)
    · simp only [S, hw, ite_true]
      exact ⟨Finset.Subset.refl _, Finset.disjoint_left.2 fun x hx hx' => hdisj i hx hx'⟩
    · simp only [S, hw, ite_false]
      refine ⟨fun x hx => by simpa using mem_bestCandidates.1 hx a,
        Finset.disjoint_left.2 fun x hx hx' => hw (mem_worstCandidates.2 fun b => ?_)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact hx'.trans (mem_worstCandidates.1 hx b)
  · intro x hx y hy
    by_cases hw : a ∈ worstCandidates (u i)
    · simp only [S, hw, ite_true] at hx
      exact mem_bestCandidates.1 hx y
    · simp only [S, hw, ite_false, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx hy
      exact hy.le.trans hx
  · refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun b hb => ?_⟩
    by_contra hba
    have := (card_ballots_le_iff S b a).1 (mem_electionWinners.1 hb a)
    have := hcard b
    have := hcard' b
    have := hstrict b hba
    omega

end Election

section Failure

universe v

variable {A : Type v} [DecidableEq A] [Fintype A] {s : Finset ℕ}

omit [Fintype A] in
private theorem threeLevels_lt_iff {X : Finset A} {a b : A} :
    threeLevels X ∅ a < threeLevels X ∅ b ↔ b ∈ X ∧ a ∉ X := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [threeLevels, ha, hb]

/-- **Every other system can miss the majority winners.** For every system that is not approval
voting, there is an election in which each voter divides the candidates into good and bad ones. All
ballots are admissible. But one candidate wins all direct votes, and it is not among the winners.

Reference: Brams, *Voting Procedures*, in *Handbook of Game Theory* 2 (1994), Theorem 6 (Brams and
Fishburn). -/
theorem exists_majority_not_mem_electionWinners (hs : s ⊆ approvalSystem A) (hne : s.Nonempty)
    (hs' : s ≠ approvalSystem A) :
    ∃ (n : ℕ) (u : Fin n → A → ℝ) (S : Fin n → Finset A) (a : A),
      (∀ i, levelCount (u i) = 2) ∧
        (∀ i R P, IsOutcomePreference (u i) R P → IsAdmissibleBallot R P s (S i)) ∧
        (∀ b, b ≠ a → ({i | u i a < u i b} : Finset (Fin n)).card <
          ({i | u i b < u i a} : Finset (Fin n)).card) ∧
        a ∉ electionWinners S := by
  -- It is enough to give the good candidates `X i` and the ballots `S i` of finitely many voters.
  suffices h : ∃ (ι : Type v) (_ : Fintype ι) (X S : ι → Finset A) (a : A),
      (∀ i, (X i).Nonempty ∧ X i ≠ Finset.univ) ∧
        (∀ i R P, IsOutcomePreference (threeLevels (X i) ∅) R P → IsAdmissibleBallot R P s (S i)) ∧
        (∀ b, b ≠ a → ({i | b ∈ X i} : Finset ι).card < ({i | a ∈ X i} : Finset ι).card) ∧
        ∃ b, ({i | a ∈ S i} : Finset ι).card < ({i | b ∈ S i} : Finset ι).card by
    obtain ⟨ι, _, X, S, a, h1, h2, h3, b, h4⟩ := h
    let e := (Fintype.equivFin ι).symm
    have hcard (p : ι → Prop) [DecidablePred p] : ({i | p (e i)} : Finset (Fin _)).card =
        ({i | p i} : Finset ι).card :=
      Finset.card_equiv e fun i => by simp
    refine ⟨_, fun i => threeLevels (X (e i)) ∅, fun i => S (e i), a, fun i => ?_,
      fun i => h2 (e i), fun b hb => ?_, fun hmem => ?_⟩
    · obtain ⟨l, hl⟩ : ∃ l, l ∉ X (e i) := by
        by_contra! hall
        exact (h1 (e i)).2 (Finset.eq_univ_iff_forall.2 hall)
      exact levelCount_twoLevels (h1 (e i)).1 hl
    · simp only [threeLevels_lt_iff]
      have := h3 b hb
      rw [← hcard fun i => b ∈ X i, ← hcard fun i => a ∈ X i, ← not_le,
        card_ballots_le_iff (fun i => X (e i)), not_le] at this
      exact this
    · have := mem_electionWinners.1 hmem b
      rw [hcard fun i => b ∈ S i, hcard fun i => a ∈ S i] at this
      omega
  have hset {m : ℕ} (hm : m ≤ Fintype.card A) : ∃ Z : Finset A, Z.card = m := by
    obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A)) (n := m)
      (by rwa [Finset.card_univ])
    exact ⟨Z, hZ⟩
  rcases exists_gap hs hne hs' with ⟨k, hk0, hk, hk', hkm⟩ | ⟨k, hk0, hk, hk', hkm⟩
  · -- All voters like `a`, but they do not name it.
    obtain ⟨Z, hZ⟩ := hset (m := k + 2) (by omega)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
    have hZa := Finset.card_erase_add_one ha
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.1 (by omega : 1 < (Z.erase a).card)
    have haX (i : {x // x ∈ Z.erase a}) : a ∈ Z.erase i.1 :=
      Finset.mem_erase.2 ⟨(Finset.mem_erase.1 i.2).1.symm, ha⟩
    refine ⟨{x // x ∈ Z.erase a}, inferInstance, fun i => Z.erase i.1,
      fun i => (Z.erase i.1).erase a, a, fun i => ⟨⟨a, haX i⟩, fun hall => ?_⟩,
      fun i R P h => ?_, fun d hd => ?_, b, ?_⟩
    · exact Finset.notMem_erase i.1 Z (Finset.eq_univ_iff_forall.1 hall _)
    · have h1 := Finset.card_erase_add_one (Finset.mem_of_mem_erase i.2)
      have h2 := Finset.card_erase_add_one (haX i)
      refine isAdmissibleBallot_erase h hs (Finset.notMem_erase i.1 Z) (haX i) ?_ ?_
      · rwa [show ((Z.erase i.1).erase a).card = k by omega]
      · rwa [show (Z.erase i.1).card = k + 1 by omega]
    · simp only [haX, Finset.filter_true]
      rw [Finset.card_univ, Finset.card_lt_iff_ne_univ]
      intro hall
      by_cases hdZ : d ∈ Z
      · have := Finset.mem_univ (⟨d, Finset.mem_erase.2 ⟨hd, hdZ⟩⟩ : {x // x ∈ Z.erase a})
        rw [← hall] at this
        simp at this
      · have := Finset.mem_univ (⟨b, hb⟩ : {x // x ∈ Z.erase a})
        rw [← hall] at this
        simp [hdZ] at this
    · simp only [Finset.notMem_erase, Finset.filter_false, Finset.card_empty]
      refine Finset.card_pos.2 ⟨⟨c, hc⟩, ?_⟩
      have hb' := Finset.mem_erase.1 hb
      simp [hbc, hb'.1, hb'.2]
  · -- The voters also name bad candidates.
    obtain ⟨Z, hZ⟩ := hset (m := k + 1) (by omega)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
    have hZa := Finset.card_erase_add_one ha
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (Z.erase a).card)
    have hb' := Finset.mem_erase.1 hb
    obtain ⟨z, hz⟩ : ∃ z, z ∉ Z := by
      by_contra! hall
      rw [Finset.eq_univ_iff_forall.2 hall, Finset.card_univ] at hZ
      omega
    have hza : z ∉ Z.erase a := fun h => hz (Finset.mem_of_mem_erase h)
    let ι := Option ({x // x ∈ Z.erase a} × Bool)
    let _ : Fintype ι := inferInstanceAs (Fintype (Option _))
    let _ : DecidableEq ι := inferInstanceAs (DecidableEq (Option _))
    let X : ι → Finset A := fun i => i.elim (Z.erase a) fun i => Z.erase i.1.1
    let S : ι → Finset A := fun i => i.elim (insert z (Z.erase a)) fun _ => Z
    have haX (i : {x // x ∈ Z.erase a} × Bool) : a ∈ X (some i) :=
      Finset.mem_erase.2 ⟨(Finset.mem_erase.1 i.1.2).1.symm, ha⟩
    refine ⟨ι, inferInstance, X, S, a, ?_, ?_, fun d hd => ?_, b, ?_⟩
    · rintro (_ | i)
      · exact ⟨⟨b, hb⟩, fun hall => Finset.notMem_erase a Z
          (Finset.eq_univ_iff_forall.1 hall _)⟩
      · exact ⟨⟨a, haX i⟩, fun hall => Finset.notMem_erase i.1.1 Z
          (Finset.eq_univ_iff_forall.1 hall _)⟩
    · rintro (_ | i) R P h
      · refine isAdmissibleBallot_insert h hs ⟨b, hb⟩ hza ?_ ?_
        · rwa [show (Z.erase a).card + 1 = k + 1 by omega]
        · rwa [show (Z.erase a).card = k by omega]
      · have hi := Finset.mem_of_mem_erase i.1.2
        have h1 := Finset.card_erase_add_one hi
        have := isAdmissibleBallot_insert (X := Z.erase i.1.1) h hs ⟨a, haX i⟩
          (Finset.notMem_erase i.1.1 Z)
          (by rwa [show (Z.erase i.1.1).card + 1 = k + 1 by omega])
          (by rwa [show (Z.erase i.1.1).card = k by omega])
        rwa [Finset.insert_erase hi] at this
    · rw [← not_le, card_ballots_le_iff, not_le]
      by_cases hdZ : d ∈ Z
      · let e : {x // x ∈ Z.erase a} := ⟨d, Finset.mem_erase.2 ⟨hd, hdZ⟩⟩
        have h1 : ({i | d ∈ X i ∧ a ∉ X i} : Finset ι) ⊆ {none} := by
          rintro (_ | i) hi
          · exact Finset.mem_singleton_self _
          · exact absurd (haX i) (Finset.mem_filter.1 hi).2.2
        have h2 : ({some (e, true), some (e, false)} : Finset ι) ⊆
            ({i | a ∈ X i ∧ d ∉ X i} : Finset ι) := by
          intro i hi
          rw [Finset.mem_filter]
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact ⟨Finset.mem_univ _, haX _, Finset.notMem_erase d Z⟩
          · rw [Finset.mem_singleton.1 hi]
            exact ⟨Finset.mem_univ _, haX _, Finset.notMem_erase d Z⟩
        have h3 := Finset.card_le_card h1
        have h4 := Finset.card_le_card h2
        rw [Finset.card_singleton] at h3
        rw [Finset.card_pair fun h => by
          simpa using congrArg Prod.snd (Option.some.inj h)] at h4
        omega
      · have hdX (i : ι) : d ∉ X i := by
          rcases i with _ | i <;> exact fun h => hdZ (Finset.mem_of_mem_erase h)
        simp only [hdX, false_and, Finset.filter_false, Finset.card_empty]
        exact Finset.card_pos.2 ⟨some (⟨b, hb⟩, true), Finset.mem_filter.2
          ⟨Finset.mem_univ _, haX _, not_false⟩⟩
    · have hbS (i : ι) : b ∈ S i := by
        rcases i with _ | i
        · exact Finset.mem_insert_of_mem hb
        · exact hb'.2
      simp only [hbS, Finset.filter_true]
      rw [Finset.card_univ, Finset.card_lt_iff_ne_univ]
      intro hall
      have := Finset.mem_univ (none : ι)
      rw [← hall] at this
      rcases Finset.mem_insert.1 (Finset.mem_filter.1 this).2 with h | h
      · exact hz (h ▸ ha)
      · exact Finset.notMem_erase a Z h

end Failure

end

end GameTheoryLib
