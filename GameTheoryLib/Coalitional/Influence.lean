module

public import GameTheoryLib.Coalitional.VotingGame
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SetFamily.Compression.Down
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The influence of a group on a vote

Each player votes yes or no, and a rule `W` says for which groups of yes-voters the answer is yes.
Suppose that the players outside of a group `T` vote at random, each way with the probability one
half, and that the members of `T` see these votes before they vote. How often can the group still
decide the answer?

- The *influence* of `T` is the probability that the votes of the others leave the answer open. It
  is the sum of two parts: what the group can add to the probability of yes, and what it can add to
  the probability of no (`influence_eq_add`).
- For a voting game and a single player, the influence is the index of Banzhaf
  (`influence_singleton_eq_banzhafValue`).
- More votes for yes can change the answer from yes to no, because `W` can be any family of groups.
  But for each `W`, there is a monotone rule with the same probability of yes in which no group has
  more influence (`exists_isUpperSet_influence_le`). So a search for rules with little influence
  only needs monotone rules.

`GameTheoryLib.Coalitional.InfluenceBound` shows that the players cannot all have a small influence.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, §4.1.
-/

namespace GameTheoryLib.Coalitional

public section

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N] {W : Finset (Finset N)} {T : Finset N} {j : N}

/-- The groups `S` of yes-voters such that the members of `T` can still reach the answer yes, if all
others vote as in `S`. -/
@[expose] def reachable (W : Finset (Finset N)) (T : Finset N) : Finset (Finset N) :=
  {S | ∃ R ∈ W, R \ T = S \ T}

/-- What the group `T` can add to the probability of yes.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.1, page 1374. -/
@[expose] noncomputable def influenceToYes (W : Finset (Finset N)) (T : Finset N) : ℝ :=
  (#(reachable W T) - #W) / 2 ^ Fintype.card N

/-- What the group `T` can add to the probability of no.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.1, page 1374. -/
@[expose] noncomputable def influenceToNo (W : Finset (Finset N)) (T : Finset N) : ℝ :=
  influenceToYes Wᶜ T

/-- **The influence of a group**: the probability that the answer is still open after the random
votes of all others.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.1, page 1374. -/
@[expose] noncomputable def influence (W : Finset (Finset N)) (T : Finset N) : ℝ :=
  #(reachable W T ∩ reachable Wᶜ T) / 2 ^ Fintype.card N

private theorem mem_reachable {S : Finset N} : S ∈ reachable W T ↔ ∃ R ∈ W, R \ T = S \ T := by
  simp [reachable]

/-- The two directions together give the influence. -/
theorem influence_eq_add (W : Finset (Finset N)) (T : Finset N) :
    influence W T = influenceToYes W T + influenceToNo W T := by
  have hunion : reachable W T ∪ reachable Wᶜ T = univ := by
    refine eq_univ_of_forall fun S => mem_union.2 ?_
    by_cases hS : S ∈ W
    · exact Or.inl (mem_reachable.2 ⟨S, hS, rfl⟩)
    · exact Or.inr (mem_reachable.2 ⟨S, mem_compl.2 hS, rfl⟩)
  have h₁ := card_union_add_card_inter (reachable W T) (reachable Wᶜ T)
  have h₂ := card_add_card_compl W
  rw [hunion, card_univ, ← h₂] at h₁
  have h₃ : (#W + #Wᶜ + #(reachable W T ∩ reachable Wᶜ T) : ℝ) =
      #(reachable W T) + #(reachable Wᶜ T) := by exact_mod_cast h₁
  rw [influence, influenceToNo, influenceToYes, influenceToYes, ← add_div]
  congr 1
  linarith

/-- The answers yes and no have the same role. -/
theorem influence_compl (W : Finset (Finset N)) (T : Finset N) :
    influence Wᶜ T = influence W T := by
  rw [influence, influence, compl_compl, inter_comm]

/-- No influence is negative. -/
theorem influenceToYes_nonneg (W : Finset (Finset N)) (T : Finset N) : 0 ≤ influenceToYes W T := by
  refine div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (card_le_card fun S hS => ?_))) (by positivity)
  exact mem_reachable.2 ⟨S, hS, rfl⟩

/-- No influence is negative. -/
theorem influence_nonneg (W : Finset (Finset N)) (T : Finset N) : 0 ≤ influence W T := by
  unfold influence
  positivity

omit [Fintype N] in
private theorem sdiff_singleton_eq_iff {R S : Finset N} {i : N} :
    R \ {i} = S \ {i} ↔ R = S.erase i ∨ R = insert i S := by
  constructor
  · intro h
    have h' (k : N) (hk : k ≠ i) : k ∈ R ↔ k ∈ S := by
      have := congrArg (k ∈ ·) h
      simpa [hk] using this
    by_cases hi : i ∈ R
    · right
      ext k
      by_cases hk : k = i
      · simp [hk, hi]
      · simp [hk, h' k hk]
    · left
      ext k
      by_cases hk : k = i
      · simp [hk, hi]
      · simp [hk, h' k hk]
  · rintro (rfl | rfl)
    · ext k
      by_cases hk : k = i <;> simp [hk]
    · ext k
      by_cases hk : k = i <;> simp [hk]

/-- **One player.** The influence of player `i` is the probability that the vote of `i` changes the
answer. -/
theorem influence_singleton (W : Finset (Finset N)) (i : N) : influence W {i} =
    #{S | ¬(S.erase i ∈ W ↔ insert i S ∈ W)} / 2 ^ Fintype.card N := by
  rw [influence]
  congr 3
  ext S
  simp only [mem_inter, mem_reachable, sdiff_singleton_eq_iff, mem_filter, mem_univ, true_and,
    mem_compl]
  constructor
  · rintro ⟨⟨R, hR, rfl | rfl⟩, R', hR', rfl | rfl⟩ <;> tauto
  · intro h
    by_cases h₁ : S.erase i ∈ W
    · exact ⟨⟨_, h₁, Or.inl rfl⟩, _, fun h₂ => h ⟨fun _ => h₂, fun _ => h₁⟩, Or.inr rfl⟩
    · refine ⟨⟨_, ?_, Or.inr rfl⟩, _, h₁, Or.inl rfl⟩
      by_contra h₂
      exact h ⟨fun h => absurd h h₁, fun h => absurd h h₂⟩

/-- **The index of Banzhaf.** In a voting game, the influence of a player is the index of Banzhaf.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.1, page 1374. -/
theorem influence_singleton_eq_banzhafValue {G : CoalitionalGame N ℝ} (hG : G.IsVotingGame)
    (i : N) : influence {S | G.worth S = 1} {i} = G.banzhafValue i := by
  set W : Finset (Finset N) := {S | G.worth S = 1}
  have hW {S : Finset N} : S ∈ W ↔ G.worth S = 1 := by simp [W]
  set B := {S ∈ (univ.erase i).powerset | G.worth S = 0 ∧ G.worth (insert i S) = 1} with hBdef
  have hB {S : Finset N} : S ∈ B ↔ i ∉ S ∧ G.worth S = 0 ∧ G.worth (insert i S) = 1 := by
    rw [hBdef, mem_filter, mem_powerset, subset_erase, and_iff_right (subset_univ S)]
  -- A group in which the vote of `i` matters comes from `B`, with or without `i`.
  have hiff {S : Finset N} (hS : i ∉ S) : ¬(S ∈ W ↔ insert i S ∈ W) ↔ S ∈ B := by
    rw [hB, hW, hW]
    rcases hG.eq_zero_or_eq_one S with h | h
    · simp [h, hS]
    · simp [h, hG.worth_eq_one_of_subset (subset_insert i S) h]
  have hset : ({S | ¬(S.erase i ∈ W ↔ insert i S ∈ W)} : Finset (Finset N)) =
      B ∪ B.image (insert i) := by
    ext S
    rw [mem_filter, and_iff_right (mem_univ S), mem_union, mem_image]
    by_cases hi : i ∈ S
    · have h₁ : i ∉ S.erase i := by simp
      have h₂ := hiff h₁
      rw [insert_erase hi] at h₂
      rw [insert_eq_of_mem hi, h₂]
      refine ⟨fun h => Or.inr ⟨_, h, insert_erase hi⟩, ?_⟩
      rintro (h | ⟨R, hR, rfl⟩)
      · exact absurd hi (hB.1 h).1
      · rwa [erase_insert (hB.1 hR).1]
    · rw [erase_eq_of_notMem hi, hiff hi]
      refine ⟨Or.inl, ?_⟩
      rintro (h | ⟨R, -, rfl⟩)
      · exact h
      · exact absurd (mem_insert_self i R) hi
  have hcard : #(B ∪ B.image (insert i)) = 2 * #B := by
    rw [card_union_of_disjoint, card_image_of_injOn, two_mul]
    · intro S hS R hR h
      rw [← erase_insert (hB.1 hS).1, ← erase_insert (hB.1 hR).1]
      exact congrArg (·.erase i) h
    · rw [disjoint_left]
      intro S hS hS'
      obtain ⟨R, -, rfl⟩ := mem_image.1 hS'
      exact (hB.1 hS).1 (mem_insert_self i R)
  have hN : Fintype.card N = Fintype.card N - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)).symm
  rw [influence_singleton, hset, hcard, hG.banzhafValue_eq, hN, pow_succ, Nat.add_sub_cancel]
  push_cast
  field_simp
  congr!

/-! ### Monotone rules -/

/-- Replace no by yes in the vote of player `j` whenever this helps: if exactly one of the groups
`S` and `S ∪ {j}` belongs to `W`, then the new rule contains the larger one. -/
private def shift (j : N) (W : Finset (Finset N)) : Finset (Finset N) :=
  {S | (j ∈ S ∧ (S ∈ W ∨ S.erase j ∈ W)) ∨ (j ∉ S ∧ S ∈ W ∧ insert j S ∈ W)}

private theorem mem_shift {S : Finset N} : S ∈ shift j W ↔
    (j ∈ S ∧ (S ∈ W ∨ S.erase j ∈ W)) ∨ (j ∉ S ∧ S ∈ W ∧ insert j S ∈ W) := by
  simp [shift]

private theorem memberSubfamily_shift : (shift j W).memberSubfamily j =
    W.memberSubfamily j ∪ W.nonMemberSubfamily j := by
  ext S
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [mem_shift, hj]

private theorem nonMemberSubfamily_shift : (shift j W).nonMemberSubfamily j =
    W.memberSubfamily j ∩ W.nonMemberSubfamily j := by
  ext S
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [mem_shift, hj, and_comm]

private theorem card_shift : #(shift j W) = #W := by
  rw [← card_memberSubfamily_add_card_nonMemberSubfamily j (shift j W), memberSubfamily_shift,
    nonMemberSubfamily_shift, card_union_add_card_inter,
    card_memberSubfamily_add_card_nonMemberSubfamily]

omit [Fintype N] in
private theorem sum_card_eq (j : N) (W : Finset (Finset N)) : ∑ S ∈ W, #S =
    ∑ S ∈ W.memberSubfamily j, #S + ∑ S ∈ W.nonMemberSubfamily j, #S + #(W.memberSubfamily j) := by
  have h : ∑ S ∈ W with j ∈ S, #S = ∑ S ∈ W.memberSubfamily j, (#S + 1) := by
    rw [memberSubfamily, sum_image fun S hS S' hS' h => by
      rw [← insert_erase (mem_filter.1 hS).2, ← insert_erase (mem_filter.1 hS').2, h]]
    exact sum_congr rfl fun S hS => (card_erase_add_one (mem_filter.1 hS).2).symm
  rw [← sum_filter_add_sum_filter_not W (j ∈ ·), h, sum_add_distrib, nonMemberSubfamily,
    card_eq_sum_ones]
  ring

/-- The change makes the groups larger. -/
private theorem sum_card_lt {S : Finset N} (hS : S ∈ W) (hj : j ∉ S) (hS' : insert j S ∉ W) :
    ∑ S ∈ W, #S < ∑ S ∈ shift j W, #S := by
  rw [sum_card_eq j, sum_card_eq j (shift j W), memberSubfamily_shift, nonMemberSubfamily_shift,
    sum_union_inter]
  refine Nat.add_lt_add_left (card_lt_card ⟨subset_union_left, fun h => hS' ?_⟩) _
  exact (mem_memberSubfamily.1 (h (mem_union_right _ (mem_nonMemberSubfamily.2 ⟨hS, hj⟩)))).1

omit [Fintype N] in
private theorem erase_sdiff_eq {R S : Finset N} (h : R \ T = S \ T) (k : N) :
    R.erase k \ T = S.erase k \ T := by
  rw [erase_sdiff_comm, erase_sdiff_comm, h]

omit [Fintype N] in
private theorem insert_sdiff_eq {R S : Finset N} (h : R \ T = S \ T) (k : N) :
    insert k R \ T = insert k S \ T := by
  by_cases hk : k ∈ T
  · rw [insert_sdiff_of_mem _ hk, insert_sdiff_of_mem _ hk, h]
  · rw [insert_sdiff_of_notMem _ hk, insert_sdiff_of_notMem _ hk, h]

omit [Fintype N] in
private theorem mem_iff_of_sdiff_eq {R S : Finset N} (h : R \ T = S \ T) (hj : j ∉ T) :
    j ∈ R ↔ j ∈ S := by
  have := congrArg (j ∈ ·) h
  simpa [hj] using this

/-- After the change, no group reaches yes more often. -/
private theorem card_reachable_shift_le : #(reachable (shift j W) T) ≤ #(reachable W T) := by
  by_cases hj : j ∈ T
  · refine card_le_card fun S hS => ?_
    obtain ⟨R, hR, h⟩ := mem_reachable.1 hS
    rcases mem_shift.1 hR with ⟨-, hR | hR⟩ | ⟨-, hR, -⟩
    · exact mem_reachable.2 ⟨R, hR, h⟩
    · refine mem_reachable.2 ⟨_, hR, ?_⟩
      rw [← h, erase_sdiff_comm, erase_eq_of_notMem (by simp [hj])]
    · exact mem_reachable.2 ⟨R, hR, h⟩
  · rw [← card_shift (j := j) (W := reachable W T)]
    refine card_le_card fun S hS => mem_shift.2 ?_
    obtain ⟨R, hR, h⟩ := mem_reachable.1 hS
    have hjR := mem_iff_of_sdiff_eq h hj
    rcases mem_shift.1 hR with ⟨hjS, hR | hR⟩ | ⟨hjS, hR, hR'⟩
    · exact Or.inl ⟨hjR.1 hjS, Or.inl (mem_reachable.2 ⟨R, hR, h⟩)⟩
    · exact Or.inl ⟨hjR.1 hjS, Or.inr (mem_reachable.2 ⟨_, hR, erase_sdiff_eq h j⟩)⟩
    · exact Or.inr ⟨fun h => hjS (hjR.2 h), mem_reachable.2 ⟨R, hR, h⟩,
        mem_reachable.2 ⟨_, hR', insert_sdiff_eq h j⟩⟩

/-- After the change, no group reaches no more often. -/
private theorem card_reachable_compl_shift_le :
    #(reachable (shift j W)ᶜ T) ≤ #(reachable Wᶜ T) := by
  -- Compare the groups for which the answer is yes for all votes of `T`.
  have hmem {W : Finset (Finset N)} {S : Finset N} :
      S ∈ (reachable Wᶜ T)ᶜ ↔ ∀ R, R \ T = S \ T → R ∈ W := by
    simp only [mem_compl, mem_reachable, not_exists, not_and]
    exact ⟨fun h R hR => by_contra fun h' => h R h' hR, fun h R h' hR => h' (h R hR)⟩
  suffices h : #(reachable Wᶜ T)ᶜ ≤ #(reachable (shift j W)ᶜ T)ᶜ by
    have h₁ := card_add_card_compl (reachable Wᶜ T)
    have h₂ := card_add_card_compl (reachable (shift j W)ᶜ T)
    omega
  by_cases hj : j ∈ T
  · refine card_le_card fun S hS => hmem.2 fun R hR => mem_shift.2 ?_
    have hS := hmem.1 hS
    by_cases hjR : j ∈ R
    · exact Or.inl ⟨hjR, Or.inl (hS R hR)⟩
    · refine Or.inr ⟨hjR, hS R hR, hS _ ?_⟩
      rw [insert_sdiff_of_mem _ hj, hR]
  · rw [← card_shift (j := j) (W := (reachable Wᶜ T)ᶜ)]
    refine card_le_card fun S hS => hmem.2 fun R hR => mem_shift.2 ?_
    have hjR := mem_iff_of_sdiff_eq hR hj
    rcases mem_shift.1 hS with ⟨hjS, hS | hS⟩ | ⟨hjS, hS, hS'⟩
    · exact Or.inl ⟨hjR.2 hjS, Or.inl (hmem.1 hS R hR)⟩
    · exact Or.inl ⟨hjR.2 hjS, Or.inr (hmem.1 hS _ (erase_sdiff_eq hR j))⟩
    · exact Or.inr ⟨fun h => hjS (hjR.1 h), hmem.1 hS R hR,
        hmem.1 hS' _ (insert_sdiff_eq hR j)⟩

/-- **Monotone rules are enough.** For each rule, there is a monotone rule with the same probability
of yes such that no group has more influence, in both directions.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Proposition 4.1 (Ben-Or and
Linial). -/
theorem exists_isUpperSet_influence_le (W : Finset (Finset N)) :
    ∃ W' : Finset (Finset N), IsUpperSet (W' : Set (Finset N)) ∧ #W' = #W ∧
      ∀ T, influenceToYes W' T ≤ influenceToYes W T ∧ influenceToNo W' T ≤ influenceToNo W T ∧
        influence W' T ≤ influence W T := by
  -- Among all rules with these bounds, take one with the largest groups.
  let P (V : Finset (Finset N)) : Prop := #V = #W ∧ ∀ T, #(reachable V T) ≤ #(reachable W T) ∧
    #(reachable Vᶜ T) ≤ #(reachable Wᶜ T)
  classical
  obtain ⟨V, hV, hmax⟩ := exists_max_image ({V | P V} : Finset (Finset (Finset N)))
    (fun V => ∑ S ∈ V, #S) ⟨W, by simp [P]⟩
  obtain ⟨hcard, hV⟩ : P V := (mem_filter.1 hV).2
  have hyes (T : Finset N) : influenceToYes V T ≤ influenceToYes W T := by
    rw [influenceToYes, influenceToYes, hcard]
    have := (hV T).1
    gcongr
  have hno (T : Finset N) : influenceToNo V T ≤ influenceToNo W T := by
    have h₁ : #Vᶜ = #Wᶜ := by rw [card_compl, card_compl, hcard]
    rw [influenceToNo, influenceToNo, influenceToYes, influenceToYes, h₁]
    have := (hV T).2
    gcongr
  refine ⟨V, ?_, hcard, fun T => ⟨hyes T, hno T, ?_⟩⟩
  · have hinsert {S : Finset N} (hS : S ∈ V) (j : N) : insert j S ∈ V := by
      by_contra h
      have hj : j ∉ S := fun hj => h (by rwa [insert_eq_of_mem hj])
      refine (sum_card_lt hS hj h).not_ge (hmax _ (mem_filter.2 ⟨mem_univ _, ?_⟩))
      exact ⟨card_shift.trans hcard, fun T => ⟨card_reachable_shift_le.trans (hV T).1,
        card_reachable_compl_shift_le.trans (hV T).2⟩⟩
    intro S S' hSS' hS
    have hunion (U : Finset N) : U ∪ S ∈ V := by
      induction U using Finset.induction_on with
      | empty => simpa using hS
      | insert j U _ ih =>
        rw [insert_union]
        exact hinsert ih j
    have h := hunion S'
    rwa [union_eq_left.2 hSS'] at h
  · rw [influence_eq_add, influence_eq_add]
    exact add_le_add (hyes T) (hno T)

end

end GameTheoryLib.Coalitional
