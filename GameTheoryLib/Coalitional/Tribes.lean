module

public import GameTheoryLib.Coalitional.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Preimage

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tribes: a rule without influential players

The players belong to `m` tribes with `b` members each. The answer is yes if all members of some
tribe vote yes. This is the rule `tribes`. Ben-Or and Linial used it to show that all influences can
be of the order `log n / n`. By the theorem of Kahn, Kalai and Linial, they cannot all be smaller;
see `GameTheoryLib.Coalitional.InfluenceLogBound`.

- `card_tribes`: the probability of no is `(1 - 1 / 2 ^ b) ^ m`.
- `influence_tribes_singleton`: the exact influence of each player.
- `influence_tribes_eq_one`: a group has the influence one if it contains a whole tribe and at least
  one member of each tribe.
- `influence_addDummies`: players without a vote do not change the influences of the others.
- `exists_influence_le_log_div`: for each number `n ≥ 2` of players, there is a rule for which the
  probability of yes is between `1 / 2` and `3 / 4`, and each player has at most the influence
  `12 * log n / n`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, §4.1, Example 4.3, page 1375. The source gives the orders of these numbers. The exact
formulas, the constants and the proofs are our own.
-/

namespace GameTheoryLib.Coalitional

public section

open Finset

section Tribes

variable {M B : Type*} [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]

/-- **The rule of the tribes.** The player `(j, k)` is the member `k` of the tribe `j`. The answer
is yes if some tribe votes yes without exception.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Example 4.3. -/
@[expose] def tribes (M B : Type*) [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B] :
    Finset (Finset (M × B)) :=
  {S | ∃ j, ∀ k, (j, k) ∈ S}

/-- The members of the tribe `j` that vote yes. -/
@[expose] def blockVotes (S : Finset (M × B)) (j : M) : Finset B := {k | (j, k) ∈ S}

omit [Fintype M] in
/-- A member belongs to the yes-voters of the tribe if the pair votes yes. -/
theorem mem_blockVotes {S : Finset (M × B)} {j : M} {k : B} : k ∈ blockVotes S j ↔ (j, k) ∈ S := by
  simp [blockVotes]

private theorem mem_tribes {S : Finset (M × B)} : S ∈ tribes M B ↔ ∃ j, blockVotes S j = univ := by
  simp [tribes, eq_univ_iff_forall, mem_blockVotes]

/-- The tribes vote independently. So the number of votes with one condition for each tribe is a
product. -/
theorem card_forall_blockVotes (F : M → Finset (Finset B)) :
    #({S | ∀ j, blockVotes S j ∈ F j} : Finset (Finset (M × B))) = ∏ j, #(F j) := by
  rw [← Fintype.card_piFinset]
  refine card_nbij' blockVotes (fun g => ({p | p.2 ∈ g p.1} : Finset (M × B))) (fun S hS => ?_)
    (fun g hg => ?_) (fun S _ => ?_) fun g _ => ?_
  · simpa using hS
  · have h (j : M) : blockVotes ({p | p.2 ∈ g p.1} : Finset (M × B)) j = g j := by
      ext k
      simp [mem_blockVotes]
    simpa [h] using hg
  · ext ⟨j, k⟩
    simp [mem_blockVotes]
  · funext j
    ext k
    simp [mem_blockVotes]

/-- There are `(2 ^ b - 1) ^ m` votes for which no tribe is unanimous. So the probability of no is
`(1 - 1 / 2 ^ b) ^ m`. -/
theorem card_tribes : (#(tribes M B) : ℝ) / 2 ^ Fintype.card (M × B) =
    1 - (1 - 1 / 2 ^ Fintype.card B) ^ Fintype.card M := by
  have h₁ : (tribes M B)ᶜ =
      ({S | ∀ j, blockVotes S j ∈ (univ.erase univ : Finset (Finset B))} :
        Finset (Finset (M × B))) := by
    ext S
    simp [mem_tribes]
  have h₂ : #(tribes M B)ᶜ = (2 ^ Fintype.card B - 1) ^ Fintype.card M := by
    rw [h₁, card_forall_blockVotes, prod_const, card_erase_of_mem (mem_univ _), card_univ,
      card_univ, Fintype.card_finset]
  have h₃ := card_add_card_compl (tribes M B)
  rw [Fintype.card_finset, h₂] at h₃
  have h₄ : (#(tribes M B) : ℝ) + (2 ^ Fintype.card B - 1) ^ Fintype.card M =
      2 ^ Fintype.card (M × B) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_sub Nat.one_le_two_pow]
    exact_mod_cast h₃
  have h₅ : (2 : ℝ) ^ Fintype.card (M × B) = (2 ^ Fintype.card B) ^ Fintype.card M := by
    rw [Fintype.card_prod, mul_comm, pow_mul]
  have h₆ : (1 - 1 / 2 ^ Fintype.card B : ℝ) = (2 ^ Fintype.card B - 1) / 2 ^ Fintype.card B := by
    field_simp
  rw [h₆, div_pow, ← h₅, eq_sub_iff_add_eq, ← add_div, h₄, div_self (by positivity)]

/-- **The influence in a tribe.** A player decides if all others in the tribe vote yes, and no other
tribe is unanimous.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Example 4.3. -/
theorem influence_tribes_singleton (i : M × B) : influence (tribes M B) {i} =
    2 / 2 ^ Fintype.card B * (1 - 1 / 2 ^ Fintype.card B) ^ (Fintype.card M - 1) := by
  obtain ⟨j₀, k₀⟩ := i
  let F : M → Finset (Finset B) := fun j =>
    if j = j₀ then {univ, univ.erase k₀} else univ.erase univ
  have hset : ({S | ¬(S.erase (j₀, k₀) ∈ tribes M B ↔ insert (j₀, k₀) S ∈ tribes M B)} :
      Finset (Finset (M × B))) = ({S | ∀ j, blockVotes S j ∈ F j} : Finset (Finset (M × B))) := by
    ext S
    have h₁ : blockVotes (S.erase (j₀, k₀)) j₀ ≠ univ := fun h => by
      have := mem_blockVotes.1 (h ▸ mem_univ k₀)
      simp at this
    have h₂ : blockVotes (insert (j₀, k₀) S) j₀ = insert k₀ (blockVotes S j₀) := by
      ext k
      simp [mem_blockVotes]
    have h₃ {j : M} (hj : j ≠ j₀) : blockVotes (S.erase (j₀, k₀)) j = blockVotes S j := by
      ext k
      simp [mem_blockVotes, hj]
    have h₄ {j : M} (hj : j ≠ j₀) : blockVotes (insert (j₀, k₀) S) j = blockVotes S j := by
      ext k
      simp [mem_blockVotes, hj]
    have h₅ : insert k₀ (blockVotes S j₀) = univ ↔
        blockVotes S j₀ = univ ∨ blockVotes S j₀ = univ.erase k₀ := by
      constructor
      · intro h
        by_cases hk : k₀ ∈ blockVotes S j₀
        · exact Or.inl (insert_eq_of_mem hk ▸ h)
        · exact Or.inr (by rw [← h, erase_insert hk])
      · rintro (h | h) <;> simp [h]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h j
      have hno (j : M) (hj : j ≠ j₀) : blockVotes S j ≠ univ := fun hu => h
        ⟨fun _ => mem_tribes.2 ⟨j, (h₄ hj).trans hu⟩, fun _ => mem_tribes.2 ⟨j, (h₃ hj).trans hu⟩⟩
      by_cases hj : j = j₀
      · subst hj
        by_contra hF
        refine h ⟨fun h' => ?_, fun h' => ?_⟩
        · obtain ⟨l, hl⟩ := mem_tribes.1 h'
          by_cases hlj : l = j
          · exact absurd (hlj ▸ hl) h₁
          · exact absurd ((h₃ hlj).symm.trans hl) (hno l hlj)
        · obtain ⟨l, hl⟩ := mem_tribes.1 h'
          by_cases hlj : l = j
          · subst hlj
            rw [h₂, h₅] at hl
            simp [F, hl] at hF
          · exact absurd ((h₄ hlj).symm.trans hl) (hno l hlj)
      · simp [F, hj, hno j hj]
    · intro h h'
      have hj₀ := h j₀
      simp only [F, ite_true, mem_insert, mem_singleton] at hj₀
      obtain ⟨l, hl⟩ := mem_tribes.1 (h'.2 (mem_tribes.2 ⟨j₀, h₂.trans (h₅.2 hj₀)⟩))
      by_cases hlj : l = j₀
      · exact absurd (hlj ▸ hl) h₁
      · have := h l
        rw [h₃ hlj] at hl
        simp [F, hlj, hl] at this
  have hF : ∏ j, #(F j) = 2 * (2 ^ Fintype.card B - 1) ^ (Fintype.card M - 1) := by
    rw [← mul_prod_erase univ _ (mem_univ j₀)]
    have h₁ : #(F j₀) = 2 := by
      simp only [F, ite_true]
      refine card_pair fun h => ?_
      exact (erase_ne_self.2 (mem_univ k₀)) h.symm
    have h₂ : ∀ j ∈ univ.erase j₀, #(F j) = 2 ^ Fintype.card B - 1 := fun j hj => by
      simp only [F, ite_eq_right (ne_of_mem_erase hj)]
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset]
    rw [h₁, prod_congr rfl h₂, prod_const, card_erase_of_mem (mem_univ _), card_univ]
  have hM : 0 < Fintype.card M := Fintype.card_pos_iff.2 ⟨j₀⟩
  have h₅ : (2 : ℝ) ^ Fintype.card (M × B) =
      2 ^ Fintype.card B * (2 ^ Fintype.card B) ^ (Fintype.card M - 1) := by
    rw [Fintype.card_prod, mul_comm, pow_mul, ← pow_succ', Nat.sub_add_cancel hM]
  have h₆ : (1 - 1 / 2 ^ Fintype.card B : ℝ) = (2 ^ Fintype.card B - 1) / 2 ^ Fintype.card B := by
    field_simp
  rw [influence_singleton, hset, card_forall_blockVotes, hF, h₅, h₆, div_pow, div_mul_div_comm]
  push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := Fintype.card B))]
  rfl

/-- **A group with all influence.** If a group contains a whole tribe and at least one member of
each tribe, then it always decides. With `m` tribes of `b` members, `m + b - 1` players are enough.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Example 4.3. -/
theorem influence_tribes_eq_one {T : Finset (M × B)} (hall : ∃ j, ∀ k, (j, k) ∈ T)
    (hone : ∀ j, ∃ k, (j, k) ∈ T) : influence (tribes M B) T = 1 := by
  obtain ⟨j, hj⟩ := hall
  have h₁ : reachable (tribes M B) T = univ := eq_univ_of_forall fun S => by
    simp only [reachable, mem_filter, mem_univ, true_and]
    exact ⟨S ∪ T, mem_filter.2 ⟨mem_univ _, j, fun k => mem_union_right _ (hj k)⟩,
      union_sdiff_right _ _⟩
  have h₂ : reachable (tribes M B)ᶜ T = univ := eq_univ_of_forall fun S => by
    simp only [reachable, mem_filter, mem_univ, true_and]
    refine ⟨S \ T, mem_compl.2 fun h => ?_, sdiff_idem _ _⟩
    obtain ⟨l, hl⟩ := (mem_filter.1 h).2
    obtain ⟨k, hk⟩ := hone l
    exact (mem_sdiff.1 (hl k)).2 hk
  rw [influence, h₁, h₂, univ_inter, card_univ, Fintype.card_finset]
  push_cast
  exact div_self (by positivity)

end Tribes

section Dummies

variable {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']

/-- The rule for the larger set `N'` of players that only looks at the votes of the players in `N`.
-/
@[expose] noncomputable def addDummies (f : N ↪ N') (W : Finset (Finset N)) : Finset (Finset N') :=
  {S | S.preimage f f.injective.injOn ∈ W}

omit [DecidableEq N'] in
/-- All votes of the players in `N` are equally likely. -/
private theorem card_preimage_mem (f : N ↪ N') (W : Finset (Finset N)) :
    (#({S | S.preimage f f.injective.injOn ∈ W} : Finset (Finset N')) : ℝ) /
      2 ^ Fintype.card N' = #W / 2 ^ Fintype.card N := by
  classical
  have hle : Fintype.card N ≤ Fintype.card N' := Fintype.card_le_of_embedding f
  have hfib (R : Finset N) (hR : R ∈ W) :
      #{S ∈ ({S | S.preimage f f.injective.injOn ∈ W} : Finset (Finset N')) |
        S.preimage f f.injective.injOn = R} = 2 ^ (Fintype.card N' - Fintype.card N) := by
    have h₁ : {S ∈ ({S | S.preimage f f.injective.injOn ∈ W} : Finset (Finset N')) |
        S.preimage f f.injective.injOn = R} = Icc (R.map f) (R.map f ∪ (univ.map f)ᶜ) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_Icc]
      constructor
      · rintro ⟨-, rfl⟩
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
          exact mem_preimage.1 hy
        · by_cases h : ∃ y, f y = x
          · obtain ⟨y, rfl⟩ := h
            exact mem_union_left _ (mem_map_of_mem f (mem_preimage.2 hx))
          · exact mem_union_right _ (by simpa using h)
      · rintro ⟨h₁, h₂⟩
        have h₃ : S.preimage f f.injective.injOn = R := by
          ext y
          rw [mem_preimage]
          refine ⟨fun hy => ?_, fun hy => h₁ (mem_map_of_mem f hy)⟩
          simpa using h₂ hy
        exact ⟨h₃.symm ▸ hR, h₃⟩
    have h₂ : Disjoint (R.map f) (univ.map f)ᶜ :=
      disjoint_right.2 fun x hx hx' =>
        mem_compl.1 hx (map_subset_map.2 (subset_univ R) hx')
    rw [h₁, card_Icc_finset subset_union_left, card_union_of_disjoint h₂, card_compl, card_map,
      card_map, card_univ, Nat.add_sub_cancel_left]
  have hsum := card_eq_sum_card_fiberwise
    (s := ({S | S.preimage f f.injective.injOn ∈ W} : Finset (Finset N')))
    (f := fun S => S.preimage f f.injective.injOn) (t := W) fun S hS => (mem_filter.1 hS).2
  rw [hsum, sum_congr rfl hfib, sum_const, smul_eq_mul,
    div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

omit [DecidableEq N'] in
/-- Players without a vote do not change the probability of yes. -/
theorem card_addDummies (f : N ↪ N') (W : Finset (Finset N)) :
    (#(addDummies f W) : ℝ) / 2 ^ Fintype.card N' = #W / 2 ^ Fintype.card N :=
  card_preimage_mem f W

/-- **Players without a vote.** They have no influence, and they do not change the influences of the
other players. -/
theorem influence_addDummies (f : N ↪ N') (W : Finset (Finset N)) :
    (∀ i, influence (addDummies f W) {f i} = influence W {i}) ∧
      ∀ x, (∀ i, f i ≠ x) → influence (addDummies f W) {x} = 0 := by
  refine ⟨fun i => ?_, fun x hx => ?_⟩
  · rw [influence_singleton, influence_singleton, ← card_preimage_mem f]
    congr 3
    ext S
    have h₁ : (S.erase (f i)).preimage f f.injective.injOn =
        (S.preimage f f.injective.injOn).erase i := by
      ext y
      simp
    have h₂ : (insert (f i) S).preimage f f.injective.injOn =
        insert i (S.preimage f f.injective.injOn) := by
      ext y
      simp
    simp [addDummies, h₁, h₂]
  · rw [influence_singleton, filter_eq_empty_iff.2, card_empty, Nat.cast_zero, zero_div]
    intro S _
    have h₁ : (S.erase x).preimage f f.injective.injOn = S.preimage f f.injective.injOn := by
      ext y
      simp [hx y]
    have h₂ : (insert x S).preimage f f.injective.injOn = S.preimage f f.injective.injOn := by
      ext y
      simp [hx y]
    simp [addDummies, h₁, h₂]

end Dummies

/-- **The order `log n / n` is the best possible one.** For each number `n ≥ 2` of players, there is
a rule for which the probability of yes is between `1 / 2` and `3 / 4`, and each player has at most
the influence `12 * log n / n`. The rule has tribes of `b` members, where `b` is of the order
`log n`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Theorem 4.1 and Example 4.3. -/
theorem exists_influence_le_log_div {n : ℕ} (hn : 2 ≤ n) : ∃ W : Finset (Finset (Fin n)),
    1 / 2 ≤ (#W : ℝ) / 2 ^ n ∧ (#W : ℝ) / 2 ^ n ≤ 3 / 4 ∧
      ∀ i, influence W {i} ≤ 12 * Real.log n / n := by
  -- Take the largest `b` such that `2 ^ b` tribes of `b` members are possible.
  obtain ⟨b, hb, hbn, hnb⟩ : ∃ b, 1 ≤ b ∧ 2 ^ b * b ≤ n ∧ n < 2 ^ (b + 1) * (b + 1) := by
    have hex : ∃ b, n < 2 ^ (b + 1) * (b + 1) :=
      ⟨n, by nlinarith [Nat.one_le_two_pow (n := n + 1)]⟩
    classical
    have hspec := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h] at hspec
      omega
    · refine ⟨Nat.find hex, h, ?_, hspec⟩
      have := Nat.find_min hex (Nat.sub_lt h one_pos)
      rwa [Nat.sub_one_add_one h.ne', not_lt] at this
  obtain ⟨f⟩ : Nonempty (Fin (2 ^ b) × Fin b ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hbn)
  have hp := (card_addDummies f (tribes (Fin (2 ^ b)) (Fin b))).trans card_tribes
  simp only [Fintype.card_fin] at hp
  have hx : (0 : ℝ) < 1 / 2 ^ b := by positivity
  have hx₁ : (1 : ℝ) / 2 ^ b ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    exact_mod_cast Nat.le_self_pow (by omega) 2
  refine ⟨addDummies f (tribes _ _), ?_, ?_, fun i => ?_⟩
  · rw [hp]
    have h₁ : (1 - 1 / 2 ^ b : ℝ) ^ 2 ^ b ≤ Real.exp (-1) := by
      refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have h₂ : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.exp_one_gt_d9])
    linarith
  · rw [hp]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
    have h₁ := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 ^ (c + 1)) by linarith) (2 ^ c)
    have h₂ : (1 : ℝ) + (2 ^ c : ℕ) * -(1 / 2 ^ (c + 1)) = 1 / 2 := by
      push_cast
      rw [pow_succ]
      field_simp
      norm_num
    rw [h₂, ← sub_eq_add_neg] at h₁
    have h₃ : (1 - 1 / 2 ^ (c + 1) : ℝ) ^ 2 ^ (c + 1) =
        ((1 - 1 / 2 ^ (c + 1) : ℝ) ^ 2 ^ c) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [h₃]
    nlinarith
  · have hn₀ : (0 : ℝ) < n := by positivity
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    by_cases hi : ∃ y, f y = i
    · obtain ⟨y, rfl⟩ := hi
      rw [(influence_addDummies f _).1, influence_tribes_singleton]
      simp only [Fintype.card_fin]
      have h₁ : (1 - 1 / 2 ^ b : ℝ) ^ (2 ^ b - 1) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      have h₂ : (b : ℝ) * Real.log 2 ≤ Real.log n := by
        rw [← Real.log_pow]
        refine Real.log_le_log (by positivity) ?_
        exact_mod_cast (Nat.le_mul_of_pos_right _ hb).trans hbn
      have h₃ : (n : ℝ) ≤ 4 * b * 2 ^ b := by
        have h₄ : (n : ℝ) < 2 ^ (b + 1) * (b + 1) := by exact_mod_cast hnb
        have h₅ : (1 : ℝ) ≤ b := by exact_mod_cast hb
        have h₆ : (0 : ℝ) < 2 ^ b := by positivity
        rw [pow_succ] at h₄
        nlinarith
      have h₄ : 8 * (b : ℝ) ≤ 12 * Real.log n := by
        have h₅ : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        nlinarith [Real.log_two_gt_d9]
      calc 2 / 2 ^ b * (1 - 1 / 2 ^ b : ℝ) ^ (2 ^ b - 1) ≤ 2 / 2 ^ b * 1 := by gcongr
        _ ≤ 8 * b / n := by
          rw [mul_one, div_le_div_iff₀ (by positivity) hn₀]
          linarith
        _ ≤ 12 * Real.log n / n := by gcongr
    · rw [(influence_addDummies f _).2 i fun y hy => hi ⟨y, hy⟩]
      positivity

end

end GameTheoryLib.Coalitional
