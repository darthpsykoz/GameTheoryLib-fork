module

public import GameTheoryLib.Coalitional.FixedPayoffs
public import GameTheoryLib.Coalitional.SingleMoves

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Partners who never settle

Two examples with three players in which each pair is attractive.

In the first one, the payoffs are fixed. Player `0` likes the pair with `2` best, player `1` the
pair with `0`, and player `2` the pair with `1`. Two players always agree about two coalitions to
which both belong (`lt_iff_lt`). But there is no stable partition (`not_isStablePartition`). So this
kind of agreement is not enough for a stable partition. The players need one ranking of all
coalitions, as in `IsCommonRanking`.

In the second one, each pair shares `4`, a single player gets `1`, and all three together get
nothing. Then no coalition structure is individually stable (`not_isIndividuallyStable`): a single
player always finds somebody who gains from a new pair. If players need the consent of their old
partners, then a pair and a single player are stable for all ways to share
(`isContractuallyStable`).

Reference: Greenberg, *Coalition Structures*, in: *Handbook of Game Theory* 2 (1994), ch. 37, §5
for the second example. The first one is our own.
-/

namespace GameTheoryLib.Examples.RestlessPartners

public section

open Finset CoalitionalGame

/-- If not all players work together, then one of them is alone. -/
private theorem exists_alone (P : Finpartition (univ : Finset (Fin 3))) :
    univ ∈ P.parts ∨ ∃ k, {k} ∈ P.parts ∧
      ({k + 1} ∈ P.parts ∨ {k + 1, k + 2} ∈ P.parts) := by
  have hmem (i : Fin 3) := P.part_mem.2 (mem_univ i)
  have hself (i : Fin 3) := P.mem_part (mem_univ i)
  have hcases : ∀ k : Fin 3, ∀ A : Finset (Fin 3), k ∈ A →
      A = univ ∨ A = {k} ∨ A = {k, k + 1} ∨ A = {k, k + 2} := by decide
  have hnot {i j : Fin 3} (h : i ∉ P.part j) : j ∉ P.part i := fun h' =>
    h (P.eq_of_mem_parts (hmem j) (hmem i) (hself j) h' ▸ hself i)
  have halone : ∀ k : Fin 3, ∀ A : Finset (Fin 3), k ∈ A → k + 1 ∉ A → k + 2 ∉ A → A = {k} := by
    decide
  have hpair : ∀ k : Fin 3, ∀ A : Finset (Fin 3), k + 1 ∈ A → k ∉ A →
      A = {k + 1} ∨ A = {k + 1, k + 2} := by decide
  have hfin (k : Fin 3) (hk : P.part k = {k}) : ∃ k, {k} ∈ P.parts ∧
      ({k + 1} ∈ P.parts ∨ {k + 1, k + 2} ∈ P.parts) := by
    refine ⟨k, hk ▸ hmem k, ?_⟩
    rcases hpair k _ (hself (k + 1)) (hnot (by simp [hk])) with h | h
    exacts [Or.inl (h ▸ hmem (k + 1)), Or.inr (h ▸ hmem (k + 1))]
  rcases hcases 0 _ (hself 0) with h | h | h | h
  · exact Or.inl (by simpa only [h] using hmem 0)
  · exact Or.inr (hfin 0 h)
  · have h' : P.part 1 = {0, 1} := (P.part_eq_of_mem (hmem 0) (by simp [h])).trans h
    exact Or.inr (hfin 2 (halone 2 _ (hself 2) (hnot (i := 2) (j := 0) (by simp [h]))
      (hnot (i := 2) (j := 1) (by simp [h']))))
  · have h' : P.part 2 = {0, 2} := (P.part_eq_of_mem (hmem 0) (by simp [h])).trans h
    exact Or.inr (hfin 1 (halone 1 _ (hself 1) (hnot (i := 1) (j := 2) (by simp [h']))
      (hnot (i := 1) (j := 0) (by simp [h]))))

/-! ### Fixed payoffs -/

/-- Each player likes one pair best, then the other pair. All other coalitions are worth nothing. -/
@[expose] def payoff (S : Finset (Fin 3)) (i : Fin 3) : ℕ :=
  if S = {i, i + 2} then 2 else if S = {i, i + 1} then 1 else 0

/-- Two members of two coalitions always agree which one is better. -/
theorem lt_iff_lt : ∀ S T : Finset (Fin 3), ∀ i ∈ S ∩ T, ∀ j ∈ S ∩ T,
    payoff T i < payoff S i ↔ payoff T j < payoff S j := by
  decide

/-- There is no stable partition. -/
theorem not_isStablePartition (P : Finpartition (univ : Finset (Fin 3))) :
    ¬ IsStablePartition payoff P := by
  intro h
  have hpart {i : Fin 3} {B : Finset (Fin 3)} (hB : B ∈ P.parts) (hi : i ∈ B) : P.part i = B :=
    P.part_eq_of_mem hB hi
  rcases exists_alone P with hN | ⟨k, hk, hk'⟩
  · obtain ⟨i, hi, hle⟩ := h {0, 1} (by simp)
    rw [hpart hN (mem_univ i)] at hle
    revert i
    decide
  · -- The player who is alone wins the next player.
    obtain ⟨i, hi, hle⟩ := h {k, k + 1} (by simp)
    rcases mem_insert.1 hi with rfl | hi
    · rw [hpart hk (mem_singleton_self _)] at hle
      clear hk hk' hi
      revert i
      decide
    · rw [mem_singleton] at hi
      subst hi
      rcases hk' with hk' | hk' <;> rw [hpart hk' (by simp)] at hle <;> clear hk hk' <;>
        revert k <;> decide

/-! ### Shared payoffs -/

/-- A pair shares `4`, a single player gets `1`, and three players together get nothing. -/
@[expose] noncomputable def game : CoalitionalGame (Fin 3) ℝ where
  worth S := if #S = 1 then 1 else if #S = 2 then 4 else 0
  worth_empty := by simp

/-- No coalition structure is individually stable. -/
theorem not_isIndividuallyStable (P : Finpartition (univ : Finset (Fin 3))) (x : Fin 3 → ℝ) :
    ¬ game.IsIndividuallyStable P x := by
  rintro ⟨⟨hx, h₁⟩, h₂⟩
  have h₁ (i : Fin 3) : 1 ≤ x i := by simpa [game] using h₁ i
  by_cases hN : univ ∈ P.parts
  · have h := hx univ hN
    simp [game, Fin.sum_univ_three] at h
    linarith [h₁ 0, h₁ 1, h₁ 2]
  -- Some player `k` is alone. So everybody else needs at least `3`.
  obtain ⟨k, hkP, hk'⟩ := (exists_alone P).resolve_left hN
  have hxk : x k = 1 := by simpa [game] using hx _ hkP
  have h₃ (i : Fin 3) (hi : i ≠ k) : 3 ≤ x i := by
    have h := h₂ _ hkP i (by simpa using hi)
    rw [sum_pair hi, hxk] at h
    simp [game, card_pair hi] at h
    linarith
  -- But another player gets at most `1` alone, and a pair shares only `4`.
  have hne : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by decide
  have h₄ := h₃ (k + 1) (hne k).1
  have h₅ := h₃ (k + 2) (hne k).2.1
  rcases hk' with hA | hA
  · have h := hx _ hA
    simp [game] at h
    linarith
  · have h := hx _ hA
    rw [sum_pair (hne k).2.2] at h
    simp [game, card_pair (hne k).2.2] at h
    linarith

/-- A pair and a single player are stable under contracts, for all ways to share. -/
theorem isContractuallyStable {P : Finpartition (univ : Finset (Fin 3))} (h₁ : {0, 1} ∈ P.parts)
    (h₂ : {2} ∈ P.parts) {x : Fin 3 → ℝ} (hx : x 0 + x 1 = 4) (hx' : x 2 = 1) :
    game.IsContractuallyStable P x := by
  have hparts : ∀ B ∈ P.parts, B = {0, 1} ∨ B = {2} := by
    intro B hB
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
    fin_cases i
    exacts [Or.inl (P.eq_of_mem_parts hB h₁ hi (by simp)),
      Or.inl (P.eq_of_mem_parts hB h₁ hi (by simp)), Or.inr (P.eq_of_mem_parts hB h₂ hi (by simp))]
  have hsum : ∀ B ∈ P.parts, ∑ i ∈ B, x i = game.worth B := by
    intro B hB
    rcases hparts B hB with rfl | rfl
    · rw [sum_pair (by decide), hx]
      simp [game]
    · simp [game, hx']
  refine isContractuallyStable_of_sum_eq (le_antisymm (sum_parts_le_worth_superadditiveCover P) ?_)
    hsum
  -- No structure is worth more than `5`.
  let H : CoalitionalGame (Fin 3) ℝ :=
    { worth := fun S => if #S = 0 then 0 else if #S = 1 then 1 else if #S = 2 then 4 else 5
      worth_empty := by simp }
  have hH : H.IsSuperadditive := by
    intro S T hST
    have h := card_union_of_disjoint hST
    have h' := card_le_univ (S ∪ T)
    rw [Fintype.card_fin] at h'
    simp only [H]
    split_ifs <;> first | omega | norm_num
  refine (worth_superadditiveCover_le hH (fun S => ?_) univ).trans ?_
  · simp only [game, H]
    split_ifs <;> first | omega | norm_num
  · rw [← sum_congr rfl hsum, ← sum_eq_sum_parts, Fin.sum_univ_three, hx, hx']
    norm_num [H]

end

end GameTheoryLib.Examples.RestlessPartners
