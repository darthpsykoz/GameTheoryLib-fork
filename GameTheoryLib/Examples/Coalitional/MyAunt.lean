module

public import GameTheoryLib.Coalitional.Kernel
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Me and my aunt

Player 0 is strong and can make `7` with any other player. The four other players can make `7` only
if all of them work together. If all five players share the `7`, then the kernel has one element:
player 0 gets `3`, and the others get `1` each (`kernel_all`). So this is the nucleolus. If players
0 and 1 form a coalition without the others, then the kernel tells them to share equally, although
player 0 seems to be stronger (`kernel_pair`).

The second game shows that `exists_le_worth_insert_sub` is only true for the coalition of all
players. Player 0 adds nothing to any coalition, but gets `1` in the kernel for some coalition
structure (`useless_mem_kernel`).

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Example 4.15.
-/

namespace GameTheoryLib.Examples.MyAunt

open CoalitionalGame Finset

public section

/-- Player 0 with anyone else, or all others together, make `7`. -/
@[expose]
def money (S : Finset (Fin 5)) : ℕ :=
  if (0 ∈ S ∧ S ≠ {0}) ∨ S = {1, 2, 3, 4} then 7 else 0

/-- The game of player 0 and the four others. -/
@[expose]
def game : CoalitionalGame (Fin 5) ℝ where
  worth S := money S
  worth_empty := by rw [show money ∅ = 0 by decide, Nat.cast_zero]

/-- Players 0 and 1 form a coalition, and the others stay alone. -/
@[expose]
def pair : Finpartition (univ : Finset (Fin 5)) where
  parts := {{0, 1}, {2}, {3}, {4}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

private theorem worth_eq {S : Finset (Fin 5)} {n : ℕ} (h : money S = n) : game.worth S = n :=
  congrArg Nat.cast h

private theorem worth_singleton (i : Fin 5) : game.worth {i} = 0 := by
  have h : ∀ i : Fin 5, money {i} = 0 := by decide
  exact (worth_eq (h i)).trans Nat.cast_zero

theorem isZeroMonotonic : game.IsZeroMonotonic := by
  have h : ∀ S : Finset (Fin 5), ∀ i ∉ S, money S + money {i} ≤ money (insert i S) := by decide
  intro S i hi
  simp only [game]
  exact_mod_cast h S i hi

variable {x : Fin 5 → ℝ}

/-- Player 1 can only hope for the coalition without player 0. -/
private theorem surplus_one (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7) :
    game.surplus x 1 0 = x 0 := by
  have hrest : game.excess x {1, 2, 3, 4} = x 0 := by
    rw [excess, worth_eq (n := 7) (by decide)]
    rw [Fin.sum_univ_five] at hsum
    simp [sum_insert]
    linarith
  refine le_antisymm ((surplus_le_iff (by decide)).2 fun S _ h => ?_)
    (hrest ▸ excess_le_surplus (by decide) (by decide))
  by_cases hS : S = {1, 2, 3, 4}
  · rw [hS, hrest]
  · rw [excess, worth_eq (n := 0) (by simp [money, hS, h]), Nat.cast_zero]
    linarith [hx 0, sum_nonneg fun i (_ : i ∈ S) => hx i]

/-- Player 0 can hope for a coalition with the cheapest other player. -/
private theorem surplus_zero (hx : ∀ i, 0 ≤ x i) (h₇ : x 2 ≤ 7) (h₃ : x 2 ≤ x 3) (h₄ : x 2 ≤ x 4) :
    game.surplus x 0 1 = 7 - x 0 - x 2 := by
  have h₀₂ : game.excess x {0, 2} = 7 - x 0 - x 2 := by
    rw [excess, worth_eq (n := 7) (by decide), sum_pair (by decide)]
    push_cast
    ring
  refine le_antisymm ((surplus_le_iff (by decide)).2 fun S h h' => ?_)
    (h₀₂ ▸ excess_le_surplus (by decide) (by decide))
  by_cases hS : S = {0}
  · rw [hS, excess, worth_singleton, sum_singleton]
    linarith
  · have hex : ∀ S : Finset (Fin 5), 0 ∈ S → 1 ∉ S → S ≠ {0} → 2 ∈ S ∨ 3 ∈ S ∨ 4 ∈ S := by decide
    obtain ⟨j, hj, hj', hxj⟩ : ∃ j ∈ S, 0 ≠ j ∧ x 2 ≤ x j := by
      rcases hex S h h' hS with h | h | h
      exacts [⟨2, h, by decide, le_rfl⟩, ⟨3, h, by decide, h₃⟩, ⟨4, h, by decide, h₄⟩]
    have h₁ := sum_le_sum_of_subset_of_nonneg (insert_subset_iff.2 ⟨h, singleton_subset_iff.2 hj⟩)
      fun i _ _ => hx i
    rw [sum_pair hj'] at h₁
    rw [excess, worth_eq (n := 7) (by simp [money, hS, h])]
    push_cast
    linarith

/-- **The kernel for all players.** Player 0 gets three times as much as each other player. -/
theorem kernel_all : game.kernel ⊤ = {![3, 1, 1, 1, 1]} := by
  have huniv : game.worth univ = 7 := worth_eq (by decide)
  have hne : (game.kernel ⊤).Nonempty := kernel_nonempty <| by
    rw [imputationsFor_top]
    exact imputations_nonempty_iff.2 isZeroMonotonic.sum_worth_le
  refine hne.subset_singleton_iff.1 fun x hx => ?_
  have hk := isZeroMonotonic.kernel_top_eq ▸ hx
  have hi := (mem_kernel_top.1 hx).1
  have hpos (i : Fin 5) : 0 ≤ x i := worth_singleton i ▸ hi.2 i
  have hsum := hi.1.trans huniv
  -- The four other players are interchangeable.
  have hsym (i : Fin 5) (h : i ≠ 0) : x i = x 2 := by
    have h₁ : ∀ i : Fin 5, i ≠ 0 → ∀ S, i ∉ S → 2 ∉ S →
        money (insert i S) = money (insert 2 S) := by decide
    obtain ⟨B, hB, -⟩ := (⊤ : Finpartition (univ : Finset (Fin 5))).exists_mem (mem_univ 0)
    have hu := mem_singleton.1 (Finpartition.parts_top_subset _ hB)
    subst hu
    exact (le_of_mem_kernel hx hB (mem_univ _) (mem_univ _) fun S h₂ h₃ =>
      (congrArg Nat.cast (h₁ i h S h₃ h₂)).le).antisymm
      (le_of_mem_kernel hx hB (mem_univ _) (mem_univ _) fun S h₂ h₃ =>
        (congrArg Nat.cast (h₁ i h S h₂ h₃)).ge)
  have h₁ := hsym 1 (by decide)
  have h₃ := hsym 3 (by decide)
  have h₄ := hsym 4 (by decide)
  have hsum' := hsum
  rw [Fin.sum_univ_five, h₁, h₃, h₄] at hsum'
  have hs := (mem_prekernel_top.1 hk).2 0 1 (by decide)
  rw [surplus_zero hpos (by linarith [hpos 0, hpos 2]) h₃.ge h₄.ge, surplus_one hpos hsum] at hs
  have hx₂ : x 2 = 1 := by linarith
  have hx₀ : x 0 = 3 := by linarith
  funext i
  fin_cases i
  exacts [hx₀, h₁.trans hx₂, hx₂, h₃.trans hx₂, h₄.trans hx₂]

/-- The nucleolus for all players. -/
theorem nucleolus_eq : game.nucleolus = {![3, 1, 1, 1, 1]} := by
  have hne : game.nucleolus.Nonempty := (existsUnique_mem_nucleolus
    (imputations_nonempty_iff.2 isZeroMonotonic.sum_worth_le)).exists
  exact hne.subset_singleton_iff.1 (kernel_all ▸ nucleolus_subset_kernel)

/-- **The kernel for players 0 and 1.** They share equally. -/
theorem kernel_pair : game.kernel pair = {![7 / 2, 7 / 2, 0, 0, 0]} := by
  have hpair : game.worth {0, 1} = 7 := worth_eq (by decide)
  have hne : (game.kernel pair).Nonempty := by
    refine kernel_nonempty ⟨![7, 0, 0, 0, 0], fun B hB => ?_, fun i => ?_⟩
    · simp only [pair, mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · rw [hpair, sum_pair (by decide)]
        simp
      all_goals rw [worth_singleton, sum_singleton]; rfl
    · rw [worth_singleton]
      fin_cases i <;> simp
  refine hne.subset_singleton_iff.1 fun x hx => ?_
  have hpos (i : Fin 5) : 0 ≤ x i := worth_singleton i ▸ hx.1.2 i
  have h₀₁ := hx.1.1 {0, 1} (by decide)
  rw [hpair, sum_pair (by decide)] at h₀₁
  have h₂ := hx.1.1 {2} (by decide)
  have h₃ := hx.1.1 {3} (by decide)
  have h₄ := hx.1.1 {4} (by decide)
  rw [worth_singleton, sum_singleton] at h₂ h₃ h₄
  have hsum : ∑ i, x i = 7 := by
    rw [Fin.sum_univ_five]
    linarith
  have hs₀ := surplus_zero hpos (by linarith) (h₂.trans h₃.symm).le (h₂.trans h₄.symm).le
  have hs₁ := surplus_one hpos hsum
  have hk := hx.2 {0, 1} (by decide)
  have h₁ := hk 0 (by decide) 1 (by decide) (by decide)
  have h₅ := hk 1 (by decide) 0 (by decide) (by decide)
  rw [hs₀, hs₁, worth_singleton] at h₁ h₅
  have hx₀ : x 0 = 7 / 2 := by
    rcases lt_trichotomy (x 0) (7 / 2) with h | h | h
    · linarith [h₁ (by linarith)]
    · exact h
    · linarith [h₅ (by linarith)]
  funext i
  fin_cases i
  exacts [hx₀, (by linarith : x 1 = 7 / 2), h₂, h₃, h₄]

/-! ### A player who adds nothing -/

/-- Players 1 and 2 make `2`, but only `1` together with player 0. Players 3 and 4 make `3`, with
or without player 0. -/
@[expose]
def uselessMoney (S : Finset (Fin 5)) : ℕ :=
  if S = {0, 1, 2} then 1 else if S = {1, 2} then 2 else
    if S = {3, 4} ∨ S = {0, 3, 4} then 3 else 0

/-- The game in which player 0 adds nothing. -/
@[expose]
def useless : CoalitionalGame (Fin 5) ℝ where
  worth S := uselessMoney S
  worth_empty := by rw [show uselessMoney ∅ = 0 by decide, Nat.cast_zero]

/-- Players 0, 1 and 2 form a coalition, and the others stay alone. -/
@[expose]
def triple : Finpartition (univ : Finset (Fin 5)) where
  parts := {{0, 1, 2}, {3}, {4}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Player 0 never adds anything to a coalition. -/
theorem useless_worth_insert_le (S : Finset (Fin 5)) :
    useless.worth (insert 0 S) ≤ useless.worth S := by
  have h : ∀ S : Finset (Fin 5), uselessMoney (insert 0 S) ≤ uselessMoney S := by decide
  simp only [useless]
  exact_mod_cast h S

/-- Player 0 can still get everything in the kernel for a coalition structure. -/
theorem useless_mem_kernel : ![1, 0, 0, 0, 0] ∈ useless.kernel triple := by
  have hsingle (i : Fin 5) : useless.worth {i} = 0 := by
    have h : ∀ i : Fin 5, uselessMoney {i} = 0 := by decide
    exact (congrArg Nat.cast (h i)).trans Nat.cast_zero
  have hzero (i : Fin 5) (hi : i ≠ 0) : ![(1 : ℝ), 0, 0, 0, 0] i = 0 := by
    fin_cases i
    · exact absurd rfl hi
    all_goals rfl
  refine ⟨⟨fun B hB => ?_, fun i => ?_⟩, fun B hB k hk l hl hkl h => ?_⟩
  · simp only [triple, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · rw [show useless.worth {0, 1, 2} = (1 : ℕ) from congrArg Nat.cast (by decide)]
      simp [sum_insert]
    all_goals rw [hsingle, sum_singleton]; rfl
  · rw [hsingle]
    fin_cases i <;> simp
  · rw [hsingle]
    by_contra hne
    have hl₀ : l = 0 := by
      by_contra h'
      exact hne (hzero l h')
    subst hl₀
    have hk' : k = 1 ∨ k = 2 := by
      have : ∀ B ∈ triple.parts, 0 ∈ B → ∀ k ∈ B, k ≠ 0 → k = 1 ∨ k = 2 := by decide
      exact this B hB hl k hk hkl
    -- Player 0 can hope for `2` with players 3 and 4, and player 1 can hope for `2` with player 2.
    have h₁ : 2 ≤ useless.surplus ![1, 0, 0, 0, 0] 0 k := by
      have h₂ : (0 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)) := by decide
      have h₃ : k ∉ ({0, 3, 4} : Finset (Fin 5)) := by rcases hk' with rfl | rfl <;> decide
      refine le_trans (le_of_eq ?_) (excess_le_surplus h₂ h₃)
      rw [excess, show useless.worth {0, 3, 4} = (3 : ℕ) from congrArg Nat.cast (by decide)]
      simp [sum_insert]
      norm_num
    refine (h.trans_le ((surplus_le_iff hkl).2 fun S hkS h0S => ?_)).not_ge h₁
    have h₂ : ∀ S : Finset (Fin 5), 0 ∉ S → 1 ∈ S ∨ 2 ∈ S → uselessMoney S ≤ 2 := by decide
    have h₃ : useless.worth S ≤ (2 : ℕ) := Nat.cast_le.2
      (h₂ S h0S (by rcases hk' with rfl | rfl; exacts [.inl hkS, .inr hkS]))
    rw [excess, sum_eq_zero fun i hi => hzero i fun h => h0S (h ▸ hi), sub_zero]
    exact_mod_cast h₃

end

end GameTheoryLib.Examples.MyAunt
