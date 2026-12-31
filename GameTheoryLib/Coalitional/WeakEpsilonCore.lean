module

public import GameTheoryLib.Coalitional.BalancedCover
public import GameTheoryLib.Coalitional.LeastCore

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak approximate core

In the `ε`-core of `LeastCore`, a coalition does not object if it can gain at most `ε` in total. In
the *weak* `ε`-core, it does not object if it can gain at most `ε` for each of its members. This can
be seen as the cost for each member to join the coalition. If the core is empty, then the stable
worth says how much is missing. The weak `ε`-core is not empty if and only if at most `ε` is missing
for each player (`weakEpsilonCore_nonempty_iff`).
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [Fintype N]

/-- The **weak `ε`-core**: all players share their worth, and each coalition gets at least its worth
minus `ε` for each member.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equation (8.2). -/
@[expose]
def weakEpsilonCore (G : CoalitionalGame N ℝ) (ε : ℝ) : Set (N → ℝ) :=
  {x | ∑ i, x i = G.worth Finset.univ ∧
    ∀ S : Finset N, G.worth S - S.card * ε ≤ ∑ i ∈ S, x i}

variable {G : CoalitionalGame N ℝ} {ε δ : ℝ}

/-- The core is the weak `ε`-core for `ε = 0`. -/
theorem weakEpsilonCore_zero (G : CoalitionalGame N ℝ) : G.weakEpsilonCore 0 = G.core := by
  ext x
  simp [weakEpsilonCore, core]

/-- For a larger `ε`, the weak `ε`-core is larger. -/
theorem weakEpsilonCore_mono (h : ε ≤ δ) : G.weakEpsilonCore ε ⊆ G.weakEpsilonCore δ :=
  fun _ hx => ⟨hx.1, fun S => (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _).trans (hx.2 S)⟩

/-- The `ε`-core is a part of the weak `ε`-core.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equation (8.3). -/
theorem epsilonCore_subset_weakEpsilonCore (hε : 0 ≤ ε) :
    G.epsilonCore ε ⊆ G.weakEpsilonCore ε := by
  refine fun x hx => ⟨hx.1, fun S => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have h₁ : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have h₂ : ε ≤ S.card * ε := le_mul_of_one_le_left hε h₁
  rcases eq_or_ne S Finset.univ with rfl | hS'
  · rw [hx.1]
    linarith
  · linarith [hx.2 S hS hS']

/-- For `n` players, the weak `ε`-core is a part of the `n * ε`-core.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equation (8.3). -/
theorem weakEpsilonCore_subset_epsilonCore (hε : 0 ≤ ε) :
    G.weakEpsilonCore ε ⊆ G.epsilonCore (Fintype.card N * ε) := by
  refine fun x hx => ⟨hx.1, fun S _ _ => (sub_le_sub_left ?_ _).trans (hx.2 S)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_le_univ) hε

/-- **When the weak `ε`-core is not empty.** The stable worth is the largest weighted sum of worths
for balanced weights. It must not be larger than the worth of all players plus `ε` for each player.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
Remark 8.1. -/
theorem weakEpsilonCore_nonempty_iff [DecidableEq N] [Nonempty N] :
    (G.weakEpsilonCore ε).Nonempty ↔
      G.stableWorth ≤ G.worth Finset.univ + Fintype.card N * ε := by
  constructor
  · rintro ⟨x, hx, hxS⟩
    refine (stableWorth_le_sum (x := fun i => x i + ε) fun S => ?_).trans_eq ?_
    · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith [hxS S]
    · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hx, Finset.card_univ]
  · intro h
    obtain ⟨⟨y, hyS, hy⟩, -⟩ := G.isLeast_stableWorth
    have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
    -- Each player pays the same part of what is missing.
    let d : ℝ := (G.stableWorth - G.worth Finset.univ) / Fintype.card N
    have hd : d ≤ ε := by
      rw [div_le_iff₀ hn]
      linarith
    refine ⟨fun i => y i - d, ?_, fun S => ?_⟩
    · have h₁ : Fintype.card N * d = G.stableWorth - G.worth Finset.univ :=
        mul_div_cancel₀ _ hn.ne'
      simp only at hy
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, h₁, hy]
      ring
    · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h₁ : S.card * d ≤ S.card * ε := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      linarith [hyS S]

end

end GameTheoryLib.CoalitionalGame
