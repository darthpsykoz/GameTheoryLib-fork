module

public import GameTheoryLib.Coalitional.Technology

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The odd player

Players work in pairs, and each pair makes one unit of money. All players are of the same type. If
the number of players is odd, then one player has no partner. This player can always offer a better
deal to somebody else. So the core is empty for three or more players (`core_eq_empty`).

In a large group, one odd player is not important. For `k = 2 * m + 3` players, the weak `ε`-core is
not empty if and only if `ε ≥ 1 / (2 * k)` (`weakEpsilonCore_nonempty_iff`). In the limit, each
player gets one half (`limitWorth_eq`).

The example is our own.
-/

namespace GameTheoryLib.Examples.OddPlayer

public section

open Finset Filter Topology

/-- Each pair of players makes one unit of money. -/
@[expose] noncomputable def pairs : Technology Unit where
  worth s := (s () / 2 : ℕ)
  worth_zero := by simp

theorem isSuperadditive_pairs : pairs.IsSuperadditive := fun s s' => by
  simp only [pairs, Pi.add_apply]
  exact_mod_cast Nat.div_add_div_le_add_div

theorem isBoundedPerCapita_pairs : pairs.IsBoundedPerCapita :=
  ⟨1, fun k => by simpa [pairs] using (Nat.cast_le (α := ℝ)).2 (Nat.div_le_self k 2)⟩

/-- The worth of a coalition depends on the number of its members. -/
theorem worth_replica {k : ℕ} (S : Finset (Unit × Fin k)) :
    (pairs.replica k).worth S = (#S / 2 : ℕ) := by
  simp [Technology.replica, pairs]

/-- **One odd player.** For an odd number `k ≥ 3` of players, the weak `ε`-core is not empty if and
only if `ε` is at least `1 / (2 * k)`. -/
theorem weakEpsilonCore_nonempty_iff (m : ℕ) {ε : ℝ} :
    ((pairs.replica (2 * m + 3)).weakEpsilonCore ε).Nonempty ↔ 1 / (2 * (2 * m + 3 : ℝ)) ≤ ε := by
  have hcard : #(univ : Finset (Unit × Fin (2 * m + 3))) = 2 * m + 3 := by simp
  have hk : (0 : ℝ) < 2 * m + 3 := by positivity
  have huniv : (pairs.replica (2 * m + 3)).worth univ = m + 1 := by
    rw [worth_replica, hcard, show (2 * m + 3) / 2 = m + 1 by omega]
    push_cast
    rfl
  constructor
  · rintro ⟨x, hx, hxS⟩
    -- The others can work without player `i`, so this player gets almost nothing.
    have h (i : Unit × Fin (2 * m + 3)) : x i ≤ (2 * m + 2) * ε := by
      have h₁ := hxS (univ.erase i)
      have h₂ : #(univ.erase i) = 2 * m + 2 := by rw [card_erase_of_mem (mem_univ i), hcard]; rfl
      rw [worth_replica, h₂, show (2 * m + 2) / 2 = m + 1 by omega] at h₁
      have h₃ := add_sum_erase univ x (mem_univ i)
      push_cast at h₁
      linarith
    have h₁ := sum_le_card_nsmul univ x _ fun i _ => h i
    rw [hx, huniv, hcard, nsmul_eq_mul] at h₁
    push_cast at h₁
    have h₂ : (0 : ℝ) < m + 1 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have h₃ : (m + 1 : ℝ) * 1 ≤ (m + 1) * (ε * (2 * (2 * m + 3))) := by linarith
    exact le_of_mul_le_mul_left h₃ h₂
  · intro hε
    refine ⟨fun _ => (m + 1) / (2 * m + 3), ?_, fun S => ?_⟩
    · rw [sum_const, hcard, huniv, nsmul_eq_mul]
      push_cast
      field_simp
    · rw [worth_replica, sum_const, nsmul_eq_mul]
      have h₁ : ((#S / 2 : ℕ) : ℝ) ≤ #S / 2 := Nat.cast_div_le
      have h₂ : (1 : ℝ) / 2 ≤ (m + 1) / (2 * m + 3) + ε := by
        have : (m + 1 : ℝ) / (2 * m + 3) + 1 / (2 * (2 * m + 3)) = 1 / 2 := by
          field_simp
          ring
        linarith
      have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) #S)
      linarith

/-- For an odd number of three or more players, the core is empty. -/
theorem core_eq_empty (m : ℕ) : (pairs.replica (2 * m + 3)).core = ∅ := by
  rw [← CoalitionalGame.weakEpsilonCore_zero, ← Set.not_nonempty_iff_eq_empty,
    weakEpsilonCore_nonempty_iff, not_le]
  positivity

/-- In a large group, one half of a unit is made for each player. -/
theorem limitWorth_eq : pairs.limitWorth = 1 / 2 := by
  refine IsLUB.csSup_eq ⟨?_, fun c hc => ?_⟩ ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h : ((k / 2 : ℕ) : ℝ) ≤ k / 2 := Nat.cast_div_le
    simp only [pairs]
    rw [div_le_iff₀ hk']
    linarith
  · have := hc ⟨2, Set.mem_Ici.2 one_le_two, rfl⟩
    simpa [pairs] using this

end

end GameTheoryLib.Examples.OddPlayer
