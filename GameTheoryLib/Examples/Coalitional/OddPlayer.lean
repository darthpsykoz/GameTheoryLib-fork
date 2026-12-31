module

public import GameTheoryLib.Coalitional.LargeMarket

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

Now let the cost `ε` be for a whole coalition, not for each member. Then the odd player stays
important: the `ε`-core is empty for `ε < 1 / 3`, for any odd number of three or more players. The
game also comes from a market with one good and a continuous utility (`technology_kinkedMarket`).
The utility has kinks. For smooth utilities, this cannot happen, see `StrongEpsilonCore`.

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

/-- **One odd player, with a cost for each coalition.** Now a coalition does not object if it can
gain at most `ε` in total. For an odd number `k = 2 * m + 3` of players, this `ε`-core is not empty
if and only if `ε` is at least `(k - 1) / (2 * k)`. So the odd player stays important in a large
group. -/
theorem epsilonCore_nonempty_iff (m : ℕ) {ε : ℝ} :
    ((pairs.replica (2 * m + 3)).epsilonCore ε).Nonempty ↔ (m + 1) / (2 * m + 3 : ℝ) ≤ ε := by
  have hcard : #(univ : Finset (Unit × Fin (2 * m + 3))) = 2 * m + 3 := by simp
  have hk : (0 : ℝ) < 2 * m + 3 := by positivity
  have huniv : (pairs.replica (2 * m + 3)).worth univ = m + 1 := by
    rw [worth_replica, hcard, show (2 * m + 3) / 2 = m + 1 by omega]
    push_cast
    rfl
  constructor
  · rintro ⟨x, hx, hxS⟩
    -- The others can work without player `i`, so this player gets at most `ε`.
    have h (i : Unit × Fin (2 * m + 3)) : x i ≤ ε := by
      have h₂ : #(univ.erase i) = 2 * m + 2 := by rw [card_erase_of_mem (mem_univ i), hcard]; rfl
      have h₁ := hxS (univ.erase i) (card_pos.1 (by omega)) (erase_ne_self.2 (mem_univ i))
      rw [worth_replica, h₂, show (2 * m + 2) / 2 = m + 1 by omega] at h₁
      have h₃ := add_sum_erase univ x (mem_univ i)
      push_cast at h₁
      linarith
    have h₁ := sum_le_card_nsmul univ x _ fun i _ => h i
    rw [hx, huniv, hcard, nsmul_eq_mul] at h₁
    push_cast at h₁
    rw [div_le_iff₀ hk]
    linarith
  · intro hε
    refine ⟨fun _ => (m + 1) / (2 * m + 3), ?_, fun S _ hS => ?_⟩
    · rw [sum_const, hcard, huniv, nsmul_eq_mul]
      push_cast
      field_simp
    · rw [worth_replica, sum_const, nsmul_eq_mul]
      have h₁ : ((#S / 2 : ℕ) : ℝ) ≤ #S / 2 := Nat.cast_div_le
      have h₂ : (#S : ℝ) ≤ 2 * m + 2 := by
        have := card_lt_card (S.ssubset_univ_iff.2 hS)
        rw [hcard] at this
        exact_mod_cast (by omega : #S ≤ 2 * m + 2)
      have h₃ : (#S : ℝ) / 2 - #S * ((m + 1) / (2 * m + 3)) = #S / (2 * (2 * m + 3)) := by
        field_simp
        ring
      have h₄ : (#S : ℝ) / (2 * (2 * m + 3)) ≤ (m + 1) / (2 * m + 3) := by
        rw [div_le_div_iff₀ (by positivity) hk]
        nlinarith
      linarith

/-- A market for one good. Each player owns one unit. The first unit is worth nothing, the second
unit is worth one unit of money, and more units are worth nothing. The utility is continuous, but it
has kinks. -/
@[expose] noncomputable def kinkedMarket : LargeMarket Unit Unit where
  endowment _ _ := 1
  endowment_nonneg _ _ := zero_le_one
  utility _ x := min (max (x () - 1) 0) 1

/-- In the market with the kinked utility, each pair of players makes one unit of money. -/
theorem technology_kinkedMarket : kinkedMarket.technology = pairs := by
  have key (n : ℕ) (ι : Type) [Fintype ι] (hι : Fintype.card ι = n) :
      kinkedMarket.groupWorth (fun _ : ι => ()) = (n / 2 : ℕ) := by
    classical
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · -- Half of the players take two units. The others share the rest.
      obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := n / 2)
        (by rw [card_univ, hι]; exact Nat.div_le_self n 2)
      let r : ℝ := (n - 2 * (n / 2 : ℕ)) / (n - (n / 2 : ℕ))
      have h₁ : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
      have h₂ : (0 : ℝ) ≤ n - (n / 2 : ℕ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hr₀ : 0 ≤ r := div_nonneg (by linarith) h₂
      have hr₁ : r ≤ 1 := div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg (n / 2) :
        (0 : ℝ) ≤ (n / 2 : ℕ))]) h₂
      have hr : (n - (n / 2 : ℕ)) * r = n - 2 * (n / 2 : ℕ) := by
        rcases h₂.eq_or_lt with h | h
        · rw [← h]
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        · exact mul_div_cancel₀ _ h.ne'
      have hsum (a b : ℝ) : ∑ i : ι, (if i ∈ B then a else b) =
          (n / 2 : ℕ) * a + (n - (n / 2 : ℕ)) * b := by
        have hB' : (#Bᶜ : ℝ) = n - (n / 2 : ℕ) := by
          rw [card_compl, hι, hB, Nat.cast_sub (Nat.div_le_self n 2)]
        rw [← sum_add_sum_compl B, sum_congr rfl fun i hi => ite_eq_left hi,
          sum_congr rfl fun i hi => ite_eq_right (mem_compl.1 hi), sum_const, sum_const,
          nsmul_eq_mul, nsmul_eq_mul, hB, hB']
      refine ⟨fun i _ => if i ∈ B then 2 else r, ⟨fun i _ => ?_, ?_⟩, ?_⟩
      · dsimp only
        split_ifs
        · exact zero_le_two
        · exact hr₀
      · funext l
        rw [Finset.sum_apply, Finset.sum_apply, hsum, hr]
        simp only [kinkedMarket, sum_const, card_univ, hι, nsmul_eq_mul, mul_one]
        ring
      · have h₃ (i : ι) : kinkedMarket.utility () (fun _ => if i ∈ B then 2 else r) =
            if i ∈ B then 1 else 0 := by
          simp only [kinkedMarket]
          split_ifs
          · norm_num
          · rw [max_eq_right (by linarith), min_eq_left zero_le_one]
        simp only [h₃, hsum]
        ring
    · rintro _ ⟨x, ⟨hx₀, hx⟩, rfl⟩
      -- Only the players with more than one unit make money.
      let A : Finset ι := {i | 1 < x i ()}
      have hxn : ∑ i, x i () = n := by
        have := congrFun hx ()
        simpa [Finset.sum_apply, kinkedMarket, hι] using this
      have h₁ : ∑ i, kinkedMarket.utility () (x i) = ∑ i ∈ A, kinkedMarket.utility () (x i) := by
        refine (sum_subset (subset_univ A) fun i _ hi => ?_).symm
        have : x i () ≤ 1 := by simpa [A] using hi
        simp only [kinkedMarket]
        rw [max_eq_right (by linarith), min_eq_left zero_le_one]
      have h₂ : ∑ i ∈ A, kinkedMarket.utility () (x i) ≤ #A := by
        refine (sum_le_card_nsmul A _ 1 fun i _ => min_le_right _ _).trans_eq ?_
        rw [nsmul_eq_mul, mul_one]
      have h₃ : ∑ i ∈ A, kinkedMarket.utility () (x i) ≤ n - #A := by
        have h₄ : ∑ i ∈ A, kinkedMarket.utility () (x i) ≤ ∑ i ∈ A, (x i () - 1) := by
          refine sum_le_sum fun i hi => (min_le_left _ _).trans_eq (max_eq_left ?_)
          have : 1 < x i () := by simpa [A] using hi
          linarith
        have h₅ : ∑ i ∈ A, x i () ≤ ∑ i, x i () :=
          sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => hx₀ i ()
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h₄
        linarith
      dsimp only
      rw [h₁]
      rcases le_or_gt #A (n / 2) with h | h
      · exact h₂.trans (by exact_mod_cast h)
      · have : (n : ℝ) ≤ (n / 2 : ℕ) + #A := by exact_mod_cast (by omega : n ≤ n / 2 + #A)
        linarith
  have hworth (s : Unit → ℕ) : kinkedMarket.technology.worth s = pairs.worth s :=
    key (s ()) (Σ t, Fin (s t)) (by simp)
  cases h : kinkedMarket.technology
  cases h' : pairs
  simp only [Technology.mk.injEq]
  funext s
  simpa [h, h'] using hworth s

/-- **Kinks matter.** In the market with the kinked utility, the `ε`-core is empty for each odd
number of three or more players and each `ε < 1 / 3`. So the utility must be smooth in
`LargeMarket.exists_mem_epsilonCore_of_concaveOn`. -/
theorem epsilonCore_kinkedMarket_eq_empty (m : ℕ) {ε : ℝ} (hε : ε < 1 / 3) :
    (kinkedMarket.technology.replica (2 * m + 3)).epsilonCore ε = ∅ := by
  rw [technology_kinkedMarket, ← Set.not_nonempty_iff_eq_empty, epsilonCore_nonempty_iff, not_le]
  refine hε.trans_le ?_
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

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
