module

public import GameTheoryLib.Coalitional.TaxGame

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two neighbours and a park

Two neighbours have the income `1`. The first one only cares about a park. The second one
gets the utility `1` from each unit of money, and the utility `a` from each unit of the park, where
`0 ≤ a ≤ 1`. Alone, the first neighbour spends everything on the park, and the second one spends
nothing.

Together, they pay for twice as much with the same tax rate. But the core is empty if
`a < 1 / 2`, because then the second neighbour prefers to pay nothing. Otherwise, they can merge.

For `a = 1 / 2`, the second neighbour does not care about the rate. Then there are payoffs in the
core that are not efficient, because no coalition can make both neighbours strictly better off.
-/

namespace GameTheoryLib.Examples.SharedPark

@[expose] public section

open Finset

/-- The utilities for the private good and the public good. -/
def utility (a : ℝ) (i : Fin 2) (p : ℝ × ℝ) : ℝ := if i = 0 then p.2 else p.1 + a * p.2

/-- The economy. -/
def street (a : ℝ) (ha : 0 ≤ a) : TaxEconomy (Fin 2) where
  income _ := 1
  income_nonneg _ := zero_le_one
  utility := utility a
  continuousOn i := by
    unfold utility
    split_ifs <;> fun_prop
  quasiconcaveOn i := by
    refine ConcaveOn.quasiconcaveOn ⟨convex_Ici 0, fun p _ q _ s t _ _ _ => le_of_eq ?_⟩
    unfold utility
    split_ifs
    · simp
    · simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
      ring
  mono i x y y' _ _ h := by
    unfold utility
    split_ifs
    · exact h
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h ha)

variable {a : ℝ} {ha : 0 ≤ a}

/-- The payoffs in a coalition. -/
theorem payoff_eq (S : Finset (Fin 2)) (t : ℝ) :
    (street a ha).payoff S t 0 = t * #S ∧
      (street a ha).payoff S t 1 = 1 - t + a * (t * #S) := by
  simp [TaxEconomy.payoff, TaxEconomy.totalIncome, street, utility]

private theorem card_le (S : Finset (Fin 2)) : (#S : ℝ) ≤ 2 := by
  exact_mod_cast card_le_univ S

/-- If the second neighbour likes the park enough, then the neighbours can merge. Both are
satisfied with the tax rate `1`. -/
theorem canMerge (h : 1 / 2 ≤ a) (ha₁ : a ≤ 1) : (street a ha).CanMerge univ := by
  have h0 (S : Finset (Fin 2)) :
      (street a ha).bestPayoff S 0 ≤ (street a ha).payoff univ 1 0 := by
    obtain ⟨t, ht, h'⟩ := (street a ha).exists_payoff_eq_bestPayoff S 0
    rw [← h', (payoff_eq _ _).1, (payoff_eq _ _).1]
    exact mul_le_mul ht.2 (by exact_mod_cast card_le_univ S) (Nat.cast_nonneg _) zero_le_one
  have h1 (S : Finset (Fin 2)) (hS : #S ≤ 1) :
      (street a ha).bestPayoff S 1 ≤ (street a ha).payoff univ 1 1 := by
    obtain ⟨t, ht, h'⟩ := (street a ha).exists_payoff_eq_bestPayoff S 1
    rw [← h', (payoff_eq _ _).2, (payoff_eq _ _).2, card_univ, Fintype.card_fin]
    have h₁ : t * (#S : ℝ) ≤ t := mul_le_of_le_one_right ht.1 (by exact_mod_cast hS)
    have h₂ : a * (t * #S) ≤ 1 * t :=
      mul_le_mul ha₁ h₁ (mul_nonneg ht.1 (Nat.cast_nonneg _)) zero_le_one
    push_cast
    linarith
  have hcard {R T : Finset (Fin 2)} (hd : Disjoint R T) (hR : 0 ∈ R) : #T ≤ 1 := by
    refine card_le_one_iff_subset_singleton.mpr ⟨1, fun k hk => ?_⟩
    have : k ≠ 0 := fun h => disjoint_left.mp hd hR (h ▸ hk)
    rw [mem_singleton]
    lia
  intro R T hd _ i hi j hj
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd hj (disjoint_left.mp hd hi)
  · exact ⟨h0 R, h1 T (hcard hd hi)⟩
  · exact ⟨h1 R (hcard hd.symm hj), h0 T⟩
  · exact absurd hj (disjoint_left.mp hd hi)

/-- The core is not empty if and only if the second neighbour likes the park enough. -/
theorem core_nonempty_iff (ha₁ : a ≤ 1) : (street a ha).game.core.Nonempty ↔ 1 / 2 ≤ a := by
  refine ⟨fun ⟨x, ⟨t, ht, hx⟩, hS⟩ => ?_, fun h => (canMerge h ha₁).core_nonempty⟩
  have h₀ := hx 0 (mem_univ 0)
  have h₁ := hx 1 (mem_univ 1)
  obtain ⟨i, hi, h₂⟩ := hS {0} (singleton_nonempty 0) ((street a ha).payoff {0} 1)
    ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ _ => le_rfl⟩
  obtain rfl := mem_singleton.mp hi
  obtain ⟨j, hj, h₃⟩ := hS {1} (singleton_nonempty 1) ((street a ha).payoff {1} 0)
    ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ _ => le_rfl⟩
  obtain rfl := mem_singleton.mp hj
  simp only [(payoff_eq _ _).1, (payoff_eq _ _).2, card_univ, Fintype.card_fin, card_singleton]
    at h₀ h₁ h₂ h₃
  push_cast at h₀ h₁ h₂ h₃
  by_contra! hlt
  nlinarith

/-- For `a = 1 / 2`, the payoffs `1, 1` are in the core. They are stable, but they are not
efficient, because the payoffs `2, 1` are also possible. -/
theorem core_not_efficient {ha : (0 : ℝ) ≤ 1 / 2} :
    (1 : Fin 2 → ℝ) ∈ (street (1 / 2) ha).game.core ∧
      (street (1 / 2) ha).game.IsStable 1 ∧ ¬ (street (1 / 2) ha).game.IsEfficient 1 := by
  have hcore : (1 : Fin 2 → ℝ) ∈ (street (1 / 2) ha).game.core := by
    refine ⟨⟨1 / 2, by norm_num, fun i _ => ?_⟩, fun S hS z ⟨t, ht, hz⟩ => ?_⟩
    · fin_cases i
      · exact (by norm_num [(payoff_eq _ _).1] :
          (1 : ℝ) ≤ (street (1 / 2) ha).payoff univ (1 / 2) 0)
      · exact (by norm_num [(payoff_eq _ _).2] :
          (1 : ℝ) ≤ (street (1 / 2) ha).payoff univ (1 / 2) 1)
    by_cases h1 : (1 : Fin 2) ∈ S
    · refine ⟨1, h1, (hz 1 h1).trans ?_⟩
      have := mul_le_mul_of_nonneg_left (card_le S) ht.1
      rw [(payoff_eq _ _).2, Pi.one_apply]
      linarith
    · have hS' : S = {0} := (subset_singleton_iff.mp fun k hk => by
        have : k ≠ 1 := fun h => h1 (h ▸ hk)
        rw [mem_singleton]
        lia).resolve_left hS.ne_empty
      subst hS'
      refine ⟨0, mem_singleton_self 0, (hz 0 (mem_singleton_self 0)).trans ?_⟩
      rw [(payoff_eq _ _).1, card_singleton, Nat.cast_one, mul_one]
      exact ht.2
  refine ⟨hcore, NTUGame.isStable_of_mem_core hcore, fun h => ?_⟩
  have h₁ := h.2 (NTUGame.grand _) ((street (1 / 2) ha).payoff univ 1) (by
    rw [NTUGame.feasibleFor_grand]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ _ => le_rfl⟩) fun i => by
      fin_cases i
      · exact (by norm_num [(payoff_eq _ _).1] : (1 : ℝ) ≤ (street (1 / 2) ha).payoff univ 1 0)
      · exact (by norm_num [(payoff_eq _ _).2] : (1 : ℝ) ≤ (street (1 / 2) ha).payoff univ 1 1)
  have := congrFun h₁ 0
  norm_num [(payoff_eq _ _).1] at this

end

end GameTheoryLib.Examples.SharedPark
