module

public import GameTheoryLib.Coalitional.ThreePlayers
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A laundry and two factories

Firms `0` and `1` are factories, and firm `2` is a laundry. The laundry alone earns `9`. A factory
alone earns `1`, and both factories together earn `7`. But their smoke costs the laundry `2` if one
factory works, and `8` if both work. It is best for all together if only the laundry works.

**The factories have the right to pollute.** One firm can be sure of `1`, two firms of `7`, and all
three of `9` (`worth_freeSmoke`). The core is empty (`core_freeSmoke`): for each agreement, two
firms can do better without the third. In the bargaining set, all three can share the `9` equally
(`bargainingSet_freeSmoke`). But it also contains an agreement only between a factory and the
laundry. It gives all firms together only `8` (`mem_bargainingSet_pair`).

**The factories must pay for the damage.** Now the laundry always gets `9`. This is the only point
in the core (`core_fullDamages`), and the only point in the bargaining set for each coalition
structure (`bargainingSet_fullDamages`).

So the law matters for the result, even if all agreements are possible and cost nothing.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions*, in:
*Handbook of Game Theory* 3 (2002), ch. 60, §3.3, after Aivazian and Callen (1981).
-/

namespace GameTheoryLib.Examples.LaundryAndFactories

open CoalitionalGame Finset

public section

/-- What the coalition `S` earns if its firms in `A` work, and the other firms in `B` work. The
factories only earn `7` if both are in `S` and work. -/
@[expose] def income (A B : Finset (Fin 3)) : ℤ :=
  (if {0, 1} ⊆ A then 7 else ((A ∩ {0, 1}).card : ℤ)) +
    if 2 ∈ A then 9 - ![0, 2, 8] (Fin.ofNat 3 ((A ∪ B) ∩ {0, 1}).card) else 0

/-- The worth depends only on the number of firms. -/
@[expose] def size (S : Finset (Fin 3)) : ℤ := ![0, 1, 7, 9] (Fin.ofNat 4 S.card)

/-- The game if the factories have the right to pollute. -/
@[expose] def freeSmoke : CoalitionalGame (Fin 3) ℝ where
  worth S := size S
  worth_empty := by rw [show size ∅ = 0 by decide, Int.cast_zero]

/-- The worth of a coalition is the largest income that it can be sure of: for some choice `A` of
its working firms, it gets at least this much for all choices `B` of the others, and no more is
possible for sure. -/
theorem worth_freeSmoke (S : Finset (Fin 3)) :
    (∃ A ⊆ S, ∀ B ⊆ Sᶜ, freeSmoke.worth S ≤ income A B) ∧
      ∀ A ⊆ S, ∃ B ⊆ Sᶜ, (income A B : ℝ) ≤ freeSmoke.worth S := by
  have h : ∀ S : Finset (Fin 3), (∃ A ⊆ S, ∀ B ⊆ Sᶜ, size S ≤ income A B) ∧
      ∀ A ⊆ S, ∃ B ⊆ Sᶜ, income A B ≤ size S := by decide +kernel
  simp only [freeSmoke, Int.cast_le]
  exact h S

private theorem worth_eq {S : Finset (Fin 3)} {n : ℤ} (h : size S = n) : freeSmoke.worth S = n :=
  congrArg Int.cast h

private theorem worth_univ : freeSmoke.worth univ = 9 := by
  simpa using worth_eq (S := univ) (n := 9) (by decide)

private theorem worth_erase (i : Fin 3) : freeSmoke.worth (univ.erase i) = 7 := by
  simpa using worth_eq (S := univ.erase i) (n := 7) (by revert i; decide)

/-- No agreement is stable if the factories have the right to pollute. -/
theorem core_freeSmoke : freeSmoke.core = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h₀ := hx.1
  have h (i : Fin 3) : 7 + x i ≤ 9 := by
    have h₁ := hx.2 (univ.erase i)
    rw [worth_erase] at h₁
    rw [worth_univ, ← add_sum_erase _ x (mem_univ i)] at h₀
    linarith
  rw [worth_univ, Fin.sum_univ_three] at h₀
  linarith [h 0, h 1, h 2]

/-- If all three firms make an agreement, then the bargaining set only contains equal shares. -/
theorem bargainingSet_freeSmoke : freeSmoke.bargainingSet ⊤ = {![3, 3, 3]} := by
  have hz : freeSmoke.IsZeroMonotonic := by
    have h : ∀ S : Finset (Fin 3), ∀ i ∉ S, size S + size {i} ≤ size (insert i S) := by decide
    intro S i hi
    simp only [freeSmoke]
    exact_mod_cast h S i hi
  rw [bargainingSet_top_eq_singleton (Fintype.card_fin 3) hz core_freeSmoke]
  congr 1
  funext i
  simp only [equalExcess, worth_erase, worth_univ, Fin.sum_univ_three]
  fin_cases i <;> norm_num

/-- Factory `0` stays alone, and factory `1` makes an agreement with the laundry. -/
@[expose] def pair : Finpartition (univ : Finset (Fin 3)) where
  parts := {{0}, {1, 2}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The agreement between a factory and the laundry is also in the bargaining set. Together, the
firms only get `8` instead of `9`. -/
theorem mem_bargainingSet_pair : ![1, 7 / 2, 7 / 2] ∈ freeSmoke.bargainingSet pair := by
  have h₁ (i : Fin 3) : freeSmoke.worth {i} = 1 := by
    simpa using worth_eq (S := {i}) (n := 1) (by revert i; decide)
  have h₂ : freeSmoke.worth {1, 2} = 7 := by
    simpa using worth_eq (S := {1, 2}) (n := 7) (by decide)
  refine ⟨⟨fun B hB => ?_, fun i => ?_⟩, fun B hB k hk l hl C y hj => ?_⟩
  · simp only [pair, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · simp [h₁]
    · rw [h₂, sum_pair (by decide)]
      norm_num
  · rw [h₁]
    fin_cases i <;> norm_num
  -- The other firm can answer with the same coalition, in which the two firms are exchanged.
  have hne : k ≠ l := fun h => hj.1.2.1 (h ▸ hj.1.1)
  have hx : (![1, 7 / 2, 7 / 2] : Fin 3 → ℝ) k = ![1, 7 / 2, 7 / 2] l := by
    simp only [pair, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · simp only [mem_singleton] at hk hl
      rw [hk, hl]
    · simp only [mem_insert, mem_singleton] at hk hl
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> rfl
  have hlC : l ∉ C.erase k := fun h => hj.1.2.1 (mem_of_mem_erase h)
  have h := hj.excess_lt (D := insert l (C.erase k)) (mem_insert_self _ _)
    (by simp [hne])
  have hc : (insert l (C.erase k)).card = C.card := by
    rw [card_insert_of_notMem hlC, card_erase_add_one hj.1.1]
  have hw : freeSmoke.worth (insert l (C.erase k)) = freeSmoke.worth C := by
    simp only [freeSmoke, size, hc]
  rw [excess, excess, hw, sum_insert hlC, ← hx, add_sum_erase _ _ hj.1.1] at h
  exact h.false

/-- The game if the factories must pay for the damage. A coalition with the laundry gets the largest
possible income, and the factories alone keep nothing. -/
@[expose] def fullDamages : CoalitionalGame (Fin 3) ℝ where
  worth S := if 2 ∈ S then 9 else 0
  worth_empty := by simp

/-- The laundry gets everything in each imputation, for each coalition structure. -/
private theorem eq_of_mem_imputationsFor {P : Finpartition (univ : Finset (Fin 3))} {x : Fin 3 → ℝ}
    (hx : x ∈ fullDamages.imputationsFor P) : x = ![0, 0, 9] := by
  have hs : ∑ i, x i = 9 := by
    rw [sum_eq_sum_parts P, sum_congr rfl hx.1]
    obtain ⟨B, hB, h2⟩ := P.exists_mem (mem_univ 2)
    rw [sum_eq_single_of_mem B hB fun D hD hne => ?_]
    · simp [fullDamages, h2]
    · have h2D : 2 ∉ D := fun h => hne (P.eq_of_mem_parts hD hB h h2)
      simp [fullDamages, h2D]
  have h₀ := hx.2 0
  have h₁ := hx.2 1
  have h₂ := hx.2 2
  rw [Fin.sum_univ_three] at hs
  simp [fullDamages] at h₀ h₁ h₂
  ext i
  fin_cases i <;> simp <;> linarith

private theorem mem_coreFor (P : Finpartition (univ : Finset (Fin 3))) :
    ![0, 0, 9] ∈ fullDamages.coreFor P := by
  have h (S : Finset (Fin 3)) : ∑ i ∈ S, (![0, 0, 9] : Fin 3 → ℝ) i = fullDamages.worth S := by
    have he : (![0, 0, 9] : Fin 3 → ℝ) = fun i => if i = 2 then 9 else 0 := by
      ext i
      fin_cases i <;> simp
    rw [he, sum_ite_eq']
    rfl
  exact ⟨fun B _ => h B, fun S => (h S).ge⟩

/-- If the factories must pay, then the only stable agreement gives everything to the laundry. -/
theorem core_fullDamages : fullDamages.core = {![0, 0, 9]} := by
  rw [← coreFor_top]
  exact Set.eq_singleton_iff_unique_mem.2 ⟨mem_coreFor ⊤,
    fun _ hx => eq_of_mem_imputationsFor (coreFor_subset_imputationsFor hx)⟩

/-- If the factories must pay, then the bargaining set has the same single point for each coalition
structure. -/
theorem bargainingSet_fullDamages (P : Finpartition (univ : Finset (Fin 3))) :
    fullDamages.bargainingSet P = {![0, 0, 9]} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨coreFor_subset_bargainingSet (mem_coreFor P),
    fun _ hx => eq_of_mem_imputationsFor hx.1⟩

end

end GameTheoryLib.Examples.LaundryAndFactories
