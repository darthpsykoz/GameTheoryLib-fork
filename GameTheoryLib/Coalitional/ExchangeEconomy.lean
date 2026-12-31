module

public import GameTheoryLib.Coalitional.NTU
public import Mathlib.Analysis.Convex.Quasiconvex

import GameTheoryLib.Coalitional.Market
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

/-!
# Stable allocations in an exchange economy

Each player owns some amounts of goods and likes some bundles of goods more than others. There is no
money. The members of a coalition can exchange their goods among themselves.

If the utility functions are continuous and quasiconcave, then the goods can be shared such that no
coalition can do better for all of its members with its own goods. This follows from Scarf's
theorem. For balanced weights of the coalitions, each player can take the weighted average of the
bundles from the coalitions. Quasiconcavity says that this average is not worse than the worst of
these bundles.
-/

namespace GameTheoryLib

public section

open Finset

/-- An exchange economy with the players `N` and the goods `L`.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
§7. -/
structure ExchangeEconomy (N L : Type*) where
  /-- The goods that each player owns. -/
  endowment : N → L → ℝ
  /-- The amounts of goods are not negative. -/
  endowment_nonneg : ∀ i, 0 ≤ endowment i
  /-- How much a player likes a bundle of goods. -/
  utility : N → (L → ℝ) → ℝ
  /-- The utility functions are continuous. -/
  continuousOn_utility : ∀ i, ContinuousOn (utility i) (Set.Ici 0)
  /-- The utility functions are quasiconcave. -/
  quasiconcaveOn_utility : ∀ i, QuasiconcaveOn ℝ (Set.Ici 0) (utility i)

namespace ExchangeEconomy

variable {N L : Type*} (E : ExchangeEconomy N L)

/-- The ways to share the goods of a coalition among its members. The other players are given
nothing. -/
@[expose]
def allocations (S : Finset N) : Set (N → L → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ (∀ i ∉ S, z i = 0) ∧ ∑ i ∈ S, z i = ∑ i ∈ S, E.endowment i}

private def toMarket : Market N L where
  endowment := E.endowment
  endowment_nonneg := E.endowment_nonneg
  production _ _ := 0
  continuousOn_production _ := continuousOn_const
  concaveOn_production _ := concaveOn_const _ (convex_Ici _)

/-- The ways to share the goods of a coalition are a compact set. -/
theorem isCompact_allocations (S : Finset N) : IsCompact (E.allocations S) :=
  E.toMarket.isCompact_allocations S

private theorem continuousOn_utility_apply (S : Finset N) (i : N) :
    ContinuousOn (fun z : N → L → ℝ => E.utility i (z i)) (E.allocations S) :=
  (E.continuousOn_utility i).comp (continuous_apply i).continuousOn fun _ hz => hz.1 i

/-- The game of an exchange economy. A coalition can reach some payoffs if it can share its goods
such that each member likes the own bundle at least that much.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
§7. -/
@[expose]
def game : NTUGame N where
  feasible S := {x | ∃ z ∈ E.allocations S, ∀ i ∈ S, x i ≤ E.utility i (z i)}
  isClosed_feasible S := by
    have : CompactSpace (E.allocations S) :=
      isCompact_iff_compactSpace.1 (E.isCompact_allocations S)
    have h : IsClosed {p : E.allocations S × (N → ℝ) | ∀ i ∈ S, p.2 i ≤ E.utility i (p.1.1 i)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (by fun_prop) ?_
      exact (continuousOn_iff_continuous_domRestrict.1 (E.continuousOn_utility_apply S i)).comp
        continuous_fst
    convert isClosedMap_snd_of_compactSpace _ h using 1
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨(⟨z, hz⟩, x), hx, rfl⟩
    · rintro ⟨⟨z, _⟩, hx, rfl⟩
      exact ⟨z.1, z.2, hx⟩
  mem_of_le _ _ := fun ⟨z, hz, hx⟩ _ hy => ⟨z, hz, fun i hi => (hy i hi).trans (hx i hi)⟩

variable [Fintype N]

/-- The game of an exchange economy is balanced.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
§7. -/
theorem isBalanced_game [DecidableEq N] : E.game.IsBalanced := by
  intro w hw x hx
  -- An allocation for each coalition with a positive weight.
  have hz (S : Finset N) : ∃ z : N → L → ℝ, (∀ i, 0 ≤ z i) ∧ (w S ≠ 0 → S.Nonempty →
      z ∈ E.allocations S ∧ ∀ i ∈ S, x i ≤ E.utility i (z i)) := by
    by_cases h : S.Nonempty ∧ w S ≠ 0
    · obtain ⟨z, hz, hxz⟩ := hx S h.1 h.2
      exact ⟨z, hz.1, fun _ _ => ⟨hz, hxz⟩⟩
    · exact ⟨0, fun _ => le_rfl, fun h₁ h₂ => absurd ⟨h₂, h₁⟩ h⟩
  choose z hz₀ hz using hz
  refine ⟨fun i => ∑ S with i ∈ S, w S • z S i,
    ⟨fun i => ?_, fun i hi => absurd (mem_univ i) hi, ?_⟩, fun i _ => ?_⟩
  · exact sum_nonneg fun S _ => smul_nonneg (hw.nonneg S) (hz₀ S i)
  · -- Each coalition shares its own goods.
    have h (f : Finset N → N → L → ℝ) :
        ∑ i, ∑ S with i ∈ S, w S • f S i = ∑ S, w S • ∑ i ∈ S, f S i := by
      simp only [sum_filter, smul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun S _ => by rw [sum_ite_mem, univ_inter]
    rw [h]
    have h' : ∑ S, w S • ∑ i ∈ S, z S i = ∑ S, w S • ∑ i ∈ S, E.endowment i := by
      refine sum_congr rfl fun S _ => ?_
      rcases eq_or_ne (w S) 0 with hS | hS
      · simp [hS]
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [(hz S hS hne).1.2.2]
    rw [h', ← h fun _ => E.endowment]
    exact sum_congr rfl fun i _ => by rw [← sum_smul, hw.sum_eq_one, one_smul]
  · -- The average is at least as good as the worst bundle.
    have hsum : ∑ S with i ∈ S ∧ w S ≠ 0, w S • z S i = ∑ S with i ∈ S, w S • z S i := by
      rw [← filter_filter]
      exact sum_filter_of_ne fun S _ h h' => h (by rw [h', zero_smul])
    have hsum' : ∑ S with i ∈ S ∧ w S ≠ 0, w S = 1 := by
      rw [← filter_filter, sum_filter_ne_zero, hw.sum_eq_one]
    have := (E.quasiconcaveOn_utility i (x i)).sum_mem (t := {S | i ∈ S ∧ w S ≠ 0}) (w := w)
      (z := fun S => z S i) (fun S _ => hw.nonneg S) hsum' fun S hS => by
        have hS := (mem_filter.1 hS).2
        exact ⟨hz₀ S i, (hz S hS.2 ⟨i, hS.1⟩).2 i hS.1⟩
    rw [hsum] at this
    exact this.2

/-- **Stable allocations exist.** All goods can be shared such that no coalition can do better for
all of its members with its own goods.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 7.1. -/
theorem exists_stable_allocation [Nonempty N] : ∃ z ∈ E.allocations univ, ∀ S : Finset N,
    S.Nonempty → ∀ z' ∈ E.allocations S, ∃ i ∈ S, E.utility i (z' i) ≤ E.utility i (z i) := by
  classical
  have hbound (i : N) : ∃ K, ∀ z ∈ E.allocations univ, E.utility i (z i) ≤ K := by
    obtain ⟨K, hK⟩ := ((E.isCompact_allocations univ).image_of_continuousOn
      (E.continuousOn_utility_apply univ i)).bddAbove
    exact ⟨K, fun z hz => hK ⟨z, hz, rfl⟩⟩
  choose K hK using hbound
  have hb (i : N) : E.game.feasible {i} = {x | x i ≤ E.utility i (E.endowment i)} := by
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      have h : z i = E.endowment i := by simpa using hz.2.2
      exact h ▸ hx i (mem_singleton_self i)
    · intro hx
      refine ⟨Pi.single i (E.endowment i), ⟨fun k => ?_, fun k hk => ?_, by simp⟩, fun k hk => ?_⟩
      · rcases eq_or_ne k i with rfl | hk
        · rw [Pi.single_eq_same]
          exact E.endowment_nonneg k
        · rw [Pi.single_eq_of_ne hk]
      · exact Pi.single_eq_of_ne (by simpa using hk) _
      · obtain rfl := mem_singleton.1 hk
        rw [Pi.single_eq_same]
        exact hx
  obtain ⟨x, ⟨z, hz, hxz⟩, hx⟩ := E.isBalanced_game.core_nonempty hb
    ⟨∑ i, |K i|, fun x ⟨z, hz, hxz⟩ _ i => (hxz i (mem_univ i)).trans ((hK i z hz).trans
      ((le_abs_self _).trans
        (single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _) (mem_univ i))))⟩
  refine ⟨z, hz, fun S hS z' hz' => ?_⟩
  obtain ⟨i, hi, h⟩ := hx S hS (fun i => E.utility i (z' i)) ⟨z', hz', fun i _ => le_rfl⟩
  exact ⟨i, hi, h.trans (hxz i (mem_univ i))⟩

end ExchangeEconomy

end

end GameTheoryLib
