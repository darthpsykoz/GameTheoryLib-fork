module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# An exact condition for pure equilibria in compact games

A profile `z` upsets a profile `x` if the players gain in total when each of them alone changes from
`x` to `z`. A profile is a Nash equilibrium if and only if no profile upsets it. Now let `z` upset
`x` recursively if there is a finite chain in which each profile upsets the next one.

If the strategy sets are compact, then there is a pure Nash equilibrium if and only if the
following holds: for each `x` that is not an equilibrium, there is a profile `y` such that each
profile that upsets `y` recursively also upsets all profiles near `x`. This is Tian's theorem
(`exists_isNashEquilibrium_iff_upsets`). It needs no convexity.

The theorem is only about a relation on a compact space (`exists_forall_not_iff`). **The proof.**
Suppose that everything is upset. Finitely many of the neighborhoods cover the space. Take a point
`z` that upsets the points `y` of as many of them as possible. It lies in one of these
neighborhoods. A point that upsets the `y` of this neighborhood also upsets `z`, and so it upsets
at least as many of them. Hence `z` already upsets this `y`, and so `z` upsets itself.
-/

namespace GameTheoryLib

public section

open Relation Topology

/-- Let `r z x` mean that `z` is better than `x`, and let nothing be better than itself. On a
compact space, there is a point such that nothing is better if and only if the following holds: for
each `x` that is not such a point, there is a `y` such that everything that is better than `y` after
finitely many steps is better than all points near `x`. -/
theorem exists_forall_not_iff {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {r : X → X → Prop} (hr : ∀ x, ¬ r x x) :
    (∃ x, ∀ z, ¬ r z x) ↔
      ∀ x, (∃ z, r z x) → ∃ y, ∃ V ∈ 𝓝 x, ∀ z, TransGen r z y → ∀ x' ∈ V, r z x' := by
  constructor
  · rintro ⟨y, hy⟩ x -
    refine ⟨y, Set.univ, Filter.univ_mem, fun z hz => ?_⟩
    obtain ⟨c, -, hc⟩ := TransGen.tail'_iff.1 hz
    exact absurd hc (hy c)
  · intro h
    by_contra hmax
    push Not at hmax
    choose y V hV hyV using fun x => h x (hmax x)
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V fun x _ => hV x
    classical
    -- Take a point that upsets as many of the `y` as possible.
    let P (s : Finset X) : Prop := ∃ z, ∀ k ∈ s, TransGen r z (y k)
    obtain ⟨s, hs, hsmax⟩ := (t.powerset.filter P).exists_max_image Finset.card
      ⟨∅, by simp [P]⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs hsmax
    obtain ⟨hst, z, hz⟩ := hs
    obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
    obtain ⟨w, hw⟩ := hmax (y k)
    have hwz : r w z := hyV k w (.single hw) z hzk
    have hins := hsmax (insert k s) ⟨Finset.insert_subset hk hst, w, fun l hl => by
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact .single hw
      · exact .head hwz (hz l hl)⟩
    have hks : k ∈ s := by
      by_contra hks
      rw [Finset.card_insert_of_notMem hks] at hins
      omega
    exact hr z (hyV k z (hz k hks) z hzk)

namespace StrategicGame

variable {N : Type*} [DecidableEq N] [Fintype N] (G : StrategicGame N ℝ)

/-- The profile `z` upsets `x`: in total, the players gain if each of them alone changes from `x` to
`z`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definitions 62 and 63. -/
@[expose]
def Upsets (z x : G.Profile) : Prop :=
  ∑ i, G.payoff x i < ∑ i, G.payoff (deviate x i (z i)) i

variable {G}

/-- A profile is a Nash equilibrium if and only if no profile upsets it. -/
theorem isNashEquilibrium_iff_forall_not_upsets {x : G.Profile} :
    G.IsNashEquilibrium x ↔ ∀ z, ¬ G.Upsets z x := by
  constructor
  · exact fun h z hz => not_lt.2 (Finset.sum_le_sum fun i _ => h i (z i)) hz
  · intro h i a
    by_contra hlt
    refine h (deviate x i a) (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩)
    · rcases eq_or_ne j i with rfl | hj
      · rw [deviate_self]
        exact (not_le.1 hlt).le
      · rw [deviate_of_ne _ _ hj]
        exact (congrArg (G.payoff · j) (Function.update_eq_self j x)).ge
    · rw [deviate_self]
      exact not_le.1 hlt

/-- **Tian's theorem.** Let there be finitely many players with nonempty compact strategy sets.
There is a pure Nash equilibrium if and only if for each profile `x` that is not an equilibrium,
there is a profile `y` such that each profile that upsets `y` recursively also upsets all profiles
near `x`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 65. -/
theorem exists_isNashEquilibrium_iff_upsets [∀ i, TopologicalSpace (G.strategy i)]
    [∀ i, CompactSpace (G.strategy i)] [∀ i, Nonempty (G.strategy i)] :
    (∃ x, G.IsNashEquilibrium x) ↔ ∀ x, ¬ G.IsNashEquilibrium x →
      ∃ y : G.Profile, ∃ V ∈ 𝓝 x, ∀ z, TransGen G.Upsets z y → ∀ x' ∈ V, G.Upsets z x' := by
  have : CompactSpace G.Profile := inferInstanceAs (CompactSpace (∀ i, G.strategy i))
  have : Nonempty G.Profile := inferInstanceAs (Nonempty (∀ i, G.strategy i))
  simp only [isNashEquilibrium_iff_forall_not_upsets, not_forall, not_not]
  refine exists_forall_not_iff fun x hx => lt_irrefl _ (hx.trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => congrArg (G.payoff · i) (Function.update_eq_self i x)

end StrategicGame

end

end GameTheoryLib
