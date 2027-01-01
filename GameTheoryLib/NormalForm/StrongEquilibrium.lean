module

public import GameTheoryLib.NormalForm.Pareto
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Push

/-!
# Equilibria that no group can break

In a Nash equilibrium, no single player gains from a change. In a **strong equilibrium**, no group
of players can change its actions such that all its members gain. We also allow a limit for the size
of the group: for groups of one player, we get the Nash equilibria (`isStrongUpTo_one_iff`), and for
groups of all sizes, we get the strong equilibria (`isStrongUpTo_card_iff`).

The group of all players is also a group. So in a strong equilibrium, no other profile is better for
all players. For two players, this is enough: the strong equilibria are the Nash equilibria that
cannot be improved for both players (`isStrongEquilibrium_iff_of_card_eq_two`). For more players,
a group of two players can be better off alone, see `Examples/NormalForm/TwoOfThree`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §1.5.4.2.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*} (G : StrategicGame N U)

/-- **Strong equilibrium**: if the players in a group change their actions, then some member does
not gain.

The printed equation (1.16) asks that no member of the group gains. This is stronger than Aumann's
definition, and the book's own example does not satisfy it. Here, one member is enough.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §1.5.4.2,
equation (1.16), corrected (Aumann). -/
def IsStrongEquilibrium [LE U] (p : G.Profile) : Prop :=
  ∀ S : Set N, S.Nonempty → ∀ q : G.Profile, (∀ i ∉ S, q i = p i) →
    ∃ i ∈ S, G.payoff q i ≤ G.payoff p i

/-- No group of at most `k` players can change its actions such that all its members gain.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §1.5.4.2. -/
def IsStrongUpTo [LE U] (k : ℕ) (p : G.Profile) : Prop :=
  ∀ S : Finset N, S.Nonempty → S.card ≤ k → ∀ q : G.Profile, (∀ i ∉ S, q i = p i) →
    ∃ i ∈ S, G.payoff q i ≤ G.payoff p i

variable {G} {p : G.Profile}

theorem IsStrongEquilibrium.isStrongUpTo [LE U] (h : G.IsStrongEquilibrium p) (k : ℕ) :
    G.IsStrongUpTo k p :=
  fun S hS _ q hq => h S (Finset.coe_nonempty.2 hS) q hq

/-- A profile that is stable against groups is also stable against smaller groups. -/
theorem IsStrongUpTo.mono [LE U] {k l : ℕ} (h : G.IsStrongUpTo l p) (hkl : k ≤ l) :
    G.IsStrongUpTo k p :=
  fun S hS hk => h S hS (hk.trans hkl)

/-- For groups of one player, we get the Nash equilibria. -/
theorem isStrongUpTo_one_iff [DecidableEq N] [LE U] :
    G.IsStrongUpTo 1 p ↔ G.IsNashEquilibrium p := by
  constructor
  · intro h i a
    obtain ⟨j, hj, hle⟩ := h {i} (Finset.singleton_nonempty i) (Finset.card_singleton i).le
      (deviate p i a) fun j hj => deviate_of_ne p a (by simpa using hj)
    rwa [Finset.mem_singleton.1 hj] at hle
  · intro h S hS hcard q hq
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hcard.antisymm hS.card_pos)
    refine ⟨i, Finset.mem_singleton_self i, ?_⟩
    have hdev : q = deviate p i (q i) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [deviate_self]
      · rw [deviate_of_ne _ _ hj, hq j (by simpa using hj)]
    rw [hdev]
    exact h i _

/-- For groups of all sizes, we get the strong equilibria. -/
theorem isStrongUpTo_card_iff [Fintype N] [LE U] :
    G.IsStrongUpTo (Fintype.card N) p ↔ G.IsStrongEquilibrium p := by
  classical
  refine ⟨fun h S hS q hq => ?_, fun h => h.isStrongUpTo _⟩
  obtain ⟨i, hi, hle⟩ := h S.toFinset (Set.toFinset_nonempty.2 hS) (Finset.card_le_univ _) q
    fun i hi => hq i (by simpa using hi)
  exact ⟨i, Set.mem_toFinset.1 hi, hle⟩

/-- A strong equilibrium is a Nash equilibrium. -/
theorem IsStrongEquilibrium.isNashEquilibrium [DecidableEq N] [LE U]
    (h : G.IsStrongEquilibrium p) : G.IsNashEquilibrium p :=
  isStrongUpTo_one_iff.1 (h.isStrongUpTo 1)

/-- In a strong equilibrium, no other profile is better for all players. -/
theorem IsStrongEquilibrium.exists_payoff_le [Nonempty N] [LE U] (h : G.IsStrongEquilibrium p)
    (q : G.Profile) : ∃ i, G.payoff q i ≤ G.payoff p i := by
  obtain ⟨i, -, hi⟩ := h Set.univ Set.univ_nonempty q fun i hi => (hi (Set.mem_univ i)).elim
  exact ⟨i, hi⟩

/-- **Strong equilibria for two players.** They are the Nash equilibria for which no other profile
is better for both players.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 33.
The source states this for any number of players, but it only holds for two. -/
theorem isStrongEquilibrium_iff_of_card_eq_two [Fintype N] [DecidableEq N] [LE U]
    (h2 : Fintype.card N = 2) : G.IsStrongEquilibrium p ↔
      G.IsNashEquilibrium p ∧ ∀ q, ∃ i, G.payoff q i ≤ G.payoff p i := by
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  refine ⟨fun h => ⟨h.isNashEquilibrium, h.exists_payoff_le⟩, fun ⟨h, hq⟩ => ?_⟩
  refine isStrongUpTo_card_iff.1 fun S hS hcard q hqS => ?_
  rcases eq_or_ne S Finset.univ with rfl | hne
  · obtain ⟨i, hi⟩ := hq q
    exact ⟨i, Finset.mem_univ i, hi⟩
  · have h₁ := Finset.card_lt_univ_of_notMem (s := S)
      (not_forall.1 (mt Finset.eq_univ_iff_forall.2 hne)).choose_spec
    exact isStrongUpTo_one_iff.2 h S hS (by omega) q hqS

/-- For two players, a Nash equilibrium that is Pareto optimal is a strong equilibrium. -/
theorem IsNashEquilibrium.isStrongEquilibrium_of_card_eq_two [Fintype N] [DecidableEq N]
    [LinearOrder U] (h2 : Fintype.card N = 2) (h : G.IsNashEquilibrium p)
    (hp : G.IsParetoOptimal p) : G.IsStrongEquilibrium p := by
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  refine (isStrongEquilibrium_iff_of_card_eq_two h2).2 ⟨h, fun q => ?_⟩
  by_contra! hlt
  exact hp q ⟨fun i => (hlt i).le, Classical.arbitrary N, hlt _⟩

end

end GameTheoryLib.StrategicGame
