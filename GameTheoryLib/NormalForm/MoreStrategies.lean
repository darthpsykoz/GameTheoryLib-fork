module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# More strategies for one player

One player gets additional strategies, and nothing else changes. Then the maxmin and the minmax of
this player in mixed strategies do not fall. In a two-player zero-sum game, the equilibrium payoff
of this player does not fall. In other games it can.

The old strategies need not be a subset of the new ones. It is enough that every old strategy has a
copy in the new game, and that all strategies of the other players are copies.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Function MathlibExtras

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The highest expected payoff that player `i` can guarantee with a mixed strategy, whatever the
independent mixed strategies of the others are.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §5.7. -/
@[expose]
noncomputable def mixedMaxmin (G : StrategicGame N ℝ) (i : N) : ℝ :=
  ⨆ p : MixedStrategy (G.strategy i), ⨅ μ : G.mixedExtension.Profile,
    G.expectedPayoff (update μ i p) i

/-- The game `G'` gives more strategies to player `i` than `G`: the maps `f` turn the strategies of
`G` into strategies of `G'` with the same payoffs, and reach all strategies of the others. -/
structure GivesMoreStrategies (G G' : StrategicGame N ℝ) (i : N)
    (f : ∀ j, G.strategy j → G'.strategy j) : Prop where
  /-- The payoffs do not change. -/
  payoff_eq : ∀ s : G.Profile, G'.payoff (fun j => f j (s j)) = G.payoff s
  /-- The other players get no new strategies. -/
  surjective : ∀ j ≠ i, Surjective (f j)

namespace GivesMoreStrategies

variable {G G' : StrategicGame N ℝ} {i : N} {f : ∀ j, G.strategy j → G'.strategy j}
  (h : GivesMoreStrategies G G' i f)

include h

/-- The copy of a mixed profile has the same expected payoffs. -/
theorem expectedPayoff_map (μ : G.mixedExtension.Profile) (k : N) :
    G'.expectedPayoff (fun j => (μ j).map (f j)) k = G.expectedPayoff μ k := by
  have h₁ := iConvexComb_independentProduct (fun j => (μ j).map (f j)) fun s => G'.payoff s k
  have h₂ := iConvexComb_independentProduct μ fun s => G.payoff s k
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  rw [← map_independentProduct, iConvexComb_map]
  exact iConvexComb_congr fun s _ => congrFun (h.payoff_eq s) k

/-- Every mixed profile of the others is a copy. So the payoffs against it are those of the old
game. -/
private theorem exists_profile [Nonempty (G.strategy i)] (μ' : G'.mixedExtension.Profile) :
    ∃ μ : G.mixedExtension.Profile, ∀ p k,
      G'.expectedPayoff (update μ' i (p.map (f i))) k = G.expectedPayoff (update μ i p) k := by
  have hex (j : N) : ∃ p : MixedStrategy (G.strategy j), j ≠ i → p.map (f j) = μ' j := by
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨.single (Classical.arbitrary _), fun hj => absurd rfl hj⟩
    · obtain ⟨p, hp⟩ := (StdSimplex.mem_range_map_iff (f j) (μ' j)).mpr
        fun x hx => absurd (h.surjective j hj x) hx
      exact ⟨p, fun _ => hp⟩
  choose μ hμ using hex
  refine ⟨μ, fun p k => ?_⟩
  rw [← h.expectedPayoff_map]
  refine congrArg (G'.expectedPayoff · k) (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [update_of_ne hj, update_of_ne hj, hμ j hj]

omit h in
private theorem exists_abs_le (S : StrategicGame N ℝ) [∀ j, Finite (S.strategy j)] (k : N) :
    ∃ M, ∀ μ : S.mixedExtension.Profile, |S.expectedPayoff μ k| ≤ M := by
  have : Finite S.Profile := inferInstanceAs (Finite (∀ j, S.strategy j))
  obtain ⟨M, hM⟩ := (Set.finite_range fun s : S.Profile => |S.payoff s k|).bddAbove
  refine ⟨M, fun μ => ?_⟩
  rw [expectedPayoff, ← iConvexComb_independentProduct μ fun s => S.payoff s k]
  exact (abs_iConvexComb_le _ _).trans ((iConvexComb_mono (g := fun _ => M) fun s _ =>
    hM ⟨s, rfl⟩).trans_eq (iConvexComb_const _ _))

/-- Additional strategies do not lower the minmax of the player: the lowest payoff to which the
others can hold them with independent mixed strategies. -/
theorem mixedMinmax_le [∀ j, Finite (G.strategy j)] [∀ j, Finite (G'.strategy j)]
    [∀ j, Nonempty (G.strategy j)] :
    ⨅ μ : G.mixedExtension.Profile, ⨆ p : MixedStrategy (G.strategy i),
        G.expectedPayoff (update μ i p) i ≤
      ⨅ μ : G'.mixedExtension.Profile, ⨆ p : MixedStrategy (G'.strategy i),
        G'.expectedPayoff (update μ i p) i := by
  have (j : N) : Nonempty (G'.strategy j) := .map (f j) inferInstance
  have : Nonempty (MixedStrategy (G.strategy i)) := ⟨.single (Classical.arbitrary _)⟩
  have : Nonempty G'.mixedExtension.Profile := ⟨fun j => .single (Classical.arbitrary _)⟩
  obtain ⟨M, hM⟩ := exists_abs_le G i
  obtain ⟨M', hM'⟩ := exists_abs_le G' i
  have hbdd (μ : G.mixedExtension.Profile) : BddAbove (Set.range
      fun p : MixedStrategy (G.strategy i) => G.expectedPayoff (update μ i p) i) :=
    ⟨M, Set.forall_mem_range.mpr fun p => (abs_le.mp (hM _)).2⟩
  refine le_ciInf fun μ' => ?_
  obtain ⟨μ, hμ⟩ := h.exists_profile μ'
  refine (ciInf_le ⟨-M, Set.forall_mem_range.mpr fun μ => ?_⟩ μ).trans (ciSup_le fun p => ?_)
  · exact (abs_le.mp (hM _)).1.trans (le_ciSup (hbdd μ) (Classical.arbitrary _))
  · rw [← hμ]
    exact le_ciSup (f := fun p : MixedStrategy (G'.strategy i) =>
      G'.expectedPayoff (update μ' i p) i)
      ⟨M', Set.forall_mem_range.mpr fun p => (abs_le.mp (hM' _)).2⟩ (p.map (f i))

/-- Additional strategies do not lower the maxmin of the player. -/
theorem mixedMaxmin_le [∀ j, Finite (G.strategy j)] [∀ j, Finite (G'.strategy j)]
    [∀ j, Nonempty (G.strategy j)] : G.mixedMaxmin i ≤ G'.mixedMaxmin i := by
  have (j : N) : Nonempty (G'.strategy j) := .map (f j) inferInstance
  have : Nonempty (MixedStrategy (G.strategy i)) := ⟨.single (Classical.arbitrary _)⟩
  have : Nonempty G'.mixedExtension.Profile := ⟨fun j => .single (Classical.arbitrary _)⟩
  obtain ⟨M, hM⟩ := exists_abs_le G i
  obtain ⟨M', hM'⟩ := exists_abs_le G' i
  have hbdd (p : MixedStrategy (G'.strategy i)) : BddBelow (Set.range
      fun μ : G'.mixedExtension.Profile => G'.expectedPayoff (update μ i p) i) :=
    ⟨-M', Set.forall_mem_range.mpr fun μ => (abs_le.mp (hM' _)).1⟩
  refine ciSup_le fun p => le_trans ?_ (le_ciSup (f := fun p : MixedStrategy (G'.strategy i) =>
    ⨅ μ : G'.mixedExtension.Profile, G'.expectedPayoff (update μ i p) i) ?_ (p.map (f i)))
  · refine le_ciInf fun μ' => ?_
    obtain ⟨μ, hμ⟩ := h.exists_profile μ'
    rw [hμ]
    exact ciInf_le (f := fun μ : G.mixedExtension.Profile => G.expectedPayoff (update μ i p) i)
      ⟨-M, Set.forall_mem_range.mpr fun μ => (abs_le.mp (hM _)).1⟩ μ
  · refine ⟨M', Set.forall_mem_range.mpr fun p => ?_⟩
    exact (ciInf_le (hbdd p) (Classical.arbitrary _)).trans (abs_le.mp (hM' _)).2

/-- In a two-player zero-sum game, additional strategies do not lower the equilibrium payoff of the
player. -/
theorem expectedPayoff_le_of_zeroSum {j : N} (hij : ∀ k, k = i ∨ k = j)
    (hz : ∀ s, G.payoff s i + G.payoff s j = 0) {μ : G.mixedExtension.Profile}
    {μ' : G'.mixedExtension.Profile} (hμ : G.mixedExtension.IsNashEquilibrium μ)
    (hμ' : G'.mixedExtension.IsNashEquilibrium μ') :
    G.expectedPayoff μ i ≤ G'.expectedPayoff μ' i := by
  have hz' (ν : G.mixedExtension.Profile) : G.expectedPayoff ν i = -G.expectedPayoff ν j := by
    rw [expectedPayoff, expectedPayoff, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_neg, eq_neg_of_add_eq_zero_left (hz s)]
  have : Nonempty (G.strategy i) := (μ i).nonempty
  obtain ⟨ν, hν⟩ := h.exists_profile μ'
  have h₁ : G.expectedPayoff (update ν i (μ i)) i ≤ G'.expectedPayoff μ' i :=
    (hν (μ i) i).symm.trans_le (hμ' i ((μ i).map (f i)))
  have h₂ : update ν i (μ i) = update μ j (update ν i (μ i) j) := by
    funext k
    by_cases hkj : k = j
    · subst hkj
      rw [update_self]
    · obtain rfl := (hij k).resolve_right hkj
      rw [update_self, update_of_ne hkj]
  have h₃ : G.expectedPayoff (update ν i (μ i)) j ≤ G.expectedPayoff μ j := by
    rw [h₂]
    exact hμ j _
  rw [hz'] at h₁ ⊢
  linarith

end GivesMoreStrategies

end

end GameTheoryLib.StrategicGame
