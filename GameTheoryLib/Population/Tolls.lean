module

public import GameTheoryLib.Population.Potential

import Mathlib.Data.Fintype.Lattice
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith

/-!
# Tolls in load games

In a load game, the payoff of an action depends on the share of the population that uses it. Here
the payoffs fall with the share. The equilibrium can be bad for the population, since nobody cares
about the losses of the others. A toll is a fixed charge for an action.

With suitable tolls, every state becomes the only equilibrium. In particular, tolls can lead to the
state with the highest total payoff. The tolls can be chosen such that nobody gets money. But if the
tolls are the differences of the payoffs in the new state and in the old equilibrium, then some of
them are negative.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity MathlibExtras Set

variable {A : Type*} {c : A → ℝ → ℝ} {β : A → ℝ} {x z : StdSimplex ℝ A}

/-- The payoffs after the toll `β a` for action `a`. -/
@[expose]
def withTolls (c : A → ℝ → ℝ) (β : A → ℝ) (a : A) (s : ℝ) : ℝ :=
  c a s - β a

/-- Tolls do not change the fact that payoffs fall. -/
theorem strictAntiOn_withTolls (hc : ∀ a, StrictAntiOn (c a) (Icc 0 1)) (β : A → ℝ) (a : A) :
    StrictAntiOn (withTolls c β a) (Icc 0 1) := fun _ hs _ ht h =>
  sub_lt_sub_right (hc a hs ht h) _

private theorem weights_mem_Icc (x : StdSimplex ℝ A) (a : A) : x.weights a ∈ Icc (0 : ℝ) 1 :=
  ⟨x.weights_nonneg a, x.weights_apply_le_one a⟩

/-- Of two different states, each one has an action that is more frequent than in the other. -/
private theorem exists_weights_lt [Finite A] (h : x ≠ z) : ∃ a, x.weights a < z.weights a := by
  let := Fintype.ofFinite A
  by_contra! hle
  refine h (StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_))
  refine ((Finset.sum_eq_sum_iff_of_le fun a _ => hle a).1 ?_ a (Finset.mem_univ a)).symm
  rw [x.total_of_fintype, z.total_of_fintype]

/-- If the payoffs fall strictly, then there is at most one equilibrium. -/
theorem isNashEquilibrium_loadGame_unique [Finite A] (hc : ∀ a, StrictAntiOn (c a) (Icc 0 1))
    (hx : (loadGame c).IsNashEquilibrium x) (hz : (loadGame c).IsNashEquilibrium z) : x = z := by
  by_contra hne
  obtain ⟨a, ha⟩ := exists_weights_lt hne
  obtain ⟨b, hb⟩ := exists_weights_lt (Ne.symm hne)
  -- In the state `x` nobody wants to leave `b`, and in the state `z` nobody wants to leave `a`.
  have h₁ := isNashEquilibrium_iff_forall_mem_support.1 hx b
    (Finsupp.mem_support_iff.2 ((z.weights_nonneg b).trans_lt hb).ne') a
  have h₂ := isNashEquilibrium_iff_forall_mem_support.1 hz a
    (Finsupp.mem_support_iff.2 ((x.weights_nonneg a).trans_lt ha).ne') b
  have h₃ := hc a (weights_mem_Icc x a) (weights_mem_Icc z a) ha
  have h₄ := hc b (weights_mem_Icc z b) (weights_mem_Icc x b) hb
  simp only [loadGame] at h₁ h₂
  linarith

/-- **Every state is the only equilibrium for suitable tolls.** The toll makes the payoffs of all
actions equal in this state.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.3.2,
equations (8.27) and (8.28), where the payoffs are costs for the time of a transmission. -/
theorem isNashEquilibrium_withTolls_iff [Finite A] (hc : ∀ a, StrictAntiOn (c a) (Icc 0 1)) {k : ℝ}
    (hβ : ∀ a, β a = c a (z.weights a) - k) :
    (loadGame (withTolls c β)).IsNashEquilibrium x ↔ x = z := by
  have hz : (loadGame (withTolls c β)).IsNashEquilibrium z := by
    rw [isNashEquilibrium_iff_forall_mem_support]
    intro a _ b
    simp only [loadGame, withTolls, hβ, sub_sub_cancel, le_refl]
  exact ⟨fun hx => isNashEquilibrium_loadGame_unique (strictAntiOn_withTolls hc β) hx hz,
    fun h => h ▸ hz⟩

/-- If a state in which all actions are in use is an equilibrium, then the tolls make all payoffs
equal. So the tolls are unique up to a constant. -/
theorem IsNashEquilibrium.exists_toll_eq [Nonempty A]
    (hz : (loadGame (withTolls c β)).IsNashEquilibrium z) (hpos : ∀ a, 0 < z.weights a) :
    ∃ k, ∀ a, β a = c a (z.weights a) - k := by
  refine ⟨(loadGame (withTolls c β)).groupPayoff z z, fun a => ?_⟩
  have h := hz.payoff_eq (Finsupp.mem_support_iff.2 (hpos a).ne')
  change c a (z.weights a) - β a = _ at h
  linarith

/-- The total payoff of the population. -/
@[expose]
noncomputable def welfare (G : PopulationGame A) (x : StdSimplex ℝ A) : ℝ :=
  G.groupPayoff x x

/-- **Tolls can lead to the highest total payoff.** No toll is negative. The total payoff does not
count the tolls. -/
theorem exists_tolls_welfare [Finite A] [Nonempty A]
    (hcont : ∀ a, ContinuousOn (c a) (Icc 0 1)) (hc : ∀ a, StrictAntiOn (c a) (Icc 0 1)) :
    ∃ (z : StdSimplex ℝ A) (β : A → ℝ), (∀ y, (loadGame c).welfare y ≤ (loadGame c).welfare z) ∧
      (∀ a, 0 ≤ β a) ∧ ∀ x, (loadGame (withTolls c β)).IsNashEquilibrium x ↔ x = z := by
  have hpay (a : A) : Continuous fun x => (loadGame c).payoff x a :=
    (hcont a).comp_continuous (StdSimplex.continuous_weights_apply ℝ a)
      fun x => weights_mem_Icc x a
  have hW : Continuous fun x => (loadGame c).welfare x :=
    (continuous_groupPayoff hpay).comp (g := fun z => (loadGame c).groupPayoff z.1 z.2)
      (f := fun x => (x, x)) (continuous_id.prodMk continuous_id)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have : Nonempty A := ⟨a₀⟩
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn (⟨.single a₀, mem_univ _⟩ :
    (univ : Set (StdSimplex ℝ A)).Nonempty) hW.continuousOn
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => c a (z.weights a)
  exact ⟨z, fun a => c a (z.weights a) - c b (z.weights b), fun y => hz (mem_univ y),
    fun a => sub_nonneg.2 (hb a), fun x => isNashEquilibrium_withTolls_iff hc fun a => rfl⟩

/-- **Tolls from the difference of two states.** Let `x` be the old equilibrium, and let the toll of
each action be the difference of its payoffs in the new state `z` and in `x`. If the new state uses
only actions that the old one uses, then it is the only equilibrium with the tolls.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.3.2,
equation (8.28). There, all actions are in use in the old equilibrium. -/
theorem IsNashEquilibrium.withTolls_iff [Finite A] (hc : ∀ a, StrictAntiOn (c a) (Icc 0 1))
    (hx : (loadGame c).IsNashEquilibrium x) (hsupp : z.weights.support ⊆ x.weights.support)
    (hβ : ∀ a, β a = c a (z.weights a) - c a (x.weights a)) {y : StdSimplex ℝ A} :
    (loadGame (withTolls c β)).IsNashEquilibrium y ↔ y = z := by
  have hz : (loadGame (withTolls c β)).IsNashEquilibrium z := by
    rw [isNashEquilibrium_iff_forall_mem_support] at hx ⊢
    intro a ha b
    simpa only [loadGame, withTolls, hβ, sub_sub_cancel] using hx a (hsupp ha) b
  exact ⟨fun hy => isNashEquilibrium_loadGame_unique (strictAntiOn_withTolls hc β) hy hz,
    fun h => h ▸ hz⟩

/-- Let the toll of each action be the difference of its payoffs in the new state `z` and in the
old state `x`. If the two states are different, then some tolls are negative and some are
positive.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.3.2,
equation (8.28). The source asks for tolls that are not negative. -/
theorem exists_toll_neg_and_pos [Finite A] (hc : ∀ a, StrictAntiOn (c a) (Icc 0 1))
    (hxz : x ≠ z)
    (hβ : ∀ a, β a = c a (z.weights a) - c a (x.weights a)) : (∃ a, β a < 0) ∧ ∃ a, 0 < β a := by
  obtain ⟨a, ha⟩ := exists_weights_lt hxz
  obtain ⟨b, hb⟩ := exists_weights_lt hxz.symm
  exact ⟨⟨a, by rw [hβ]; exact sub_neg.2 (hc a (weights_mem_Icc x a) (weights_mem_Icc z a) ha)⟩,
    b, by rw [hβ]; exact sub_pos.2 (hc b (weights_mem_Icc z b) (weights_mem_Icc x b) hb)⟩

/-- If all payoffs change by the same strictly increasing function, then the equilibria do not
change. -/
theorem isNashEquilibrium_loadGame_comp_iff {φ : ℝ → ℝ} {S : Set ℝ} (hφ : StrictMonoOn φ S)
    (hS : ∀ a, c a (x.weights a) ∈ S) :
    (loadGame fun a s => φ (c a s)).IsNashEquilibrium x ↔ (loadGame c).IsNashEquilibrium x := by
  simp only [isNashEquilibrium_iff_forall_mem_support, loadGame]
  exact forall₂_congr fun a _ => forall_congr' fun b => hφ.le_iff_le (hS b) (hS a)

end

end GameTheoryLib.PopulationGame
