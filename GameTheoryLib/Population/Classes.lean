module

public import GameTheoryLib.Population.Potential

import GameTheoryLib.MathlibExtras.SimplexProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Large populations with several classes

The agents of a large population can belong to different classes. Each class has its own actions and
its own payoffs, and the payoffs depend on the states of all classes. At a Nash equilibrium, each
agent uses an action with the highest payoff for the own class. With finitely many classes and
actions and with continuous payoffs, there is an equilibrium.

If all classes choose between the same places, then the *load* of a place is the share of all agents
who are there. Suppose that the payoff of a class at a place is a common part that falls with the
load, plus a number for the class and the place. Then all equilibria have the same loads. If all
classes rank the places in the same way, then only the loads matter: a state is an equilibrium if
and only if the loads are an equilibrium for one class.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.3.2.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Set

/-- A game in a large population with the classes `Θ`. The states of all classes determine the
payoff of each action for each class. -/
structure ClassGame (Θ : Type*) (A : Θ → Type*) where
  /-- The payoff of an action for a member of a class. -/
  payoff : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → ℝ

namespace ClassGame

variable {Θ : Type*} {A : Θ → Type*} {G : ClassGame Θ A} {x : ∀ θ, StdSimplex ℝ (A θ)}

/-- In a Nash equilibrium, no group from a class does better than this class.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Definition
132. -/
@[expose] def IsNashEquilibrium (G : ClassGame Θ A) (x : ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  ∀ θ (y : StdSimplex ℝ (A θ)), y.iConvexComb (G.payoff x θ) ≤ (x θ).iConvexComb (G.payoff x θ)

/-- **Wardrop's first principle.** At an equilibrium, all actions in use have the highest payoff for
their class.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem
133. -/
theorem isNashEquilibrium_iff_forall_mem_support : G.IsNashEquilibrium x ↔
    ∀ θ, ∀ a ∈ (x θ).weights.support, ∀ b, G.payoff x θ b ≤ G.payoff x θ a :=
  forall_congr' fun θ => iConvexComb_max_iff (x θ) (G.payoff x θ)

/-- It is enough to look at the sum over all classes, if every class has a positive weight.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Definition
134, with all weights equal to one. -/
theorem isNashEquilibrium_iff_sum_le [Fintype Θ] {w : Θ → ℝ} (hw : ∀ θ, 0 < w θ) :
    G.IsNashEquilibrium x ↔ ∀ y : ∀ θ, StdSimplex ℝ (A θ),
      ∑ θ, w θ * (y θ).iConvexComb (G.payoff x θ) ≤
        ∑ θ, w θ * (x θ).iConvexComb (G.payoff x θ) := by
  classical
  refine ⟨fun h y => Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ _) (hw θ).le,
    fun h θ y => ?_⟩
  have := h (Function.update x θ y)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ θ), Function.update_self,
    Finset.sum_congr rfl fun ψ hψ => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hψ)]] at this
  exact le_of_mul_le_mul_left (le_of_add_le_add_right this) (hw θ)

/-- **Existence.** With finitely many classes and actions and with continuous payoffs, there is a
Nash equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem
136. -/
theorem exists_isNashEquilibrium [Finite Θ] [∀ θ, Finite (A θ)] [∀ θ, Nonempty (A θ)]
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) : ∃ x, G.IsNashEquilibrium x :=
  exists_forall_iConvexComb_le hG

section Loads

variable {B : Type*} {w : StdSimplex ℝ Θ} {c : Θ → B → ℝ → ℝ} {x y : Θ → StdSimplex ℝ B}

/-- All classes choose between the places `B`, and the class `θ` has the share `w θ` of all agents.
The payoff at a place depends on the class and on the share of all agents at this place. -/
@[expose] noncomputable def loadGame (w : StdSimplex ℝ Θ) (c : Θ → B → ℝ → ℝ) :
    ClassGame Θ fun _ => B where
  payoff x θ b := c θ b ((w.iConvexComb x).weights b)

/-- An equilibrium exists, if the payoffs are continuous in the load. -/
theorem exists_isNashEquilibrium_loadGame [Finite Θ] [Finite B] [Nonempty B]
    (hc : ∀ θ b, Continuous (c θ b)) : ∃ x, (loadGame w c).IsNashEquilibrium x := by
  let := Fintype.ofFinite Θ
  refine exists_isNashEquilibrium fun θ b => (hc θ b).comp ?_
  simp only [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun ψ _ => continuous_const.mul
    ((StdSimplex.continuous_weights_apply ℝ b).comp (continuous_apply ψ))

/-- **Only the loads matter** if all classes rank the places by the same function `d` of the load:
a state is an equilibrium if and only if its loads are an equilibrium for one class. -/
theorem isNashEquilibrium_loadGame_iff [Finite Θ] {d : B → ℝ → ℝ} (hw : ∀ θ, 0 < w.weights θ)
    (hcd : ∀ θ a b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c θ a s ≤ c θ b t ↔ d a s ≤ d b t) :
    (loadGame w c).IsNashEquilibrium x ↔
      (PopulationGame.loadGame d).IsNashEquilibrium (w.iConvexComb x) := by
  let := Fintype.ofFinite Θ
  have hmem (b : B) : (w.iConvexComb x).weights b ∈ Icc (0 : ℝ) 1 :=
    ⟨(w.iConvexComb x).weights_nonneg b, (w.iConvexComb x).weights_apply_le_one b⟩
  have hsupp (b : B) : b ∈ (w.iConvexComb x).weights.support ↔
      ∃ θ, b ∈ (x θ).weights.support := by
    have h₀ (θ : Θ) : 0 ≤ w.weights θ * (x θ).weights b :=
      mul_nonneg (hw θ).le ((x θ).weights_nonneg b)
    simp only [Finsupp.mem_support_iff, weights_iConvexComb_apply, iConvexComb_eq_univ_sum,
      Ne, Finset.sum_eq_zero_iff_of_nonneg fun θ _ => h₀ θ, Finset.mem_univ, true_imp_iff,
      mul_eq_zero, (hw _).ne', false_or, not_forall]
  rw [isNashEquilibrium_iff_forall_mem_support,
    PopulationGame.isNashEquilibrium_iff_forall_mem_support]
  simp only [hsupp, forall_exists_index]
  exact ⟨fun h a θ ha b => (hcd θ b a _ (hmem b) _ (hmem a)).1 (h θ a ha b),
    fun h θ a ha b => (hcd θ b a _ (hmem b) _ (hmem a)).2 (h a θ ha b)⟩

/-- **All equilibria have the same loads**, if the payoff of a class at a place is a common part
that falls with the load, plus a number for the class and the place. The states of the single
classes can be different. -/
theorem iConvexComb_eq_of_isNashEquilibrium [Finite Θ] [Finite B] {d : B → ℝ → ℝ} {e : Θ → B → ℝ}
    (hd : ∀ b, StrictAntiOn (d b) (Icc 0 1))
    (hx : (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium x)
    (hy : (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium y) :
    w.iConvexComb x = w.iConvexComb y := by
  let := Fintype.ofFinite Θ
  let := Fintype.ofFinite B
  let X := w.iConvexComb x
  let Y := w.iConvexComb y
  have hmem (z : StdSimplex ℝ B) (b : B) : z.weights b ∈ Icc (0 : ℝ) 1 :=
    ⟨z.weights_nonneg b, z.weights_apply_le_one b⟩
  have hsum (z : Θ → StdSimplex ℝ B) (b : B) :
      (w.iConvexComb z).weights b = ∑ θ, w.weights θ * (z θ).weights b := by
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  -- Add the inequalities of all classes for both states.
  have h₁ : ∑ θ, w.weights θ * ∑ b, ((y θ).weights b - (x θ).weights b) *
      (d b (X.weights b) - d b (Y.weights b)) ≤ 0 := by
    refine Finset.sum_nonpos fun θ _ => mul_nonpos_of_nonneg_of_nonpos (w.weights_nonneg θ) ?_
    have hxθ := hx θ (y θ)
    have hyθ := hy θ (x θ)
    simp only [iConvexComb_eq_univ_sum, loadGame] at hxθ hyθ
    have : ∑ b, ((y θ).weights b - (x θ).weights b) *
        (d b (X.weights b) - d b (Y.weights b)) =
        (∑ b, (y θ).weights b * (d b (X.weights b) + e θ b) -
          ∑ b, (x θ).weights b * (d b (X.weights b) + e θ b)) +
        (∑ b, (x θ).weights b * (d b (Y.weights b) + e θ b) -
          ∑ b, (y θ).weights b * (d b (Y.weights b) + e θ b)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this]
    linarith
  have h₂ : ∑ θ, w.weights θ * ∑ b, ((y θ).weights b - (x θ).weights b) *
      (d b (X.weights b) - d b (Y.weights b)) =
      ∑ b, (Y.weights b - X.weights b) * (d b (X.weights b) - d b (Y.weights b)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [X, Y, hsum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have hpos (b : B) : 0 ≤ (Y.weights b - X.weights b) *
      (d b (X.weights b) - d b (Y.weights b)) := by
    rcases le_total (X.weights b) (Y.weights b) with h | h
    · exact mul_nonneg (sub_nonneg.2 h)
        (sub_nonneg.2 ((hd b).antitoneOn (hmem X b) (hmem Y b) h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 ((hd b).antitoneOn (hmem Y b) (hmem X b) h))
  rw [h₂] at h₁
  have h₀ := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hpos b).1
    (h₁.antisymm (Finset.sum_nonneg fun b _ => hpos b))
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun b => ?_)
  rcases mul_eq_zero.1 (h₀ b (Finset.mem_univ b)) with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact (hd b).injOn (hmem X b) (hmem Y b) (sub_eq_zero.1 h)

/-- **All equilibria give the same payoffs** in the case of
`iConvexComb_eq_of_isNashEquilibrium`: the average payoff of each class is the same. -/
theorem iConvexComb_payoff_eq_of_isNashEquilibrium [Finite Θ] [Finite B] {d : B → ℝ → ℝ}
    {e : Θ → B → ℝ} (hd : ∀ b, StrictAntiOn (d b) (Icc 0 1))
    (hx : (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium x)
    (hy : (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium y) (θ : Θ) :
    (x θ).iConvexComb ((loadGame w fun θ b s => d b s + e θ b).payoff x θ) =
      (y θ).iConvexComb ((loadGame w fun θ b s => d b s + e θ b).payoff y θ) := by
  have h : (loadGame w fun θ b s => d b s + e θ b).payoff x =
      (loadGame w fun θ b s => d b s + e θ b).payoff y := by
    funext ψ b
    simp only [loadGame, iConvexComb_eq_of_isNashEquilibrium hd hx hy]
  exact le_antisymm (h ▸ hy θ (x θ)) (h ▸ hx θ (y θ))

end Loads

end ClassGame

end

end GameTheoryLib
