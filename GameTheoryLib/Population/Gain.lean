module

public import GameTheoryLib.MathlibExtras.SimplexFlow
public import GameTheoryLib.Population.ClassReplicator

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Lattice

/-!
# What the classes can gain

In a large population with several classes, the *gain* of a state is what all classes together would
earn more if each agent changed to a best action while the payoffs stayed as they are. The gain is
never negative. It is zero exactly at the equilibria (`gain_eq_zero_iff`). It is at least as large
as the advantage of each other state (`advantage_le_gain`).

If the payoffs are continuous or Lipschitz in the state, then so is the gain.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity MathlibExtras Set

variable {Θ : Type*} {A : Θ → Type*} {G : ClassGame Θ A} {w : Θ → ℝ}
  {x : ∀ θ, StdSimplex ℝ (A θ)}

/-- The highest payoff of the class `θ` in the state `x`. -/
@[expose] noncomputable def topPayoff (G : ClassGame Θ A) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) :
    ℝ :=
  ⨆ a, G.payoff x θ a

section Finite

variable [∀ θ, Finite (A θ)]

/-- No action earns more than the highest payoff. -/
theorem payoff_le_topPayoff (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
    G.payoff x θ a ≤ G.topPayoff x θ :=
  le_ciSup (finite_range _).bddAbove a

/-- No group of a class earns more than the highest payoff. -/
theorem iConvexComb_payoff_le_topPayoff (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ)
    (q : StdSimplex ℝ (A θ)) : q.iConvexComb (G.payoff x θ) ≤ G.topPayoff x θ := by
  have := Fintype.ofFinite (A θ)
  rw [iConvexComb_eq_univ_sum]
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (payoff_le_topPayoff x θ a) (q.weights_nonneg a)).trans_eq ?_
  rw [← Finset.sum_mul, q.total_of_fintype, one_mul]

/-- The highest payoff is the average payoff of a group if no other group does better. -/
theorem iConvexComb_payoff_eq_topPayoff_iff {θ : Θ} {q : StdSimplex ℝ (A θ)} :
    q.iConvexComb (G.payoff x θ) = G.topPayoff x θ ↔
      ∀ p : StdSimplex ℝ (A θ), p.iConvexComb (G.payoff x θ) ≤ q.iConvexComb (G.payoff x θ) := by
  refine ⟨fun h p => h ▸ iConvexComb_payoff_le_topPayoff x θ p, fun h =>
    (iConvexComb_payoff_le_topPayoff x θ q).antisymm ?_⟩
  obtain ⟨a, -⟩ := q.support_weights_nonempty
  have : Nonempty (A θ) := ⟨a⟩
  exact ciSup_le fun a => by simpa using h (.single a)

end Finite

variable [Fintype Θ]

/-- **The gain.** This is what all classes together can gain in the state `x` if the payoffs do not
change. The class `θ` has the weight `w θ`. -/
@[expose] noncomputable def gain (G : ClassGame Θ A) (w : Θ → ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) :
    ℝ :=
  ∑ θ, w θ * (G.topPayoff x θ - (x θ).iConvexComb (G.payoff x θ))

section Finite

variable [∀ θ, Finite (A θ)]

omit [Fintype Θ] in
private theorem term_nonneg (hw : ∀ θ, 0 ≤ w θ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) :
    0 ≤ w θ * (G.topPayoff x θ - (x θ).iConvexComb (G.payoff x θ)) :=
  mul_nonneg (hw θ) (sub_nonneg.2 (iConvexComb_payoff_le_topPayoff x θ (x θ)))

/-- The gain is never negative. -/
theorem gain_nonneg (hw : ∀ θ, 0 ≤ w θ) (x : ∀ θ, StdSimplex ℝ (A θ)) : 0 ≤ G.gain w x :=
  Finset.sum_nonneg fun θ _ => term_nonneg hw x θ

/-- The gain of a state is at least the advantage of each other state. -/
theorem advantage_le_gain (hw : ∀ θ, 0 ≤ w θ) (p x : ∀ θ, StdSimplex ℝ (A θ)) :
    G.advantage w p x ≤ G.gain w x :=
  Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (iConvexComb_payoff_le_topPayoff x θ (p θ)) _) (hw θ)

/-- **The gain is zero exactly at the equilibria.** -/
theorem gain_eq_zero_iff (hw : ∀ θ, 0 < w θ) : G.gain w x = 0 ↔ G.IsNashEquilibrium x := by
  rw [gain, Finset.sum_eq_zero_iff_of_nonneg fun θ _ => term_nonneg (fun θ => (hw θ).le) x θ]
  simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero, (hw _).ne', false_or, sub_eq_zero]
  exact forall_congr' fun θ => eq_comm.trans iConvexComb_payoff_eq_topPayoff_iff

/-- The gain is continuous in the state. -/
theorem continuous_gain (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) :
    Continuous (G.gain w) := by
  refine continuous_finsetSum _ fun θ _ => continuous_const.mul
    (Continuous.sub ?_ (continuous_iConvexComb_payoff_self hG θ))
  have := Fintype.ofFinite (A θ)
  rcases isEmpty_or_nonempty (A θ) with _ | _
  · simpa only [topPayoff, Real.iSup_of_isEmpty] using continuous_const
  · simp only [topPayoff, ← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun a _ => hG θ a

end Finite

variable [∀ θ, Fintype (A θ)]

/-- The highest payoff is Lipschitz in the state, if the payoffs are. -/
theorem isLipschitzOnStates_topPayoff (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (θ : Θ) : IsLipschitzOnStates fun x => G.topPayoff x θ := by
  choose K hK using hG θ
  have h (x y : ∀ θ, StdSimplex ℝ (A θ)) :
      G.topPayoff x θ - G.topPayoff y θ ≤ (∑ a, |K a|) * ∑ ψ, l1Dist (x ψ) (y ψ) := by
    obtain ⟨a₀, -⟩ := (x θ).support_weights_nonempty
    have : Nonempty (A θ) := ⟨a₀⟩
    rw [sub_le_iff_le_add]
    refine ciSup_le fun a => ?_
    have h₁ := (le_abs_self _).trans ((hK a x y).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun a => |K a|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
          (Finset.sum_nonneg fun ψ _ => l1Dist_nonneg (x ψ) (y ψ))))
    linarith [payoff_le_topPayoff (G := G) y θ a]
  refine ⟨∑ a, |K a|, fun x y => abs_sub_le_iff.2 ⟨h x y, ?_⟩⟩
  simpa only [l1Dist, abs_sub_comm] using h y x

/-- The gain is Lipschitz in the state, if the payoffs are. -/
theorem isLipschitzOnStates_gain (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) :
    IsLipschitzOnStates (G.gain w) := by
  refine IsLipschitzOnStates.sum _ fun θ _ => (IsLipschitzOnStates.const _).mul
    ((isLipschitzOnStates_topPayoff hG θ).sub ?_)
  simp only [iConvexComb_eq_univ_sum]
  exact IsLipschitzOnStates.sum _ fun a _ => (IsLipschitzOnStates.weights θ a).mul (hG θ a)

end

end GameTheoryLib.ClassGame
