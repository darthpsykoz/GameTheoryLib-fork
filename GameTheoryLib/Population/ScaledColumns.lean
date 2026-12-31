module

public import GameTheoryLib.Population.Convergence

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiply the columns of a game by positive numbers

Two agents meet at random. Multiply the payoffs of all actions against the action `b` by a number
`d b > 0`. Then the replicator dynamics do not change much: if we also multiply the shares by these
numbers, then the new shares follow the old dynamics, but with another speed.

So let `p` be a state such that the state with the new shares is globally evolutionarily stable in
the old game. Then `p` attracts all paths of the new game that use all actions of `p`
(`tendsto_scaledColumns`), and paths that start close to `p` stay close to it
(`eventually_forall_mem_scaledColumns`). But `p` does not have to be evolutionarily stable in the
new game, see `GameTheoryLib.Examples.Population.StableWithoutBarrier`.

The change of the shares is well known in the literature. The proofs here are our own.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} [Fintype A] {u : A → A → ℝ} {d : A → ℝ} {p : StdSimplex ℝ A}
  {x : ℝ → StdSimplex ℝ A}

private theorem sum_mul_weights_pos (hd : ∀ a, 0 < d a) (x : StdSimplex ℝ A) :
    0 < ∑ a, d a * x.weights a := by
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 x.weights_ne_zero
  exact Finset.sum_pos' (fun b _ => mul_nonneg (hd b).le (x.weights_nonneg b))
    ⟨a, Finset.mem_univ a, mul_pos (hd a)
      ((x.weights_nonneg a).lt_of_ne' (Finsupp.mem_support_iff.1 ha))⟩

/-- Multiply each share `x a` by the positive number `d a`, and divide by the sum. -/
noncomputable def rescale (d : A → ℝ) (hd : ∀ a, 0 < d a) (x : StdSimplex ℝ A) :
    StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a => d a * x.weights a / ∑ b, d b * x.weights b
  nonneg a := div_nonneg (mul_nonneg (hd a).le (x.weights_nonneg a)) (sum_mul_weights_pos hd x).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, d a * x.weights a / ∑ b, d b * x.weights b = 1
    rw [← Finset.sum_div]
    exact div_self (sum_mul_weights_pos hd x).ne'

/-- The new shares. -/
theorem weights_rescale (hd : ∀ a, 0 < d a) (x : StdSimplex ℝ A) (a : A) :
    (rescale d hd x).weights a = d a * x.weights a / ∑ b, d b * x.weights b := by rfl

/-- The new share of an action is positive if and only if the old one is. -/
theorem weights_rescale_pos_iff (hd : ∀ a, 0 < d a) (x : StdSimplex ℝ A) (a : A) :
    0 < (rescale d hd x).weights a ↔ 0 < x.weights a := by
  rw [weights_rescale, div_pos_iff_of_pos_right (sum_mul_weights_pos hd x),
    mul_pos_iff_of_pos_left (hd a)]

/-- The change of the shares can be undone. -/
theorem rescale_inv_rescale (hd : ∀ a, 0 < d a) (x : StdSimplex ℝ A) :
    rescale (fun a => (d a)⁻¹) (fun a => inv_pos.2 (hd a)) (rescale d hd x) = x := by
  have hS := (sum_mul_weights_pos hd x).ne'
  have h (a : A) : (d a)⁻¹ * (rescale d hd x).weights a =
      x.weights a / ∑ b, d b * x.weights b := by
    rw [weights_rescale]
    have := (hd a).ne'
    field_simp
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
  rw [weights_rescale]
  simp only [h]
  rw [← Finset.sum_div, x.total_of_fintype, div_div_div_cancel_right₀ hS, div_one]

/-- The new shares depend continuously on the old ones. -/
theorem continuous_rescale (hd : ∀ a, 0 < d a) : Continuous (rescale d hd) := by
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous_iff.2
    (continuous_pi fun a => ?_)
  exact (continuous_const.mul (StdSimplex.continuous_weights_apply ℝ a)).div₀
    (continuous_finsetSum _ fun b _ =>
      continuous_const.mul (StdSimplex.continuous_weights_apply ℝ b))
    fun x => (sum_mul_weights_pos hd x).ne'

/-- The old game, with another speed. -/
private noncomputable def fastGame (u : A → A → ℝ) (d : A → ℝ) : PopulationGame A where
  payoff y a := (∑ b, (d b)⁻¹ * y.weights b)⁻¹ * (matching u).payoff y a

private theorem continuous_payoff_fastGame (hd : ∀ a, 0 < d a) (a : A) :
    Continuous fun y => (fastGame u d).payoff y a :=
  ((continuous_finsetSum _ fun b _ =>
    continuous_const.mul (StdSimplex.continuous_weights_apply ℝ b)).inv₀ fun y =>
      (sum_mul_weights_pos (fun b => inv_pos.2 (hd b)) y).ne').mul (continuous_payoff_matching u a)

private theorem groupPayoff_fastGame (y z : StdSimplex ℝ A) :
    (fastGame u d).groupPayoff y z =
      (∑ b, (d b)⁻¹ * z.weights b)⁻¹ * (matching u).groupPayoff y z := by
  simp only [groupPayoff_eq_sum, fastGame, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The new shares follow the replicator dynamics of the old game, with another speed. -/
private theorem isReplicatorSolution_rescale (hd : ∀ a, 0 < d a)
    (hx : (matching fun a b => u a b * d b).IsReplicatorSolution x) :
    (fastGame u d).IsReplicatorSolution fun t => rescale d hd (x t) := by
  intro t ht a
  set S := ∑ b, d b * (x t).weights b with hS
  have hS₀ : 0 < S := sum_mul_weights_pos hd (x t)
  set P := (matching fun a b => u a b * d b).payoff (x t) with hP
  set m := (matching fun a b => u a b * d b).groupPayoff (x t) (x t)
  have hspeed : (∑ b, (d b)⁻¹ * (rescale d hd (x t)).weights b)⁻¹ = S := by
    have h (b : A) : (d b)⁻¹ * (rescale d hd (x t)).weights b = (x t).weights b / S := by
      rw [weights_rescale, ← hS]
      have := (hd b).ne'
      field_simp
    simp only [h]
    rw [← Finset.sum_div, (x t).total_of_fintype, one_div, inv_inv]
  have hpay (b : A) : (fastGame u d).payoff (rescale d hd (x t)) b = P b := by
    change (∑ b, (d b)⁻¹ * (rescale d hd (x t)).weights b)⁻¹ * _ = _
    rw [hspeed, hP]
    simp only [matching, iConvexComb_eq_univ_sum, weights_rescale, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hS]
    field_simp
  have h₁ := (hx t ht a).const_mul (d a)
  have h₂ : HasDerivWithinAt (fun s => ∑ b, d b * (x s).weights b)
      (∑ b, d b * ((x t).weights b * (P b - m))) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun b _ => (hx t ht b).const_mul (d b)
  refine (h₁.fun_div h₂ hS₀.ne').congr_deriv ?_
  have h₃ : (fastGame u d).groupPayoff (rescale d hd (x t)) (rescale d hd (x t)) =
      (∑ b, d b * ((x t).weights b * P b)) / S := by
    rw [groupPayoff_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hpay, weights_rescale, ← hS]
    ring
  have h₄ : ∑ b, d b * ((x t).weights b * (P b - m)) =
      ∑ b, d b * ((x t).weights b * P b) - S * m := by
    rw [hS, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h₃, h₄, hpay, weights_rescale, ← hS]
  field_simp
  ring

private theorem IsGloballyEvolutionarilyStable.fastGame (hd : ∀ a, 0 < d a)
    (hp : (matching u).IsGloballyEvolutionarilyStable p) :
    (fastGame u d).IsGloballyEvolutionarilyStable p := fun y hy => by
  rw [groupPayoff_fastGame, groupPayoff_fastGame]
  exact mul_lt_mul_of_pos_left (hp y hy)
    (inv_pos.2 (sum_mul_weights_pos (fun b => inv_pos.2 (hd b)) y))

/-- **A state that attracts after a change of the columns.** Let the state with the shares
`d a * p a`, divided by their sum, be globally evolutionarily stable. Then `p` attracts all paths of
the replicator dynamics for the payoffs `u a b * d b` that use all actions of `p`. -/
theorem tendsto_scaledColumns (hd : ∀ a, 0 < d a)
    (hp : (matching u).IsGloballyEvolutionarilyStable (rescale d hd p))
    (hx : (matching fun a b => u a b * d b).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < p.weights a → 0 < (x 0).weights a) : Tendsto x atTop (𝓝 p) := by
  have h₁ := (hp.fastGame hd).tendsto (continuous_payoff_fastGame hd)
    (isReplicatorSolution_rescale hd hx) fun a ha =>
      (weights_rescale_pos_iff hd _ a).2 (h₀ a ((weights_rescale_pos_iff hd _ a).1 ha))
  have h₂ := ((continuous_rescale fun a => inv_pos.2 (hd a)).tendsto _).comp h₁
  rw [rescale_inv_rescale] at h₂
  exact h₂.congr fun t => rescale_inv_rescale hd (x t)

/-- **This state is also stable**: paths of the replicator dynamics that start close to `p` stay
close to it. -/
theorem eventually_forall_mem_scaledColumns (hd : ∀ a, 0 < d a)
    (hp : (matching u).IsGloballyEvolutionarilyStable (rescale d hd p))
    {U : Set (StdSimplex ℝ A)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 p, ∀ x, (matching fun a b => u a b * d b).IsReplicatorSolution x → x 0 = y →
      ∀ t, 0 ≤ t → x t ∈ U := by
  have hcont := (continuous_rescale fun a => inv_pos.2 (hd a)).tendsto (rescale d hd p)
  rw [rescale_inv_rescale] at hcont
  have h₁ := (hp.fastGame hd).isEvolutionarilyStable.eventually_forall_mem
    (continuous_payoff_fastGame hd) (hcont hU)
  filter_upwards [((continuous_rescale hd).tendsto p).eventually h₁] with y hy x hx hxy t ht
  have h₂ := hy _ (isReplicatorSolution_rescale hd hx) (congrArg _ hxy) t ht
  rwa [mem_preimage, rescale_inv_rescale] at h₂

end

end GameTheoryLib.PopulationGame
