module

public import GameTheoryLib.Population.Revision

import GameTheoryLib.MathlibExtras.GrowthTransform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Learning in rounds in a large population

The replicator dynamics and the Brown–von Neumann–Nash dynamics also have versions in rounds, where
the state jumps from one round to the next one. A number `κ` says how large the steps are. For a
large `κ`, the steps are small.

* In the replicator dynamics in rounds (`replicatorStep`), the share of an action is multiplied by
  `κ` plus its payoff, and then all shares are divided by the same number. A state stays as it is if
  and only if the dynamics in continuous time rest there (`replicatorStep_eq_iff`). If all actions
  are in use at the start and the states converge, then the limit is a Nash equilibrium
  (`isNashEquilibrium_of_tendsto_iterate`).
* In the other dynamics (`excessStep`), an action gets more users if it earns more than the average.
  A state stays as it is if and only if it is a Nash equilibrium (`excessStep_eq_iff`).

Let two agents meet at random, and let both get the same payoff. Then the average payoff grows in
each round of the replicator dynamics, except at the rest points (`groupPayoff_lt_replicatorStep`).
So all limit points are rest points (`replicatorStep_eq_of_mapClusterPt`). This holds for all step
sizes, also for large ones.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4,
equations (3.60) and (3.62), for one class with the mass one. The book does not treat the limits of
the versions in rounds.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} [Fintype A] {G : PopulationGame A} {κ : ℝ} {x z : StdSimplex ℝ A}

/-! ### The replicator dynamics in rounds -/

private theorem sum_mul_add (G : PopulationGame A) (κ : ℝ) (x : StdSimplex ℝ A) :
    ∑ a, x.weights a * (κ + G.payoff x a) = κ + G.groupPayoff x x := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype,
    one_mul, groupPayoff_eq_sum]

omit [Fintype A] in
/-- If `κ` plus each payoff is positive, then so is `κ` plus the average payoff. -/
theorem add_groupPayoff_pos [Finite A] (hκ : ∀ x a, 0 < κ + G.payoff x a) (x : StdSimplex ℝ A) :
    0 < κ + G.groupPayoff x x := by
  have := Fintype.ofFinite A
  rw [← sum_mul_add]
  have h (a : A) : 0 ≤ x.weights a * (κ + G.payoff x a) :=
    mul_nonneg (x.weights_nonneg a) (hκ x a).le
  refine (Finset.sum_nonneg fun a _ => h a).lt_of_ne' fun h₀ => ?_
  have h₁ := StdSimplex.total_of_fintype x
  rw [Finset.sum_eq_zero fun a ha => ?_] at h₁
  · exact zero_ne_one h₁
  · have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h a).1 h₀ a ha
    exact (mul_eq_zero.1 h₂).resolve_right (hκ x a).ne'

/-- **One round of the replicator dynamics.** The share of the action `a` is multiplied by
`κ + G.payoff x a` and divided by `κ` plus the average payoff.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.62), for one class with the mass one. -/
noncomputable def replicatorStep (G : PopulationGame A) (κ : ℝ) (hκ : ∀ x a, 0 < κ + G.payoff x a)
    (x : StdSimplex ℝ A) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a =>
    x.weights a * (κ + G.payoff x a) / (κ + G.groupPayoff x x)
  nonneg a := div_nonneg (mul_nonneg (x.weights_nonneg a) (hκ x a).le) (add_groupPayoff_pos hκ x).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, x.weights a * (κ + G.payoff x a) / (κ + G.groupPayoff x x) = 1
    rw [← Finset.sum_div, sum_mul_add, div_self (add_groupPayoff_pos hκ x).ne']

/-- The share of the action `a` after one round. -/
theorem weights_replicatorStep (hκ : ∀ x a, 0 < κ + G.payoff x a) (x : StdSimplex ℝ A) (a : A) :
    (G.replicatorStep κ hκ x).weights a =
      x.weights a * (κ + G.payoff x a) / (κ + G.groupPayoff x x) := by
  rfl

/-- In one round, a share changes by the drift of the replicator dynamics, divided by `κ` plus the
average payoff. -/
theorem weights_replicatorStep_sub (hκ : ∀ x a, 0 < κ + G.payoff x a) (x : StdSimplex ℝ A) (a : A) :
    (G.replicatorStep κ hκ x).weights a - x.weights a =
      drift G.imitationRule x a / (κ + G.groupPayoff x x) := by
  have := (add_groupPayoff_pos hκ x).ne'
  rw [weights_replicatorStep, drift_imitationRule]
  field_simp
  ring

/-- **Rest points.** A state stays as it is if and only if the replicator dynamics in continuous
time rest there. -/
theorem replicatorStep_eq_iff (hκ : ∀ x a, 0 < κ + G.payoff x a) :
    G.replicatorStep κ hκ x = x ↔ ∀ a, drift G.imitationRule x a = 0 := by
  have h (a : A) : (G.replicatorStep κ hκ x).weights a = x.weights a ↔
      drift G.imitationRule x a = 0 := by
    rw [← sub_eq_zero, weights_replicatorStep_sub,
      div_eq_zero_iff, or_iff_left (add_groupPayoff_pos hκ x).ne']
  simp only [← h]
  exact ⟨fun h a => by rw [h], fun h => StdSimplex.weights_inj.1 (Finsupp.ext h)⟩

/-- Each Nash equilibrium stays as it is. -/
theorem IsNashEquilibrium.replicatorStep_eq (h : G.IsNashEquilibrium x)
    (hκ : ∀ x a, 0 < κ + G.payoff x a) : G.replicatorStep κ hκ x = x :=
  (replicatorStep_eq_iff hκ).2 (drift_imitationRule_eq_zero h)

omit [Fintype A] in
private theorem continuous_average [Finite A] (hG : ∀ a, Continuous fun x => G.payoff x a) :
    Continuous fun x => G.groupPayoff x x :=
  (continuous_groupPayoff hG).comp (f := fun x : StdSimplex ℝ A => (x, x)) (by fun_prop)

/-- For continuous payoffs, the next state depends continuously on the present state. -/
theorem continuous_replicatorStep (hκ : ∀ x a, 0 < κ + G.payoff x a)
    (hG : ∀ a, Continuous fun x => G.payoff x a) : Continuous (G.replicatorStep κ hκ) := by
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous_iff.2
    (continuous_pi fun a => ?_)
  exact ((StdSimplex.continuous_weights_apply ℝ a).mul (continuous_const.add (hG a))).div
    (continuous_const.add (continuous_average hG)) fun x => (add_groupPayoff_pos hκ x).ne'

/-- An action that is in use stays in use. -/
theorem weights_iterate_pos (hκ : ∀ x a, 0 < κ + G.payoff x a) {a : A} (ha : 0 < x.weights a)
    (t : ℕ) : 0 < ((G.replicatorStep κ hκ)^[t] x).weights a := by
  induction t with
  | zero => exact ha
  | succ t ih =>
    rw [Function.iterate_succ_apply', weights_replicatorStep]
    exact div_pos (mul_pos ih (hκ _ a)) (add_groupPayoff_pos hκ _)

/-- **Limits are equilibria.** Let all actions be in use at the start. If the states converge, then
the limit is a Nash equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4, page
108, state this for the dynamics in continuous time. -/
theorem isNashEquilibrium_of_tendsto_iterate (hκ : ∀ x a, 0 < κ + G.payoff x a)
    (hG : ∀ a, Continuous fun x => G.payoff x a) (hx : ∀ a, 0 < x.weights a)
    (hz : Tendsto (fun t => (G.replicatorStep κ hκ)^[t] x) atTop (𝓝 z)) :
    G.IsNashEquilibrium z := by
  have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).t2Space
  have hfix : G.replicatorStep κ hκ z = z := by
    have h₁ := ((continuous_replicatorStep hκ hG).tendsto z).comp hz
    refine tendsto_nhds_unique h₁ ?_
    simp only [Function.comp_def, ← Function.iterate_succ_apply']
    exact hz.comp (tendsto_add_atTop_nat 1)
  refine isNashEquilibrium_iff_forall_payoff_le.2 fun a => ?_
  by_contra! ha
  -- From some round on, the share of `a` grows. So it does not disappear.
  have hev : ∀ᶠ t in atTop, G.groupPayoff ((G.replicatorStep κ hκ)^[t] x)
      ((G.replicatorStep κ hκ)^[t] x) < G.payoff ((G.replicatorStep κ hκ)^[t] x) a :=
    (((continuous_average hG).tendsto z).comp hz).eventually_lt (((hG a).tendsto z).comp hz) ha
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hle (t : ℕ) (ht : T ≤ t) : ((G.replicatorStep κ hκ)^[T] x).weights a ≤
      ((G.replicatorStep κ hκ)^[t] x).weights a := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      refine ih.trans ?_
      rw [Function.iterate_succ_apply', weights_replicatorStep,
        le_div_iff₀ (add_groupPayoff_pos hκ _)]
      exact mul_le_mul_of_nonneg_left (by linarith [hT t ht])
        (((G.replicatorStep κ hκ)^[t] x).weights_nonneg a)
  have hpos : 0 < z.weights a := (weights_iterate_pos hκ (hx a) T).trans_le
    (ge_of_tendsto (((StdSimplex.continuous_weights_apply ℝ a).tendsto z).comp hz)
      (eventually_atTop.2 ⟨T, hle⟩))
  have h₁ := (replicatorStep_eq_iff hκ).1 hfix a
  rw [drift_imitationRule] at h₁
  exact ha.ne' (sub_eq_zero.1 ((mul_eq_zero.1 h₁).resolve_left hpos.ne'))

/-! ### Two agents with the same payoff -/

section Common

variable {u : A → A → ℝ}

private theorem add_payoff_eq (u : A → A → ℝ) (κ : ℝ) (x : StdSimplex ℝ A) (a : A) :
    κ + (matching u).payoff x a = ∑ b, (κ + u a b) * x.weights b := by
  simp only [matching, iConvexComb_eq_univ_sum, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    StdSimplex.total_of_fintype, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

omit [Fintype A] in
/-- If `κ` plus each entry of the matrix is positive, then so is `κ` plus each payoff. -/
theorem add_payoff_matching_pos [Finite A] (hκ : ∀ a b, 0 < κ + u a b) (x : StdSimplex ℝ A)
    (a : A) : 0 < κ + (matching u).payoff x a := by
  have := Fintype.ofFinite A
  rw [add_payoff_eq]
  have h (b : A) : 0 ≤ (κ + u a b) * x.weights b := mul_nonneg (hκ a b).le (x.weights_nonneg b)
  refine (Finset.sum_nonneg fun b _ => h b).lt_of_ne' fun h₀ => ?_
  have h₁ := StdSimplex.total_of_fintype x
  rw [Finset.sum_eq_zero fun b hb => ?_] at h₁
  · exact zero_ne_one h₁
  · have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => h b).1 h₀ b hb
    exact (mul_eq_zero.1 h₂).resolve_left (hκ a b).ne'

private theorem add_groupPayoff_step (hκ : ∀ a b, 0 < κ + u a b) (x : StdSimplex ℝ A) :
    κ + (matching u).groupPayoff ((matching u).replicatorStep κ (add_payoff_matching_pos hκ) x)
      ((matching u).replicatorStep κ (add_payoff_matching_pos hκ) x) =
        ∑ a, ∑ b, (κ + u a b) *
          (x.weights a * (κ + (matching u).payoff x a) / (κ + (matching u).groupPayoff x x)) *
          (x.weights b * (κ + (matching u).payoff x b) / (κ + (matching u).groupPayoff x x)) := by
  rw [← sum_mul_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_payoff_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [weights_replicatorStep, weights_replicatorStep]
    ring

/-- **The average payoff never falls** in the replicator dynamics in rounds, if both agents always
get the same payoff. -/
theorem groupPayoff_le_replicatorStep (hκ : ∀ a b, 0 < κ + u a b) (hu : ∀ a b, u a b = u b a)
    (x : StdSimplex ℝ A) : (matching u).groupPayoff x x ≤
      (matching u).groupPayoff ((matching u).replicatorStep κ (add_payoff_matching_pos hκ) x)
        ((matching u).replicatorStep κ (add_payoff_matching_pos hκ) x) := by
  rw [← add_le_add_iff_left κ, add_groupPayoff_step hκ]
  exact le_quadratic_growth (fun a b => (hκ a b).le) (fun a b => by rw [hu]) x.weights_nonneg
    (StdSimplex.total_of_fintype x) (add_payoff_eq u κ x) (add_payoff_matching_pos hκ x)
    (add_groupPayoff_pos (add_payoff_matching_pos hκ) x) (sum_mul_add _ κ x)

/-- **The average payoff grows** in each round, except if the state stays as it is. -/
theorem groupPayoff_lt_replicatorStep (hκ : ∀ a b, 0 < κ + u a b) (hu : ∀ a b, u a b = u b a)
    (hx : (matching u).replicatorStep κ (add_payoff_matching_pos hκ) x ≠ x) :
    (matching u).groupPayoff x x <
      (matching u).groupPayoff ((matching u).replicatorStep κ (add_payoff_matching_pos hκ) x)
        ((matching u).replicatorStep κ (add_payoff_matching_pos hκ) x) := by
  rw [Ne, replicatorStep_eq_iff] at hx
  push Not at hx
  obtain ⟨a, ha⟩ := hx
  rw [drift_imitationRule] at ha
  rw [← add_lt_add_iff_left κ, add_groupPayoff_step hκ]
  exact lt_quadratic_growth (fun a b => (hκ a b).le) (fun a b => by rw [hu]) x.weights_nonneg
    (StdSimplex.total_of_fintype x) (add_payoff_eq u κ x) (add_payoff_matching_pos hκ x)
    (add_groupPayoff_pos (add_payoff_matching_pos hκ) x) (sum_mul_add _ κ x)
    (left_ne_zero_of_mul ha) fun h => right_ne_zero_of_mul ha (sub_eq_zero.2 (add_left_cancel h))

/-- **Limit points are rest points**, if both agents always get the same payoff. This holds for each
start and each step size. -/
theorem replicatorStep_eq_of_mapClusterPt (hκ : ∀ a b, 0 < κ + u a b) (hu : ∀ a b, u a b = u b a)
    (hz : MapClusterPt z atTop
      fun t => ((matching u).replicatorStep κ (add_payoff_matching_pos hκ))^[t] x) :
    (matching u).replicatorStep κ (add_payoff_matching_pos hκ) z = z := by
  let S := (matching u).replicatorStep κ (add_payoff_matching_pos hκ)
  let φ (x : StdSimplex ℝ A) : ℝ := (matching u).groupPayoff x x
  have hG := continuous_payoff_matching u
  have hφ : Continuous φ := continuous_average hG
  have hS : Continuous S := continuous_replicatorStep _ hG
  -- The average payoffs converge, and they have the same limit one round later.
  have hmono : Monotone fun t => φ (S^[t] x) := monotone_nat_of_le_succ fun t => by
    rw [Function.iterate_succ_apply']
    exact groupPayoff_le_replicatorStep hκ hu _
  have hbdd : BddAbove (range fun t => φ (S^[t] x)) :=
    (isCompact_range hφ).bddAbove.mono (range_comp_subset_range (fun t => S^[t] x) φ)
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have h₁ : φ z = ⨆ t, φ (S^[t] x) :=
    eq_of_nhds_neBot (ClusterPt.mono (hz.continuousAt_comp hφ.continuousAt) hlim)
  have h₂ : φ (S z) = ⨆ t, φ (S^[t] x) := by
    refine eq_of_nhds_neBot (ClusterPt.mono
      (hz.continuousAt_comp (f := fun x => φ (S x)) (hφ.comp hS).continuousAt) ?_)
    change Tendsto (fun t => φ (S (S^[t] x))) atTop _
    simp only [← Function.iterate_succ_apply']
    exact hlim.comp (tendsto_add_atTop_nat 1)
  by_contra h
  exact (groupPayoff_lt_replicatorStep hκ hu h).ne (h₁.trans h₂.symm)

end Common

/-! ### Actions that earn more than the average -/

private theorem add_sum_pos (hκ : 0 < κ) (x : StdSimplex ℝ A) :
    0 < κ + ∑ a, max 0 (G.payoff x a - G.groupPayoff x x) :=
  add_pos_of_pos_of_nonneg hκ (Finset.sum_nonneg fun _ _ => le_max_left _ _)

/-- **One round of the Brown–von Neumann–Nash dynamics.** An action gets more weight if it earns
more than the average.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.60), for one class with the mass one. -/
noncomputable def excessStep (G : PopulationGame A) (κ : ℝ) (hκ : 0 < κ) (x : StdSimplex ℝ A) :
    StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a =>
    (κ * x.weights a + max 0 (G.payoff x a - G.groupPayoff x x)) /
      (κ + ∑ b, max 0 (G.payoff x b - G.groupPayoff x x))
  nonneg a := div_nonneg (add_nonneg (mul_nonneg hκ.le (x.weights_nonneg a)) (le_max_left _ _))
    (add_sum_pos hκ x).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, (κ * x.weights a + max 0 (G.payoff x a - G.groupPayoff x x)) /
      (κ + ∑ b, max 0 (G.payoff x b - G.groupPayoff x x)) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, StdSimplex.total_of_fintype,
      mul_one, div_self (add_sum_pos hκ x).ne']

/-- The share of the action `a` after one round. -/
theorem weights_excessStep (hκ : 0 < κ) (x : StdSimplex ℝ A) (a : A) :
    (G.excessStep κ hκ x).weights a =
      (κ * x.weights a + max 0 (G.payoff x a - G.groupPayoff x x)) /
        (κ + ∑ b, max 0 (G.payoff x b - G.groupPayoff x x)) := by
  rfl

/-- In one round, a share changes by the drift of the excess payoff rule, divided by a positive
number. -/
theorem weights_excessStep_sub (hκ : 0 < κ) (x : StdSimplex ℝ A) (a : A) :
    (G.excessStep κ hκ x).weights a - x.weights a = drift G.excessPayoffRule x a /
      (κ + ∑ b, max 0 (G.payoff x b - G.groupPayoff x x)) := by
  have := (add_sum_pos (G := G) hκ x).ne'
  rw [weights_excessStep, drift_excessPayoffRule]
  field_simp
  ring

/-- **The state stays as it is exactly at the Nash equilibria.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), the
statement after (3.60). -/
theorem excessStep_eq_iff (hκ : 0 < κ) : G.excessStep κ hκ x = x ↔ G.IsNashEquilibrium x := by
  rw [← hasNashStationarity_excessPayoffRule x]
  have h (a : A) : (G.excessStep κ hκ x).weights a = x.weights a ↔
      drift G.excessPayoffRule x a = 0 := by
    rw [← sub_eq_zero, weights_excessStep_sub, div_eq_zero_iff,
      or_iff_left (add_sum_pos hκ x).ne']
  simp only [← h]
  exact ⟨fun h a => by rw [h], fun h => StdSimplex.weights_inj.1 (Finsupp.ext h)⟩

end

end GameTheoryLib.PopulationGame
