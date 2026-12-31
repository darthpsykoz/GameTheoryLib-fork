module

public import GameTheoryLib.MathlibExtras.GibbsLaw
public import GameTheoryLib.NormalForm.Potential.Basic

import GameTheoryLib.MathlibExtras.MixingChain
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.OrderClosed

/-!
# Players who sometimes make mistakes

In each step, one player is drawn at random and chooses a new action. An action has a probability
proportional to `exp (u / η)`, where `u` is its payoff against the actions of the others. So the
player mostly chooses good actions, but each mistake is possible. The number `η > 0` is the noise.

In a game with an exact potential `Φ`, the law of the play converges to the Gibbs law of `Φ`, from
every start. So with little noise, the play is almost always at a profile where the potential is
maximal. This selects some of the pure Nash equilibria.

## References

* `[LT11]`, §5.4
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter MathlibExtras
open scoped Topology

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} [∀ i, Fintype (G.strategy i)]
  [∀ i, Nonempty (G.strategy i)] {Φ : G.Profile → ℝ} {η : ℝ} {m : StdSimplex ℝ N}
  {σ τ : G.Profile}

/-- One step of the play with the noise `η`: the law `m` draws a player, who chooses the action `a`
with a probability proportional to `exp (u / η)`. Here `u` is the payoff of `a` if the others do not
change.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(5.14). -/
noncomputable def logitStep (G : StrategicGame N ℝ) [∀ i, Fintype (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (η : ℝ) (m : StdSimplex ℝ N) (σ : G.Profile) :
    StdSimplex ℝ G.Profile :=
  m.iConvexComb fun i => (gibbs η fun a => G.payoff (deviate σ i a) i).map (deviate σ i)

/-- The average of `f` after one step: first draw the player, then the action. -/
theorem iConvexComb_logitStep (η : ℝ) (m : StdSimplex ℝ N)
    (σ : G.Profile) (f : G.Profile → ℝ) :
    (G.logitStep η m σ).iConvexComb f = m.iConvexComb fun i =>
      (gibbs η fun a => G.payoff (deviate σ i a) i).iConvexComb fun a => f (deviate σ i a) := by
  rw [logitStep, ← iConvexComb_assoc]
  simp only [iConvexComb_map]

/-- The probability of a step from `σ` to `τ`. Only one player can change. -/
theorem logitStep_weights (η : ℝ) (m : StdSimplex ℝ N) (σ τ : G.Profile) :
    (G.logitStep η m σ).weights τ = m.iConvexComb fun i =>
      open Classical in if deviate σ i (τ i) = τ then
        (gibbs η fun a => G.payoff (deviate σ i a) i).weights (τ i) else 0 := by
  classical
  rw [logitStep, weights_iConvexComb_apply]
  congr 1
  funext i
  split_ifs with h
  · conv_lhs => rw [← h]
    exact Finsupp.mapDomain_apply_of_injective (Function.update_injective σ i) _ _
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨a, rfl⟩
    exact h (by rw [deviate_self])

/-- A player who can be drawn chooses each action with a positive probability. -/
theorem logitStep_weights_pos [Finite N] (η : ℝ) {i : N} (hm : 0 < m.weights i) (σ : G.Profile)
    (a : G.strategy i) : 0 < (G.logitStep η m σ).weights (deviate σ i a) := by
  classical
  let := Fintype.ofFinite N
  rw [logitStep_weights, iConvexComb_eq_univ_sum]
  refine Finset.sum_pos' (fun j _ => mul_nonneg (m.weights_nonneg j) ?_)
    ⟨i, Finset.mem_univ i, mul_pos hm ?_⟩
  · split_ifs
    exacts [(gibbs_weights_pos _ _ _).le, le_rfl]
  · rw [deviate_self, ite_eq_left rfl]
    exact gibbs_weights_pos _ _ _

variable [Fintype N]

/-- **The flows cancel each other.** In the Gibbs law of the potential, a step from `σ` to `τ` is as
frequent as a step from `τ` to `σ`.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Proposition
151, which only counts how many players choose each action. -/
theorem IsExactPotential.gibbs_mul_logitStep (hΦ : G.IsExactPotential Φ) (η : ℝ)
    (m : StdSimplex ℝ N) (σ τ : G.Profile) :
    (gibbs η Φ).weights σ * (G.logitStep η m σ).weights τ =
      (gibbs η Φ).weights τ * (G.logitStep η m τ).weights σ := by
  classical
  simp only [logitStep_weights, ← iConvexComb_const_mul]
  congr 1
  funext i
  by_cases h : deviate σ i (τ i) = τ
  · have h' : deviate τ i (σ i) = σ := by rw [← h]; simp [deviate]
    have hdev (a : G.strategy i) : deviate τ i a = deviate σ i a := by rw [← h]; simp [deviate]
    have hpot := hΦ σ i (τ i)
    rw [h] at hpot
    rw [ite_eq_left h, ite_eq_left h', gibbs_weights_eq, gibbs_weights_eq, gibbs_weights_eq,
      gibbs_weights_eq]
    simp only [hdev]
    rw [h, deviate_eq_self, div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add,
      ← add_div, ← add_div, show Φ σ + G.payoff τ i = Φ τ + G.payoff σ i by linarith]
  · have h' : ¬deviate τ i (σ i) = σ := fun h' => h (by rw [← h']; simp [deviate])
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

/-- The Gibbs law of the potential is stationary. -/
theorem IsExactPotential.gibbs_iConvexComb_logitStep (hΦ : G.IsExactPotential Φ) (η : ℝ)
    (m : StdSimplex ℝ N) : (gibbs η Φ).iConvexComb (G.logitStep η m) = gibbs η Φ :=
  iConvexComb_eq_self_of_reversible (hΦ.gibbs_mul_logitStep η m)

/-- The law of the play after `n` steps, if the law `p` draws the first profile. -/
noncomputable def logitLaw (G : StrategicGame N ℝ) [∀ i, Fintype (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (η : ℝ) (m : StdSimplex ℝ N) (p : StdSimplex ℝ G.Profile)
    (n : ℕ) : StdSimplex ℝ G.Profile :=
  (fun q : StdSimplex ℝ G.Profile => q.iConvexComb (G.logitStep η m))^[n] p

omit [Fintype N] in
/-- The law after `n` steps comes from `n` applications of the same map. -/
theorem logitLaw_eq_iterate (p : StdSimplex ℝ G.Profile) (n : ℕ) :
    G.logitLaw η m p n =
      (fun q : StdSimplex ℝ G.Profile => q.iConvexComb (G.logitStep η m))^[n] p := by
  rfl

omit [Fintype N] in
/-- A stationary law does not change. -/
theorem logitLaw_eq_self {p : StdSimplex ℝ G.Profile} (hp : p.iConvexComb (G.logitStep η m) = p)
    (n : ℕ) : G.logitLaw η m p n = p := by
  exact Function.iterate_fixed hp n

omit [Fintype N] in
@[simp]
theorem logitLaw_zero (p : StdSimplex ℝ G.Profile) : G.logitLaw η m p 0 = p := by
  rfl

omit [Fintype N] in
/-- The law after one more step. -/
theorem logitLaw_succ (p : StdSimplex ℝ G.Profile) (n : ℕ) :
    G.logitLaw η m p (n + 1) = (G.logitLaw η m p n).iConvexComb (G.logitStep η m) := by
  exact Function.iterate_succ_apply' _ _ _

/-- **The law of the play converges** to the Gibbs law of the potential, from every start. Each
player is drawn with a positive probability. -/
theorem IsExactPotential.tendsto_logitLaw (hΦ : G.IsExactPotential Φ) (η : ℝ)
    (hm : ∀ i, 0 < m.weights i) (p : StdSimplex ℝ G.Profile) (σ : G.Profile) :
    Tendsto (fun n => (G.logitLaw η m p n).weights σ) atTop (𝓝 ((gibbs η Φ).weights σ)) := by
  classical
  have hN : Nonempty N := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using m.total_of_fintype
  refine tendsto_iterate_iConvexComb (fun σ => ?_) (fun σ τ => ?_)
    (hΦ.gibbs_iConvexComb_logitStep η m) p σ
  · obtain ⟨i⟩ := hN
    simpa using logitStep_weights_pos (G := G) η (hm i) σ (σ i)
  · have h (s : Finset N) : Relation.ReflTransGen
        (fun σ τ => 0 < (G.logitStep η m σ).weights τ) σ (s.piecewise τ σ) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.piecewise_empty]
      | insert j t _ ih =>
        rw [Finset.piecewise_insert]
        exact ih.tail (logitStep_weights_pos η (hm j) _ _)
    simpa using h Finset.univ

open Classical in
/-- **Little noise selects the highest potential.** For each `ε > 0`, if the noise is small enough,
then after a long time the play is at a profile with the highest potential with a probability of
more than `1 - ε`. This holds for every start.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Proposition
152, on the time that this takes. For the time, see `LogitTime`. -/
theorem IsExactPotential.exists_forall_eventually_lt (hΦ : G.IsExactPotential Φ)
    (hm : ∀ i, 0 < m.weights i) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ p, ∀ᶠ n in atTop,
      1 - ε < ∑ σ with ∀ τ, Φ τ ≤ Φ σ, (G.logitLaw η m p n).weights σ := by
  have hlim : Tendsto (fun η => ∑ σ with ∀ τ, Φ τ ≤ Φ σ, (gibbs η Φ).weights σ) (𝓝[>] 0)
      (𝓝 1) := by
    have h := tendsto_finsetSum ({σ | ∀ τ, Φ τ ≤ Φ σ} : Finset G.Profile) fun σ _ =>
      tendsto_gibbs_weights Φ σ
    convert h using 2
    obtain ⟨σ, hσ⟩ := Finite.exists_max Φ
    have hcard : (({σ | ∀ τ, Φ τ ≤ Φ σ} : Finset G.Profile).card : ℝ) ≠ 0 := by
      have : σ ∈ ({σ | ∀ τ, Φ τ ≤ Φ σ} : Finset G.Profile) := by simpa using hσ
      exact_mod_cast (Finset.card_pos.2 ⟨σ, this⟩).ne'
    rw [Finset.sum_congr rfl fun σ hσ => ite_eq_left (Finset.mem_filter.1 hσ).2, Finset.sum_const,
      nsmul_eq_mul, mul_one_div_cancel hcard]
  have hev := hlim.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η₀, hη₀, h⟩ := hev
  refine ⟨η₀, hη₀, fun η h₀ h₁ p => ?_⟩
  exact (tendsto_finsetSum _ fun σ _ => hΦ.tendsto_logitLaw η hm p σ).eventually
    (lt_mem_nhds (h (by rwa [Real.dist_eq, sub_zero, abs_of_pos h₀]) h₀))

/-- A profile with the highest potential is a pure Nash equilibrium. So
`IsExactPotential.exists_forall_eventually_lt` says that the play mostly is at an equilibrium. -/
theorem IsExactPotential.isNashEquilibrium_of_forall_le {N : Type*} [DecidableEq N]
    {G : StrategicGame N ℝ} {Φ : G.Profile → ℝ} (hΦ : G.IsExactPotential Φ) {σ : G.Profile}
    (hσ : ∀ τ, Φ τ ≤ Φ σ) : G.IsNashEquilibrium σ :=
  (hΦ.isOrdinalPotential.isNashEquilibrium_iff σ).2 fun _ _ => hσ _

end

end GameTheoryLib.StrategicGame
