module

public import GameTheoryLib.MathlibExtras.SimplexFlow
public import GameTheoryLib.Population.ClassReplicator

import GameTheoryLib.MathlibExtras.Dissipation
import GameTheoryLib.MathlibExtras.SimplexFlowStart
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.ProjIcc

/-!
# Rules for changing the action with several classes

The agents of a large population belong to different classes, and they change their actions from
time to time. A rule says for each class at which rate its members switch from one action to another
one. The *drift* of an action is the inflow minus the outflow.

Each class can use its own rule for one population, such as the excess payoff rule or the comparison
rule (`perClass`). If the rule of each class rests exactly at the equilibria, then the whole
population rests exactly at the equilibria (`hasNashStationarity_perClass`). For Lipschitz rates,
there is a path from each start (`exists_isRevisionPath`).

Suppose that there is a *potential*: a function of the state that changes at the rate of the
payoffs. Then all limit points of a path are equilibria
(`IsRevisionPath.isNashEquilibrium_of_mapClusterPt`).
One case are load games: all classes choose between the same places, and the payoff is a common
part, plus a number for the class and the place. If the common part falls with the load, then the
loads converge to the loads of the equilibria from *each* start (`IsRevisionPath.tendsto_loads`).
For the replicator dynamics, this needs a start that uses the actions of an equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4, for
the rules and their rest points. The book gives no proofs.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {Θ : Type*} {A : Θ → Type*} {G : ClassGame Θ A}
  {ρ : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → A θ → ℝ}
  {R : ∀ θ, PopulationGame (A θ) → StdSimplex ℝ (A θ) → A θ → A θ → ℝ}
  {x z : ∀ θ, StdSimplex ℝ (A θ)} {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)}

/-- The game of the class `θ` while the payoffs stay as they are in the state `x`. -/
@[expose] def oneClass (G : ClassGame Θ A) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) :
    PopulationGame (A θ) where
  payoff _ := G.payoff x θ

/-- Each class uses its own rule for one population, with the present payoffs. -/
@[expose] def perClass (R : ∀ θ, PopulationGame (A θ) → StdSimplex ℝ (A θ) → A θ → A θ → ℝ)
    (G : ClassGame Θ A) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) : A θ → A θ → ℝ :=
  R θ (G.oneClass x θ) (x θ)

/-- A state is an equilibrium if and only if each class is in equilibrium for the present
payoffs. -/
theorem isNashEquilibrium_iff_forall_oneClass :
    G.IsNashEquilibrium x ↔ ∀ θ, (G.oneClass x θ).IsNashEquilibrium (x θ) :=
  Iff.rfl

section Drift

variable [∀ θ, Fintype (A θ)]

/-- The inflow minus the outflow of the action `a` of the class `θ` in the state `x`. The members of
the class switch from `b` to `a` at the rate `ρ x θ b a`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(3.56)–(3.58). -/
@[expose] def drift (ρ : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → A θ → ℝ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) : ℝ :=
  PopulationGame.drift (fun _ => ρ x θ) (x θ) a

/-- The path `y` follows the drift of the rule `ρ` for all times `t ≥ 0`. -/
@[expose] def IsRevisionPath (ρ : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → A θ → ℝ)
    (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  ∀ t, 0 ≤ t → ∀ θ a,
    HasDerivWithinAt (fun s => (y s θ).weights a) (drift ρ (y t) θ a) (Ici 0) t

/-- The drift is zero exactly at the Nash equilibria. -/
@[expose] def HasNashStationarity (G : ClassGame Θ A)
    (ρ : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → A θ → ℝ) : Prop :=
  ∀ x, (∀ θ a, drift ρ x θ a = 0) ↔ G.IsNashEquilibrium x

/-- If the drift of a class is not zero, then the present payoffs of this class increase along the
drift. -/
@[expose] def HasPositiveCorrelation (G : ClassGame Θ A)
    (ρ : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → A θ → ℝ) : Prop :=
  ∀ x θ, (∃ a, drift ρ x θ a ≠ 0) → 0 < ∑ a, drift ρ x θ a * G.payoff x θ a

/-- The shares of each class always add up to one, so the drift of each class adds up to zero. -/
theorem sum_drift (ρ : (∀ θ, StdSimplex ℝ (A θ)) → ∀ θ, A θ → A θ → ℝ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) : ∑ a, drift ρ x θ a = 0 :=
  PopulationGame.sum_drift _ _

/-- The drift only depends on the rates in the present state. -/
theorem drift_perClass (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
    drift (perClass R G) x θ a = PopulationGame.drift (R θ (G.oneClass x θ)) (x θ) a :=
  rfl

/-- **The rest points of the whole population.** If the rule of each class rests exactly at the
equilibria of the games with one class, then the population rests exactly at the equilibria. The
classes can use different rules. -/
theorem hasNashStationarity_perClass (h : ∀ θ H, PopulationGame.HasNashStationarity H (R θ H)) :
    G.HasNashStationarity (perClass R G) :=
  fun x => forall_congr' fun θ => h θ (G.oneClass x θ) (x θ)

/-- If the rule of each class has positive correlation, then so has the rule of the population. -/
theorem hasPositiveCorrelation_perClass
    (h : ∀ θ H, PopulationGame.HasPositiveCorrelation H (R θ H)) :
    G.HasPositiveCorrelation (perClass R G) :=
  fun x θ => h θ (G.oneClass x θ) (x θ)

/-- **The Brown–von Neumann–Nash dynamics** rest exactly at the equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.59) and the statement after (3.60), with all masses equal to one. -/
theorem hasNashStationarity_excessPayoffRule :
    G.HasNashStationarity (perClass (fun _ H => H.excessPayoffRule) G) :=
  hasNashStationarity_perClass fun _ _ => PopulationGame.hasNashStationarity_excessPayoffRule

/-- **The generalized Smith dynamics** rest exactly at the equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.63) and the statement after it, for exponents `γ ≥ 1`. Each class can have its own exponent. -/
theorem hasNashStationarity_comparisonRule {γ : Θ → ℝ} (hγ : ∀ θ, 0 < γ θ) :
    G.HasNashStationarity (perClass (fun θ H => H.comparisonRule (γ θ)) G) :=
  hasNashStationarity_perClass fun θ _ => PopulationGame.hasNashStationarity_comparisonRule (hγ θ)

/-- If all classes imitate, then the paths are the paths of the replicator dynamics. -/
theorem isRevisionPath_imitationRule_iff :
    IsRevisionPath (perClass (fun _ H => H.imitationRule) G) y ↔ G.IsReplicatorPath y := by
  simp only [IsRevisionPath, IsReplicatorPath, drift_perClass, PopulationGame.drift_imitationRule]
  rfl

/-! ### Continuous rates and Lipschitz rates -/

/-- If the rates are continuous in the state, then so is the drift. -/
theorem continuous_drift (hρ : ∀ θ b a, Continuous fun x => ρ x θ b a) (θ : Θ) (a : A θ) :
    Continuous fun x => drift ρ x θ a := by
  have h (a : A θ) : Continuous fun x : ∀ θ, StdSimplex ℝ (A θ) => (x θ).weights a :=
    (StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ)
  exact (continuous_finsetSum _ fun b _ => (h b).mul (hρ θ b a)).sub
    ((h a).mul (continuous_finsetSum _ fun b _ => hρ θ a b))

omit [∀ θ, Fintype (A θ)] in
/-- The rates of the excess payoff rule are continuous in the state. -/
theorem continuous_excessPayoffRule [∀ θ, Finite (A θ)]
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (θ : Θ) (b a : A θ) :
    Continuous fun x => (G.oneClass x θ).excessPayoffRule (x θ) b a :=
  continuous_const.max ((hG θ a).sub (continuous_iConvexComb_payoff_self hG θ))

omit [∀ θ, Fintype (A θ)] in
/-- The rates of the comparison rule are continuous in the state. -/
theorem continuous_comparisonRule (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) {γ : ℝ}
    (hγ : 0 ≤ γ) (θ : Θ) (b a : A θ) :
    Continuous fun x => (G.oneClass x θ).comparisonRule γ (x θ) b a :=
  (continuous_const.max ((hG θ a).sub (hG θ b))).rpow_const fun _ => .inr hγ

variable [Fintype Θ]

private theorem isLipschitz_drift (hρ : ∀ θ b a, IsLipschitzOnStates fun x => ρ x θ b a) (θ : Θ)
    (a : A θ) : IsLipschitzOnStates fun x => drift ρ x θ a :=
  (IsLipschitzOnStates.sum _ fun b _ => (IsLipschitzOnStates.weights θ b).mul (hρ θ b a)).sub
    ((IsLipschitzOnStates.weights θ a).mul (IsLipschitzOnStates.sum _ fun b _ => hρ θ a b))

/-- **Existence of paths.** If the rates are Lipschitz in the state and never negative, then a path
starts at each state. -/
theorem exists_isRevisionPath (hρ : ∀ θ b a, IsLipschitzOnStates fun x => ρ x θ b a)
    (hρ₀ : ∀ x θ b a, 0 ≤ ρ x θ b a) (p : ∀ θ, StdSimplex ℝ (A θ)) :
    ∃ y, IsRevisionPath ρ y ∧ y 0 = p := by
  obtain ⟨y, hy₀, hy⟩ := exists_simplexPath (isLipschitz_drift hρ) (sum_drift ρ) (fun x θ a ha => by
    rw [drift, PopulationGame.drift, ha, zero_mul, sub_zero]
    exact Finset.sum_nonneg fun b _ => mul_nonneg ((x θ).weights_nonneg b) (hρ₀ x θ b a)) p
  exact ⟨y, hy, hy₀⟩

/-- **Paths do not meet.** If the rates are Lipschitz in the state, then two paths that are in the
same state at one time are in the same state at each time. In particular, only one path starts at
each state. -/
theorem IsRevisionPath.eq_of_eq (hρ : ∀ θ b a, IsLipschitzOnStates fun x => ρ x θ b a)
    {z : ℝ → ∀ θ, StdSimplex ℝ (A θ)} (hy : IsRevisionPath ρ y) (hz : IsRevisionPath ρ z) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : y s = z s) : y t = z t :=
  IsSimplexPath.eq_of_eq (isLipschitz_drift hρ) hy hz hs ht h

/-- For each fixed time, the present state depends continuously on the start, if the rates are
Lipschitz in the state. -/
theorem IsRevisionPath.eventually_mem (hρ : ∀ θ b a, IsLipschitzOnStates fun x => ρ x θ b a)
    (hy : IsRevisionPath ρ y) {t : ℝ} (ht : 0 ≤ t) {U : Set (∀ θ, StdSimplex ℝ (A θ))}
    (hU : U ∈ 𝓝 (y t)) :
    ∀ᶠ x in 𝓝 (y 0), ∀ z, IsRevisionPath ρ z → z 0 = x → z t ∈ U :=
  IsSimplexPath.eventually_mem (isLipschitz_drift hρ) hy ht hU

/-- For Lipschitz payoffs, the rates of the excess payoff rule are Lipschitz. -/
theorem isLipschitzOnStates_excessPayoffRule
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) (θ : Θ) (b a : A θ) :
    IsLipschitzOnStates fun x => (G.oneClass x θ).excessPayoffRule (x θ) b a := by
  refine ((hG θ a).sub ?_).max_zero
  simp only [PopulationGame.groupPayoff, iConvexComb_eq_univ_sum]
  exact IsLipschitzOnStates.sum _ fun b _ => (IsLipschitzOnStates.weights θ b).mul (hG θ b)

/-- For Lipschitz payoffs, the rates of the comparison rule are Lipschitz, if the exponent is at
least `1`. -/
theorem isLipschitzOnStates_comparisonRule
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) {γ : ℝ} (hγ : 1 ≤ γ) (θ : Θ)
    (b a : A θ) : IsLipschitzOnStates fun x => (G.oneClass x θ).comparisonRule γ (x θ) b a :=
  (((hG θ a).sub (hG θ b)).max_zero).rpow (fun _ => le_max_left _ _) hγ

/-! ### Potential games -/

/-- The function `P` is a potential for the weights `w` of the classes: if the shares change at the
rates `v`, then `P` changes at the rate `∑ θ, w θ * ∑ a, v θ a * G.payoff x θ a`. -/
@[expose] def IsPotential (G : ClassGame Θ A) (w : Θ → ℝ)
    (P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ) : Prop :=
  ∀ (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) (v : ∀ θ, A θ → ℝ) (t : ℝ),
    (∀ θ a, HasDerivWithinAt (fun s => (y s θ).weights a) (v θ a) (Ici 0) t) →
      HasDerivWithinAt (fun s => P (y s)) (∑ θ, w θ * ∑ a, v θ a * G.payoff (y t) θ a) (Ici 0) t

variable {w : Θ → ℝ} {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ}

omit [Fintype Θ] in
private theorem sum_drift_nonneg (h : G.HasPositiveCorrelation ρ) (x : ∀ θ, StdSimplex ℝ (A θ))
    (θ : Θ) : 0 ≤ ∑ a, drift ρ x θ a * G.payoff x θ a := by
  by_cases hx : ∃ a, drift ρ x θ a ≠ 0
  · exact (h x θ hx).le
  · push Not at hx
    simp [hx]

/-- **Limit points in potential games.** Let the rule have positive correlation. If a path comes
close to a state again and again, then the drift is zero in this state. -/
theorem IsRevisionPath.drift_eq_zero_of_mapClusterPt (hy : IsRevisionPath ρ y)
    (hw : ∀ θ, 0 < w θ) (hP : G.IsPotential w P) (hPc : Continuous P)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (hd : ∀ θ a, Continuous fun x => drift ρ x θ a) (hρ : G.HasPositiveCorrelation ρ)
    (hz : MapClusterPt z atTop y) (θ : Θ) (a : A θ) : drift ρ z θ a = 0 := by
  let g (x : ∀ θ, StdSimplex ℝ (A θ)) : ℝ :=
    ∑ θ, w θ * ∑ a, drift ρ x θ a * G.payoff x θ a
  have hg : Continuous g := continuous_finsetSum _ fun θ _ => continuous_const.mul
    (continuous_finsetSum _ fun a _ => (hd θ a).mul (hG θ a))
  have hterm (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) :
      0 ≤ w θ * ∑ a, drift ρ x θ a * G.payoff x θ a :=
    mul_nonneg (hw θ).le (sum_drift_nonneg hρ x θ)
  -- The speed is bounded.
  choose C hC using fun q : Σ θ, A θ => (isCompact_range (hd q.1 q.2).abs).bddAbove
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  obtain ⟨B, hB⟩ := (isCompact_range hPc).bddAbove
  have hlim : Tendsto (fun t => g (y t)) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivWithinAt_neg (V := fun t => B - P (y t))
      (fun t ht => (hP y _ t (hy t ht)).const_sub B) (fun t _ => sub_nonneg.2 (hB ⟨_, rfl⟩))
      (fun t _ => Finset.sum_nonneg fun θ _ => hterm _ θ)
      (uniformContinuousOn_comp_path (C := D) hg hy fun t _ θ a =>
        (hC ⟨θ, a⟩ ⟨_, rfl⟩).trans (hD ⟨⟨θ, a⟩, rfl⟩))
  have hgz : g z = 0 := by
    have h₁ : MapClusterPt (g z) atTop fun t => g (y t) := hz.continuousAt_comp hg.continuousAt
    exact eq_of_nhds_neBot (ClusterPt.mono h₁ hlim)
  by_contra ha
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => hterm z θ).1 hgz θ (Finset.mem_univ θ)
  exact (mul_pos (hw θ) (hρ z θ ⟨a, ha⟩)).ne' h₂

/-- **Learning finds equilibria in potential games.** Let the rule have positive correlation and
Nash stationarity. If a path comes close to a state again and again, then this state is a Nash
equilibrium. This holds for each start. -/
theorem IsRevisionPath.isNashEquilibrium_of_mapClusterPt (hy : IsRevisionPath ρ y)
    (hw : ∀ θ, 0 < w θ) (hP : G.IsPotential w P) (hPc : Continuous P)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (hd : ∀ θ a, Continuous fun x => drift ρ x θ a) (hρ : G.HasPositiveCorrelation ρ)
    (hρ' : G.HasNashStationarity ρ) (hz : MapClusterPt z atTop y) : G.IsNashEquilibrium z :=
  (hρ' z).1 (hy.drift_eq_zero_of_mapClusterPt hw hP hPc hG hd hρ hz)

/-- If a continuous function has the same value at all equilibria of a potential game, then it tends
to this value along each path. -/
theorem IsRevisionPath.tendsto_of_forall_isNashEquilibrium {Y : Type*} [TopologicalSpace Y]
    (hy : IsRevisionPath ρ y) (hw : ∀ θ, 0 < w θ) (hP : G.IsPotential w P) (hPc : Continuous P)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (hd : ∀ θ a, Continuous fun x => drift ρ x θ a) (hρ : G.HasPositiveCorrelation ρ)
    (hρ' : G.HasNashStationarity ρ) {φ : (∀ θ, StdSimplex ℝ (A θ)) → Y} {c : Y}
    (hφ : Continuous φ) (hc : ∀ x, G.IsNashEquilibrium x → φ x = c) :
    Tendsto (fun t => φ (y t)) atTop (𝓝 c) := by
  rw [tendsto_nhds]
  intro U hU hcU
  by_contra hev
  obtain ⟨x, hx, hcl⟩ := (hU.isClosed_compl.preimage hφ).isCompact.exists_mapClusterPt_of_frequently
    (l := atTop) (f := y) (not_eventually.1 hev)
  exact hx (show φ x ∈ U by
    rwa [hc x (hy.isNashEquilibrium_of_mapClusterPt hw hP hPc hG hd hρ hρ' hcl)])

end Drift

/-! ### Load games -/

section Loads

variable {B : Type*} {w : StdSimplex ℝ Θ} {d : B → ℝ → ℝ} {e : Θ → B → ℝ}
  {ρ : (Θ → StdSimplex ℝ B) → Θ → B → B → ℝ}

private theorem weights_load [Fintype Θ] (z : Θ → StdSimplex ℝ B) (b : B) :
    (w.iConvexComb z).weights b = ∑ θ, w.weights θ * (z θ).weights b := by
  rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]

private theorem weights_mem (z : StdSimplex ℝ B) (b : B) : z.weights b ∈ Icc (0 : ℝ) 1 :=
  ⟨z.weights_nonneg b, z.weights_apply_le_one b⟩

private theorem continuous_weights (θ : Θ) (b : B) :
    Continuous fun x : Θ → StdSimplex ℝ B => (x θ).weights b :=
  (StdSimplex.continuous_weights_apply ℝ b).comp (continuous_apply θ)

private theorem continuous_load [Finite Θ] (b : B) :
    Continuous fun x : Θ → StdSimplex ℝ B => (w.iConvexComb x).weights b := by
  have := Fintype.ofFinite Θ
  simp only [weights_load]
  exact continuous_finsetSum _ fun ψ _ => continuous_const.mul (continuous_weights ψ b)

variable [Fintype B] [Fintype Θ]

/-- **Load games have a potential.** The payoff is a common part, plus a number for the class and
the place. The potential is the sum of the integrals of the common parts from `0` to the loads, plus
the sum of the numbers over all agents. -/
theorem isPotential_loadGame (hd : ∀ b, Continuous (d b)) :
    (loadGame w fun θ b s => d b s + e θ b).IsPotential w.weights fun x =>
      (∑ b, ∫ s in 0..(w.iConvexComb x).weights b, d b s) +
        ∑ θ, w.weights θ * ∑ b, (x θ).weights b * e θ b := by
  intro y v t hv
  have h₁ (b : B) : HasDerivWithinAt (fun s => (w.iConvexComb (y s)).weights b)
      (∑ θ, w.weights θ * v θ b) (Ici 0) t := by
    simp only [weights_load]
    exact HasDerivWithinAt.fun_sum fun θ _ => (hv θ b).const_mul _
  have h₂ : HasDerivWithinAt (fun s => ∑ b, ∫ r in 0..(w.iConvexComb (y s)).weights b, d b r)
      (∑ b, d b ((w.iConvexComb (y t)).weights b) * ∑ θ, w.weights θ * v θ b) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun b _ =>
      ((hd b).integral_hasStrictDerivAt 0 _).hasDerivAt.comp_hasDerivWithinAt t (h₁ b)
  have h₃ : HasDerivWithinAt (fun s => ∑ θ, w.weights θ * ∑ b, (y s θ).weights b * e θ b)
      (∑ θ, w.weights θ * ∑ b, v θ b * e θ b) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun θ _ =>
      (HasDerivWithinAt.fun_sum fun b _ => (hv θ b).mul_const _).const_mul _
  refine (h₂.fun_add h₃).congr_deriv ?_
  simp only [loadGame, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun b _ => by ring

/-- The payoffs of a load game are Lipschitz in the state, if they are Lipschitz in the load. -/
theorem isLipschitzOnStates_payoff_loadGame {c : Θ → B → ℝ → ℝ} {K : ℝ}
    (hc : ∀ θ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |c θ b s - c θ b t| ≤ K * |s - t|)
    (θ : Θ) (b : B) : IsLipschitzOnStates fun x => (loadGame w c).payoff x θ b := by
  refine IsLipschitzOnStates.comp (f := fun x : Θ → StdSimplex ℝ B => (w.iConvexComb x).weights b)
    (h := c θ b) ?_ fun x y => hc θ b _ (weights_mem _ b) _ (weights_mem _ b)
  simp only [weights_load]
  exact IsLipschitzOnStates.sum _ fun ψ _ =>
    (IsLipschitzOnStates.const _).mul (IsLipschitzOnStates.weights (A := fun _ => B) ψ b)

/-- A load game has a potential that is Lipschitz in the state, if the common part of the payoff is
continuous on `[0, 1]`. -/
theorem exists_isPotential_loadGame (hd : ∀ b, ContinuousOn (d b) (Icc 0 1)) :
    ∃ P, IsLipschitzOnStates P ∧
      (loadGame w fun θ b s => d b s + e θ b).IsPotential w.weights P := by
  -- Outside of `[0, 1]`, the common part does not matter, so make it continuous there.
  let d' (b : B) : ℝ → ℝ := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict (d b))
  have hd' (b : B) : Continuous (d' b) :=
    (continuousOn_iff_continuous_domRestrict.1 (hd b)).Icc_extend'
  have heq : (loadGame w fun θ b s => d b s + e θ b) = loadGame w fun θ b s => d' b s + e θ b := by
    simp only [loadGame, mk.injEq]
    funext x θ b
    rw [show d' b _ = _ from IccExtend_of_mem _ _ (weights_mem (w.iConvexComb x) b),
      domRestrict_apply]
  rw [heq]
  refine ⟨_, ?_, isPotential_loadGame hd'⟩
  have hw (θ : Θ) (b : B) : IsLipschitzOnStates fun x : Θ → StdSimplex ℝ B => (x θ).weights b :=
    IsLipschitzOnStates.weights (A := fun _ => B) θ b
  refine (IsLipschitzOnStates.sum _ fun b _ => ?_).add (IsLipschitzOnStates.sum _ fun θ _ =>
    (IsLipschitzOnStates.const _).mul (IsLipschitzOnStates.sum _ fun b _ =>
      (hw θ b).mul (IsLipschitzOnStates.const _)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd' b).continuousOn
    (s := Icc (0 : ℝ) 1)
  refine IsLipschitzOnStates.comp (f := fun x : Θ → StdSimplex ℝ B => (w.iConvexComb x).weights b)
    (h := fun r => ∫ s in 0..r, d' b s) (C := C) ?_ fun x y => ?_
  · simp only [weights_load]
    exact IsLipschitzOnStates.sum _ fun θ _ => (IsLipschitzOnStates.const _).mul (hw θ b)
  · rw [intervalIntegral.integral_interval_sub_left ((hd' b).intervalIntegrable _ _)
      ((hd' b).intervalIntegrable _ _)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => hC s
      (uIcc_subset_Icc (weights_mem _ b) (weights_mem _ b) (uIoc_subset_uIcc hs))

omit [Fintype B] [Fintype Θ] in
/-- The loads are continuous in the state. -/
theorem continuous_iConvexComb_state [Finite B] [Finite Θ] :
    Continuous fun x : Θ → StdSimplex ℝ B => w.iConvexComb x :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ B).continuous_iff.2 (continuous_pi continuous_load)

omit [Fintype Θ] in
/-- **A continuous function that is the same at all equilibria** of a load game tends to this value
along each path, for each start. The rule has a continuous drift, positive correlation and Nash
stationarity. -/
theorem IsRevisionPath.tendsto_of_loadGame [Finite Θ] {Y : Type*} [TopologicalSpace Y]
    (hd : ∀ b, ContinuousOn (d b) (Icc 0 1)) (hw : ∀ θ, 0 < w.weights θ)
    (hρc : ∀ θ b, Continuous fun x => drift ρ x θ b)
    (hρ : (loadGame w fun θ b s => d b s + e θ b).HasPositiveCorrelation ρ)
    (hρ' : (loadGame w fun θ b s => d b s + e θ b).HasNashStationarity ρ)
    {y : ℝ → Θ → StdSimplex ℝ B} (hy : IsRevisionPath ρ y) {φ : (Θ → StdSimplex ℝ B) → Y} {c : Y}
    (hφ : Continuous φ)
    (hc : ∀ x, (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium x → φ x = c) :
    Tendsto (fun t => φ (y t)) atTop (𝓝 c) := by
  have := Fintype.ofFinite Θ
  obtain ⟨P, hPl, hP⟩ := exists_isPotential_loadGame (w := w) (e := e) hd
  exact hy.tendsto_of_forall_isNashEquilibrium hw hP hPl.continuous
    (continuous_payoff_loadGame fun θ b => (hd b).add continuousOn_const) hρc hρ hρ' hφ hc

omit [Fintype Θ] in
/-- **The loads converge from each start.** Let the common part of the payoff fall with the load.
Then all equilibria have the same loads, and along each path, the loads converge to them. The rule
has a continuous drift, positive correlation and Nash stationarity. -/
theorem IsRevisionPath.tendsto_loads [Finite Θ] (hd : ∀ b, StrictAntiOn (d b) (Icc 0 1))
    (hdc : ∀ b, ContinuousOn (d b) (Icc 0 1)) (hw : ∀ θ, 0 < w.weights θ)
    (hρc : ∀ θ b, Continuous fun x => drift ρ x θ b)
    (hρ : (loadGame w fun θ b s => d b s + e θ b).HasPositiveCorrelation ρ)
    (hρ' : (loadGame w fun θ b s => d b s + e θ b).HasNashStationarity ρ)
    {y : ℝ → Θ → StdSimplex ℝ B} (hy : IsRevisionPath ρ y) {p : Θ → StdSimplex ℝ B}
    (hp : (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium p) :
    Tendsto (fun t => w.iConvexComb (y t)) atTop (𝓝 (w.iConvexComb p)) :=
  hy.tendsto_of_loadGame hdc hw hρc hρ hρ' continuous_iConvexComb_state
    fun _ hx => iConvexComb_eq_of_isNashEquilibrium hd hx hp

end Loads

end

end GameTheoryLib.ClassGame
