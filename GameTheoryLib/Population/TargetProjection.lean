module

public import GameTheoryLib.MathlibExtras.SimplexProjection
public import GameTheoryLib.Population.BestResponseRate
public import GameTheoryLib.Population.ClassRevision

import GameTheoryLib.MathlibExtras.Dissipation
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The target projection dynamics

Each class adds its payoffs, times a step size, to its present shares. The result is in general not
a law, so take the nearest law. This is the *target* (`targetState`). The shares always move in the
direction of the target.

A state is an equilibrium if and only if it is its own target
(`isNashEquilibrium_iff_targetState_eq`). So the dynamics rest exactly at the equilibria. The
dynamics are also given by a rule for changing the action (`targetRule`), and this rule has positive
correlation. So for Lipschitz payoffs, exactly one path starts at each state, and in potential games
all limit points are equilibria.

For contractive games, there is a function that never grows along a path: the *projection gap*
(`projectionGap`). It is the largest gain of a move minus a cost for the squared length of the move.
If moves always become strictly less attractive, then all paths converge to the only equilibrium
(`IsTargetPath.tendsto_of_isContractive`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4,
equations (3.71) and (3.72). The book does not treat the limits of the paths.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras MeasureTheory Set
open scoped Topology

variable {Θ : Type*} {A : Θ → Type*} [∀ θ, Fintype (A θ)] [∀ θ, Nonempty (A θ)]
  {G : ClassGame Θ A} {ς w : Θ → ℝ} {x z : ∀ θ, StdSimplex ℝ (A θ)}
  {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)}

/-- The law that is nearest to the present shares plus `ς θ` times the present payoffs.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.71), with payoffs in place of costs and with all masses equal to one. -/
noncomputable def targetState (G : ClassGame Θ A) (ς : Θ → ℝ) (x : ∀ θ, StdSimplex ℝ (A θ))
    (θ : Θ) : StdSimplex ℝ (A θ) :=
  simplexProjection fun a => (x θ).weights a + ς θ * G.payoff x θ a

/-- The members of a class switch to each action at a rate that is the share of the action in the
target. -/
noncomputable def targetRule (G : ClassGame Θ A) (ς : Θ → ℝ) (x : ∀ θ, StdSimplex ℝ (A θ))
    (θ : Θ) (_ a : A θ) : ℝ :=
  (G.targetState ς x θ).weights a

/-- The path `y` follows the **target projection dynamics** for all times `t ≥ 0`: the shares move
in the direction of the target.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.71). -/
@[expose] def IsTargetPath (G : ClassGame Θ A) (ς : Θ → ℝ) (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) :
    Prop :=
  ∀ t, 0 ≤ t → ∀ θ a, HasDerivWithinAt (fun s => (y s θ).weights a)
    ((G.targetState ς (y t) θ).weights a - (y t θ).weights a) (Ici 0) t

/-- The target is the only law `p` with this inequality for all laws `q`. -/
theorem targetState_eq_iff (θ : Θ) (p : StdSimplex ℝ (A θ)) : G.targetState ς x θ = p ↔
    ∀ q : StdSimplex ℝ (A θ), ∑ a, ((x θ).weights a + ς θ * G.payoff x θ a - p.weights a) *
      (q.weights a - p.weights a) ≤ 0 :=
  simplexProjection_eq_iff _ _

private theorem sum_target_le (G : ClassGame Θ A) (ς : Θ → ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ)
    (q : StdSimplex ℝ (A θ)) :
    ∑ a, ((x θ).weights a + ς θ * G.payoff x θ a - (G.targetState ς x θ).weights a) *
      (q.weights a - (G.targetState ς x θ).weights a) ≤ 0 :=
  (targetState_eq_iff θ _).1 rfl q

/-- The present payoffs increase in the direction of the target, at least at the rate of the squared
distance divided by the step size. -/
theorem sum_sq_le_mul_sum (G : ClassGame Θ A) (ς : Θ → ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) :
    ∑ a, ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2 ≤
      ς θ * ∑ a, ((G.targetState ς x θ).weights a - (x θ).weights a) * G.payoff x θ a := by
  rw [← sub_nonpos, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl fun a _ => by ring).trans_le (sum_target_le G ς x θ (x θ))

/-- **Equilibria are their own targets.** A state is a Nash equilibrium if and only if it is equal
to its target.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.72). -/
theorem isNashEquilibrium_iff_targetState_eq (hς : ∀ θ, 0 < ς θ) :
    G.IsNashEquilibrium x ↔ G.targetState ς x = x := by
  rw [funext_iff]
  refine forall_congr' fun θ => ?_
  rw [targetState_eq_iff]
  refine forall_congr' fun q => ?_
  have h : ∑ a, ((x θ).weights a + ς θ * G.payoff x θ a - (x θ).weights a) *
      (q.weights a - (x θ).weights a) =
        ς θ * (q.iConvexComb (G.payoff x θ) - (x θ).iConvexComb (G.payoff x θ)) := by
    simp only [iConvexComb_eq_univ_sum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h]
  exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos (hς θ).le (sub_nonpos.2 h),
    fun h => sub_nonpos.1 (nonpos_of_mul_nonpos_right h (hς θ))⟩

/-! ### A rule for changing the action -/

/-- The drift of the target rule is the difference between the target and the present state. -/
theorem drift_targetRule (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
    drift (G.targetRule ς) x θ a = (G.targetState ς x θ).weights a - (x θ).weights a := by
  simp only [drift, PopulationGame.drift, targetRule]
  rw [← Finset.sum_mul, StdSimplex.total_of_fintype, StdSimplex.total_of_fintype, one_mul, mul_one]

/-- The target projection dynamics are the paths of the target rule. -/
theorem isRevisionPath_targetRule_iff :
    IsRevisionPath (G.targetRule ς) y ↔ G.IsTargetPath ς y := by
  simp only [IsRevisionPath, IsTargetPath, drift_targetRule]

/-- **The target projection dynamics rest exactly at the equilibria.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), the
statement after (3.72). -/
theorem hasNashStationarity_targetRule (hς : ∀ θ, 0 < ς θ) :
    G.HasNashStationarity (G.targetRule ς) := by
  intro x
  rw [isNashEquilibrium_iff_targetState_eq hς, funext_iff]
  refine forall_congr' fun θ => ?_
  simp only [drift_targetRule, sub_eq_zero]
  exact ⟨fun h => StdSimplex.weights_inj.1 (Finsupp.ext h), fun h a => by rw [h]⟩

/-- The payoffs of a class increase along the target projection dynamics, if the class moves. -/
theorem hasPositiveCorrelation_targetRule (hς : ∀ θ, 0 < ς θ) :
    G.HasPositiveCorrelation (G.targetRule ς) := by
  rintro x θ ⟨a, ha⟩
  simp only [drift_targetRule] at ha ⊢
  refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ (sum_sq_le_mul_sum G ς x θ)) (hς θ).le
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ a, by positivity⟩

/-- The target is continuous in the state. -/
theorem continuous_targetState (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (θ : Θ) :
    Continuous fun x => G.targetState ς x θ :=
  continuous_simplexProjection.comp (continuous_pi fun a =>
    ((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ)).add
      (continuous_const.mul (hG θ a)))

private theorem continuous_drift_targetRule (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (θ : Θ)
    (a : A θ) : Continuous fun x => drift (G.targetRule ς) x θ a :=
  continuous_drift (fun θ _ a =>
    (StdSimplex.continuous_weights_apply ℝ a).comp (continuous_targetState hG θ)) θ a

variable [Fintype Θ]

/-- For Lipschitz payoffs, the target is Lipschitz in the state. -/
theorem isLipschitzOnStates_targetState (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (θ : Θ) (a : A θ) : IsLipschitzOnStates fun x => (G.targetState ς x θ).weights a := by
  choose K hK using fun b => (IsLipschitzOnStates.weights θ b).add
    ((IsLipschitzOnStates.const (ς θ)).mul (hG θ b))
  refine ⟨∑ b, K b, fun x y => (abs_weights_simplexProjection_sub_le _ _ a).trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun b _ => hK b x y

/-- **Existence.** For Lipschitz payoffs, a path of the target projection dynamics starts at each
state. -/
theorem exists_isTargetPath (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (p : ∀ θ, StdSimplex ℝ (A θ)) : ∃ y, G.IsTargetPath ς y ∧ y 0 = p := by
  simp only [← isRevisionPath_targetRule_iff]
  exact exists_isRevisionPath (fun θ _ a => isLipschitzOnStates_targetState hG θ a)
    (fun x θ _ a => (G.targetState ς x θ).weights_nonneg a) p

/-- **Paths do not meet.** For Lipschitz payoffs, two paths that are in the same state at one time
are in the same state at each time. -/
theorem IsTargetPath.eq_of_eq (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    {z : ℝ → ∀ θ, StdSimplex ℝ (A θ)} (hy : G.IsTargetPath ς y) (hz : G.IsTargetPath ς z)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : y s = z s) : y t = z t :=
  IsRevisionPath.eq_of_eq (fun θ _ a => isLipschitzOnStates_targetState hG θ a)
    (isRevisionPath_targetRule_iff.2 hy) (isRevisionPath_targetRule_iff.2 hz) hs ht h

/-- **Potential games.** If a path of the target projection dynamics comes close to a state again
and again, then this state is a Nash equilibrium. This holds for each start. -/
theorem IsTargetPath.isNashEquilibrium_of_isPotential {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ}
    (hy : G.IsTargetPath ς y) (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 < w θ) (hP : G.IsPotential w P)
    (hPc : Continuous P) (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (hz : MapClusterPt z atTop y) : G.IsNashEquilibrium z :=
  (isRevisionPath_targetRule_iff.2 hy).isNashEquilibrium_of_mapClusterPt hw hP hPc hG
    (continuous_drift_targetRule hG) (hasPositiveCorrelation_targetRule hς)
    (hasNashStationarity_targetRule hς) hz

omit [∀ θ, Fintype (A θ)] [∀ θ, Nonempty (A θ)] [Fintype Θ] in
/-- **Load games.** Let the common part of the payoff fall with the load. Then along each path of
the target projection dynamics, the loads converge to the loads of the equilibria. -/
theorem IsTargetPath.tendsto_loads [Finite Θ] {B : Type*} [Fintype B] [Nonempty B]
    {w : StdSimplex ℝ Θ} {d : B → ℝ → ℝ} {e : Θ → B → ℝ} {y : ℝ → Θ → StdSimplex ℝ B}
    (hy : (loadGame w fun θ b s => d b s + e θ b).IsTargetPath ς y) (hς : ∀ θ, 0 < ς θ)
    (hd : ∀ b, StrictAntiOn (d b) (Icc 0 1)) (hdc : ∀ b, ContinuousOn (d b) (Icc 0 1))
    (hw : ∀ θ, 0 < w.weights θ) {p : Θ → StdSimplex ℝ B}
    (hp : (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium p) :
    Tendsto (fun t => w.iConvexComb (y t)) atTop (𝓝 (w.iConvexComb p)) :=
  (isRevisionPath_targetRule_iff.2 hy).tendsto_loads hd hdc hw
    (continuous_drift_targetRule (continuous_payoff_loadGame fun _ b =>
      (hdc b).add continuousOn_const)) (hasPositiveCorrelation_targetRule hς)
    (hasNashStationarity_targetRule hς) hp

/-! ### The projection gap -/

/-- The present gain of the move to the target, minus the squared length of the move divided by
twice the step size. The class `θ` has the weight `w θ`. -/
noncomputable def projectionGap (G : ClassGame Θ A) (ς w : Θ → ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) :
    ℝ :=
  ∑ θ, w θ * ∑ a, (((G.targetState ς x θ).weights a - (x θ).weights a) * G.payoff x θ a -
    ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2 / (2 * ς θ))

/-- The target is the best move, if a move has a cost: its squared length divided by twice the step
size. -/
theorem le_projectionGap (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 ≤ w θ) (x p : ∀ θ, StdSimplex ℝ (A θ)) :
    ∑ θ, w θ * ∑ a, (((p θ).weights a - (x θ).weights a) * G.payoff x θ a -
      ((p θ).weights a - (x θ).weights a) ^ 2 / (2 * ς θ)) ≤ G.projectionGap ς w x := by
  refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hw θ)
  have h := sum_target_le G ς x θ (p θ)
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  refine nonpos_of_mul_nonpos_right (a := ς θ) (le_trans ?_ h) (hς θ)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have := (hς θ).ne'
  have h₁ : ς θ * (((p θ).weights a - (x θ).weights a) * G.payoff x θ a -
      ((p θ).weights a - (x θ).weights a) ^ 2 / (2 * ς θ) -
      (((G.targetState ς x θ).weights a - (x θ).weights a) * G.payoff x θ a -
        ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2 / (2 * ς θ))) =
      ((x θ).weights a + ς θ * G.payoff x θ a - (G.targetState ς x θ).weights a) *
        ((p θ).weights a - (G.targetState ς x θ).weights a) -
        ((p θ).weights a - (G.targetState ς x θ).weights a) ^ 2 / 2 := by
    field_simp
    ring
  rw [h₁]
  linarith [sq_nonneg ((p θ).weights a - (G.targetState ς x θ).weights a)]

omit [Fintype Θ] in
private theorem sum_sq_le_term (hς : ∀ θ, 0 < ς θ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) :
    ∑ a, ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2 / (2 * ς θ) ≤
      ∑ a, (((G.targetState ς x θ).weights a - (x θ).weights a) * G.payoff x θ a -
        ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2 / (2 * ς θ)) := by
  have h := sum_sq_le_mul_sum G ς x θ
  have h₀ := hς θ
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [← div_le_iff₀' h₀] at h
  have : (∑ a, ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2) / ς θ =
      (∑ a, ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2) / (2 * ς θ) +
        (∑ a, ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2) / (2 * ς θ) := by
    field_simp
    ring
  linarith

/-- The projection gap is never negative. -/
theorem projectionGap_nonneg (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 ≤ w θ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) : 0 ≤ G.projectionGap ς w x :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) ((Finset.sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (mul_pos two_pos (hς θ)).le).trans (sum_sq_le_term hς x θ))

/-- The projection gap is zero exactly at the Nash equilibria. -/
theorem projectionGap_eq_zero_iff (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 < w θ) :
    G.projectionGap ς w x = 0 ↔ G.IsNashEquilibrium x := by
  rw [isNashEquilibrium_iff_targetState_eq hς]
  constructor
  · intro h
    have h₀ (θ : Θ) := (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => div_nonneg
      (sq_nonneg ((G.targetState ς x θ).weights a - (x θ).weights a))
        (mul_pos two_pos (hς θ)).le)
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => mul_nonneg (hw θ).le
      ((h₀ θ).trans (sum_sq_le_term hς x θ))).1 h
    funext θ
    have h₂ := (mul_eq_zero.1 (h₁ θ (Finset.mem_univ θ))).resolve_left (hw θ).ne'
    have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => div_nonneg (sq_nonneg _)
      (mul_pos two_pos (hς θ)).le).1 (le_antisymm ((sum_sq_le_term hς x θ).trans_eq h₂) (h₀ θ))
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => sub_eq_zero.1 ?_)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 (h₃ a (Finset.mem_univ a)))
      |>.resolve_right (mul_pos two_pos (hς θ)).ne')
  · intro h
    simp [projectionGap, h]

/-- For Lipschitz payoffs, the projection gap is Lipschitz in the state. -/
theorem isLipschitzOnStates_projectionGap
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) :
    IsLipschitzOnStates (G.projectionGap ς w) := by
  have hv (θ : Θ) (a : A θ) := (isLipschitzOnStates_targetState (ς := ς) hG θ a).sub
    (IsLipschitzOnStates.weights θ a)
  exact IsLipschitzOnStates.sum _ fun θ _ => (IsLipschitzOnStates.const _).mul
    (IsLipschitzOnStates.sum _ fun a _ => ((hv θ a).mul (hG θ a)).sub
      ((((hv θ a).mul (hv θ a)).mul (IsLipschitzOnStates.const (2 * ς θ)⁻¹)).congr
        fun x => by rw [div_eq_mul_inv, sq]))

/-- The part of the speed of the projection gap that comes from the length of the move. -/
private noncomputable def slack (G : ClassGame Θ A) (ς w : Θ → ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) :
    ℝ :=
  ∑ θ, w θ * ∑ a, (((G.targetState ς x θ).weights a - (x θ).weights a) * G.payoff x θ a -
    ((G.targetState ς x θ).weights a - (x θ).weights a) ^ 2 / ς θ)

private theorem slack_nonneg (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 ≤ w θ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) : 0 ≤ G.slack ς w x := by
  refine Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, sub_nonneg, div_le_iff₀' (hς θ)]
  exact sum_sq_le_mul_sum G ς x θ

/-- The speed of the projection gap. -/
private noncomputable def gapSpeed (G : ClassGame Θ A) (ς w : Θ → ℝ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) : ℝ :=
  G.attraction w x (G.targetState ς x) - G.slack ς w x

private theorem continuous_gapSpeed (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) :
    Continuous (G.gapSpeed ς w) := by
  have hq (θ : Θ) (a : A θ) : Continuous fun x => (G.targetState ς x θ).weights a :=
    (StdSimplex.continuous_weights_apply ℝ a).comp (continuous_targetState hG θ)
  have hx (θ : Θ) (a : A θ) : Continuous fun x : ∀ θ, StdSimplex ℝ (A θ) => (x θ).weights a :=
    (StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ)
  have hF (θ : Θ) (a : A θ) : Continuous fun x => G.payoff (G.targetState ς x) θ a :=
    (hG θ a).comp (continuous_pi (continuous_targetState hG))
  unfold gapSpeed attraction slack
  simp only [iConvexComb_eq_univ_sum]
  have hsum (θ : Θ) {g h : A θ → (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hg : ∀ a, Continuous (g a))
      (hh : ∀ a, Continuous (h a)) : Continuous fun x => ∑ a, g a x * h a x :=
    continuous_finsetSum _ fun a _ => (hg a).mul (hh a)
  exact (continuous_finsetSum _ fun θ _ => continuous_const.mul
    (((hsum θ (hq θ) (hF θ)).sub (hsum θ (hx θ) (hF θ))).sub
      ((hsum θ (hq θ) (hG θ)).sub (hsum θ (hx θ) (hG θ))))).sub
    (continuous_finsetSum _ fun θ _ => continuous_const.mul (continuous_finsetSum _ fun a _ =>
      (((hq θ a).sub (hx θ a)).mul (hG θ a)).sub
        ((((hq θ a).sub (hx θ a)).pow 2).div_const _)))

/-- At almost all times, the projection gap changes at the speed `gapSpeed`. -/
private theorem IsTargetPath.hasDerivWithinAt_projectionGap (hy : G.IsTargetPath ς y)
    (hG : G.HasAffinePayoffs) (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 ≤ w θ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => G.projectionGap ς w (y s)) (G.gapSpeed ς w (y t)) (Ici 0) t := by
  have hGl := hG.isLipschitzOnStates
  have hGc := fun θ a => (hGl θ a).continuous
  have hlip (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) (θ : Θ) (a : A θ) :
      |(y s θ).weights a - (y t θ).weights a| ≤ 1 * |s - t| :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun s => (y s θ).weights a) (fun r hr => hy r hr θ a) (fun r _ => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(y r θ).weights_nonneg a, (y r θ).weights_apply_le_one a,
          (G.targetState ς (y r) θ).weights_nonneg a,
          (G.targetState ς (y r) θ).weights_apply_le_one a]) (convex_Ici 0) ht hs
  obtain ⟨L, hL⟩ := (isLipschitzOnStates_projectionGap (ς := ς) (w := w)
    hGl).exists_lipschitzOnWith_comp (S := Ici 0) hlip
  have hyc : ContinuousOn y (Ici 0) := continuousOn_pi.2 fun θ =>
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (A θ)).continuousOn_iff.2
      (continuousOn_pi.2 fun a t ht => (hy t ht θ a).continuousWithinAt)
  refine hasDerivWithinAt_of_ae (g := fun t => G.gapSpeed ς w (y t)) hL
    ((continuous_gapSpeed hGc).comp_continuousOn hyc) ?_ ht
  filter_upwards [hL.ae_differentiableWithinAt_of_mem_real] with t hdt ht₀
  have hd := (hdt ht₀.le).differentiableAt (Ici_mem_nhds ht₀)
  let q := G.targetState ς (y t)
  have hyt (θ : Θ) (a : A θ) := (hy t ht₀.le θ a).hasDerivAt (Ici_mem_nhds ht₀)
  have hF (θ : Θ) (a : A θ) := hasDerivWithinAt_univ.1
    (hG.hasDerivWithinAt (fun θ a => hasDerivWithinAt_univ.2 (hyt θ a)) θ a)
  -- The gap changes like the value of the fixed move `q`.
  have h₁ : HasDerivAt (fun s => ∑ θ, w θ * ∑ a, (((q θ).weights a - (y s θ).weights a) *
      G.payoff (y s) θ a - ((q θ).weights a - (y s θ).weights a) ^ 2 / (2 * ς θ)))
      (G.gapSpeed ς w (y t)) t := by
    refine (HasDerivAt.fun_sum fun θ _ => (HasDerivAt.fun_sum fun a _ =>
      ((((hyt θ a).const_sub ((q θ).weights a)).fun_mul (hF θ a)).fun_sub
        ((((hyt θ a).const_sub ((q θ).weights a)).fun_pow 2).div_const (2 * ς θ)))).const_mul
          (w θ)).congr_deriv ?_
    rw [gapSpeed, attraction, slack, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    have := (hς θ).ne'
    simp only [iConvexComb_eq_univ_sum]
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    simp only [q]
    field_simp
    ring
  have h₂ := hd.hasDerivAt.fun_sub h₁
  have h₃ : IsLocalMin (fun s => G.projectionGap ς w (y s) -
      ∑ θ, w θ * ∑ a, (((q θ).weights a - (y s θ).weights a) * G.payoff (y s) θ a -
        ((q θ).weights a - (y s θ).weights a) ^ 2 / (2 * ς θ))) t := by
    refine .of_forall fun s => ?_
    exact (sub_self (G.projectionGap ς w (y t))).trans_le
      (sub_nonneg.2 (le_projectionGap hς hw (y s) q))
  exact (sub_eq_zero.1 (h₃.hasDerivAt_eq_zero h₂)) ▸ hd.hasDerivAt

/-- **The projection gap never grows** along a path of the target projection dynamics in a
contractive game whose payoffs are linear in the state, plus a constant. -/
theorem IsTargetPath.antitoneOn_projectionGap (hy : G.IsTargetPath ς y) (hG : G.HasAffinePayoffs)
    (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 ≤ w θ) (hc : G.IsContractive w) :
    AntitoneOn (fun t => G.projectionGap ς w (y t)) (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun _ ht => (hy.hasDerivWithinAt_projectionGap hG hς hw ht).continuousWithinAt)
    (fun _ ht => (hy.hasDerivWithinAt_projectionGap hG hς hw (interior_subset ht)).mono
      interior_subset)
    fun _ _ => sub_nonpos.2 ((hc _ _).trans (slack_nonneg hς hw _))

/-- **Strictly contractive games.** Let the payoffs be linear in the state, plus a constant. Let
each move become strictly less attractive after the move. If a path of the target projection
dynamics comes close to a state again and again, then this state is a Nash equilibrium. -/
theorem IsTargetPath.isNashEquilibrium_of_isContractive (hy : G.IsTargetPath ς y)
    (hG : G.HasAffinePayoffs) (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 ≤ w θ)
    (hc : ∀ x p, x ≠ p → G.attraction w x p < 0) (hz : MapClusterPt z atTop y) :
    G.IsNashEquilibrium z := by
  have hc' : G.IsContractive w := fun x p => by
    rcases eq_or_ne x p with rfl | h
    · simp [attraction]
    · exact (hc x p h).le
  have hGc := fun θ a => (hG.isLipschitzOnStates θ a).continuous
  have hs := continuous_gapSpeed (ς := ς) (w := w) hGc
  have hneg (x : ∀ θ, StdSimplex ℝ (A θ)) : G.gapSpeed ς w x ≤ 0 :=
    sub_nonpos.2 ((hc' _ _).trans (slack_nonneg hς hw _))
  have hlim : Tendsto (fun t => -G.gapSpeed ς w (y t)) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivWithinAt_neg (V := fun t => G.projectionGap ς w (y t))
      (fun t ht => by
        rw [neg_neg]
        exact hy.hasDerivWithinAt_projectionGap hG hς hw ht)
      (fun t _ => projectionGap_nonneg hς hw _) (fun t _ => neg_nonneg.2 (hneg _))
      (uniformContinuousOn_comp_path (C := 1) hs.neg hy fun r _ θ a => by
        rw [abs_le]
        constructor <;> linarith [(y r θ).weights_nonneg a, (y r θ).weights_apply_le_one a,
          (G.targetState ς (y r) θ).weights_nonneg a,
          (G.targetState ς (y r) θ).weights_apply_le_one a])
  have h₁ : MapClusterPt (-G.gapSpeed ς w z) atTop fun t => -G.gapSpeed ς w (y t) :=
    hz.continuousAt_comp (f := fun x => -G.gapSpeed ς w x) hs.neg.continuousAt
  have h₂ : -G.gapSpeed ς w z = 0 := eq_of_nhds_neBot (ClusterPt.mono h₁ hlim)
  rw [isNashEquilibrium_iff_targetState_eq hς]
  by_contra h
  have h₃ := hc z (G.targetState ς z) (Ne.symm h)
  have h₄ := slack_nonneg (G := G) hς hw z
  simp only [gapSpeed] at h₂
  linarith

omit [∀ θ, Fintype (A θ)] [∀ θ, Nonempty (A θ)] in
/-- If each move becomes strictly less attractive after the move, then there is at most one Nash
equilibrium. -/
theorem eq_of_isNashEquilibrium_of_attraction_neg (hw : ∀ θ, 0 ≤ w θ)
    (hc : ∀ x p, x ≠ p → G.attraction w x p < 0) (hx : G.IsNashEquilibrium x)
    (hz : G.IsNashEquilibrium z) : x = z := by
  by_contra h
  refine (hc x z h).not_ge (Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) ?_)
  linarith [hx θ (z θ), hz θ (x θ)]

/-- **Convergence.** In the games of `IsTargetPath.isNashEquilibrium_of_isContractive`, each path of
the target projection dynamics converges to the only Nash equilibrium. -/
theorem IsTargetPath.tendsto_of_isContractive (hy : G.IsTargetPath ς y)
    (hG : G.HasAffinePayoffs) (hς : ∀ θ, 0 < ς θ) (hw : ∀ θ, 0 ≤ w θ)
    (hc : ∀ x p, x ≠ p → G.attraction w x p < 0) (hz : G.IsNashEquilibrium z) :
    Tendsto y atTop (𝓝 z) :=
  isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun _ _ hp =>
    eq_of_isNashEquilibrium_of_attraction_neg hw hc
      (hy.isNashEquilibrium_of_isContractive hG hς hw hc hp) hz

end

end GameTheoryLib.ClassGame
