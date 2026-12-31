module

public import GameTheoryLib.Population.BestResponseRate
public import GameTheoryLib.Population.ClassRevision
public import GameTheoryLib.Population.LogitRule

import GameTheoryLib.MathlibExtras.Dissipation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The logit rule with several classes

A large population has several classes, and each class uses the logit rule: the agents choose the
action `a` with a probability proportional to `exp (u a / η θ)`, where `u` are the present payoffs
of the class `θ` and `η θ > 0` is its noise. This is a smooth form of the best response dynamics.

The path rests exactly at the *logit states*, where each class is equal to its logit choice
(`isLogitPath_const_iff`). There is such a state for continuous payoffs (`exists_isLogitState`). If
the noise goes to zero, then the limits of logit states are Nash equilibria.

The *logit gain* measures how far the state is from a logit state (`logitGain_eq_zero_iff`).

* In a potential game, all limit points of a path are logit states
  (`IsLogitPath.isLogitState_of_mapClusterPt`). In load games where the payoff of a place falls with
  its load, there is only one logit state, and each path converges to it
  (`exists_forall_tendsto_logit_loadGame`).
* In a contractive game with payoffs that are linear in the state, plus a constant, the logit gain
  at the time `t` is at most `exp (-t)` times the logit gain at the start
  (`IsLogitPath.logitGain_le`). There is only one logit state, and each path converges to it.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.67), for the dynamics. The book has no proofs.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {Θ : Type*} {A : Θ → Type*} [∀ θ, Fintype (A θ)] [∀ θ, Nonempty (A θ)]
  {G : ClassGame Θ A} {η : Θ → ℝ} {w : Θ → ℝ} {x z : ∀ θ, StdSimplex ℝ (A θ)}
  {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)}

/-- In a logit state, each class is equal to its logit choice for the present payoffs. The class `θ`
has the noise `η θ`. -/
@[expose] def IsLogitState (G : ClassGame Θ A) (η : Θ → ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  ∀ θ, x θ = gibbs (η θ) (G.payoff x θ)

/-- **The logit dynamics.** In each class, the agents use the logit rule with the noise `η θ`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.67), with all masses equal to one. -/
@[expose] def IsLogitPath (G : ClassGame Θ A) (η : Θ → ℝ) (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) :
    Prop :=
  IsRevisionPath (perClass (fun θ H => H.logitRule (η θ)) G) y

/-- The state of each class moves in the direction of its logit choice. -/
theorem isLogitPath_iff : G.IsLogitPath η y ↔ ∀ t, 0 ≤ t → ∀ θ a,
    HasDerivWithinAt (fun s => (y s θ).weights a)
      ((gibbs (η θ) (G.payoff (y t) θ)).weights a - (y t θ).weights a) (Ici 0) t := by
  simp only [IsLogitPath, IsRevisionPath, drift_perClass, PopulationGame.drift_logitRule,
    PopulationGame.logit_eq_gibbs]
  rfl

/-- A path can stay at a state for all times if and only if this is a logit state.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), the
statement after equation (3.67), without a proof. -/
theorem isLogitPath_const_iff : G.IsLogitPath η (fun _ => x) ↔ G.IsLogitState η x := by
  rw [isLogitPath_iff]
  refine ⟨fun h θ => StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_), fun h t _ θ a => ?_⟩
  · have h₁ := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h 0 le_rfl θ a)
      (hasDerivWithinAt_const _ _ _)
    exact (sub_eq_zero.1 h₁).symm
  · rw [← h θ, sub_self]
    exact hasDerivWithinAt_const _ _ _

/-- For continuous payoffs, the logit choice is continuous in the state. -/
theorem continuous_gibbs_payoff (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (θ : Θ) (a : A θ) :
    Continuous fun x => (gibbs (η θ) (G.payoff x θ)).weights a := by
  have h (a : A θ) : Continuous fun x => Real.exp (G.payoff x θ a / η θ) :=
    Real.continuous_exp.comp ((hG θ a).div_const _)
  simp only [gibbs_weights_eq]
  exact (h a).div (continuous_finsetSum _ fun b _ => h b) fun x =>
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

/-- **Existence.** If the payoffs are continuous, then there is a logit state for each noise. -/
theorem exists_isLogitState [Finite Θ] (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (η : Θ → ℝ) : ∃ x, G.IsLogitState η x := by
  -- Take an equilibrium of the game where an action earns its logit choice minus its share.
  let H : ClassGame Θ A :=
    ⟨fun x θ a => (gibbs (η θ) (G.payoff x θ)).weights a - (x θ).weights a⟩
  obtain ⟨x, hx⟩ := exists_isNashEquilibrium (G := H) fun θ a =>
    (continuous_gibbs_payoff hG θ a).sub
      ((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ))
  refine ⟨x, fun θ => StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)⟩
  let L := gibbs (η θ) (G.payoff x θ)
  let m : ℝ := (x θ).iConvexComb (H.payoff x θ)
  have hle (a : A θ) : L.weights a - (x θ).weights a ≤ m := by
    have h : H.payoff x θ a ≤ (x θ).iConvexComb (H.payoff x θ) := by simpa using hx θ (.single a)
    exact h
  have hm : m ≤ 0 := by
    -- If `m` is positive, then all actions in use have a positive difference.
    by_contra! hm
    have h₁ (a : A θ) : 0 ≤ (x θ).weights a * (m - (L.weights a - (x θ).weights a)) :=
      mul_nonneg ((x θ).weights_nonneg a) (sub_nonneg.2 (hle a))
    have h₂ : ∑ a, (x θ).weights a * (m - (L.weights a - (x θ).weights a)) = 0 := by
      simp only [mul_sub _ m, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (x θ).total_of_fintype, one_mul]
      exact sub_eq_zero.2 (iConvexComb_eq_univ_sum _ _)
    have h₃ (a : A θ) : 0 < L.weights a - (x θ).weights a := by
      rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => h₁ a).1 h₂ a
        (Finset.mem_univ a)) with h | h
      · rw [h, sub_zero]
        exact gibbs_weights_pos _ _ a
      · linarith
    have h₄ := Finset.sum_pos (fun a (_ : a ∈ Finset.univ) => h₃ a) Finset.univ_nonempty
    rw [Finset.sum_sub_distrib, L.total_of_fintype, (x θ).total_of_fintype, sub_self] at h₄
    exact lt_irrefl _ h₄
  have h₁ : ∑ a, ((x θ).weights a - L.weights a) = 0 := by
    rw [Finset.sum_sub_distrib, L.total_of_fintype, (x θ).total_of_fintype, sub_self]
  exact sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => by
    linarith [hle a]).1 h₁ a (Finset.mem_univ a))

/-- Along a path of the logit dynamics, all actions are in use after the start. -/
theorem IsLogitPath.weights_pos (hy : G.IsLogitPath η y) {t : ℝ} (ht : 0 < t) (θ : Θ) (a : A θ) :
    0 < (y t θ).weights a := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun s => (y s θ).weights a * Real.exp s)
      ((gibbs (η θ) (G.payoff (y s) θ)).weights a * Real.exp s) (Ici 0) s :=
    ((isLogitPath_iff.1 hy s hs θ a).fun_mul
      (Real.hasDerivAt_exp s).hasDerivWithinAt).congr_deriv (by ring)
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    fun s _ => mul_pos (gibbs_weights_pos _ _ a) (Real.exp_pos s)
  have h₁ := hmono self_mem_Ici ht.le ht
  simp only [Real.exp_zero, mul_one] at h₁
  exact pos_of_mul_pos_left (((y 0 θ).weights_nonneg a).trans_lt h₁) (Real.exp_pos t).le

variable [Fintype Θ]

/-- **Existence of paths.** If the payoffs are Lipschitz, then a path of the logit dynamics starts
at each state. -/
theorem exists_isLogitPath (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (hη : ∀ θ, 0 < η θ) (p : ∀ θ, StdSimplex ℝ (A θ)) : ∃ y, G.IsLogitPath η y ∧ y 0 = p := by
  refine exists_isRevisionPath (fun θ b a => ?_)
    (fun x θ b a => (PopulationGame.logit_weights_pos _ _ a).le) p
  choose K hK using hG θ
  refine ⟨4 * ∑ b, |K b| / η θ, fun x x' => ?_⟩
  have hD : 0 ≤ ∑ ψ, l1Dist (x ψ) (x' ψ) := Finset.sum_nonneg fun _ _ => l1Dist_nonneg _ _
  have hK₀ (b : A θ) : 0 ≤ |K b| / η θ := div_nonneg (abs_nonneg _) (hη θ).le
  rw [mul_assoc]
  refine PopulationGame.abs_logit_sub_le
    (mul_nonneg (Finset.sum_nonneg fun b _ => hK₀ b) hD) (fun b => ?_) a
  rw [← sub_div, abs_div, abs_of_pos (hη θ)]
  calc |G.payoff x θ b - G.payoff x' θ b| / η θ
      ≤ |K b| * (∑ ψ, l1Dist (x ψ) (x' ψ)) / η θ :=
        div_le_div_of_nonneg_right ((hK b x x').trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) hD)) (hη θ).le
    _ = |K b| / η θ * ∑ ψ, l1Dist (x ψ) (x' ψ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun b => |K b| / η θ) (fun b _ => hK₀ b) (Finset.mem_univ b)) hD

/-! ### The logit gain -/

/-- This number measures how far the state is from a logit state. It is the sum of the relative
entropies of the classes with respect to their logit choices. The class `θ` has the weight
`w θ * η θ`. -/
@[expose] noncomputable def logitGain (G : ClassGame Θ A) (η w : Θ → ℝ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) : ℝ :=
  ∑ θ, w θ * (η θ * relEntropy (x θ) (gibbs (η θ) (G.payoff x θ)))

omit [Fintype Θ] in
private theorem term_nonneg (hη : ∀ θ, 0 < η θ) (hw : ∀ θ, 0 ≤ w θ) (x : ∀ θ, StdSimplex ℝ (A θ))
    (θ : Θ) : 0 ≤ w θ * (η θ * relEntropy (x θ) (gibbs (η θ) (G.payoff x θ))) :=
  mul_nonneg (hw θ) (mul_nonneg (hη θ).le
    (relEntropy_nonneg fun a _ => gibbs_weights_pos _ _ a))

/-- The logit gain is never negative. -/
theorem logitGain_nonneg (hη : ∀ θ, 0 < η θ) (hw : ∀ θ, 0 ≤ w θ) (x : ∀ θ, StdSimplex ℝ (A θ)) :
    0 ≤ G.logitGain η w x :=
  Finset.sum_nonneg fun θ _ => term_nonneg hη hw x θ

/-- **The logit gain is zero exactly at the logit states.** -/
theorem logitGain_eq_zero_iff (hη : ∀ θ, 0 < η θ) (hw : ∀ θ, 0 < w θ) :
    G.logitGain η w x = 0 ↔ G.IsLogitState η x := by
  rw [logitGain,
    Finset.sum_eq_zero_iff_of_nonneg fun θ _ => term_nonneg hη (fun θ => (hw θ).le) x θ]
  simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero, (hw _).ne', (hη _).ne', false_or]
  refine forall_congr' fun θ => ⟨fun h => StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_),
    fun h => by rw [← h, relEntropy_self]⟩
  have h₃ := sq_weights_sub_le_relEntropy (p := x θ) (x := gibbs (η θ) (G.payoff x θ))
    (fun a _ => gibbs_weights_pos _ _ a) a
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

/-- The logit gain in terms of the payoffs and the entropies. -/
private theorem logitGain_eq (hη : ∀ θ, 0 < η θ) (x : ∀ θ, StdSimplex ℝ (A θ)) :
    G.logitGain η w x = ∑ θ, w θ * (η θ * Real.log (∑ b, Real.exp (G.payoff x θ b / η θ)) -
      (∑ a, (x θ).weights a * G.payoff x θ a -
        η θ * ∑ a, (x θ).weights a * Real.log ((x θ).weights a))) := by
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [sum_mul_sub_eq (hη θ).ne']
  ring

omit [∀ θ, Nonempty (A θ)] [Fintype Θ] in
private theorem continuous_entropy (θ : Θ) : Continuous fun x : ∀ θ, StdSimplex ℝ (A θ) =>
    ∑ a, (x θ).weights a * Real.log ((x θ).weights a) :=
  continuous_finsetSum _ fun a _ => Real.continuous_mul_log.comp
    ((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ))

/-- For continuous payoffs, the logit gain is continuous in the state. -/
theorem continuous_logitGain (hη : ∀ θ, 0 < η θ) (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) :
    Continuous (G.logitGain η w) := by
  rw [show G.logitGain η w = _ from funext (logitGain_eq hη)]
  refine continuous_finsetSum _ fun θ _ => continuous_const.mul ((continuous_const.mul
    (Continuous.log (continuous_finsetSum _ fun b _ =>
      Real.continuous_exp.comp ((hG θ b).div_const _)) fun x =>
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne')).sub
    ((continuous_finsetSum _ fun a _ => ((StdSimplex.continuous_weights_apply ℝ a).comp
      (continuous_apply θ)).mul (hG θ a)).sub (continuous_const.mul (continuous_entropy θ))))

private theorem entropy_le {B : Type*} [Fintype B] [Nonempty B] {r : ℝ} (hr : 0 < r)
    (p : StdSimplex ℝ B) :
    -(r * ∑ a, p.weights a * Real.log (p.weights a)) ≤ r * Real.log (Fintype.card B) := by
  have h := sum_mul_sub_eq hr.ne' (fun _ => 0) p
  have h₁ := mul_nonneg hr.le (relEntropy_nonneg (p := p) (x := gibbs r fun _ => 0)
    fun a _ => gibbs_weights_pos _ _ a)
  simp only [mul_zero, Finset.sum_const_zero, zero_div, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, zero_sub] at h
  linarith

/-- **Close to a logit state, nobody can gain much.** The gain of a state is at most the logit gain
plus the noise of the classes times the logarithm of their numbers of actions. -/
theorem gain_le_logitGain_add (hη : ∀ θ, 0 < η θ) (hw : ∀ θ, 0 ≤ w θ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) : G.gain w x ≤
      G.logitGain η w x + ∑ θ, w θ * (η θ * Real.log (Fintype.card (A θ))) := by
  rw [logitGain_eq hη, gain, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw θ)
  have h₁ : G.topPayoff x θ ≤ η θ * Real.log (∑ b, Real.exp (G.payoff x θ b / η θ)) := by
    refine ciSup_le fun a => ?_
    rw [← div_le_iff₀' (hη θ), Real.le_log_iff_exp_le
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)]
    exact Finset.single_le_sum (f := fun b => Real.exp (G.payoff x θ b / η θ))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a)
  have h₂ := entropy_le (hη θ) (x θ)
  rw [iConvexComb_eq_univ_sum]
  linarith

omit [Fintype Θ] in
/-- **Little noise.** If the noise of all classes goes to zero, then the limits of logit states are
Nash equilibria. -/
theorem isNashEquilibrium_of_tendsto_isLogitState [Finite Θ] {ι : Type*} {l : Filter ι} [l.NeBot]
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) {η : ι → Θ → ℝ}
    {x : ι → ∀ θ, StdSimplex ℝ (A θ)} (hη : ∀ i θ, 0 < η i θ)
    (hη₀ : ∀ θ, Tendsto (fun i => η i θ) l (𝓝 0)) (hx : ∀ i, G.IsLogitState (η i) (x i))
    (hz : Tendsto x l (𝓝 z)) : G.IsNashEquilibrium z := by
  have := Fintype.ofFinite Θ
  refine (gain_eq_zero_iff (w := fun _ => 1) fun _ => one_pos).1
    (le_antisymm ?_ (gain_nonneg (fun _ => zero_le_one) z))
  have h₁ := ((continuous_gain (w := fun _ => 1) hG).tendsto z).comp hz
  have h₂ : Tendsto (fun i => ∑ θ, (1 : ℝ) * (η i θ * Real.log (Fintype.card (A θ)))) l
      (𝓝 (∑ θ : Θ, 1 * (0 * Real.log (Fintype.card (A θ))))) :=
    tendsto_finsetSum _ fun θ _ => ((hη₀ θ).mul_const _).const_mul _
  simp only [zero_mul, mul_zero, Finset.sum_const_zero] at h₂
  refine le_of_tendsto_of_tendsto' h₁ h₂ fun i => ?_
  have h := gain_le_logitGain_add (G := G) (w := fun _ => 1) (hη i) (fun _ => zero_le_one) (x i)
  rwa [(logitGain_eq_zero_iff (hη i) fun _ => one_pos).2 (hx i), zero_add] at h

/-- If a class moves to its logit choice, then its payoff plus the entropy grows at least at the
rate of the relative entropy. -/
private theorem mul_relEntropy_le {B : Type*} [Fintype B] [Nonempty B] {r : ℝ} (hr : 0 < r)
    (u : B → ℝ) {p : StdSimplex ℝ B} (hp : ∀ a, 0 < p.weights a) :
    r * relEntropy p (gibbs r u) ≤
      ∑ a, ((gibbs r u).weights a - p.weights a) * (u a - r * Real.log (p.weights a)) := by
  have h₁ := sum_mul_sub_eq hr.ne' u p
  have h₂ := sum_mul_sub_eq hr.ne' u (gibbs r u)
  have h₃ := mul_nonneg hr.le (relEntropy_nonneg (p := gibbs r u) (x := p) fun a _ => hp a)
  have h₄ : relEntropy (gibbs r u) p =
      ∑ a, (gibbs r u).weights a * Real.log ((gibbs r u).weights a) -
        ∑ a, (gibbs r u).weights a * Real.log (p.weights a) := by
    rw [relEntropy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.log_div (gibbs_weights_pos _ _ a).ne' (hp a).ne', mul_sub]
  have h₅ : ∑ a, ((gibbs r u).weights a - p.weights a) * (u a - r * Real.log (p.weights a)) =
      ∑ a, (gibbs r u).weights a * u a - ∑ a, p.weights a * u a -
        (r * ∑ a, (gibbs r u).weights a * Real.log (p.weights a) -
          r * ∑ a, p.weights a * Real.log (p.weights a)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [relEntropy_self] at h₂
  rw [h₄] at h₃
  rw [h₅]
  linarith

omit [Fintype Θ] in
private theorem IsLogitPath.hasDerivWithinAt_entropy (hy : G.IsLogitPath η y) {t : ℝ} (ht : 0 ≤ t)
    (θ : Θ) (hpos : ∀ a, 0 < (y t θ).weights a) :
    HasDerivWithinAt (fun s => ∑ a, (y s θ).weights a * Real.log ((y s θ).weights a))
      (∑ a, ((gibbs (η θ) (G.payoff (y t) θ)).weights a - (y t θ).weights a) *
        Real.log ((y t θ).weights a)) (Ici 0) t := by
  refine (HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ =>
    (Real.hasDerivAt_mul_log (hpos a).ne').comp_hasDerivWithinAt t
      (isLogitPath_iff.1 hy t ht θ a)).congr_deriv ?_
  have h : ∑ a, ((gibbs (η θ) (G.payoff (y t) θ)).weights a - (y t θ).weights a) = 0 := by
    rw [Finset.sum_sub_distrib, StdSimplex.total_of_fintype, StdSimplex.total_of_fintype, sub_self]
  rw [← add_zero (∑ a, _ * Real.log _), ← h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-! ### Potential games -/

/-- **The logit dynamics in potential games.** If a path comes close to a state again and again,
then this is a logit state. This holds for each start. -/
theorem IsLogitPath.isLogitState_of_mapClusterPt (hy : G.IsLogitPath η y) (hη : ∀ θ, 0 < η θ)
    (hw : ∀ θ, 0 < w θ) {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hP : G.IsPotential w P)
    (hPc : Continuous P) (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (hz : MapClusterPt z atTop y) : G.IsLogitState η z := by
  let Q (x : ∀ θ, StdSimplex ℝ (A θ)) : ℝ :=
    P x - ∑ θ, w θ * (η θ * ∑ a, (x θ).weights a * Real.log ((x θ).weights a))
  have hQ : Continuous Q := hPc.sub (continuous_finsetSum _ fun θ _ =>
    continuous_const.mul (continuous_const.mul (continuous_entropy θ)))
  obtain ⟨B, hB⟩ := (isCompact_range hQ).bddAbove
  -- Start one unit of time later. Then all actions are in use.
  let y' (t : ℝ) : ∀ θ, StdSimplex ℝ (A θ) := y (t + 1)
  have hy' : G.IsLogitPath η y' := fun t ht θ a => by
    have h := (hy (t + 1) (by linarith) θ a).comp t
      ((hasDerivAt_id t).add_const 1).hasDerivWithinAt (s := Ici 0)
      fun s (hs : 0 ≤ s) => (by simp only [id, mem_Ici]; linarith)
    rwa [mul_one] at h
  have hpos (t : ℝ) (ht : 0 ≤ t) (θ : Θ) (a : A θ) : 0 < (y' t θ).weights a :=
    hy.weights_pos (by linarith) θ a
  have hz' : MapClusterPt z atTop y' := by
    have h : map (fun t : ℝ => t + 1) atTop = atTop := (OrderIso.addRight (1 : ℝ)).map_atTop
    rw [MapClusterPt, ← h, map_map] at hz
    exact hz
  have hc := continuous_logitGain (w := w) hη hG
  have hlim : Tendsto (fun t => G.logitGain η w (y' t)) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_le (V := fun t => B - Q (y' t))
      (fun t ht => ((hP y' _ t (isLogitPath_iff.1 hy' t ht)).fun_sub
        (HasDerivWithinAt.fun_sum fun θ _ => ((hy'.hasDerivWithinAt_entropy ht θ
          (hpos t ht θ)).const_mul (η θ)).const_mul (w θ))).const_sub B)
      (fun t ht => ?_) (fun t _ => sub_nonneg.2 (hB ⟨_, rfl⟩))
      (fun t _ => logitGain_nonneg hη (fun θ => (hw θ).le) _)
      (uniformContinuousOn_comp_path (C := 1) hc (isLogitPath_iff.1 hy') fun t _ θ a => ?_)
    · rw [neg_le_neg_iff, logitGain, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun θ _ => ?_
      rw [← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ((mul_relEntropy_le (hη θ) _ (hpos t ht θ)).trans_eq
        (Finset.sum_congr rfl fun a _ => by ring)) (hw θ).le
    · rw [abs_le]
      have h₁ := (gibbs (η θ) (G.payoff (y' t) θ)).weights_nonneg a
      have h₂ := (gibbs (η θ) (G.payoff (y' t) θ)).weights_apply_le_one a
      have h₃ := (y' t θ).weights_nonneg a
      have h₄ := (y' t θ).weights_apply_le_one a
      constructor <;> linarith
  exact (logitGain_eq_zero_iff hη hw).1
    (eq_of_nhds_neBot (ClusterPt.mono (hz'.continuousAt_comp hc.continuousAt) hlim))

/-! ### Contractive games -/

/-- **Uniqueness.** In a contractive game, there is at most one logit state for each noise. -/
theorem IsContractive.eq_of_isLogitState (h : G.IsContractive w) (hw : ∀ θ, 0 < w θ)
    (hη : ∀ θ, 0 < η θ) (hx : G.IsLogitState η x) (hz : G.IsLogitState η z) : x = z := by
  have hterm (θ : Θ) : (((z θ).iConvexComb (G.payoff z θ) - (x θ).iConvexComb (G.payoff z θ)) -
      ((z θ).iConvexComb (G.payoff x θ) - (x θ).iConvexComb (G.payoff x θ))) =
        ∑ a, ((gibbs (η θ) (G.payoff z θ)).weights a - (gibbs (η θ) (G.payoff x θ)).weights a) *
          (G.payoff z θ a - G.payoff x θ a) := by
    rw [← hx θ, ← hz θ]
    simp only [iConvexComb_eq_univ_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hnonneg (θ : Θ) := mul_nonneg (hw θ).le
    (sum_gibbs_sub_mul_nonneg (hη θ) (G.payoff z θ) (G.payoff x θ))
  have h₁ := h x z
  simp only [attraction, hterm] at h₁
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => hnonneg θ).1
    (le_antisymm h₁ (Finset.sum_nonneg fun θ _ => hnonneg θ))
  funext θ
  rw [hx θ, hz θ]
  exact (gibbs_eq_of_sum_nonpos (hη θ)
    ((mul_eq_zero.1 (h₂ θ (Finset.mem_univ θ))).resolve_left (hw θ).ne').le).symm

/-- **The logit gain falls at an exponential rate.** Let the payoffs be linear in the state, plus a
constant, and let the game be contractive. Then the logit gain at the time `t` is at most `exp (-t)`
times the logit gain at the start. -/
theorem IsLogitPath.logitGain_le (hy : G.IsLogitPath η y) (hη : ∀ θ, 0 < η θ) (hw : ∀ θ, 0 ≤ w θ)
    (hG : G.HasAffinePayoffs) (hc : G.IsContractive w) {t : ℝ} (ht : 0 ≤ t) :
    G.logitGain η w (y t) ≤ Real.exp (-t) * G.logitGain η w (y 0) := by
  have hGc (θ : Θ) (a : A θ) := (hG.isLipschitzOnStates θ a).continuous
  have hpath := isLogitPath_iff.1 hy
  have hcont : ContinuousOn (fun t => G.logitGain η w (y t)) (Ici 0) :=
    (uniformContinuousOn_comp_path (C := 1) (continuous_logitGain hη hGc) hpath
      fun t _ θ a => by
        rw [abs_le]
        have h₁ := (gibbs (η θ) (G.payoff (y t) θ)).weights_nonneg a
        have h₂ := (gibbs (η θ) (G.payoff (y t) θ)).weights_apply_le_one a
        have h₃ := (y t θ).weights_nonneg a
        have h₄ := (y t θ).weights_apply_le_one a
        constructor <;> linarith).continuousOn
  -- The logit gain falls at least at a rate equal to its value.
  have hd (t : ℝ) (ht : 0 < t) : ∃ r, HasDerivWithinAt (fun t => G.logitGain η w (y t)) r
      (Ici 0) t ∧ r ≤ -G.logitGain η w (y t) := by
    let L (θ : Θ) := gibbs (η θ) (G.payoff (y t) θ)
    let D (θ : Θ) (a : A θ) : ℝ := G.payoff L θ a - G.payoff (y t) θ a
    have hF (θ : Θ) (a : A θ) : HasDerivWithinAt (fun s => G.payoff (y s) θ a) (D θ a) (Ici 0) t :=
      hG.hasDerivWithinAt (q := L) (hpath t ht.le) θ a
    have hZ (θ : Θ) : 0 < ∑ b, Real.exp (G.payoff (y t) θ b / η θ) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hlog (θ : Θ) : HasDerivWithinAt
        (fun s => η θ * Real.log (∑ b, Real.exp (G.payoff (y s) θ b / η θ)))
        (∑ a, (L θ).weights a * D θ a) (Ici 0) t := by
      refine (((HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ =>
        ((hF θ a).div_const (η θ)).exp).log (hZ θ).ne').const_mul (η θ)).congr_deriv ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := (hη θ).ne'
      simp only [L, gibbs_weights_eq]
      field_simp
    refine ⟨_, by
      simp only [logitGain_eq hη]
      exact HasDerivWithinAt.fun_sum fun θ _ => ((hlog θ).fun_sub
        ((HasDerivWithinAt.fun_sum fun a _ => (hpath t ht.le θ a).fun_mul (hF θ a)).fun_sub
          ((hy.hasDerivWithinAt_entropy ht.le θ (hy.weights_pos ht θ)).const_mul
            (η θ)))).const_mul (w θ), ?_⟩
    have h₁ : ∑ θ, w θ * ∑ a, ((L θ).weights a - (y t θ).weights a) * D θ a ≤ 0 := by
      refine le_of_eq_of_le ?_ (hc (y t) L)
      refine Finset.sum_congr rfl fun θ _ => congrArg _ ?_
      simp only [iConvexComb_eq_univ_sum, ← Finset.sum_sub_distrib, D]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h₂ : G.logitGain η w (y t) ≤ ∑ θ, w θ * ∑ a, ((L θ).weights a - (y t θ).weights a) *
        (G.payoff (y t) θ a - η θ * Real.log ((y t θ).weights a)) :=
      Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
        (mul_relEntropy_le (hη θ) _ (hy.weights_pos ht θ)) (hw θ)
    refine le_trans (le_of_eq ?_) (sub_le_sub h₁ h₂ |>.trans_eq (zero_sub _))
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← mul_sub]
    refine congrArg _ ?_
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hanti : AntitoneOn (fun t => Real.exp t * G.logitGain η w (y t)) (Ici 0) := by
    choose! r hr hle using hd
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (Real.continuous_exp.continuousOn.mul hcont)
      (f' := fun t => Real.exp t * G.logitGain η w (y t) + Real.exp t * r t)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht ⊢
      exact ((Real.hasDerivAt_exp t).hasDerivWithinAt.fun_mul (hr t ht)).mono Ioi_subset_Ici_self
    · rw [interior_Ici] at ht
      rw [← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le (by linarith [hle t ht])
  have h₁ := hanti self_mem_Ici ht ht
  simp only [Real.exp_zero, one_mul] at h₁
  rwa [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos t)]

/-- **The logit dynamics find almost equilibria.** In a contractive game with payoffs that are
linear in the state, plus a constant, the gain at the time `t` is at most `exp (-t)` times the logit
gain at the start, plus a small number that depends on the noise. -/
theorem IsLogitPath.gain_le (hy : G.IsLogitPath η y) (hη : ∀ θ, 0 < η θ) (hw : ∀ θ, 0 ≤ w θ)
    (hG : G.HasAffinePayoffs) (hc : G.IsContractive w) {t : ℝ} (ht : 0 ≤ t) :
    G.gain w (y t) ≤ Real.exp (-t) * G.logitGain η w (y 0) +
      ∑ θ, w θ * (η θ * Real.log (Fintype.card (A θ))) :=
  (gain_le_logitGain_add hη hw (y t)).trans
    (add_le_add_left (hy.logitGain_le hη hw hG hc ht) _)

/-- **Convergence in contractive games.** Let the payoffs be linear in the state, plus a constant.
In a contractive game, there is exactly one logit state for each noise, and each path converges
to it. -/
theorem IsContractive.exists_forall_tendsto_logit (hc : G.IsContractive w) (hw : ∀ θ, 0 < w θ)
    (hη : ∀ θ, 0 < η θ) (hG : G.HasAffinePayoffs) :
    ∃ z, (∀ x, G.IsLogitState η x ↔ x = z) ∧ ∀ y, G.IsLogitPath η y → Tendsto y atTop (𝓝 z) := by
  have hGc (θ : Θ) (a : A θ) := (hG.isLipschitzOnStates θ a).continuous
  obtain ⟨z, hz⟩ := exists_isLogitState hGc η
  have h₁ (x) (hx : G.IsLogitState η x) : x = z := hc.eq_of_isLogitState hw hη hx hz
  refine ⟨z, fun x => ⟨h₁ x, fun h => h ▸ hz⟩, fun y hy => ?_⟩
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun x _ hx => h₁ x ?_
  have h₂ : Tendsto (fun t => Real.exp (-t) * G.logitGain η w (y 0)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const (G.logitGain η w (y 0))
  have h₃ : Tendsto (fun t => G.logitGain η w (y t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
      (.of_forall fun t => logitGain_nonneg hη (fun θ => (hw θ).le) _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
      using hy.logitGain_le hη (fun θ => (hw θ).le) hG hc ht
  exact (logitGain_eq_zero_iff hη hw).1 (eq_of_nhds_neBot
    (ClusterPt.mono (hx.continuousAt_comp (continuous_logitGain hη hGc).continuousAt) h₃))

/-! ### Load games -/

omit [Fintype Θ] in
/-- **Loads.** All classes choose between the places `B`. The payoff is a common part that never
grows with the load, plus a number for the class and the place. For each noise, there is exactly one
logit state, and each path of the logit dynamics converges to it. -/
theorem exists_forall_tendsto_logit_loadGame [Finite Θ] {B : Type*} [Fintype B] [Nonempty B]
    {v : StdSimplex ℝ Θ} {d : B → ℝ → ℝ} {e : Θ → B → ℝ} (hv : ∀ θ, 0 < v.weights θ)
    (hη : ∀ θ, 0 < η θ) (hd : ∀ b, AntitoneOn (d b) (Icc 0 1))
    (hdc : ∀ b, ContinuousOn (d b) (Icc 0 1)) :
    ∃ z, (∀ x, (loadGame v fun θ b s => d b s + e θ b).IsLogitState η x ↔ x = z) ∧
      ∀ y, (loadGame v fun θ b s => d b s + e θ b).IsLogitPath η y → Tendsto y atTop (𝓝 z) := by
  have := Fintype.ofFinite Θ
  have hG := continuous_payoff_loadGame (w := v) (c := fun θ b s => d b s + e θ b)
    fun θ b => (hdc b).add continuousOn_const
  obtain ⟨z, hz⟩ := exists_isLogitState hG η
  have h₁ (x) (hx : (loadGame v fun θ b s => d b s + e θ b).IsLogitState η x) : x = z :=
    (isContractive_loadGame hd).eq_of_isLogitState hv hη hx hz
  obtain ⟨P, hPl, hP⟩ := exists_isPotential_loadGame (w := v) (e := e) hdc
  exact ⟨z, fun x => ⟨h₁ x, fun h => h ▸ hz⟩, fun y hy =>
    isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun x _ hx =>
      h₁ x (hy.isLogitState_of_mapClusterPt hη hv hP hPl.continuous hG hx)⟩

end

end GameTheoryLib.ClassGame
