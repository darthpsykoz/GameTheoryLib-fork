module

public import GameTheoryLib.MathlibExtras.GibbsLaw
public import GameTheoryLib.MathlibExtras.Tilt
public import GameTheoryLib.MathlibExtras.TimeMean
public import GameTheoryLib.Population.AlmostBestResponse

import GameTheoryLib.Population.FictitiousPlay
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averages over time of the replicator dynamics with several classes

A path of the replicator dynamics does not have to converge. Here we look at the average state from
the time `0` to the time `T`. The payoffs are linear in the state, plus a constant. This is the case
if the agents meet agents of all classes at random, and in each game with two players.

At the time `T`, the shares are proportional to the shares at the start times `exp (T * u a)`, where
`u a` is the payoff of the action `a` in the average state (`IsReplicatorPath.eq_tilt`). So if all
actions have the same share at the start, then the present state is the logit choice for the average
state, with the noise `1 / T` (`IsReplicatorPath.eq_gibbs`). The average state moves towards the
present state with the speed `1 / T` (`IsReplicatorPath.hasDerivAt_averageState`). So the averages
follow fictitious play in continuous time, but with small mistakes that disappear
(`IsReplicatorPath.topPayoff_averageState_le`).

Let all actions be in use at the start.

* **Contractive games.** The gain in the average state is at most a constant divided by `T`
  (`IsReplicatorPath.gain_averageState_le`). So all limit points of the average state are
  equilibria.
* **Potential games.** All limit points of the average state are equilibria
  (`IsReplicatorPath.isNashEquilibrium_of_isPotential`).
* **All games.** The set of the limit points of the average state is invariant for the best response
  dynamics (`IsReplicatorPath.exists_forall_mapClusterPt_averageState`). If the average state
  converges, then the limit is an equilibrium
  (`IsReplicatorPath.isNashEquilibrium_of_tendsto_averageState`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4,
pages 108 and 109. The text refers to Hofbauer, Sorin & Viossat (2009) for the relation with best
responses, and it has no proofs.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras MeasureTheory Set
open scoped Topology

variable {Θ : Type*} {A : Θ → Type*} [∀ θ, Finite (A θ)] {G : ClassGame Θ A} {w : Θ → ℝ}
  {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} {z : ∀ θ, StdSimplex ℝ (A θ)} {T δ : ℝ}

/-- The state with the average shares from the time `0` to the time `T`. -/
@[expose] noncomputable def averageState (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) (T : ℝ) :
    ∀ θ, StdSimplex ℝ (A θ) :=
  fun θ => timeMean (fun t => y t θ) T

/-- The integral of a continuous function on `[0, ∞)` is differentiable. -/
private theorem hasDerivWithinAt_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun t => ∫ s in 0..t, g s) (g t) (Ici 0) t := by
  have hg' : Continuous fun s => g (max s 0) :=
    hg.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right _ _
  have h := ((hg'.integral_hasStrictDerivAt 0 t).hasDerivAt).hasDerivWithinAt (s := Ici 0)
  rw [max_eq_left ht] at h
  have heq (r : ℝ) (hr : 0 ≤ r) : ∫ s in 0..r, g s = ∫ s in 0..r, g (max s 0) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hr] at hs
      simp only [max_eq_left hs.1]
  exact h.congr heq (heq t ht)

namespace IsReplicatorPath

omit [∀ θ, Finite (A θ)] in
private theorem continuousOn_weights (h : G.IsReplicatorPath y) (θ : Θ) (a : A θ) :
    ContinuousOn (fun t => (y t θ).weights a) (Ici 0) :=
  fun t ht => (h t ht θ a).continuousWithinAt

private theorem continuousOn (h : G.IsReplicatorPath y) : ContinuousOn y (Ici 0) := by
  refine continuousOn_pi.2 fun θ => ?_
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (A θ)).isInducing.continuousOn_iff]
  exact continuousOn_pi.2 fun a => h.continuousOn_weights θ a

/-- **The shares grow with the accumulated payoffs.** The share of an action at the time `T` is its
share at the start times the exponential of a number. This number is the integral of the payoff of
the action minus the average payoff of its class. -/
theorem weights_eq (h : G.IsReplicatorPath y) (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (hT : 0 ≤ T) (θ : Θ) (a : A θ) :
    (y T θ).weights a = (y 0 θ).weights a * Real.exp ((∫ t in 0..T, G.payoff (y t) θ a) -
      ∫ t in 0..T, (y t θ).iConvexComb (G.payoff (y t) θ)) := by
  let S (t : ℝ) : ℝ := (∫ s in 0..t, G.payoff (y s) θ a) -
    ∫ s in 0..t, (y s θ).iConvexComb (G.payoff (y s) θ)
  have hS (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt S
      (G.payoff (y t) θ a - (y t θ).iConvexComb (G.payoff (y t) θ)) (Ici 0) t :=
    (hasDerivWithinAt_integral ((hG θ a).comp_continuousOn h.continuousOn) ht).fun_sub
      (hasDerivWithinAt_integral
        ((continuous_iConvexComb_payoff_self hG θ).comp_continuousOn h.continuousOn) ht)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt
      (fun t => (y t θ).weights a * Real.exp (-S t)) 0 (Ici 0) t :=
    ((h t ht θ a).fun_mul (hS t ht).fun_neg.exp).congr_deriv (by ring)
  have h₁ := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (fun t ht => ((hd t ht.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun t ht => (hd t ht.1).mono (Ici_subset_Ici.2 ht.1)) T (right_mem_Icc.2 hT)
  have h₂ : S 0 = 0 := by simp [S]
  rw [h₂, neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv,
    div_eq_iff (Real.exp_pos _).ne'] at h₁
  exact h₁

variable [Fintype Θ]

/-- In a game with payoffs that are linear in the state, plus a constant, the payoff in the average
state is the average payoff over time. -/
theorem payoff_averageState (h : G.IsReplicatorPath y) (hG : G.HasAffinePayoffs) (hT : 0 < T)
    (θ : Θ) (a : A θ) :
    G.payoff (averageState y T) θ a = T⁻¹ * ∫ t in 0..T, G.payoff (y t) θ a := by
  obtain ⟨c, u, hu⟩ := hG θ a
  have hc (ψ : Θ) : ContinuousOn (fun t => (y t ψ).iConvexComb (u ψ)) (Icc 0 T) :=
    continuousOn_iConvexComb (fun b => (h.continuousOn_weights ψ b).mono Icc_subset_Ici_self) _
  have hi (ψ : Θ) := (hc ψ).intervalIntegrable_of_Icc (μ := volume) hT.le
  simp only [hu, averageState]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuousOn_finsetSum _ fun ψ _ => hc ψ).intervalIntegrable_of_Icc hT.le),
    intervalIntegral.integral_finsetSum fun ψ _ => hi ψ, intervalIntegral.integral_const,
    mul_add, Finset.mul_sum, sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
  exact congrArg _ (Finset.sum_congr rfl fun ψ _ => iConvexComb_timeMean hT
    (fun b => (h.continuousOn_weights ψ b).mono Icc_subset_Ici_self) _)

omit [∀ θ, Finite (A θ)] in
private theorem continuous_payoff [∀ θ, Finite (A θ)] (hG : G.HasAffinePayoffs) (θ : Θ)
    (a : A θ) : Continuous fun x => G.payoff x θ a := by
  have := fun θ => Fintype.ofFinite (A θ)
  exact (hG.isLipschitzOnStates θ a).continuous

/-- **The present state is a smooth reply to the average state.** The shares at the time `T` are
proportional to the shares at the start times `exp (T * u a)`, where `u a` is the payoff of the
action `a` in the average state. -/
theorem eq_tilt [∀ θ, Fintype (A θ)] (h : G.IsReplicatorPath y) (hG : G.HasAffinePayoffs)
    (hT : 0 < T) (θ : Θ) :
    y T θ = tilt (y 0 θ) fun a => T * G.payoff (averageState y T) θ a := by
  refine eq_tilt_of_forall
    (k := Real.exp (-∫ t in 0..T, (y t θ).iConvexComb (G.payoff (y t) θ))) fun a => ?_
  rw [h.weights_eq (continuous_payoff hG) hT.le, h.payoff_averageState hG hT, ← mul_assoc,
    mul_inv_cancel₀ hT.ne', one_mul, mul_assoc, ← Real.exp_add, sub_eq_add_neg]

/-- **The logit choice with the noise `1 / T`.** Let all actions of a class have the same share at
the start. Then at the time `T`, the class uses the logit rule for the payoffs in the average state,
with the noise `1 / T`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), page 109,
which refers to Hofbauer, Sorin & Viossat (2009). -/
theorem eq_gibbs [∀ θ, Fintype (A θ)] (h : G.IsReplicatorPath y) (hG : G.HasAffinePayoffs)
    (hT : 0 < T) (θ : Θ) [Nonempty (A θ)]
    (h₀ : ∀ a b, (y 0 θ).weights a = (y 0 θ).weights b) :
    y T θ = gibbs T⁻¹ (G.payoff (averageState y T) θ) := by
  obtain ⟨c, hc⟩ := (y 0 θ).support_weights_nonempty
  have hc' : (y 0 θ).weights c ≠ 0 := Finsupp.mem_support_iff.1 hc
  rw [h.eq_tilt hG hT]
  refine (eq_tilt_of_forall (k := ((y 0 θ).weights c *
    ∑ b, Real.exp (G.payoff (averageState y T) θ b / T⁻¹))⁻¹) fun a => ?_).symm
  rw [gibbs_weights_eq, h₀ a c, div_inv_eq_mul, mul_comm (G.payoff _ θ a)]
  field_simp

/-! ### The average state follows perturbed best responses -/

omit [Fintype Θ] in
/-- **The average state moves towards the present state**, with the speed `1 / T`. -/
theorem hasDerivAt_averageState (h : G.IsReplicatorPath y) (hT : 0 < T) (θ : Θ) (a : A θ) :
    HasDerivAt (fun T => (averageState y T θ).weights a)
      (((y T θ).weights a - (averageState y T θ).weights a) / T) T := by
  have hw {S : ℝ} (hS : 0 < S) : (averageState y S θ).weights a =
      S⁻¹ * ∫ t in 0..S, (y t θ).weights a :=
    timeMean_weights hS (fun b => (h.continuousOn_weights θ b).mono Icc_subset_Ici_self) a
  have h₁ := (hasDerivWithinAt_integral (h.continuousOn_weights θ a) hT.le).hasDerivAt
    (Ici_mem_nhds hT)
  refine (((hasDerivAt_inv hT.ne').fun_mul h₁).congr_deriv ?_).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hT] with S hS using hw hS)
  rw [hw hT]
  field_simp
  ring

/-- **The gain of an action until the time `T`.** If at least the share `δ > 0` of the class uses an
action at the start, then in the average state, its payoff is at most the average payoff of the
class over time plus `log (1 / δ) / T`. -/
theorem payoff_averageState_le (h : G.IsReplicatorPath y) (hG : G.HasAffinePayoffs) (hT : 0 < T)
    (hδ : 0 < δ) {θ : Θ} {a : A θ} (h₀ : δ ≤ (y 0 θ).weights a) :
    G.payoff (averageState y T) θ a ≤
      T⁻¹ * (∫ t in 0..T, (y t θ).iConvexComb (G.payoff (y t) θ)) + Real.log (1 / δ) / T := by
  have h₁ := h.weights_eq (continuous_payoff hG) hT.le θ a
  have h₂ := (y T θ).weights_apply_le_one a
  rw [h₁] at h₂
  have h₃ := Real.log_le_log (mul_pos (hδ.trans_le h₀) (Real.exp_pos _)) h₂
  rw [Real.log_mul (hδ.trans_le h₀).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at h₃
  have h₄ := Real.log_le_log hδ h₀
  rw [h.payoff_averageState hG hT, one_div, Real.log_inv, div_eq_inv_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hT.le)

/-- **The present state is almost a best reply to the average state.** If at least the share `δ > 0`
of the class uses each action at the start, then the error is at most `log (1 / δ) / T`. -/
theorem topPayoff_averageState_le (h : G.IsReplicatorPath y) (hG : G.HasAffinePayoffs)
    (hT : 0 < T) (hδ : 0 < δ) {θ : Θ} (h₀ : ∀ a, δ ≤ (y 0 θ).weights a) :
    G.topPayoff (averageState y T) θ ≤
      (y T θ).iConvexComb (G.payoff (averageState y T) θ) + Real.log (1 / δ) / T := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨c, -⟩ := (y 0 θ).support_weights_nonempty
  have : Nonempty (A θ) := ⟨c⟩
  refine ciSup_le fun a => ?_
  set u := G.payoff (averageState y T) θ with hu
  -- All scores are compared with the average of the logarithms of the growth factors.
  let B := ∫ t in 0..T, (y t θ).iConvexComb (G.payoff (y t) θ)
  have hlog (b : A θ) : Real.log ((y T θ).weights b / (y 0 θ).weights b) = T * u b - B := by
    rw [h.weights_eq (continuous_payoff hG) hT.le θ b,
      mul_div_cancel_left₀ _ (hδ.trans_le (h₀ b)).ne', Real.log_exp, hu,
      h.payoff_averageState hG hT, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  have h₁ : 0 ≤ T * (y T θ).iConvexComb u - B := by
    have h₂ := relEntropy_nonneg (p := y T θ) (x := y 0 θ) fun b _ => hδ.trans_le (h₀ b)
    simp only [relEntropy, hlog, mul_sub, Finset.sum_sub_distrib] at h₂
    rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul] at h₂
    rw [iConvexComb_eq_univ_sum, Finset.mul_sum]
    refine h₂.trans_eq (congrArg (· - B) (Finset.sum_congr rfl fun b _ => by ring))
  have h₂ : T * u a - B ≤ Real.log (1 / δ) := by
    rw [← hlog]
    have hpos : 0 < (y T θ).weights a := by
      rw [h.weights_eq (continuous_payoff hG) hT.le θ a]
      exact mul_pos (hδ.trans_le (h₀ a)) (Real.exp_pos _)
    exact Real.log_le_log (div_pos hpos (hδ.trans_le (h₀ a)))
      (div_le_div₀ zero_le_one ((y T θ).weights_apply_le_one a) hδ (h₀ a))
  rw [← sub_le_iff_le_add', le_div_iff₀ hT]
  linarith

/-! ### Contractive games -/

/-- **The average state is almost an equilibrium in contractive games.** Let the payoffs be linear
in the state, plus a constant. If at least the share `δ > 0` of each class uses each action at the
start, then the gain in the average state at the time `T` is at most `log (1 / δ) / T` times the sum
of the weights. -/
theorem gain_averageState_le (h : G.IsReplicatorPath y) (hG : G.HasAffinePayoffs)
    (hc : G.IsContractive w) (hw : ∀ θ, 0 ≤ w θ) (hT : 0 < T) (hδ : 0 < δ)
    (h₀ : ∀ θ a, δ ≤ (y 0 θ).weights a) :
    G.gain w (averageState y T) ≤ (∑ θ, w θ) * (Real.log (1 / δ) / T) := by
  have := fun θ => Fintype.ofFinite (A θ)
  let p := averageState y T
  have hcont := continuous_payoff hG
  have hint {φ : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hφ : Continuous φ) :
      IntervalIntegrable (fun t => φ (y t)) volume 0 T :=
    ((hφ.comp_continuousOn h.continuousOn).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  -- The average payoffs over time are not larger than the payoffs in the average state.
  have key : ∑ θ, w θ * (T⁻¹ * ∫ t in 0..T, (y t θ).iConvexComb (G.payoff (y t) θ)) ≤
      ∑ θ, w θ * (p θ).iConvexComb (G.payoff p θ) := by
    have h₁ (θ : Θ) := hint (continuous_iConvexComb_payoff_self hcont θ)
    have h₂ (θ : Θ) := hint (continuous_iConvexComb_payoff hcont θ (p θ))
    have h₃ (θ : Θ) : IntervalIntegrable (fun t => (y t θ).iConvexComb (G.payoff p θ))
        volume 0 T := by
      refine hint (φ := fun x => (x θ).iConvexComb (G.payoff p θ)) ?_
      simp only [iConvexComb_eq_univ_sum]
      exact continuous_finsetSum _ fun a _ => ((StdSimplex.continuous_weights_apply ℝ a).comp
        (continuous_apply θ)).mul continuous_const
    have h₄ : ∫ t in 0..T, G.attraction w p (y t) ≤ 0 := by
      have := intervalIntegral.integral_nonneg (μ := volume) hT.le fun t (_ : t ∈ Icc 0 T) =>
        neg_nonneg.2 (hc p (y t))
      rwa [intervalIntegral.integral_neg, neg_nonneg] at this
    have h₅ : ∫ t in 0..T, G.attraction w p (y t) =
        T * (∑ θ, w θ * (T⁻¹ * ∫ t in 0..T, (y t θ).iConvexComb (G.payoff (y t) θ)) -
          ∑ θ, w θ * (p θ).iConvexComb (G.payoff p θ)) := by
      simp only [attraction]
      rw [intervalIntegral.integral_finsetSum fun θ _ => ((((h₁ θ).sub (h₂ θ)).sub
        ((h₃ θ).sub intervalIntegrable_const)).const_mul _), ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ => ?_
      have h₆ : ∫ t in 0..T, (p θ).iConvexComb (G.payoff (y t) θ) =
          T * (p θ).iConvexComb (G.payoff p θ) := by
        simp only [iConvexComb_eq_univ_sum]
        rw [intervalIntegral.integral_finsetSum fun a _ => (hint (hcont θ a)).const_mul _,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [intervalIntegral.integral_const_mul, h.payoff_averageState hG hT]
        field_simp
      have h₇ : ∫ t in 0..T, (y t θ).iConvexComb (G.payoff p θ) =
          T * (p θ).iConvexComb (G.payoff p θ) := by
        rw [show p θ = timeMean (fun t => y t θ) T from rfl, iConvexComb_timeMean hT
          fun b => (h.continuousOn_weights θ b).mono Icc_subset_Ici_self]
        field_simp
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((h₁ θ).sub (h₂ θ)) ((h₃ θ).sub intervalIntegrable_const),
        intervalIntegral.integral_sub (h₁ θ) (h₂ θ), intervalIntegral.integral_sub (h₃ θ)
          intervalIntegrable_const, h₆, h₇, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp
      ring
    rw [h₅] at h₄
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h₄ hT)
  have htop (θ : Θ) : G.topPayoff p θ ≤
      T⁻¹ * (∫ t in 0..T, (y t θ).iConvexComb (G.payoff (y t) θ)) + Real.log (1 / δ) / T := by
    obtain ⟨c, -⟩ := (y 0 θ).support_weights_nonempty
    have : Nonempty (A θ) := ⟨c⟩
    exact ciSup_le fun a => h.payoff_averageState_le hG hT hδ (h₀ θ a)
  have h₁ := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (htop θ) (hw θ)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h₁
  simp only [gain, mul_sub, Finset.sum_sub_distrib]
  change (∑ θ, w θ * G.topPayoff p θ) - ∑ θ, w θ * (p θ).iConvexComb (G.payoff p θ) ≤ _
  linarith

omit [Fintype Θ] in
private theorem exists_le_weights [Finite Θ] {x : ∀ θ, StdSimplex ℝ (A θ)}
    (h₀ : ∀ θ a, 0 < (x θ).weights a) : ∃ δ > 0, ∀ θ a, δ ≤ (x θ).weights a := by
  rcases isEmpty_or_nonempty (Σ θ, A θ) with hE | _
  · exact ⟨1, one_pos, fun θ a => hE.elim ⟨θ, a⟩⟩
  · obtain ⟨q, hq⟩ := Finite.exists_min fun q : Σ θ, A θ => (x q.1).weights q.2
    exact ⟨_, h₀ q.1 q.2, fun θ a => hq ⟨θ, a⟩⟩

/-- **The averages find equilibria in contractive games.** Let the payoffs be linear in the state,
plus a constant, and let all actions be in use at the start. If the average state comes close to a
state again and again, then this state is a Nash equilibrium. -/
theorem isNashEquilibrium_of_isContractive (h : G.IsReplicatorPath y) (hG : G.HasAffinePayoffs)
    (hc : G.IsContractive w) (hw : ∀ θ, 0 < w θ) (h₀ : ∀ θ a, 0 < (y 0 θ).weights a)
    (hz : MapClusterPt z atTop (averageState y)) : G.IsNashEquilibrium z := by
  obtain ⟨δ, hδ, hle⟩ := exists_le_weights h₀
  have hlim : Tendsto (fun T => G.gain w (averageState y T)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun T => (∑ θ, w θ) * (Real.log (1 / δ) / T)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (∑ θ, w θ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      (.of_forall fun T => gain_nonneg (fun θ => (hw θ).le) _) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
      using h.gain_averageState_le hG hc (fun θ => (hw θ).le) hT hδ hle
  exact (gain_eq_zero_iff hw).1 (eq_of_nhds_neBot (ClusterPt.mono
    (hz.continuousAt_comp (continuous_gain (continuous_payoff hG)).continuousAt) hlim))

/-! ### The average state follows almost best responses -/

/-- **The averages follow almost best responses**, if the time is measured on a logarithmic scale.
If at least the share `δ > 0` of each class uses each action at the start, then the error at the
time `s` is at most `log (1 / δ) * exp (-s)`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), page 109,
which refers to Hofbauer, Sorin & Viossat (2009). -/
theorem isAlmostBestResponsePath (h : G.IsReplicatorPath y) (hG : G.HasAffinePayoffs) (hδ : 0 < δ)
    (h₀ : ∀ θ a, δ ≤ (y 0 θ).weights a) :
    G.IsAlmostBestResponsePath (fun s => Real.log (1 / δ) * Real.exp (-s))
      fun s => averageState y (Real.exp s) := by
  have hd (s : ℝ) (θ : Θ) (a : A θ) := ((h.hasDerivAt_averageState (Real.exp_pos s) θ a).comp s
    (Real.hasDerivAt_exp s)).congr_deriv (div_mul_cancel₀ _ (Real.exp_pos s).ne')
  refine ⟨fun θ a s _ => (hd s θ a).continuousAt.continuousWithinAt, fun s _ θ =>
    ⟨y (Real.exp s) θ, ?_, fun a => (hd s θ a).hasDerivWithinAt⟩⟩
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact h.topPayoff_averageState_le hG (Real.exp_pos s) hδ (h₀ θ)

private theorem tendsto_error (C : ℝ) : Tendsto (fun s => C * Real.exp (-s)) atTop (𝓝 0) := by
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

/-- **The limit points of the averages are invariant** for the best response dynamics. The payoffs
are linear in the state, plus a constant, and all actions are in use at the start. If the average
state comes close to `z` again and again, then there is a path `x` of the best response dynamics for
all times, also the negative ones. At the time `0`, it is in the state `z`. At each time, its state
is a limit point of the average state. -/
theorem exists_forall_mapClusterPt_averageState (h : G.IsReplicatorPath y)
    (hG : G.HasAffinePayoffs) (h₀ : ∀ θ a, 0 < (y 0 θ).weights a)
    (hz : MapClusterPt z atTop (averageState y)) :
    ∃ x : ℝ → ∀ θ, StdSimplex ℝ (A θ), x 0 = z ∧ (∀ s, MapClusterPt (x s) atTop (averageState y)) ∧
      ∀ r, G.IsBestResponsePath fun s => x (s + r) := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨δ, hδ, hle⟩ := exists_le_weights h₀
  obtain ⟨x, hx₀, hx, hx'⟩ := (h.isAlmostBestResponsePath hG hδ hle).exists_forall_mapClusterPt
    hG.isLipschitzOnStates (tendsto_error _) (mapClusterPt_comp_exp_iff.2 hz)
  exact ⟨x, hx₀, fun s => mapClusterPt_comp_exp_iff.1 (hx s), hx'⟩

/-- **The averages find equilibria in potential games.** In a potential game with payoffs that are
linear in the state, plus a constant, let all actions be in use at the start. If the average state
comes close to a state again and again, then this state is a Nash equilibrium. -/
theorem isNashEquilibrium_of_isPotential [∀ θ, Fintype (A θ)] (h : G.IsReplicatorPath y)
    (hG : G.HasAffinePayoffs) {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hP : G.IsPotential w P)
    (hPc : Continuous P) (hw : ∀ θ, 0 < w θ) (h₀ : ∀ θ a, 0 < (y 0 θ).weights a)
    (hz : MapClusterPt z atTop (averageState y)) : G.IsNashEquilibrium z := by
  obtain ⟨δ, hδ, hle⟩ := exists_le_weights h₀
  exact (h.isAlmostBestResponsePath hG hδ hle).isNashEquilibrium_of_isPotential hP hPc
    (continuous_payoff hG) hw (fun _ _ => le_rfl) (mapClusterPt_comp_exp_iff.2 hz)

/-! ### Averages that converge -/

/-- **If the average state converges, then the limit is an equilibrium.** The payoffs are linear in
the state, plus a constant, and all actions are in use at the start.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), page 108,
for two players. -/
theorem isNashEquilibrium_of_tendsto_averageState (h : G.IsReplicatorPath y)
    (hG : G.HasAffinePayoffs) (h₀ : ∀ θ a, 0 < (y 0 θ).weights a)
    (hz : Tendsto (averageState y) atTop (𝓝 z)) : G.IsNashEquilibrium z := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨δ, hδ, hle⟩ := exists_le_weights h₀
  have hcont := continuous_payoff hG
  refine isNashEquilibrium_iff_forall_mem_support.2 fun θ a ha b => ?_
  have hza : 0 < (z θ).weights a :=
    ((z θ).weights_nonneg a).lt_of_ne (Finsupp.mem_support_iff.1 ha).symm
  by_contra! hlt
  obtain ⟨e, he₀, he⟩ := exists_between (sub_pos.2 hlt)
  -- The action is worse than another one, so its share tends to zero.
  have hy : Tendsto (fun T => (y T θ).weights a) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun T => Real.log (1 / δ) / T * e⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const e⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      (.of_forall fun T => (y T θ).weights_nonneg a) ?_
    filter_upwards [((((hcont θ b).sub (hcont θ a)).tendsto z).comp hz).eventually_const_lt he,
      eventually_gt_atTop 0] with T hT hT₀
    have h₂ := h.topPayoff_averageState_le hG hT₀ hδ (hle θ)
    have h₃ := payoff_le_topPayoff (G := G) (averageState y T) θ
    set m := G.topPayoff (averageState y T) θ
    have h₄ : (y T θ).weights a * e ≤ m - (y T θ).iConvexComb (G.payoff (averageState y T) θ) := by
      have h₅ : m - (y T θ).iConvexComb (G.payoff (averageState y T) θ) =
          ∑ c, (y T θ).weights c * (m - G.payoff (averageState y T) θ c) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          StdSimplex.total_of_fintype, one_mul, iConvexComb_eq_univ_sum]
      rw [h₅]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ((y T θ).weights_nonneg a))
        (Finset.single_le_sum (f := fun c => (y T θ).weights c *
          (m - G.payoff (averageState y T) θ c)) (fun c _ => mul_nonneg
            ((y T θ).weights_nonneg c) (sub_nonneg.2 (h₃ c))) (Finset.mem_univ a))
      change e < G.payoff (averageState y T) θ b - G.payoff (averageState y T) θ a at hT
      linarith [h₃ b]
    rw [← div_eq_mul_inv, le_div_iff₀ he₀]
    linarith
  -- So the average share falls with a speed that does not tend to zero.
  let f (s : ℝ) : ℝ := (averageState y (Real.exp s) θ).weights a
  have hf : Tendsto f atTop (𝓝 ((z θ).weights a)) :=
    ((StdSimplex.continuous_weights_apply ℝ a).tendsto (z θ)).comp
      ((tendsto_pi_nhds.1 hz θ).comp Real.tendsto_exp_atTop)
  have hd (s : ℝ) := (h.hasDerivAt_averageState (Real.exp_pos s) θ a).comp s
    (Real.hasDerivAt_exp s) |>.congr_deriv (div_mul_cancel₀ _ (Real.exp_pos s).ne')
  have hlim : Tendsto (fun s => (y (Real.exp s) θ).weights a - f s) atTop
      (𝓝 (-(z θ).weights a)) := by
    simpa using (hy.comp Real.tendsto_exp_atTop).sub hf
  set c := (z θ).weights a
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show -c < -(c / 2) by linarith))
  have hanti : AntitoneOn (fun s => f s + c / 2 * s) (Ici S) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici S)
      (f' := fun s => (y (Real.exp s) θ).weights a - f s + c / 2 * 1)
      (fun s _ => ((hd s).fun_add ((hasDerivAt_id s).const_mul _)).continuousAt.continuousWithinAt)
      (fun s _ => ((hd s).fun_add ((hasDerivAt_id s).const_mul _)).hasDerivWithinAt)
      (fun s hs => by linarith [hS s (interior_subset hs)])
  have h₁ := hanti self_mem_Ici (show S ≤ S + 4 / c by linarith [show 0 < 4 / c by positivity])
    (by linarith [show 0 < 4 / c by positivity])
  have h₂ : c / 2 * (4 / c) = 2 := by field_simp; norm_num
  have h₃ : f S ≤ 1 := (averageState y (Real.exp S) θ).weights_apply_le_one a
  have h₄ : 0 ≤ f (S + 4 / c) := (averageState y (Real.exp _) θ).weights_nonneg a
  simp only [mul_add, h₂] at h₁
  linarith

end IsReplicatorPath

end

end GameTheoryLib.ClassGame
