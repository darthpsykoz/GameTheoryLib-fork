module

public import GameTheoryLib.Population.FictitiousPlay

import GameTheoryLib.MathlibExtras.Dissipation
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The best response dynamics in contractive games

Let the payoffs be linear in the state, plus a constant (`HasAffinePayoffs`), and let the game be
contractive (`IsContractive`): if a group moves to other actions, then these actions do not become
more attractive compared with the old ones. Then the gain of the state falls at an exponential rate
along each path of the best response dynamics (`IsBestResponsePath.gain_le`). So all limit points
are equilibria. If moves never change the comparison (`IsNeutral`), then the gain at the time `t` is
exactly `exp (-t)` times the gain at the start (`IsBestResponsePath.gain_eq`). This is the case for
two players with opposite interests, see `GameTheoryLib.Population.PlayersFictitiousPlay`.

Load games are contractive if more users never make a place better. So the rate holds if the payoffs
fall linearly with the load (`IsBestResponsePath.gain_le_loadGame`).

For fictitious play in continuous time, `exp (-t)` becomes `1 / t` (`IsFictitiousPlayPath.gain_le`).

The dynamics are from Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
equation (3.64). The results are not in the book. For two players with opposite interests, the
exponential rate is a classical result on fictitious play in continuous time.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras MeasureTheory Set
open scoped NNReal Topology

variable {Θ : Type*} [Fintype Θ] {A : Θ → Type*} {G : ClassGame Θ A} {w : Θ → ℝ}
  {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} {z : ∀ θ, StdSimplex ℝ (A θ)}

/-- Each payoff is a constant plus a sum over all classes. Each summand is an average over the
actions of the class. This holds if the agents meet agents of all classes at random. -/
@[expose] def HasAffinePayoffs (G : ClassGame Θ A) : Prop :=
  ∀ θ a, ∃ (c : ℝ) (u : ∀ ψ, A ψ → ℝ), ∀ x, G.payoff x θ a = c + ∑ ψ, (x ψ).iConvexComb (u ψ)

/-- This number says how much more attractive the move from `x` to `p` becomes after the move. -/
@[expose] noncomputable def attraction (G : ClassGame Θ A) (w : Θ → ℝ)
    (x p : ∀ θ, StdSimplex ℝ (A θ)) : ℝ :=
  ∑ θ, w θ * (((p θ).iConvexComb (G.payoff p θ) - (x θ).iConvexComb (G.payoff p θ)) -
    ((p θ).iConvexComb (G.payoff x θ) - (x θ).iConvexComb (G.payoff x θ)))

/-- No move becomes more attractive after the move. The class `θ` has the weight `w θ`.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), equation
(13.38), for one class. -/
@[expose] def IsContractive (G : ClassGame Θ A) (w : Θ → ℝ) : Prop :=
  ∀ x p, G.attraction w x p ≤ 0

/-- Moves become neither more nor less attractive. The class `θ` has the weight `w θ`. -/
@[expose] def IsNeutral (G : ClassGame Θ A) (w : Θ → ℝ) : Prop :=
  ∀ x p, G.attraction w x p = 0

/-- A neutral game is contractive. -/
theorem IsNeutral.isContractive (h : G.IsNeutral w) : G.IsContractive w :=
  fun x p => (h x p).le

variable [∀ θ, Finite (A θ)]

omit [∀ θ, Finite (A θ)] in
/-- Payoffs that are linear plus a constant are Lipschitz in the state. -/
theorem HasAffinePayoffs.isLipschitzOnStates [∀ θ, Fintype (A θ)]
    (h : G.HasAffinePayoffs) (θ : Θ) (a : A θ) :
    IsLipschitzOnStates fun x => G.payoff x θ a := by
  obtain ⟨c, u, hu⟩ := h θ a
  simp only [hu, iConvexComb_eq_univ_sum]
  exact (IsLipschitzOnStates.const c).add (IsLipschitzOnStates.sum _ fun ψ _ =>
    IsLipschitzOnStates.sum _ fun b _ =>
      (IsLipschitzOnStates.weights ψ b).mul (IsLipschitzOnStates.const _))

/-- If the state moves in the direction of `q`, then each payoff changes in the direction of its
value in the state `q`. -/
theorem HasAffinePayoffs.hasDerivWithinAt (h : G.HasAffinePayoffs) {S : Set ℝ} {t : ℝ}
    {q : ∀ θ, StdSimplex ℝ (A θ)}
    (hy : ∀ θ a, HasDerivWithinAt (fun s => (y s θ).weights a)
      ((q θ).weights a - (y t θ).weights a) S t) (θ : Θ) (a : A θ) :
    HasDerivWithinAt (fun s => G.payoff (y s) θ a)
      (G.payoff q θ a - G.payoff (y t) θ a) S t := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨c, u, hu⟩ := h θ a
  simp only [hu, iConvexComb_eq_univ_sum]
  refine ((HasDerivWithinAt.fun_sum fun ψ _ => HasDerivWithinAt.fun_sum fun b _ =>
    (hy ψ b).mul_const (u ψ b)).const_add c).congr_deriv ?_
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- At almost all times, the gain changes at the rate of the attraction of the best replies, minus
the gain. -/
private theorem IsBestResponsePath.ae_hasDerivAt_gain (h : G.IsBestResponsePath y)
    (hG : G.HasAffinePayoffs) : ∀ᵐ t : ℝ, 0 < t → ∃ q, HasDerivAt (fun s => G.gain w (y s))
      (G.attraction w (y t) q - G.gain w (y t)) t := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨⟨K, hK⟩, hd⟩ := h
  have hdiff : ∀ᵐ t : ℝ, ∀ θ, 0 < t →
      DifferentiableAt ℝ (fun s => G.topPayoff (y s) θ) t := by
    refine ae_all_iff.2 fun θ => ?_
    obtain ⟨L, hL⟩ := (isLipschitzOnStates_topPayoff
      hG.isLipschitzOnStates θ).exists_lipschitzOnWith_comp (S := Ici 0) hK
    filter_upwards [hL.ae_differentiableWithinAt_of_mem_real] with t h ht
    exact (h ht.le).differentiableAt (Ici_mem_nhds ht)
  filter_upwards [hd, hdiff] with t h ht ht₀
  choose q hq hq' using h ht₀
  have hF (θ : Θ) (a : A θ) := hasDerivWithinAt_univ.1
    (hG.hasDerivWithinAt (fun θ a => hasDerivWithinAt_univ.2 (hq' θ a)) θ a)
  -- The highest payoff changes like the payoff of the best reply.
  have htop (θ : Θ) : HasDerivAt (fun s => G.topPayoff (y s) θ)
      (∑ a, (q θ).weights a * (G.payoff q θ a - G.payoff (y t) θ a)) t := by
    have h₁ : HasDerivAt (fun s => ∑ a, (q θ).weights a * G.payoff (y s) θ a)
        (∑ a, (q θ).weights a * (G.payoff q θ a - G.payoff (y t) θ a)) t :=
      HasDerivAt.fun_sum fun a _ => (hF θ a).const_mul _
    have h₂ := (ht θ ht₀).hasDerivAt.fun_sub h₁
    have h₃ : IsLocalMin (fun s => G.topPayoff (y s) θ -
        ∑ a, (q θ).weights a * G.payoff (y s) θ a) t := by
      refine .of_forall fun s => ?_
      simp only [← iConvexComb_eq_univ_sum]
      rw [(hq θ).iConvexComb_payoff_eq, sub_self]
      exact sub_nonneg.2 (iConvexComb_payoff_le_topPayoff _ _ _)
    exact (sub_eq_zero.1 (h₃.hasDerivAt_eq_zero h₂)) ▸ (ht θ ht₀).hasDerivAt
  refine ⟨q, ?_⟩
  have h₁ : HasDerivAt (fun s => ∑ θ, w θ * (G.topPayoff (y s) θ -
      ∑ a, (y s θ).weights a * G.payoff (y s) θ a)) (∑ θ, w θ *
        (∑ a, (q θ).weights a * (G.payoff q θ a - G.payoff (y t) θ a) -
          ∑ a, (((q θ).weights a - (y t θ).weights a) * G.payoff (y t) θ a +
            (y t θ).weights a * (G.payoff q θ a - G.payoff (y t) θ a)))) t :=
    HasDerivAt.fun_sum fun θ _ => ((htop θ).fun_sub (HasDerivAt.fun_sum fun a _ =>
      (hq' θ a).fun_mul (hF θ a))).const_mul _
  simp only [gain, iConvexComb_eq_univ_sum]
  refine h₁.congr_deriv ?_
  rw [attraction, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← (hq θ).iConvexComb_payoff_eq]
  simp only [iConvexComb_eq_univ_sum, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- **The gain falls at an exponential rate.** Let the payoffs be linear in the state, plus a
constant, and let the game be contractive. Then along each path of the best response dynamics, the
gain at the time `t` is at most `exp (-t)` times the gain at the start. -/
theorem IsBestResponsePath.gain_le (h : G.IsBestResponsePath y) (hG : G.HasAffinePayoffs)
    (hc : G.IsContractive w) {t : ℝ} (ht : 0 ≤ t) :
    G.gain w (y t) ≤ Real.exp (-t) * G.gain w (y 0) := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨K, hK⟩ := h.1
  obtain ⟨L, hL⟩ := (isLipschitzOnStates_gain (w := w)
    hG.isLipschitzOnStates).exists_lipschitzOnWith_comp (S := Ici 0) hK
  have h₁ := exp_mul_le_of_ae hL (by
    filter_upwards [h.ae_hasDerivAt_gain (w := w) hG] with s hs hs₀
    obtain ⟨q, hq⟩ := hs hs₀
    exact ⟨_, hq, by linarith [hc (y s) q]⟩) le_rfl ht
  rw [Real.exp_zero, one_mul] at h₁
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos t)]
  exact h₁

/-- **The exact rate in neutral games.** If moves become neither more nor less attractive, then the
gain at the time `t` is equal to `exp (-t)` times the gain at the start. -/
theorem IsBestResponsePath.gain_eq (h : G.IsBestResponsePath y) (hG : G.HasAffinePayoffs)
    (hc : G.IsNeutral w) {t : ℝ} (ht : 0 ≤ t) :
    G.gain w (y t) = Real.exp (-t) * G.gain w (y 0) := by
  have := fun θ => Fintype.ofFinite (A θ)
  refine (h.gain_le hG hc.isContractive ht).antisymm ?_
  obtain ⟨K, hK⟩ := h.1
  obtain ⟨L, hL⟩ := (isLipschitzOnStates_gain (w := w)
    hG.isLipschitzOnStates).exists_lipschitzOnWith_comp (S := Ici 0) hK
  have h₁ := exp_mul_le_of_ae (f := fun t => -G.gain w (y t)) (K := L)
    (LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [dist_neg_neg]
      exact hL.dist_le_mul s hs t ht) (by
    filter_upwards [h.ae_hasDerivAt_gain (w := w) hG] with s hs hs₀
    obtain ⟨q, hq⟩ := hs hs₀
    exact ⟨_, hq.fun_neg, by rw [hc (y s) q]; linarith⟩) le_rfl ht
  rw [Real.exp_zero, one_mul, mul_neg, neg_le_neg_iff] at h₁
  rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀' (Real.exp_pos t)]
  exact h₁

/-- The gain tends to zero along each path of the best response dynamics in a contractive game. -/
theorem IsBestResponsePath.tendsto_gain (h : G.IsBestResponsePath y) (hG : G.HasAffinePayoffs)
    (hc : G.IsContractive w) (hw : ∀ θ, 0 ≤ w θ) :
    Tendsto (fun t => G.gain w (y t)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t => Real.exp (-t) * G.gain w (y 0)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const (G.gain w (y 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (.of_forall fun t => gain_nonneg hw _) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using h.gain_le hG hc ht

/-- **Best responses find equilibria in contractive games.** Let the payoffs be linear in the state,
plus a constant. If a path of the best response dynamics comes close to a state again and again,
then this state is a Nash equilibrium. This holds for each start. -/
theorem IsBestResponsePath.isNashEquilibrium_of_isContractive (h : G.IsBestResponsePath y)
    (hG : G.HasAffinePayoffs) (hc : G.IsContractive w) (hw : ∀ θ, 0 < w θ)
    (hz : MapClusterPt z atTop y) : G.IsNashEquilibrium z := by
  have := fun θ => Fintype.ofFinite (A θ)
  have hg : Continuous (G.gain w) := (isLipschitzOnStates_gain hG.isLipschitzOnStates).continuous
  have h₁ : MapClusterPt (G.gain w z) atTop fun t => G.gain w (y t) :=
    hz.continuousAt_comp hg.continuousAt
  exact (gain_eq_zero_iff hw).1
    (eq_of_nhds_neBot (ClusterPt.mono h₁ (h.tendsto_gain hG hc fun θ => (hw θ).le)))

/-! ### Fictitious play in continuous time -/

variable {x : ℝ → ∀ θ, StdSimplex ℝ (A θ)}

/-- **The rate of fictitious play.** Let the payoffs be linear in the state, plus a constant, and
let the game be contractive. Then the gain at the time `t` is at most the gain at the time `1`
divided by `t`. -/
theorem IsFictitiousPlayPath.gain_le (h : G.IsFictitiousPlayPath x) (hG : G.HasAffinePayoffs)
    (hc : G.IsContractive w) {t : ℝ} (ht : 1 ≤ t) : G.gain w (x t) ≤ G.gain w (x 1) / t := by
  have ht₀ : 0 < t := one_pos.trans_le ht
  have h₁ := (isFictitiousPlayPath_iff.1 h).gain_le hG hc (Real.log_nonneg ht)
  simpa only [Real.exp_neg, Real.exp_log ht₀, Real.exp_zero, inv_mul_eq_div] using h₁

/-- In a neutral game, the gain at the time `t` is equal to the gain at the time `1` divided
by `t`. -/
theorem IsFictitiousPlayPath.gain_eq (h : G.IsFictitiousPlayPath x) (hG : G.HasAffinePayoffs)
    (hc : G.IsNeutral w) {t : ℝ} (ht : 1 ≤ t) : G.gain w (x t) = G.gain w (x 1) / t := by
  have ht₀ : 0 < t := one_pos.trans_le ht
  have h₁ := (isFictitiousPlayPath_iff.1 h).gain_eq hG hc (Real.log_nonneg ht)
  simpa only [Real.exp_neg, Real.exp_log ht₀, Real.exp_zero, inv_mul_eq_div] using h₁

/-- If a path of fictitious play in a contractive game comes close to a state again and again, then
this state is a Nash equilibrium. The payoffs are linear in the state, plus a constant. -/
theorem IsFictitiousPlayPath.isNashEquilibrium_of_isContractive (h : G.IsFictitiousPlayPath x)
    (hG : G.HasAffinePayoffs) (hc : G.IsContractive w) (hw : ∀ θ, 0 < w θ)
    (hz : MapClusterPt z atTop x) : G.IsNashEquilibrium z :=
  (isFictitiousPlayPath_iff.1 h).isNashEquilibrium_of_isContractive hG hc hw
    (mapClusterPt_comp_exp_iff.2 hz)

/-! ### Load games -/

section Loads

variable {B : Type*} [Finite B] {v : StdSimplex ℝ Θ} {d : B → ℝ → ℝ} {e : Θ → B → ℝ}

/-- A load game is contractive if more users at a place never make this place better. The classes
have their shares as weights. -/
theorem isContractive_loadGame (hd : ∀ b, AntitoneOn (d b) (Icc 0 1)) :
    (loadGame v fun θ b s => d b s + e θ b).IsContractive v.weights := by
  have := Fintype.ofFinite B
  intro x p
  have hmem (q : Θ → StdSimplex ℝ B) (b : B) : (v.iConvexComb q).weights b ∈ Icc (0 : ℝ) 1 :=
    ⟨(v.iConvexComb q).weights_nonneg b, (v.iConvexComb q).weights_apply_le_one b⟩
  have h : (loadGame v fun θ b s => d b s + e θ b).attraction v.weights x p =
      ∑ b, (d b ((v.iConvexComb p).weights b) - d b ((v.iConvexComb x).weights b)) *
        ((v.iConvexComb p).weights b - (v.iConvexComb x).weights b) := by
    simp only [weights_iConvexComb_apply _ p, weights_iConvexComb_apply _ x]
    simp only [attraction, loadGame, iConvexComb_eq_univ_sum, weights_iConvexComb_apply,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun θ _ => by ring
  rw [h]
  refine Finset.sum_nonpos fun b _ => ?_
  rcases le_total ((v.iConvexComb p).weights b) ((v.iConvexComb x).weights b) with hle | hle
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hd b (hmem p b) (hmem x b) hle))
      (sub_nonpos.2 hle)
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hd b (hmem x b) (hmem p b) hle))
      (sub_nonneg.2 hle)

/-- If the payoffs change linearly with the load, then they are linear in the state. -/
theorem hasAffinePayoffs_loadGame (r : B → ℝ) :
    (loadGame v fun θ b s => r b * s + e θ b).HasAffinePayoffs := by
  classical
  have := Fintype.ofFinite B
  refine fun θ b => ⟨e θ b, fun ψ a => if a = b then r b * v.weights ψ else 0, fun x => ?_⟩
  simp only [loadGame, weights_iConvexComb_apply, iConvexComb_eq_univ_sum, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun ψ _ => by ring)

/-- **Best responses with linear loads.** Let the payoff at each place fall linearly with the load,
with the same slope for all classes. Then the gain at the time `t` is at most `exp (-t)` times the
gain at the start. -/
theorem IsBestResponsePath.gain_le_loadGame {r : B → ℝ} (hr : ∀ b, r b ≤ 0)
    {y : ℝ → Θ → StdSimplex ℝ B}
    (hy : (loadGame v fun θ b s => r b * s + e θ b).IsBestResponsePath y) {t : ℝ} (ht : 0 ≤ t) :
    (loadGame v fun θ b s => r b * s + e θ b).gain v.weights (y t) ≤
      Real.exp (-t) * (loadGame v fun θ b s => r b * s + e θ b).gain v.weights (y 0) :=
  hy.gain_le (hasAffinePayoffs_loadGame r) (isContractive_loadGame (d := fun b s => r b * s)
    fun b _ _ _ _ h => mul_le_mul_of_nonpos_left h (hr b)) ht

end Loads

end

end GameTheoryLib.ClassGame
