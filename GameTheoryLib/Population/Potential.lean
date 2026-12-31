module

public import GameTheoryLib.Population.Revision
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GameTheoryLib.Population.Equilibrium
import GameTheoryLib.Population.Stability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potential games in large populations

A function `P` of the state is a *potential* if it changes along each path at the rate of the
payoffs (`IsPotential`). There are two important cases. In random matching with common interests,
half of the average payoff is a potential (`isPotential_matching`). If the payoff of an action only
depends on its own share, then the sum of the integrals of the payoffs is a potential
(`isPotential_loadGame`). For example, the actions are the channels of a wireless network, and the
data rate of a channel depends on its load.

If a rule has positive correlation, then the potential never decreases. So the path comes close only
to states in which the drift is zero (`drift_eq_zero_of_mapClusterPt`). With Nash stationarity,
these states are Nash equilibria (`IsRevisionPath.isNashEquilibrium_of_mapClusterPt`). If there is
only one equilibrium, then each path converges to it, for each start
(`IsRevisionPath.tendsto_of_unique`).

## References

* `[LT11]`, §6.7
* `[San15]`
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter Set
open scoped Topology

variable {A : Type*} [Fintype A] {G : PopulationGame A} {P : StdSimplex ℝ A → ℝ}
  {ρ : StdSimplex ℝ A → A → A → ℝ} {x : ℝ → StdSimplex ℝ A} {z : StdSimplex ℝ A}

/-- The function `P` is a potential: if the shares change at the rates `v`, then `P` changes at the
rate `∑ a, v a * G.payoff x a`. -/
@[expose]
def IsPotential (G : PopulationGame A) (P : StdSimplex ℝ A → ℝ) : Prop :=
  ∀ (x : ℝ → StdSimplex ℝ A) (v : A → ℝ) (t : ℝ),
    (∀ a, HasDerivWithinAt (fun s => (x s).weights a) (v a) (Ici 0) t) →
      HasDerivWithinAt (fun s => P (x s)) (∑ a, v a * G.payoff (x t) a) (Ici 0) t

/-! ### Two kinds of potential games -/

/-- **Common interests.** If two matched agents always receive the same payoff, then half of the
average payoff is a potential. -/
theorem isPotential_matching {u : A → A → ℝ} (hu : ∀ a b, u a b = u b a) :
    (matching u).IsPotential fun x => (matching u).groupPayoff x x / 2 := by
  intro x v t hv
  have hF (y : StdSimplex ℝ A) (a : A) : (matching u).payoff y a = ∑ b, y.weights b * u a b :=
    MathlibExtras.iConvexComb_eq_univ_sum _ _
  have h₁ : HasDerivWithinAt (fun s => ∑ a, (x s).weights a * ∑ b, (x s).weights b * u a b)
      (∑ a, (v a * ∑ b, (x t).weights b * u a b + (x t).weights a * ∑ b, v b * u a b))
      (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun a _ => (hv a).fun_mul
      (HasDerivWithinAt.fun_sum fun b _ => (hv b).mul_const (u a b))
  simp only [groupPayoff_eq_sum, hF]
  refine (h₁.div_const 2).congr_deriv ?_
  have h₂ : ∑ a, (x t).weights a * ∑ b, v b * u a b =
      ∑ a, v a * ∑ b, (x t).weights b * u a b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hu b a]
    ring
  rw [Finset.sum_add_distrib, h₂]
  ring

omit [Fintype A] in
/-- The payoff of each action depends only on the share of this action. For example, `c a` is the
data rate of the channel `a` as a function of its load. -/
@[expose]
def loadGame (c : A → ℝ → ℝ) : PopulationGame A where
  payoff x a := c a (x.weights a)

omit [Fintype A] in
/-- If the functions are continuous, then the payoffs are continuous in the state. -/
theorem continuous_payoff_loadGame {c : A → ℝ → ℝ} (hc : ∀ a, Continuous (c a)) (a : A) :
    Continuous fun x => (loadGame c).payoff x a :=
  (hc a).comp (StdSimplex.continuous_weights_apply ℝ a)

/-- **Load games** have a potential: the sum over all actions of the integral of the payoff from `0`
to the share of the action. -/
theorem isPotential_loadGame {c : A → ℝ → ℝ} (hc : ∀ a, Continuous (c a)) :
    (loadGame c).IsPotential fun x => ∑ a, ∫ s in 0..x.weights a, c a s := by
  intro x v t hv
  refine HasDerivWithinAt.fun_sum fun a _ => ?_
  have h₁ := ((hc a).integral_hasStrictDerivAt 0 ((x t).weights a)).hasDerivAt
  exact (h₁.comp_hasDerivWithinAt t (hv a)).congr_deriv (mul_comm _ _)

omit [Fintype A] in
/-- If the payoffs fall with the load, then a load game is strictly contractive. -/
theorem isStrictlyContractive_loadGame [Finite A] {c : A → ℝ → ℝ} (hc : ∀ a, StrictAnti (c a)) :
    (loadGame c).IsStrictlyContractive := by
  let := Fintype.ofFinite A
  intro x y hxy
  obtain ⟨a, ha⟩ : ∃ a, x.weights a ≠ y.weights a := by
    by_contra! h
    exact hxy (StdSimplex.weights_inj.1 (Finsupp.ext h))
  have hle (a : A) : (y.weights a - x.weights a) *
      (c a (y.weights a) - c a (x.weights a)) ≤ 0 := by
    rcases le_total (x.weights a) (y.weights a) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 ((hc a).antitone h))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 ((hc a).antitone h))
  have hlt : (y.weights a - x.weights a) * (c a (y.weights a) - c a (x.weights a)) < 0 := by
    rcases ha.lt_or_gt with h | h
    · exact mul_neg_of_pos_of_neg (sub_pos.2 h) (sub_neg.2 (hc a h))
    · exact mul_neg_of_neg_of_pos (sub_neg.2 h) (sub_pos.2 (hc a h))
  have h₁ := Finset.sum_lt_sum (fun a _ => hle a) ⟨a, Finset.mem_univ a, hlt⟩
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const_zero] at h₁
  simp only [groupPayoff_eq_sum, loadGame]
  linarith

/-! ### Convergence -/

private theorem monotoneOn_of_deriv {f f' : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S) {T : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (hf' : ∀ t ∈ Icc S T, 0 ≤ f' t) :
    MonotoneOn f (Icc S T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc S T)
    (fun t ht => (hf t (hS.trans ht.1)).continuousWithinAt.mono fun s hs => hS.trans hs.1)
    (f' := f') (fun t ht => ?_) fun t ht => hf' t (interior_subset ht)
  have ht' := interior_subset ht
  exact (hf t (hS.trans ht'.1)).mono fun s hs => hS.trans (interior_subset hs).1

/-- In a potential game, the potential never decreases if the rule has positive correlation. -/
theorem IsRevisionPath.monotoneOn_potential (hx : IsRevisionPath ρ x) (hP : G.IsPotential P)
    (hρ : G.HasPositiveCorrelation ρ) : MonotoneOn (fun t => P (x t)) (Ici 0) := by
  intro s hs t _ hst
  refine monotoneOn_of_deriv hs (fun r hr => hP x _ r (hx r hr)) (fun r _ => ?_)
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  by_cases h : ∃ a, drift ρ (x r) a ≠ 0
  · exact (hρ _ h).le
  · push Not at h
    simp [h]

/-- **Long-run behavior in potential games.** Let the rule have positive correlation. If a path
comes close to a state again and again, then the drift is zero in this state.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section 6.7,
after Sandholm (2011). The text states convergence in potential games without a proof. -/
theorem drift_eq_zero_of_mapClusterPt (hx : IsRevisionPath ρ x) (hP : G.IsPotential P)
    (hPc : Continuous P) (hG : ∀ a, Continuous fun x => G.payoff x a)
    (hd : ∀ a, Continuous fun x => drift ρ x a) (hρ : G.HasPositiveCorrelation ρ)
    (hz : MapClusterPt z atTop x) (a : A) : drift ρ z a = 0 := by
  by_contra ha
  let g (y : StdSimplex ℝ A) : ℝ := ∑ a, drift ρ y a * G.payoff y a
  have hg : Continuous g := continuous_finsetSum _ fun a _ => (hd a).mul (hG a)
  have hgz : 0 < g z := hρ z ⟨a, ha⟩
  -- Close to `z`, the potential increases at least at the rate `c`.
  let c := g z / 2
  have hc : 0 < c := half_pos hgz
  have hnhds : {y | c < g y} ∈ 𝓝 z := (isOpen_lt continuous_const hg).mem_nhds (half_lt_self hgz)
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ A).isInducing.nhds_eq_comap] at hnhds
  obtain ⟨r, hr, hball⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 hnhds
  replace hball (y : StdSimplex ℝ A) (hy : ∀ a, |y.weights a - z.weights a| < r) : c < g y :=
    hball ((dist_pi_lt_iff hr).2 hy)
  -- The shares change at most at the rate `M`.
  obtain ⟨M, hM₀, hM⟩ : ∃ M > 0, ∀ y a, |drift ρ y a| ≤ M := by
    choose C hC using fun a => (isCompact_range (hd a).abs).bddAbove
    obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
    exact ⟨max D 1, lt_max_of_lt_right one_pos, fun y a =>
      ((hC a ⟨y, rfl⟩).trans (hD ⟨a, rfl⟩)).trans (le_max_left _ _)⟩
  let τ := r / (2 * M)
  have hτ : 0 < τ := by positivity
  have hmove {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (a : A) :
      |(x t).weights a - (x s).weights a| ≤ M * (t - s) := by
    have h₁ := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (x t).weights a) (fun q (hq : q ∈ Icc s t) =>
        (hx q (hs.trans hq.1) a).mono fun p (hp : p ∈ Icc s t) => hs.trans hp.1)
      (fun q _ => hM (x q) a) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at h₁
  have hgain {s : ℝ} (hs : 0 ≤ s) (hsz : ∀ a, |(x s).weights a - z.weights a| < r / 2) :
      P (x s) + c * τ ≤ P (x (s + τ)) := by
    have h₁ := monotoneOn_of_deriv (S := s) (T := s + τ) (f := fun t => P (x t) - c * t) hs
      (fun t ht => (hP x _ t (hx t ht)).sub
        (((hasDerivAt_id t).const_mul c).hasDerivWithinAt)) (fun t ht => ?_)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    · simp only at h₁
      linarith
    · have h₂ := hball (x t) fun a => by
        have h₃ := hmove hs ht.1 a
        have h₄ : M * (t - s) ≤ r / 2 := by
          calc M * (t - s) ≤ M * τ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM₀.le
            _ = r / 2 := by simp only [τ]; field_simp
        have h₅ := abs_sub_le ((x t).weights a) ((x s).weights a) (z.weights a)
        linarith [hsz a]
      simp only [g] at h₂
      simp only [mul_one]
      linarith
  -- But the potential has a limit.
  obtain ⟨B, hB⟩ := (isCompact_range hPc).bddAbove
  have hmono := hx.monotoneOn_potential hP hρ
  have hlim : Tendsto (fun t => P (x (max t 0))) atTop
      (𝓝 (⨆ t, P (x (max t 0)))) :=
    tendsto_atTop_ciSup (fun s t hst => hmono (le_max_right _ _) (le_max_right _ _)
      (max_le_max_right 0 hst)) ⟨B, by rintro _ ⟨t, rfl⟩; exact hB ⟨_, rfl⟩⟩
  have hdiff : Tendsto (fun t => P (x (max (t + τ) 0)) - P (x (max t 0))) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_atTop_add_const_right _ τ tendsto_id)).sub hlim
  have hsmall := (hdiff.eventually_lt_const (mul_pos hc hτ)).and (eventually_ge_atTop 0)
  have hnear : ∀ᶠ y in 𝓝 z, ∀ a, |y.weights a - z.weights a| < r / 2 := by
    refine eventually_all.2 fun a => ?_
    have h₁ : Continuous fun y : StdSimplex ℝ A => |y.weights a - z.weights a| :=
      ((StdSimplex.continuous_weights_apply ℝ a).sub continuous_const).abs
    exact (h₁.tendsto z).eventually_lt_const (by simpa using half_pos hr)
  obtain ⟨s, hs, hs', hs₀⟩ := ((mapClusterPt_iff_frequently.1 hz _ hnear).and_eventually
    hsmall).exists
  rw [max_eq_left hs₀, max_eq_left (by linarith)] at hs'
  linarith [hgain hs₀ hs]

/-- **Learning finds equilibria in potential games.** Let the rule have positive correlation and
Nash stationarity. If a path comes close to a state again and again, then this state is a Nash
equilibrium. This holds for each start. -/
theorem IsRevisionPath.isNashEquilibrium_of_mapClusterPt (hx : IsRevisionPath ρ x)
    (hP : G.IsPotential P) (hPc : Continuous P) (hG : ∀ a, Continuous fun x => G.payoff x a)
    (hd : ∀ a, Continuous fun x => drift ρ x a) (hρ : G.HasPositiveCorrelation ρ)
    (hρ' : G.HasNashStationarity ρ) (hz : MapClusterPt z atTop x) : G.IsNashEquilibrium z :=
  (hρ' z).1 (drift_eq_zero_of_mapClusterPt hx hP hPc hG hd hρ hz)

/-- If a potential game has only one Nash equilibrium, then each path converges to it. -/
theorem IsRevisionPath.tendsto_of_unique (hx : IsRevisionPath ρ x)
    (hP : G.IsPotential P) (hPc : Continuous P) (hG : ∀ a, Continuous fun x => G.payoff x a)
    (hd : ∀ a, Continuous fun x => drift ρ x a) (hρ : G.HasPositiveCorrelation ρ)
    (hρ' : G.HasNashStationarity ρ) (hz : ∀ y, G.IsNashEquilibrium y → y = z) :
    Tendsto x atTop (𝓝 z) :=
  isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun y _ hy =>
    hz y (hx.isNashEquilibrium_of_mapClusterPt hP hPc hG hd hρ hρ' hy)

/-! ### The drift is continuous -/

/-- If the rates are continuous in the state, then so is the drift. -/
theorem continuous_drift (hρ : ∀ b a, Continuous fun x => ρ x b a) (a : A) :
    Continuous fun x => drift ρ x a := by
  have h := StdSimplex.continuous_weights_apply ℝ (M := A)
  exact (continuous_finsetSum _ fun b _ => (h b).mul (hρ b a)).sub
    ((h a).mul (continuous_finsetSum _ fun b _ => hρ a b))

omit [Fintype A] in
/-- The rates of the comparison rule are continuous. -/
theorem continuous_comparisonRule (hG : ∀ a, Continuous fun x => G.payoff x a) {γ : ℝ}
    (hγ : 0 ≤ γ) (b a : A) : Continuous fun x => G.comparisonRule γ x b a :=
  (continuous_const.max ((hG a).sub (hG b))).rpow_const fun _ => .inr hγ

omit [Fintype A] in
/-- The rates of the excess payoff rule are continuous. -/
theorem continuous_excessPayoffRule [Finite A] (hG : ∀ a, Continuous fun x => G.payoff x a)
    (b a : A) :
    Continuous fun x => G.excessPayoffRule x b a :=
  continuous_const.max (continuous_payoff_sub_groupPayoff hG a)

/-- If payoffs are continuous, then the drift of the imitation rule is continuous. -/
theorem continuous_drift_imitationRule (hG : ∀ a, Continuous fun x => G.payoff x a) (a : A) :
    Continuous fun x => drift G.imitationRule x a := by
  simp only [drift_imitationRule]
  exact (StdSimplex.continuous_weights_apply ℝ a).mul (continuous_payoff_sub_groupPayoff hG a)

/-! ### Load games -/

/-- **Learning in load games.** The payoff of each action falls with its own share. Then there is
exactly one Nash equilibrium. Let a rule have a continuous drift, positive correlation and Nash
stationarity. Then all its paths converge to this equilibrium, for each start. -/
theorem exists_forall_tendsto_loadGame [Nonempty A] {c : A → ℝ → ℝ} (hc : ∀ a, Continuous (c a))
    (hc' : ∀ a, StrictAnti (c a)) : ∃ z, (∀ y, (loadGame c).IsNashEquilibrium y ↔ y = z) ∧
      ∀ ρ, (∀ a, Continuous fun x => drift ρ x a) → (loadGame c).HasPositiveCorrelation ρ →
        (loadGame c).HasNashStationarity ρ → ∀ x, IsRevisionPath ρ x → Tendsto x atTop (𝓝 z) := by
  have hG := continuous_payoff_loadGame hc
  obtain ⟨z, hz⟩ := exists_isNashEquilibrium _ hG
  have huniq (y : StdSimplex ℝ A) (hy : (loadGame c).IsNashEquilibrium y) : y = z :=
    ((isStrictlyContractive_loadGame hc').isGloballyEvolutionarilyStable
      hz).eq_of_isNashEquilibrium hy
  refine ⟨z, fun y => ⟨huniq y, fun h => h ▸ hz⟩, fun ρ hd hρ hρ' x hx => ?_⟩
  refine hx.tendsto_of_unique (isPotential_loadGame hc) ?_ hG hd hρ hρ' huniq
  exact continuous_finsetSum _ fun a _ => (intervalIntegral.continuous_primitive
    (fun r s => (hc a).intervalIntegrable r s) 0).comp (StdSimplex.continuous_weights_apply ℝ a)

/-- **Learning with common interests.** If two matched agents always receive the same payoff, then
each state that a path comes close to again and again is a Nash equilibrium. -/
theorem IsRevisionPath.isNashEquilibrium_of_commonInterest {u : A → A → ℝ}
    (hx : IsRevisionPath ρ x) (hu : ∀ a b, u a b = u b a)
    (hd : ∀ a, Continuous fun x => drift ρ x a) (hρ : (matching u).HasPositiveCorrelation ρ)
    (hρ' : (matching u).HasNashStationarity ρ) (hz : MapClusterPt z atTop x) :
    (matching u).IsNashEquilibrium z := by
  have hG := continuous_payoff_matching u
  refine hx.isNashEquilibrium_of_mapClusterPt (isPotential_matching hu) ?_ hG hd hρ hρ' hz
  simp only [groupPayoff_eq_sum]
  exact (continuous_finsetSum _ fun a _ =>
    (StdSimplex.continuous_weights_apply ℝ a).mul (hG a)).div_const 2

end

end GameTheoryLib.PopulationGame
