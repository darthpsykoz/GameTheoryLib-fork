module

public import GameTheoryLib.Population.BestResponseRate

import GameTheoryLib.MathlibExtras.Dissipation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Where almost best responses lead in the long run

The state moves in the direction of choices that are a best reply up to an error, and this error
tends to zero with the time. Two cases are fictitious play in rounds and the averages of the
replicator dynamics, if the time is measured on a logarithmic scale.

The set of the limit points is *invariant* for the best response dynamics
(`IsAlmostBestResponsePath.exists_forall_mapClusterPt`): through each limit point, there is a path
of these dynamics that only consists of limit points. It has no start and no end.

* In a contractive game with payoffs that are linear in the state, plus a constant, all limit points
  are equilibria (`IsAlmostBestResponsePath.isNashEquilibrium_of_isContractive`). A path through a
  limit point has an infinite past, and the gain falls at an exponential rate. So it is zero.
* In a potential game, all limit points are equilibria if the error falls like `exp (-s)`
  (`IsAlmostBestResponsePath.isNashEquilibrium_of_isPotential`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4, page
109, which claims the first result for fictitious play in rounds. The proofs here are our own.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {Θ : Type*} [Fintype Θ] {A : Θ → Type*} [∀ θ, Fintype (A θ)] {G : ClassGame Θ A}
  {w : Θ → ℝ} {δ : ℝ → ℝ} {x : ℝ → ∀ θ, StdSimplex ℝ (A θ)} {z : ∀ θ, StdSimplex ℝ (A θ)}

namespace IsAlmostBestResponsePath

/-- **The limit points are invariant.** Let the payoffs be Lipschitz in the state, and let the error
tend to zero. If the path comes close to `z` again and again, then there is a path `y` of the best
response dynamics for all times, also the negative ones. At the time `0`, it is in the state `z`. At
each time, its state is a limit point of `x`. -/
theorem exists_forall_mapClusterPt (h : G.IsAlmostBestResponsePath δ x)
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) (hδ : Tendsto δ atTop (𝓝 0))
    (hz : MapClusterPt z atTop x) :
    ∃ y : ℝ → ∀ θ, StdSimplex ℝ (A θ), y 0 = z ∧ (∀ s, MapClusterPt (y s) atTop x) ∧
      ∀ r, G.IsBestResponsePath fun s => y (s + r) := by
  classical
  obtain ⟨F, hF, hFz⟩ := mapClusterPt_iff_ultrafilter.1 hz
  have hlim (r : ℝ) : ∃ q, Tendsto (fun n => x (n + r)) F (𝓝 q) := by
    obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds' (F.map fun n => x (n + r)) univ_mem
    exact ⟨q, hq⟩
  choose y hy using hlim
  let y' : ℝ → ∀ θ, StdSimplex ℝ (A θ) := Function.update y 0 z
  have hy' (r : ℝ) : Tendsto (fun n => x (n + r)) F (𝓝 (y' r)) := by
    rcases eq_or_ne r 0 with rfl | hr
    · simpa only [add_zero, y', Function.update_self] using hFz
    · simpa only [y', Function.update_of_ne hr] using hy r
  refine ⟨y', Function.update_self _ _ _, fun s => ?_, fun r => ?_⟩
  · exact (hy' s).mapClusterPt.of_comp (tendsto_atTop_add_const_right _ s hF)
  · refine isBestResponsePath_of_tendsto hG (l := F) (u := fun n s => x (s + (n + r)))
      (δ := fun n s => δ (s + (n + r))) ?_ (fun T ε hε => ?_) fun t _ => ?_
    · filter_upwards [hF (eventually_ge_atTop (-r))] with n hn
      exact h.shift (by linarith [show -r ≤ n from hn])
    · obtain ⟨M, hM⟩ := eventually_atTop.1 (hδ.eventually_le_const hε)
      filter_upwards [hF (eventually_ge_atTop (M - r))] with n hn s hs
      exact hM _ (by linarith [hs.1, show M - r ≤ n from hn])
    · refine (hy' (t + r)).congr fun n => ?_
      rw [add_left_comm]

omit [∀ θ, Fintype (A θ)] in
/-- **Contractive games.** Let the payoffs be linear in the state, plus a constant, and let the
error tend to zero. If the path comes close to a state again and again, then this state is a Nash
equilibrium. -/
theorem isNashEquilibrium_of_isContractive [∀ θ, Finite (A θ)]
    (h : G.IsAlmostBestResponsePath δ x) (hG : G.HasAffinePayoffs) (hc : G.IsContractive w)
    (hw : ∀ θ, 0 < w θ) (hδ : Tendsto δ atTop (𝓝 0)) (hz : MapClusterPt z atTop x) :
    G.IsNashEquilibrium z := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨y, rfl, -, hy⟩ := h.exists_forall_mapClusterPt hG.isLipschitzOnStates hδ hz
  obtain ⟨M, hM⟩ := (isCompact_range
    (isLipschitzOnStates_gain (w := w) hG.isLipschitzOnStates).continuous).bddAbove
  refine (gain_eq_zero_iff hw).1 (le_antisymm ?_ (gain_nonneg (fun θ => (hw θ).le) _))
  have hlim : Tendsto (fun T => Real.exp (-T) * M) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const M
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have h₁ := (hy (-T)).gain_le (w := w) hG hc hT
  rw [add_neg_cancel] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (hM ⟨_, rfl⟩) (Real.exp_pos _).le)

/-- **Potential games.** Let the error be at most `C * exp (-s)`. Then the gain tends to zero. -/
theorem tendsto_gain (h : G.IsAlmostBestResponsePath δ x)
    {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hP : G.IsPotential w P) (hPc : Continuous P)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 ≤ w θ) {C : ℝ}
    (hδ : ∀ s, 0 ≤ s → δ s ≤ C * Real.exp (-s)) :
    Tendsto (fun s => G.gain w (x s)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_range hPc).bddAbove
  have (θ : Θ) : Nonempty (StdSimplex ℝ (A θ)) := ⟨x 0 θ⟩
  choose! q hq hd using h.exists_reply
  have hxc : ContinuousOn x (Ici 0) := by
    refine continuousOn_pi.2 fun θ => ?_
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (A θ)).isInducing.continuousOn_iff]
    exact continuousOn_pi.2 fun a => h.continuousOn θ a
  let v (s : ℝ) : ℝ := ∑ θ, w θ * ∑ a, ((q s θ).weights a - (x s θ).weights a) * G.payoff (x s) θ a
  have hPx (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun r => P (x r)) (v s) (Ici s) s := by
    have h₁ := hP (fun r => x (r + s)) (fun θ a => (q s θ).weights a - (x s θ).weights a) 0
      fun θ a => by
        have h₂ : HasDerivWithinAt (fun r => r + s) 1 (Ici 0) 0 :=
          ((hasDerivAt_id (0 : ℝ)).add_const s).hasDerivWithinAt
        exact ((hd s hs θ a).scomp_of_eq 0 h₂ (fun r (hr : 0 ≤ r) => le_add_of_nonneg_left hr)
          (zero_add s).symm).congr_deriv (one_smul ℝ _)
    simp only [zero_add] at h₁
    have h₂ : HasDerivWithinAt (fun r => r - s) 1 (Ici s) s :=
      ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
    have h₃ := h₁.scomp_of_eq s h₂ (fun r (hr : s ≤ r) => sub_nonneg.2 hr) (sub_self s).symm
    refine (h₃.congr_deriv (one_smul ℝ _)).congr (fun r _ => ?_) ?_ <;> simp
  have hW : 0 ≤ ∑ θ, w θ := Finset.sum_nonneg fun θ _ => hw θ
  refine tendsto_zero_of_hasDerivWithinAt_right_le
    (V := fun s => M - P (x s) + (∑ θ, w θ) * |C| * Real.exp (-s))
    (r := fun s => -v s + (∑ θ, w θ) * |C| * (Real.exp (-s) * -1)) ?_ (fun s hs => ?_)
    (fun s hs => ?_) (fun s _ => ?_) (fun s _ => gain_nonneg hw _) ?_
  · exact (continuousOn_const.sub (hPc.comp_continuousOn hxc)).add
      (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)
  · exact ((hPx s hs).const_sub M).fun_add
      (((hasDerivAt_neg s).exp.const_mul _).hasDerivWithinAt)
  · have h₂ (θ : Θ) : G.topPayoff (x s) θ - (x s θ).iConvexComb (G.payoff (x s) θ) ≤
        (∑ a, ((q s θ).weights a - (x s θ).weights a) * G.payoff (x s) θ a) +
          |C| * Real.exp (-s) := by
      have h₃ := hq s hs θ
      have h₄ := (hδ s hs).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos (-s)).le)
      simp only [sub_mul, Finset.sum_sub_distrib, ← iConvexComb_eq_univ_sum]
      linarith
    have h₃ := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (h₂ θ) (hw θ)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h₃
    change G.gain w (x s) ≤ v s + _ at h₃
    linarith
  · exact add_nonneg (sub_nonneg.2 (hM ⟨x s, rfl⟩))
      (mul_nonneg (mul_nonneg hW (abs_nonneg C)) (Real.exp_pos _).le)
  · exact uniformContinuousOn_comp_of_abs_sub_le (C := 1) (continuous_gain hG)
      fun s hs t ht θ a => (h.abs_weights_sub_le hs ht θ a).trans_eq (one_mul _).symm

/-- In a potential game, let the error be at most `C * exp (-s)`. If the path comes close to a state
again and again, then this state is a Nash equilibrium. -/
theorem isNashEquilibrium_of_isPotential (h : G.IsAlmostBestResponsePath δ x)
    {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hP : G.IsPotential w P) (hPc : Continuous P)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 < w θ) {C : ℝ}
    (hδ : ∀ s, 0 ≤ s → δ s ≤ C * Real.exp (-s)) (hz : MapClusterPt z atTop x) :
    G.IsNashEquilibrium z :=
  (gain_eq_zero_iff hw).1 (eq_of_nhds_neBot (ClusterPt.mono
    (hz.continuousAt_comp (continuous_gain hG).continuousAt)
      (h.tendsto_gain hP hPc hG (fun θ => (hw θ).le) hδ)))

end IsAlmostBestResponsePath

end

end GameTheoryLib.ClassGame
