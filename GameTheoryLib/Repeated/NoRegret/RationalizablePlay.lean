module

public import GameTheoryLib.NormalForm.CorrelatedRationalizable
public import GameTheoryLib.Repeated.NoRegret.Inertia

import GameTheoryLib.NormalForm.Existence
import Mathlib.Tactic.Linarith

/-!
# Play without switching regret uses rationalizable actions

If the players have no switching regret in the limit, then the empirical law of play converges to
the set of correlated equilibria. Correlated equilibria only use rationalizable actions. So the
share of the rounds in which another action comes up tends to zero
(`tendsto_share_not_rationalizable`).

If each player has only one rationalizable action, then the players use these actions in almost all
rounds (`tendsto_empiricalPlay_of_subset`). For regret matching with inertia, this holds almost
surely (`ae_tendsto_empiricalPlay_of_isInertialMatching`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section 6.5,
for the procedure.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter MathlibExtras MeasureTheory
open scoped Topology

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} [Finite N]
  [∀ i, Finite (G.strategy i)]

/-- If the empirical law of play converges to the set of correlated equilibria, then the frequency
of a profile tends to zero if one of its actions is not rationalizable by correlated beliefs. -/
theorem tendsto_empiricalPlay_zero [Fintype G.Profile] {x : ℕ → G.Profile}
    (hx : Tendsto (fun n => Metric.infDist ((G.empiricalPlay x n).weights : G.Profile → ℝ)
      G.correlatedWeights) atTop (𝓝 0)) {s : G.Profile} {i : N}
    (hs : s i ∉ G.correlatedRationalizable i) :
    Tendsto (fun n => (G.empiricalPlay x n).weights s) atTop (𝓝 0) := by
  let := Fintype.ofFinite N
  have (i : N) : Nonempty (G.strategy i) := ⟨x 0 i⟩
  obtain ⟨p, hp⟩ := G.exists_isNashEquilibrium_mixedExtension
  have hne : G.correlatedWeights.Nonempty :=
    ⟨_, _, (G.isCorrelatedEquilibrium_independentProduct_iff p).2 hp, fun _ => rfl⟩
  refine squeeze_zero (fun n => (G.empiricalPlay x n).weights_nonneg s) (fun n => ?_) hx
  refine (Metric.le_infDist hne).2 ?_
  rintro w ⟨μ, hμ, hw⟩
  have h₀ : w s = 0 := by
    rw [← hw]
    exact (not_lt.1 fun h => hs (hμ.mem_correlatedRationalizable h i)).antisymm
      (μ.weights_nonneg s)
  have h₁ := dist_le_pi_dist ((G.empiricalPlay x n).weights : G.Profile → ℝ) w s
  rw [h₀, Real.dist_0_eq_abs] at h₁
  exact (le_abs_self _).trans h₁

open Classical in
/-- **Actions that are not rationalizable disappear.** If the empirical law of play converges to the
set of correlated equilibria, then the share of the rounds in which a player uses an action that is
not rationalizable tends to zero. The beliefs can be correlated. -/
theorem tendsto_share_not_rationalizable [Fintype G.Profile] {x : ℕ → G.Profile}
    (hx : Tendsto (fun n => Metric.infDist ((G.empiricalPlay x n).weights : G.Profile → ℝ)
      G.correlatedWeights) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (((Finset.range (n + 1)).filter fun t =>
      ∃ i, x t i ∉ G.correlatedRationalizable i).card : ℝ) / (n + 1)) atTop (𝓝 0) := by
  let B : G.Profile → ℝ := fun s => if ∃ i, s i ∉ G.correlatedRationalizable i then 1 else 0
  have h : Tendsto (fun n => ∑ s, (G.empiricalPlay x n).weights s * B s) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset G.Profile))]
    refine tendsto_finsetSum _ fun s _ => ?_
    by_cases hs : ∃ i, s i ∉ G.correlatedRationalizable i
    · obtain ⟨i, hi⟩ := hs
      simpa using (tendsto_empiricalPlay_zero hx hi).mul_const (B s)
    · simp only [B, ite_eq_right hs, mul_zero]
      exact tendsto_const_nhds
  refine h.congr fun n => ?_
  rw [← iConvexComb_eq_univ_sum, empiricalPlay, NoRegret.iConvexComb_empirical]
  simp only [iConvexComb_single, B, Finset.sum_boole]
  push_cast
  rfl

/-- If the empirical law of play converges to the set of correlated equilibria, and each player has
at most one action that is rationalizable by correlated beliefs, then the frequency of the profile
of these actions tends to one. -/
theorem tendsto_empiricalPlay_of_subset [Fintype G.Profile] {x : ℕ → G.Profile} {z : G.Profile}
    (hz : ∀ i, G.correlatedRationalizable i ⊆ {z i})
    (hx : Tendsto (fun n => Metric.infDist ((G.empiricalPlay x n).weights : G.Profile → ℝ)
      G.correlatedWeights) atTop (𝓝 0)) :
    Tendsto (fun n => (G.empiricalPlay x n).weights z) atTop (𝓝 1) := by
  classical
  have h₀ (s : G.Profile) (hs : s ∈ Finset.univ.erase z) :
      Tendsto (fun n => (G.empiricalPlay x n).weights s) atTop (𝓝 0) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Finset.ne_of_mem_erase hs)
    exact tendsto_empiricalPlay_zero hx fun h => hi (hz i h)
  have h₁ := (tendsto_finsetSum _ h₀).const_sub 1
  rw [Finset.sum_const_zero, sub_zero] at h₁
  refine h₁.congr fun n => ?_
  have h₂ : ∑ s, (G.empiricalPlay x n).weights s = 1 := StdSimplex.total_of_fintype _
  rw [← h₂, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), add_sub_cancel_right]

/-- **Regret matching finds the only rationalizable profile.** Let all players use regret matching
with inertia, and let each player have at most one action that is rationalizable by correlated
beliefs. Then, almost surely, the frequency of the profile of these actions tends to one. The
numbers `B i` bound the gains, and `μ i` is large enough. -/
theorem ae_tendsto_empiricalPlay_of_isInertialMatching [Fintype N] [∀ i, Fintype (G.strategy i)]
    [∀ i, MeasurableSpace (G.strategy i)] [∀ i, MeasurableSingletonClass (G.strategy i)]
    {z : G.Profile} (hz : ∀ i, G.correlatedRationalizable i ⊆ {z i})
    {σ : ∀ i, G.PlayStrategy i} {μ B : N → ℝ} (hB : ∀ i s b, |G.gain i s b| ≤ B i)
    (hμ : ∀ i, (Fintype.card (G.strategy i) - 1) * B i < μ i)
    (h : ∀ i, G.IsInertialMatching i (μ i) (σ i)) :
    ∀ᵐ x ∂G.playLaw σ, Tendsto (fun n => (G.empiricalPlay x n).weights z) atTop (𝓝 1) := by
  classical
  filter_upwards [ae_tendsto_infDist_of_isInertialMatching hB hμ h] with x hx
  exact tendsto_empiricalPlay_of_subset hz hx

end

end GameTheoryLib.StrategicGame
