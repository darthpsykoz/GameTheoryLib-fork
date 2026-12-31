module

public import GameTheoryLib.NormalForm.Potential.Approximate
public import GameTheoryLib.Population.BestResponseRate
public import GameTheoryLib.Population.PlayersPotential

import GameTheoryLib.NormalForm.ReplicatorPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fictitious play with a finite number of players

The players of a finite game follow the best response dynamics or fictitious play in continuous
time. If each player is a class of agents, then the results for several classes apply.

* In a game with a weighted potential, all limit points of fictitious play are equilibria
  (`IsWeightedPotential.isNashEquilibrium_of_isFictitiousPlayPath`).
* Let two players have opposite interests: the sum of their payoffs is constant. Along the best
  response dynamics, the profile at the time `t` is an approximate equilibrium with an error of
  `exp (-t)` times the gain at the start (`isApproxNashEquilibrium_of_isBestResponsePath`). For
  fictitious play, the error is the gain at the time `1` divided by `t`
  (`isApproxNashEquilibrium_of_isFictitiousPlayPath`). So all limit points are equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(3.64) and (3.66), for the dynamics.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity ClassGame Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  {x : ℝ → G.mixedExtension.Profile} {z : G.mixedExtension.Profile} {k : ℝ}

/-- **Existence.** In each finite game, a path of fictitious play in continuous time starts at each
mixed profile. -/
theorem exists_isFictitiousPlayPath_toClassGame [∀ i, Finite (G.strategy i)]
    (p : G.mixedExtension.Profile) : ∃ x, G.toClassGame.IsFictitiousPlayPath x ∧ x 1 = p := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  exact exists_isFictitiousPlayPath isLipschitzOnStates_payoff_toClassGame p

/-- **Fictitious play in finite potential games.** Let a finite game have a weighted potential with
positive weights. If a path of fictitious play in continuous time comes close to a mixed profile
again and again, then this profile is a Nash equilibrium. -/
theorem IsWeightedPotential.isNashEquilibrium_of_isFictitiousPlayPath
    [∀ i, Finite (G.strategy i)] {w : N → ℝ} {Φ : G.Profile → ℝ} (hΦ : G.IsWeightedPotential w Φ)
    (hw : ∀ i, 0 < w i) (hx : G.toClassGame.IsFictitiousPlayPath x) (hz : MapClusterPt z atTop x) :
    G.mixedExtension.IsNashEquilibrium z :=
  hΦ.isNashEquilibrium_of_mapClusterPt hw (isFictitiousPlayPath_iff.1 hx)
    (mapClusterPt_comp_exp_iff.2 hz)

/-! ### Two players with opposite interests -/

/-- No player can gain more than the gain of all players together. -/
theorem isApproxNashEquilibrium_gain [∀ i, Finite (G.strategy i)] (x : G.mixedExtension.Profile) :
    G.mixedExtension.IsApproxNashEquilibrium (G.toClassGame.gain (fun _ => 1) x) x := by
  intro i q
  have h₁ := iConvexComb_payoff_le_topPayoff (G := G.toClassGame) x i q
  rw [iConvexComb_payoff_toClassGame] at h₁
  have h₂ : G.toClassGame.topPayoff x i - (x i).iConvexComb (G.toClassGame.payoff x i) ≤
      G.toClassGame.gain (fun _ => 1) x := by
    simp only [gain, one_mul]
    exact Finset.single_le_sum (f := fun i => G.toClassGame.topPayoff x i -
      (x i).iConvexComb (G.toClassGame.payoff x i))
        (fun i _ => sub_nonneg.2 (iConvexComb_payoff_le_topPayoff x i (x i))) (Finset.mem_univ i)
  rw [iConvexComb_payoff_toClassGame_self] at h₂
  change G.expectedPayoff (deviate (G := G.mixedExtension) x i q) i ≤ G.expectedPayoff x i + _
  linarith

/-- Let the payoffs have the sum `k`, and let player `i` never get more than `u i`. Then the gain is
at most the sum of the numbers `u i` minus `k`. -/
theorem gain_toClassGame_le [∀ i, Finite (G.strategy i)] (hk : ∀ a, ∑ i, G.payoff a i = k)
    {u : N → ℝ} (hu : ∀ a i, G.payoff a i ≤ u i) (x : G.mixedExtension.Profile) :
    G.toClassGame.gain (fun _ => 1) x ≤ ∑ i, u i - k := by
  simp only [gain, one_mul, iConvexComb_payoff_toClassGame_self, Finset.sum_sub_distrib,
    sum_expectedPayoff hk]
  gcongr with i
  have : Nonempty (G.strategy i) := (x i).support_weights_nonempty.to_subtype.map (·.1)
  refine ciSup_le fun c => ?_
  change G.expectedPayoff _ i ≤ u i
  rw [expectedPayoff, ← iConvexComb_independentProduct _ fun a => G.payoff a i]
  exact (iConvexComb_mono fun a _ => hu a i).trans_eq (iConvexComb_const _ _)

/-- With two players, the payoffs of the classes are linear in the state. -/
theorem hasAffinePayoffs_toClassGame (hN : Fintype.card N = 2) :
    G.toClassGame.HasAffinePayoffs := by
  intro i c
  by_cases hne : Nonempty G.mixedExtension.Profile
  · obtain ⟨x₀⟩ := hne
    obtain ⟨j, -, v, hv⟩ := exists_payoff_eq_iConvexComb hN x₀ i c
    refine ⟨0, Function.update (fun _ _ => 0) j v, fun x => ?_⟩
    rw [zero_add, Finset.sum_eq_single j]
    · rw [Function.update_self]
      exact hv x
    · intro l _ hl
      rw [Function.update_of_ne hl, iConvexComb_const]
    · exact fun h => absurd (Finset.mem_univ j) h
  · exact ⟨0, fun _ _ => 0, fun x => absurd ⟨x⟩ hne⟩

/-- If two players have opposite interests, then moves become neither more nor less attractive. -/
theorem isNeutral_toClassGame (hN : Fintype.card N = 2) (hk : ∀ a, ∑ i, G.payoff a i = k) :
    G.toClassGame.IsNeutral fun _ => 1 := by
  intro x p
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  obtain ⟨j, hsum, hj⟩ := exists_opponent hN hk i
  simp only [attraction, one_mul, iConvexComb_payoff_toClassGame,
    hsum, deviate_eq_self]
  have h₁ := hj p x
  have h₂ := hj x p
  linarith [h₁.1, h₁.2, h₂.1, h₂.2]

variable [∀ i, Finite (G.strategy i)]

/-- **Best responses with opposite interests.** Let two players have payoffs with a constant sum.
Along each path of the best response dynamics, the profile at the time `t` is an approximate
equilibrium. The error is `exp (-t)` times the gain at the start. -/
theorem isApproxNashEquilibrium_of_isBestResponsePath (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (hx : G.toClassGame.IsBestResponsePath x) {t : ℝ}
    (ht : 0 ≤ t) : G.mixedExtension.IsApproxNashEquilibrium
      (Real.exp (-t) * G.toClassGame.gain (fun _ => 1) (x 0)) (x t) := by
  rw [← hx.gain_eq (hasAffinePayoffs_toClassGame hN) (isNeutral_toClassGame hN hk) ht]
  exact isApproxNashEquilibrium_gain (x t)

/-- **Fictitious play with opposite interests.** Let two players have payoffs with a constant sum.
Along each path of fictitious play in continuous time, the profile at the time `t` is an approximate
equilibrium. The error is the gain at the time `1` divided by `t`. -/
theorem isApproxNashEquilibrium_of_isFictitiousPlayPath (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (hx : G.toClassGame.IsFictitiousPlayPath x) {t : ℝ}
    (ht : 1 ≤ t) : G.mixedExtension.IsApproxNashEquilibrium
      (G.toClassGame.gain (fun _ => 1) (x 1) / t) (x t) := by
  rw [← hx.gain_eq (hasAffinePayoffs_toClassGame hN) (isNeutral_toClassGame hN hk) ht]
  exact isApproxNashEquilibrium_gain (x t)

/-- With opposite interests, all limit points of the best response dynamics are Nash equilibria.
This holds for each start. -/
theorem isNashEquilibrium_of_isBestResponsePath (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (hx : G.toClassGame.IsBestResponsePath x)
    (hz : MapClusterPt z atTop x) : G.mixedExtension.IsNashEquilibrium z :=
  isNashEquilibrium_toClassGame_iff.1 (hx.isNashEquilibrium_of_isContractive
    (hasAffinePayoffs_toClassGame hN) (isNeutral_toClassGame hN hk).isContractive
      (fun _ => one_pos) hz)

/-- With opposite interests, all limit points of fictitious play in continuous time are Nash
equilibria. This holds for each start. -/
theorem isNashEquilibrium_of_isFictitiousPlayPath (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (hx : G.toClassGame.IsFictitiousPlayPath x)
    (hz : MapClusterPt z atTop x) : G.mixedExtension.IsNashEquilibrium z :=
  isNashEquilibrium_of_isBestResponsePath hN hk (isFictitiousPlayPath_iff.1 hx)
    (mapClusterPt_comp_exp_iff.2 hz)

/-- **One equilibrium.** Let two players have payoffs with a constant sum, and let there be only one
equilibrium in mixed strategies. Then each path of fictitious play in continuous time converges
to it. -/
theorem tendsto_of_isFictitiousPlayPath (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (hx : G.toClassGame.IsFictitiousPlayPath x)
    (hz : ∀ p, G.mixedExtension.IsNashEquilibrium p → p = z) : Tendsto x atTop (𝓝 z) :=
  isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun q _ hq =>
    hz q (isNashEquilibrium_of_isFictitiousPlayPath hN hk hx hq)

end

end GameTheoryLib.StrategicGame
