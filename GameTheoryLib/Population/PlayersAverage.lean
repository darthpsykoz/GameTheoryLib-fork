module

public import GameTheoryLib.NormalForm.ReplicatorAverages
public import GameTheoryLib.Population.PlayersFictitiousPlay
public import GameTheoryLib.Population.ReplicatorAverage

/-!
# The average strategies of two players who use the replicator dynamics

Two players change their mixed strategies by the replicator dynamics. We look at their average
strategies from the time `0` to the time `T`. If a player starts with the uniform strategy, then its
strategy at the time `T` is the logit choice against the average strategy of the other player, with
the noise `1 / T` (`IsReplicatorPath.eq_gibbs`).

If the game has a weighted potential and all actions are in use at the start, then all limit points
of the average strategies are equilibria
(`IsWeightedPotential.isNashEquilibrium_of_averageStrategy`). For two players with opposite
interests, see `GameTheoryLib.NormalForm.ReplicatorAverages`.

These are the results of `GameTheoryLib.Population.ReplicatorAverage`, where each player is a class.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4,
page 109, which refers to Hofbauer, Sorin & Viossat (2009) for the first result.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter MathlibExtras
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  {y : ℝ → G.mixedExtension.Profile} {z : G.mixedExtension.Profile}

/-- **The logit choice with the noise `1 / T`.** Let there be two players, and let the player `i`
start with the uniform strategy. Then at the time `T`, the player uses the logit rule against the
average strategies until this time, with the noise `1 / T`. -/
theorem IsReplicatorPath.eq_gibbs [∀ i, Fintype (G.strategy i)] (hN : Fintype.card N = 2)
    (h : IsReplicatorPath G y) {T : ℝ} (hT : 0 < T) (i : N) [Nonempty (G.strategy i)]
    (h₀ : ∀ a b, (y 0 i).weights a = (y 0 i).weights b) :
    y T i = gibbs T⁻¹ fun c => G.expectedPayoff
      (deviate (G := G.mixedExtension) (averageStrategy y T) i (.single c)) i :=
  ClassGame.IsReplicatorPath.eq_gibbs (isReplicatorPath_toClassGame_iff.2 h)
    (hasAffinePayoffs_toClassGame hN) hT i h₀

/-- **The averages find equilibria in potential games with two players.** Let the game have a
weighted potential with positive weights, and let all actions be in use at the start. If the average
strategies come close to a mixed profile again and again, then this profile is a Nash
equilibrium. -/
theorem IsWeightedPotential.isNashEquilibrium_of_averageStrategy [∀ i, Finite (G.strategy i)]
    {w : N → ℝ} {Φ : G.Profile → ℝ} (hΦ : G.IsWeightedPotential w Φ) (hw : ∀ i, 0 < w i)
    (hN : Fintype.card N = 2) (h : IsReplicatorPath G y) (h₀ : ∀ i c, 0 < (y 0 i).weights c)
    (hz : MapClusterPt z atTop (averageStrategy y)) : G.mixedExtension.IsNashEquilibrium z := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  exact isNashEquilibrium_toClassGame_iff.1
    (ClassGame.IsReplicatorPath.isNashEquilibrium_of_isPotential
      (isReplicatorPath_toClassGame_iff.2 h) (hasAffinePayoffs_toClassGame hN)
        (hΦ.isPotential_toClassGame fun i => (hw i).ne')
          isLipschitzOnStates_expectedValue.continuous (fun i => inv_pos.2 (hw i)) h₀ hz)

end

end GameTheoryLib.StrategicGame
