module

public import GameTheoryLib.NormalForm.LogitEquilibrium
public import GameTheoryLib.Population.ClassLogit
public import GameTheoryLib.Population.PlayersFictitiousPlay

/-!
# The logit dynamics with a finite number of players

Each player of a finite game changes the mixed strategy smoothly in the direction of the logit
choice for the present expected payoffs. If each player is a class of agents, then these are the
logit dynamics for several classes. The paths rest exactly at the logit equilibria.

* In a game with a weighted potential, all limit points of a path are logit equilibria
  (`IsWeightedPotential.isLogitEquilibrium_of_mapClusterPt`).
* Let two players have opposite interests: the sum of their payoffs is constant. Then there is only
  one logit equilibrium for each noise, and each path converges to it
  (`exists_forall_tendsto_logitEquilibrium`). The profile at the time `t` is an approximate Nash
  equilibrium (`isApproxNashEquilibrium_of_isLogitPath`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Definition
150 for logit equilibria, and equation (3.67) for the dynamics. The book has no proofs.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity ClassGame Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)] {η : N → ℝ}
  {y : ℝ → G.mixedExtension.Profile} {μ : G.mixedExtension.Profile} {k : ℝ}

/-- The logit states of the classes are the logit equilibria of the players. -/
theorem isLogitState_toClassGame_iff : G.toClassGame.IsLogitState η μ ↔ G.IsLogitEquilibrium η μ :=
  Iff.rfl

/-- **Existence.** In each finite game, a path of the logit dynamics starts at each mixed
profile. -/
theorem exists_isLogitPath_toClassGame (hη : ∀ i, 0 < η i) (p : G.mixedExtension.Profile) :
    ∃ y, G.toClassGame.IsLogitPath η y ∧ y 0 = p :=
  exists_isLogitPath isLipschitzOnStates_payoff_toClassGame hη p

/-- **The logit dynamics in finite potential games.** Let a finite game have a weighted potential
with positive weights. If a path of the logit dynamics comes close to a mixed profile again and
again, then this profile is a logit equilibrium. -/
theorem IsWeightedPotential.isLogitEquilibrium_of_mapClusterPt {w : N → ℝ} {Φ : G.Profile → ℝ}
    (hΦ : G.IsWeightedPotential w Φ) (hw : ∀ i, 0 < w i) (hη : ∀ i, 0 < η i)
    (hy : G.toClassGame.IsLogitPath η y) (hμ : MapClusterPt μ atTop y) :
    G.IsLogitEquilibrium η μ :=
  isLogitState_toClassGame_iff.1 (hy.isLogitState_of_mapClusterPt hη (fun i => inv_pos.2 (hw i))
    (hΦ.isPotential_toClassGame fun i => (hw i).ne')
      isLipschitzOnStates_expectedValue.continuous continuous_payoff_toClassGame hμ)

/-- **Opposite interests.** Let two players have payoffs with a constant sum. For each noise, there
is exactly one logit equilibrium, and each path of the logit dynamics converges to it. -/
theorem exists_forall_tendsto_logitEquilibrium (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (hη : ∀ i, 0 < η i) :
    ∃ μ, (∀ ν, G.IsLogitEquilibrium η ν ↔ ν = μ) ∧
      ∀ y, G.toClassGame.IsLogitPath η y → Tendsto y atTop (𝓝 μ) :=
  (isNeutral_toClassGame hN hk).isContractive.exists_forall_tendsto_logit (fun _ => one_pos) hη
    (hasAffinePayoffs_toClassGame hN)

/-- **The rate with opposite interests.** Let two players have payoffs with a constant sum. Along
each path of the logit dynamics, the profile at the time `t` is an approximate Nash equilibrium. The
error is `exp (-t)` times the logit gain at the start, plus the noise of the players times the
logarithm of their numbers of actions. -/
theorem isApproxNashEquilibrium_of_isLogitPath (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (hη : ∀ i, 0 < η i) (hy : G.toClassGame.IsLogitPath η y)
    {t : ℝ} (ht : 0 ≤ t) : G.mixedExtension.IsApproxNashEquilibrium
      (Real.exp (-t) * G.toClassGame.logitGain η (fun _ => 1) (y 0) +
        ∑ i, η i * Real.log (Fintype.card (G.strategy i))) (y t) := by
  intro i q
  have h := hy.gain_le hη (fun _ => zero_le_one) (hasAffinePayoffs_toClassGame hN)
    (isNeutral_toClassGame hN hk).isContractive ht
  simp only [one_mul] at h
  exact (isApproxNashEquilibrium_gain (y t) i q).trans (add_le_add_right h _)

end

end GameTheoryLib.StrategicGame
