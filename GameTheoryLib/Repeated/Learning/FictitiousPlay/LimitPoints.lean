module

public import GameTheoryLib.Repeated.Learning.FictitiousPlay.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Limit points of fictitious play

If a play converges in beliefs to equilibrium, then all limit points of its beliefs are Nash
equilibria. In each finite game, a limit of the beliefs of a fictitious play is an equilibrium.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter Finset Function MathlibExtras NoRegret Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
variable [∀ i, Finite (G.strategy i)] {s : ℕ → G.Profile}


private theorem continuous_expectedPayoff (i : N) :
    Continuous fun x : G.mixedExtension.Profile => G.expectedPayoff x i := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  simp only [expectedPayoff_eq_sum]
  exact continuous_finsetSum _ fun a _ => (continuous_finsetProd _ fun j _ =>
    (StdSimplex.continuous_weights_apply ℝ (a j)).comp (continuous_apply j)).mul continuous_const

/-- The payoff of a deviation of a player depends continuously on the strategies of the others. -/
theorem continuous_expectedPayoff_deviate (i : N) (q : MixedStrategy (G.strategy i)) :
    Continuous fun x : G.mixedExtension.Profile =>
      G.expectedPayoff (deviate (G := G.mixedExtension) x i q) i :=
  (continuous_expectedPayoff i).comp (continuous_id.update i continuous_const)

/-- If a play converges in beliefs to equilibrium, then all limit points of the beliefs are Nash
equilibria. -/
theorem ConvergesInBeliefs.isNashEquilibrium_of_mapClusterPt (h : G.ConvergesInBeliefs s)
    {z : G.mixedExtension.Profile} (hz : MapClusterPt z atTop (G.beliefs s)) :
    G.mixedExtension.IsNashEquilibrium z := by
  intro i q
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : IsClosed {x : G.mixedExtension.Profile |
      G.expectedPayoff (deviate (G := G.mixedExtension) x i q) i ≤ G.expectedPayoff x i + ε} :=
    isClosed_le (continuous_expectedPayoff_deviate i q)
      ((continuous_expectedPayoff i).add continuous_const)
  exact hc.mem_of_mapClusterPt hz ((h ε hε).mono fun t ht => ht i q)

/-- If a play converges in beliefs to equilibrium, and there is only one equilibrium in mixed
strategies, then the beliefs converge to it. -/
theorem ConvergesInBeliefs.tendsto_of_unique (h : G.ConvergesInBeliefs s)
    {z : G.mixedExtension.Profile} (hz : ∀ p, G.mixedExtension.IsNashEquilibrium p → p = z) :
    Tendsto (G.beliefs s) atTop (𝓝 z) :=
  isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun q _ hq =>
    hz q (h.isNashEquilibrium_of_mapClusterPt hq)

/-- **A limit of fictitious play is an equilibrium.** If the beliefs of a fictitious play converge,
then the limit is a Nash equilibrium. This holds for all finite games. -/
theorem IsFictitiousPlay.isNashEquilibrium_of_tendsto (hs : G.IsFictitiousPlay s)
    {z : G.mixedExtension.Profile} (hz : Tendsto (G.beliefs s) atTop (𝓝 z)) :
    G.mixedExtension.IsNashEquilibrium z := by
  classical
  rw [isNashEquilibrium_mixedExtension_iff]
  intro i a ha b
  by_contra! hlt
  have hpay (c : G.strategy i) : Tendsto (fun t => G.expectedPayoff
      (deviate (G := G.mixedExtension) (G.beliefs s t) i (.single c)) i) atTop
      (𝓝 (G.expectedPayoff (deviate (G := G.mixedExtension) z i (.single c)) i)) :=
    ((continuous_expectedPayoff_deviate i (.single c)).tendsto z).comp hz
  -- From some round on, the action `a` is worse than `b`, so it is not chosen any more.
  have hne : ∀ᶠ t in atTop, s (t + 1) i ≠ a :=
    ((hpay a).eventually_lt (hpay b) hlt).mono fun t ht h =>
      ht.not_ge (h ▸ isFictitiousPlay_iff.1 hs t i b)
  let f : G.strategy i → ℝ := fun c => if c = a then 1 else 0
  have h₀ : Tendsto (fun t => f (s t i)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_const_nhds.congr' (hne.mono fun t ht => (ite_eq_right ht).symm)
  -- So its frequency tends to zero.
  have h₁ : Tendsto (fun t => (G.beliefs s t i).weights a) atTop (𝓝 0) := by
    refine (h₀.cesaro.comp (tendsto_add_atTop_nat 1)).congr fun t => ?_
    rw [← iConvexComb_weights_single (G.beliefs s t i), beliefs, iConvexComb_empirical]
    simp only [iConvexComb_single, Function.comp_apply, StdSimplex.weights_single,
      Finsupp.single_apply, f, inv_mul_eq_div]
  have h₂ : Tendsto (fun t => (G.beliefs s t i).weights a) atTop (𝓝 ((z i).weights a)) :=
    ((StdSimplex.continuous_weights_apply ℝ a).tendsto _).comp
      (((continuous_apply i).tendsto z).comp hz)
  exact Finsupp.mem_support_iff.1 ha (tendsto_nhds_unique h₂ h₁)

/-- If the beliefs converge to a Nash equilibrium, then the play converges in beliefs. -/
theorem convergesInBeliefs_of_tendsto {z : G.mixedExtension.Profile}
    (hz : Tendsto (G.beliefs s) atTop (𝓝 z)) (h : G.mixedExtension.IsNashEquilibrium z) :
    G.ConvergesInBeliefs s := by
  intro ε hε
  have key (i : N) (c : G.strategy i) : ∀ᶠ t in atTop, G.expectedPayoff
      (deviate (G := G.mixedExtension) (G.beliefs s t) i (.single c)) i ≤
        G.expectedPayoff (G.beliefs s t) i + ε := by
    have h₁ := ((continuous_expectedPayoff_deviate i (.single c)).tendsto z).comp hz
    have h₂ := (((continuous_expectedPayoff i).add (continuous_const (y := ε))).tendsto z).comp hz
    exact (h₁.eventually_lt h₂ ((h i (.single c)).trans_lt (lt_add_of_pos_right _ hε))).mono
      fun t ht => ht.le
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (key i)] with t ht i q
  change G.expectedPayoff (deviate (G := G.mixedExtension) (G.beliefs s t) i q) i ≤ _
  rw [G.expectedPayoff_update]
  exact (iConvexComb_mono fun c _ => ht i c).trans_eq (iConvexComb_const q _)

end

end GameTheoryLib.StrategicGame
