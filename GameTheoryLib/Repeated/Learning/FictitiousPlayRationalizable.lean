module

public import GameTheoryLib.NormalForm.SupermodularRationalizable
public import GameTheoryLib.Repeated.Learning.FictitiousPlay.LimitPoints

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Fictitious play only keeps rationalizable actions

In a finite game, there is a round after which all fictitious plays use only rationalizable actions
(`exists_forall_mem_rationalizable`). So the players learn to avoid each action that iterated
elimination of strictly dominated strategies removes.

If each player has only one rationalizable action, then these actions form an equilibrium, and all
fictitious plays are equal to it from some round on. This holds for games that can be solved by
strict dominance (`IsDominanceSolvable.exists_forall_eq_fictitiousPlay`) and for supermodular games
with only one pure equilibrium (`IsSupermodular.exists_forall_eq_fictitiousPlay`).

References: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Table 6.2,
and Raghavan, *Non-zero-sum two-person games*, Handbook of Game Theory with Economic Applications,
Volume 3 (2002), Section 12, state convergence for dominance solvable games, without a proof.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter Finset MathlibExtras
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- An action that was only used before the round `T` has a small frequency. -/
private theorem weights_beliefs_le {s : ℕ → G.Profile} {i : N} {b : G.strategy i} {T : ℕ}
    (h : ∀ t ≥ T, s t i ≠ b) (t : ℕ) : (G.beliefs s t i).weights b ≤ T / ((t : ℝ) + 1) := by
  classical
  rw [← iConvexComb_weights_single (G.beliefs s t i), beliefs, NoRegret.iConvexComb_empirical]
  simp only [iConvexComb_single, StdSimplex.weights_single, Finsupp.single_apply]
  push_cast
  gcongr
  rw [sum_boole]
  refine Nat.cast_le.2 ((card_le_card fun k hk => ?_).trans_eq (card_range T))
  rw [mem_filter] at hk
  exact mem_range.2 (not_le.1 fun hT => h k hT hk.2)

variable [∀ i, Finite (G.strategy i)]

omit [∀ i, Finite (G.strategy i)] in
/-- If all fictitious plays stay in `D` from some round on, then they only use best replies to
beliefs on `D` from some round on. -/
private theorem exists_forall_mem_independentBestReplies [∀ i, Finite (G.strategy i)]
    {D : ∀ i, Set (G.strategy i)}
    (hD : ∃ T, ∀ s, G.IsFictitiousPlay s → ∀ t ≥ T, ∀ i, s t i ∈ D i) :
    ∃ T, ∀ s, G.IsFictitiousPlay s → ∀ t ≥ T, ∀ i, s t i ∈ G.independentBestReplies D i := by
  obtain ⟨T, hT⟩ := hD
  -- It is enough to look at one action of one player.
  suffices h : ∀ p : Σ i, G.strategy i, ∃ S, p.2 ∉ G.independentBestReplies D p.1 →
      ∀ s, G.IsFictitiousPlay s → ∀ t ≥ S, s t p.1 ≠ p.2 by
    choose S hS using h
    obtain ⟨M, hM⟩ := (Set.finite_range S).bddAbove
    refine ⟨M, fun s hs t ht i => by_contra fun h => ?_⟩
    exact hS ⟨i, s t i⟩ h s hs t ((hM ⟨_, rfl⟩).trans ht) rfl
  rintro ⟨i, a⟩
  by_contra! h
  have ha := (h 0).1
  choose s hs t ht hst using fun S => (h (S + 1)).2
  -- The beliefs before the action `a` have a limit point.
  let μ : ℕ → G.mixedExtension.Profile := fun S => G.beliefs (s S) (t S - 1)
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_mapClusterPt (u := μ) (f := atTop) (by simp)
  have hsupp (j : N) (b : G.strategy j) (hb : b ∉ D j) : (z j).weights b = 0 := by
    have h₁ : Tendsto (fun S => (μ S j).weights b) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
      rw [mul_zero] at h
      refine squeeze_zero (fun S => (μ S j).weights_nonneg b) (fun S => ?_) h
      refine (weights_beliefs_le (s := s S) (i := j) (b := b) (T := T)
        (fun t ht h => hb (h ▸ hT _ (hs S) t ht j)) _).trans ?_
      rw [mul_one_div, ← Nat.cast_add_one, ← Nat.cast_add_one]
      have := ht S
      gcongr
      omega
    have h₂ : MapClusterPt ((z j).weights b) atTop fun S => (μ S j).weights b :=
      hz.tendsto_comp (f := fun x : G.mixedExtension.Profile => (x j).weights b)
        (((StdSimplex.continuous_weights_apply ℝ b).comp (continuous_apply j)).tendsto z)
    exact eq_of_nhds_neBot (NeBot.mono h₂ (inf_le_inf_left _ h₁))
  refine ha ⟨z, fun j b hb => by_contra fun h => hb.ne' (hsupp j b h), fun b => ?_⟩
  refine (isClosed_le (continuous_expectedPayoff_deviate i (.single b))
    (continuous_expectedPayoff_deviate i (.single a))).mem_of_mapClusterPt hz
      (.of_forall fun S => ?_)
  have h₁ := isFictitiousPlay_iff.1 (hs S) (t S - 1) i b
  rwa [Nat.sub_add_cancel ((Nat.succ_pos S).trans_le (ht S)), hst] at h₁

variable (G) in
/-- **Players learn to use rationalizable actions.** In a finite game, there is a round after which
each fictitious play uses only rationalizable actions. The round does not depend on the play. -/
theorem exists_forall_mem_rationalizable :
    ∃ T, ∀ s, G.IsFictitiousPlay s → ∀ t ≥ T, ∀ i, s t i ∈ G.rationalizable i := by
  obtain ⟨n, hn⟩ := G.exists_iterate_independentBestReplies_eq
  simp only [← hn n le_rfl]
  clear hn
  induction n with
  | zero => exact ⟨0, fun s _ t _ i => Set.mem_univ _⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact exists_forall_mem_independentBestReplies ih

variable {z : G.Profile}

/-- If each player has only one rationalizable action, then from some round on, each fictitious play
uses exactly these actions. The round does not depend on the play. -/
theorem exists_forall_eq_of_rationalizable_subset (hz : ∀ i, G.rationalizable i ⊆ {z i}) :
    ∃ T, ∀ s, G.IsFictitiousPlay s → ∀ t ≥ T, s t = z := by
  obtain ⟨T, hT⟩ := G.exists_forall_mem_rationalizable
  exact ⟨T, fun s hs t ht => funext fun i => hz i (hT s hs t ht i)⟩

omit [∀ i, Finite (G.strategy i)] in
/-- If a play is constant from some round on, then the beliefs converge to its last profile. -/
theorem tendsto_beliefs_of_forall_eq [∀ i, Finite (G.strategy i)] {s : ℕ → G.Profile} {T : ℕ}
    (h : ∀ t ≥ T, s t = z) : Tendsto (G.beliefs s) atTop
      (𝓝 (fun i => .single (z i) : G.mixedExtension.Profile)) := by
  classical
  rw [tendsto_pi_nhds]
  intro i
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (G.strategy i)).tendsto_nhds_iff,
    tendsto_pi_nhds]
  intro b
  let f : G.strategy i → ℝ := fun c => if c = b then 1 else 0
  have h₁ : Tendsto (fun t => f (s t i)) atTop (𝓝 (f (z i))) :=
    tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨T, fun t ht => congrArg f (congrFun (h t ht) i).symm⟩)
  have h₂ : (StdSimplex.single (R := ℝ) (z i)).weights b = f (z i) := by
    simp only [StdSimplex.weights_single, Finsupp.single_apply, f]
  change Tendsto _ _ (𝓝 ((StdSimplex.single (R := ℝ) (z i)).weights b))
  rw [h₂]
  refine (h₁.cesaro.comp (tendsto_add_atTop_nat 1)).congr fun t => ?_
  change _ = (G.beliefs s t i).weights b
  rw [← iConvexComb_weights_single (G.beliefs s t i), beliefs, NoRegret.iConvexComb_empirical]
  simp only [iConvexComb_single, Function.comp_apply, StdSimplex.weights_single,
    Finsupp.single_apply, f, inv_mul_eq_div]

/-- If each player has only one rationalizable action, then the game has the fictitious play
property. -/
theorem hasFictitiousPlayProperty_of_rationalizable_subset
    (hz : ∀ i, G.rationalizable i ⊆ {z i}) : G.HasFictitiousPlayProperty := by
  obtain ⟨T, hT⟩ := exists_forall_eq_of_rationalizable_subset hz
  intro s hs
  have h := tendsto_beliefs_of_forall_eq (hT s hs)
  exact convergesInBeliefs_of_tendsto h (hs.isNashEquilibrium_of_tendsto h)

/-! ### Games that can be solved by strict dominance -/

/-- **Dominance solvable games.** If only one profile survives the iterated elimination of strictly
dominated actions, then each fictitious play is equal to it from some round on. The round does not
depend on the play.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Table 6.2,
for the convergence, without a proof. -/
theorem IsDominanceSolvable.exists_forall_eq_fictitiousPlay (hG : G.IsDominanceSolvable) :
    ∃ z, G.IsNashEquilibrium z ∧ ∃ T, ∀ s, G.IsFictitiousPlay s → ∀ t ≥ T, s t = z := by
  classical
  obtain ⟨z, hz, -⟩ := existsUnique_isNashEquilibrium_of_dominanceSolvable hG
  obtain ⟨w, -, hw⟩ := hG
  obtain rfl := hw z fun i n => hz.survives n i
  refine ⟨z, hz, exists_forall_eq_of_rationalizable_subset fun i a ha => ?_⟩
  have h := congrFun (hw (Function.update z i a) fun j n => ?_) i
  · rwa [Function.update_self] at h
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact survives_of_mem_correlatedRationalizable n (rationalizable_subset j ha)
    · rw [Function.update_of_ne hj]
      exact hz.survives n j

/-! ### Supermodular games -/

omit [Fintype N] [∀ i, Finite (G.strategy i)] in
private theorem upperSemicontinuous_of_finite [∀ i, TopologicalSpace (G.strategy i)]
    [∀ i, DiscreteTopology (G.strategy i)] (σ : G.Profile) (i : N) :
    UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i :=
  continuous_of_discreteTopology.upperSemicontinuous

variable [∀ i, CompleteLattice (G.strategy i)]

/-- **Supermodular games.** In a finite supermodular game, there are pure Nash equilibria `σ` and
`τ` such that all fictitious plays stay between them from some round on. -/
theorem IsSupermodular.exists_forall_mem_Icc_fictitiousPlay (hG : G.IsSupermodular) :
    ∃ σ τ, G.IsNashEquilibrium σ ∧ G.IsNashEquilibrium τ ∧
      ∃ T, ∀ s, G.IsFictitiousPlay s → ∀ t ≥ T, s t ∈ Set.Icc σ τ := by
  let _ (i : N) : TopologicalSpace (G.strategy i) := ⊥
  have (i : N) : DiscreteTopology (G.strategy i) := ⟨rfl⟩
  have (i : N) : ClosedIciTopology (G.strategy i) := ⟨fun _ => isClosed_discrete _⟩
  have (i : N) : ClosedIicTopology (G.strategy i) := ⟨fun _ => isClosed_discrete _⟩
  obtain ⟨σ, τ, hσ, hτ, h⟩ :=
    hG.exists_isNashEquilibrium_bounds_rationalizable upperSemicontinuous_of_finite
  obtain ⟨T, hT⟩ := G.exists_forall_mem_rationalizable
  exact ⟨σ, τ, hσ, hτ, T, fun s hs t ht =>
    ⟨fun i => (h i _ (rationalizable_subset i (hT s hs t ht i))).1,
      fun i => (h i _ (rationalizable_subset i (hT s hs t ht i))).2⟩⟩

/-- **Supermodular games with one equilibrium.** If a finite supermodular game has only one pure
Nash equilibrium, then each fictitious play is equal to it from some round on. The round does not
depend on the play. -/
theorem IsSupermodular.exists_forall_eq_fictitiousPlay (hG : G.IsSupermodular)
    (hz : ∀ σ, G.IsNashEquilibrium σ → σ = z) :
    ∃ T, ∀ s, G.IsFictitiousPlay s → ∀ t ≥ T, s t = z := by
  obtain ⟨σ, τ, hσ, hτ, T, hT⟩ := hG.exists_forall_mem_Icc_fictitiousPlay
  obtain rfl := hz σ hσ
  obtain rfl := hz τ hτ
  exact ⟨T, fun s hs t ht => le_antisymm (hT s hs t ht).2 (hT s hs t ht).1⟩

end

end GameTheoryLib.StrategicGame
