module

public import GameTheoryLib.NormalForm.Replicator
public import GameTheoryLib.NormalForm.SupermodularRationalizable

import GameTheoryLib.MathlibExtras.GrowthRate
import GameTheoryLib.NormalForm.CorrelatedRationalizable
import GameTheoryLib.NormalForm.ReplicatorPaths
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The replicator dynamics only keep rationalizable actions

Take a finite game and a path of its replicator dynamics that uses all actions at the start. Then
the probability of each action that is not rationalizable by correlated beliefs goes to zero
(`IsReplicatorPath.tendsto_weights_zero_of_notMem`). So the players stop to use each action that
iterated elimination of strictly dominated strategies removes, although nobody eliminates anything.
A strategy that is always worse than a mixed strategy also counts as dominated.

If each player has only one such action left, then each path converges to it. This holds for games
that can be solved by strict dominance (`IsDominanceSolvable.exists_forall_tendsto_replicator`) and
for supermodular games with only one pure equilibrium (`IsSupermodular.tendsto_replicator`).

The proof looks at the actions that do not disappear. If such an action were not a best reply to a
belief on such actions, then some mixed strategy would be better against all of them. The relative
entropy of this mixed strategy shows that the action does disappear.

The same games have this property for fictitious play and for regret matching. Lasaulce & Tembine,
*Game Theory and Learning for Wireless Networks* (2011), §6.4.3, treats the replicator dynamics, but
not these results.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  [∀ i, Finite (G.strategy i)] {y : ℝ → G.mixedExtension.Profile} {z : G.Profile}

/-- Let the profiles outside of `D` become rare. If `g` is at least `c > 0` on `D`, then its average
is at least `c / 2` from some time on. -/
private theorem eventually_le_average {D : ∀ i, Set (G.strategy i)}
    (hD : ∀ j, ∀ b ∉ D j, Tendsto (fun t => (y t j).weights b) atTop (𝓝 0)) {g : G.Profile → ℝ}
    {c : ℝ} (hc : 0 < c) (hg : ∀ σ, (∀ j, σ j ∈ D j) → c ≤ g σ) :
    ∀ᶠ t in atTop, c / 2 ≤ (independentProduct (y t)).iConvexComb g := by
  classical
  have := fun i => Fintype.ofFinite (G.strategy i)
  have hlim : Tendsto (fun t => ∑ σ with ¬∀ j, σ j ∈ D j,
      (independentProduct (y t)).weights σ * (g σ - c)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := ({σ | ¬∀ j, σ j ∈ D j} : Finset G.Profile))]
    refine tendsto_finsetSum _ fun σ hσ => ?_
    obtain ⟨j, hj⟩ : ∃ j, σ j ∉ D j := by simpa using hσ
    rw [← zero_mul (g σ - c)]
    refine Tendsto.mul_const _ (squeeze_zero (fun t => (independentProduct (y t)).weights_nonneg σ)
      (fun t => ?_) (hD j _ hj))
    rw [independentProduct_weights, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right ((y t j).weights_nonneg _) (Finset.prod_le_one₀
      (fun k _ => (y t k).weights_nonneg _) fun k _ => (y t k).weights_apply_le_one _)
  refine (hlim.eventually (lt_mem_nhds (by linarith : -(c / 2) < 0))).mono fun t ht => ?_
  have h₁ : (independentProduct (y t)).iConvexComb g =
      c + ∑ σ, (independentProduct (y t)).weights σ * (g σ - c) := by
    rw [← iConvexComb_eq_univ_sum, iConvexComb_sub, iConvexComb_const]
    ring
  rw [h₁, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun σ : G.Profile => ∀ j, σ j ∈ D j]
  have h₂ : 0 ≤ ∑ σ with ∀ j, σ j ∈ D j, (independentProduct (y t)).weights σ * (g σ - c) :=
    Finset.sum_nonneg fun σ hσ => mul_nonneg ((independentProduct (y t)).weights_nonneg σ)
      (sub_nonneg.2 (hg σ (Finset.mem_filter.1 hσ).2))
  linarith

namespace IsReplicatorPath

/-- **Actions that are worse than a mixed strategy disappear.** Let the actions outside of `D`
disappear. If the mixed strategy `p` is better than the action `a` against all profiles in `D`, then
`a` also disappears. All actions of the player are in use at the start. -/
theorem tendsto_weights_zero_of_dominated (h : IsReplicatorPath G y) {i : N}
    (h₀ : ∀ b, 0 < (y 0 i).weights b) {D : ∀ i, Set (G.strategy i)}
    (hD : ∀ j, ∀ b ∉ D j, Tendsto (fun t => (y t j).weights b) atTop (𝓝 0))
    {a : G.strategy i} {p : MixedStrategy (G.strategy i)}
    (hp : ∀ σ : G.Profile, (∀ j, σ j ∈ D j) →
      G.payoff (deviate σ i a) i < p.iConvexComb fun b => G.payoff (deviate σ i b) i) :
    Tendsto (fun t => (y t i).weights a) atTop (𝓝 0) := by
  classical
  have := fun i => Fintype.ofFinite (G.strategy i)
  let g (σ : G.Profile) : ℝ :=
    (p.iConvexComb fun b => G.payoff (deviate σ i b) i) - G.payoff (deviate σ i a) i
  let u (x : G.mixedExtension.Profile) (b : G.strategy i) : ℝ :=
    G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single b)) i
  obtain ⟨c, hc, hgc⟩ : ∃ c > 0, ∀ σ, (∀ j, σ j ∈ D j) → c ≤ g σ := by
    rcases isEmpty_or_nonempty {σ : G.Profile // ∀ j, σ j ∈ D j} with he | _
    · exact ⟨1, one_pos, fun σ hσ => (he.false ⟨σ, hσ⟩).elim⟩
    · obtain ⟨σ, hσ⟩ := Finite.exists_min fun σ : {σ : G.Profile // ∀ j, σ j ∈ D j} => g σ
      exact ⟨g σ, sub_pos.2 (hp σ σ.2), fun τ hτ => hσ ⟨τ, hτ⟩⟩
  have havg (x : G.mixedExtension.Profile) :
      (independentProduct x).iConvexComb g = p.iConvexComb (u x) - u x a := by
    simp only [g, u, iConvexComb_sub, iConvexComb_independentProduct_deviate]
    congr 1
    simp only [← iConvexComb_independentProduct_deviate, iConvexComb_eq_univ_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_le_average hD hc hgc)
  let S := max T 0
  have hS : 0 ≤ S := le_max_right _ _
  have h' := h.shift hS
  have hpos (t : ℝ) (ht : 0 ≤ t) (b : G.strategy i) : 0 < (y (t + S) i).weights b :=
    h.weights_pos (h₀ b) (add_nonneg ht hS)
  -- This product shrinks exponentially, and it is at least the probability of `a`.
  let f (t : ℝ) : ℝ := (y (t + S) i).weights a * Real.exp (relEntropy p (y (t + S) i))
  have hf (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt f (f t * (u (y (t + S)) a - p.iConvexComb (u (y (t + S))))) (Ici 0) t := by
    have h₁ := hasDerivWithinAt_relEntropy_of_rate (p := p) (h' t ht i) fun b _ => hpos t ht b
    refine ((h' t ht i a).mul h₁.exp).congr_deriv ?_
    simp only [replicator, f, u]
    ring
  have hle {t : ℝ} (ht : 0 ≤ t) : (y (t + S) i).weights a ≤ f 0 * Real.exp (-(c / 2) * t) := by
    refine le_trans ?_ (le_mul_exp hf
      (fun s _ => mul_nonneg ((y (s + S) i).weights_nonneg a) (Real.exp_pos _).le)
      (fun s hs => ?_) ht)
    · refine le_mul_of_one_le_right ((y (t + S) i).weights_nonneg a) (Real.one_le_exp ?_)
      exact relEntropy_nonneg fun b _ => hpos t ht b
    · have h₁ := hT (s + S) ((le_max_left T 0).trans (le_add_of_nonneg_left hs))
      rw [havg] at h₁
      linarith
  have hlim : Tendsto (fun t => f 0 * Real.exp (-(c / 2) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by linarith : -(c / 2) < 0))).const_mul (f 0)
  have h₁ : Tendsto (fun t => (y (t + S) i).weights a) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => (y (t + S) i).weights_nonneg a)
      ((eventually_ge_atTop 0).mono fun t ht => hle ht) hlim
  simpa [Function.comp_def] using h₁.comp (tendsto_atTop_add_const_right atTop (-S) tendsto_id)

/-- **Only rationalizable actions remain.** All players use all actions at the start. If an action
is not rationalizable by correlated beliefs, then its probability goes to zero. -/
theorem tendsto_weights_zero_of_notMem (h : IsReplicatorPath G y)
    (h₀ : ∀ i b, 0 < (y 0 i).weights b) {i : N} {a : G.strategy i}
    (ha : a ∉ G.correlatedRationalizable i) :
    Tendsto (fun t => (y t i).weights a) atTop (𝓝 0) := by
  classical
  have := fun i => Fintype.ofFinite (G.strategy i)
  -- The actions that do not disappear.
  let D (j : N) : Set (G.strategy j) := {b | ¬Tendsto (fun t => (y t j).weights b) atTop (𝓝 0)}
  have hne (j : N) : (D j).Nonempty := by
    by_contra! he
    have h₁ := tendsto_finsetSum Finset.univ fun b (_ : b ∈ Finset.univ) =>
      not_not.1 fun hb => (he ▸ hb : b ∈ (∅ : Set (G.strategy j)))
    simp only [StdSimplex.total_of_fintype, Finset.sum_const_zero] at h₁
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₁)
  by_contra hlim
  refine ha ⟨D, fun j b hb => ?_, hlim⟩
  -- The own action does not matter, so the player can compare with all own actions.
  let E (k : N) : Set (G.strategy k) := {c | k = j ∨ c ∈ D k}
  by_cases hd : b ∈ G.mixedUndominated E j
  · obtain ⟨q, hq, hbest⟩ := exists_belief_of_mem_mixedUndominated
      (fun k => (hne k).mono fun c hc => Or.inr hc) hd
    refine ⟨q.map fun σ => deviate σ j b, fun σ hσ k => ?_, fun c => ?_⟩
    · obtain ⟨τ, hτ, rfl⟩ : ∃ τ, 0 < q.weights τ ∧ deviate τ j b = σ := by
        rw [← iConvexComb_weights_single, iConvexComb_map, iConvexComb_eq_univ_sum] at hσ
        obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ.ne'
        refine ⟨τ, lt_of_le_of_ne (q.weights_nonneg τ) (left_ne_zero_of_mul hτ).symm, ?_⟩
        by_contra hne
        exact right_ne_zero_of_mul hτ (by simp [hne])
      by_cases hk : k = j
      · subst hk
        rwa [deviate_self]
      · rw [deviate_of_ne _ _ hk]
        exact (hq τ hτ k).resolve_left hk
    · have hdd (σ : G.Profile) (c : G.strategy j) :
          deviate (deviate σ j b) j c = deviate σ j c := Function.update_idem b c σ
      simpa only [iConvexComb_map, Function.comp_def, hdd] using hbest c (Or.inl rfl)
  · have hd' : ∃ p : MixedStrategy (G.strategy j), (∀ c, 0 < p.weights c → c ∈ E j) ∧
        ∀ σ : G.Profile, (∀ k, σ k ∈ E k) →
          G.payoff (deviate σ j b) j < p.iConvexComb fun c => G.payoff (deviate σ j c) j :=
      not_not.1 fun hp => hd ⟨Or.inl rfl, hp⟩
    obtain ⟨p, -, hp⟩ := hd'
    exact absurd (h.tendsto_weights_zero_of_dominated (h₀ j) (D := D)
      (fun k c hc => not_not.1 hc) fun σ hσ => hp σ fun k => Or.inr (hσ k)) hb

/-- If each player has only one rationalizable action, then each path that starts with all actions
converges to these actions. -/
theorem tendsto_of_correlatedRationalizable_subset (h : IsReplicatorPath G y)
    (h₀ : ∀ i b, 0 < (y 0 i).weights b) (hz : ∀ i, G.correlatedRationalizable i ⊆ {z i}) :
    Tendsto y atTop (𝓝 (fun i => .single (z i) : G.mixedExtension.Profile)) := by
  classical
  have := fun i => Fintype.ofFinite (G.strategy i)
  rw [tendsto_pi_nhds]
  intro i
  have h₁ (b : G.strategy i) (hb : b ≠ z i) : Tendsto (fun t => (y t i).weights b) atTop (𝓝 0) :=
    h.tendsto_weights_zero_of_notMem h₀ fun hb' => hb (hz i hb')
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (G.strategy i)).tendsto_nhds_iff,
    tendsto_pi_nhds]
  intro b
  change Tendsto (fun t => (y t i).weights b) _
    (𝓝 ((StdSimplex.single (R := ℝ) (z i)).weights b))
  rw [StdSimplex.weights_single, Finsupp.single_apply]
  split_ifs with hb
  · subst hb
    have h₂ := (tendsto_finsetSum (Finset.univ.erase (z i)) fun b hb =>
      h₁ b (Finset.ne_of_mem_erase hb)).const_sub 1
    simp only [Finset.sum_const_zero, sub_zero] at h₂
    refine h₂.congr fun t => ?_
    rw [← (y t i).total_of_fintype, ← Finset.sum_erase_add _ _ (Finset.mem_univ (z i)),
      add_sub_cancel_left]
  · exact h₁ b (Ne.symm hb)

end IsReplicatorPath

/-- **Dominance solvable games.** If only one profile survives the iterated elimination of strictly
dominated actions, then each path of the replicator dynamics that starts with all actions converges
to it. This profile is an equilibrium. -/
theorem IsDominanceSolvable.exists_forall_tendsto_replicator (hG : G.IsDominanceSolvable) :
    ∃ z, G.IsNashEquilibrium z ∧ ∀ y, IsReplicatorPath G y → (∀ i b, 0 < (y 0 i).weights b) →
      Tendsto y atTop (𝓝 (fun i => .single (z i) : G.mixedExtension.Profile)) := by
  obtain ⟨z, hz, -⟩ := existsUnique_isNashEquilibrium_of_dominanceSolvable hG
  obtain ⟨w, hw₀, hw⟩ := hG
  obtain rfl := hw z fun i n => hz.survives n i
  exact ⟨z, hz, fun y h h₀ => h.tendsto_of_correlatedRationalizable_subset h₀
    (correlatedRationalizable_subset_of_survives hw hw₀)⟩

/-- **Supermodular games.** If a finite supermodular game has only one pure equilibrium, then each
path of the replicator dynamics that starts with all actions converges to it. -/
theorem IsSupermodular.tendsto_replicator [∀ i, CompleteLattice (G.strategy i)]
    (hG : G.IsSupermodular) (hz : ∀ σ, G.IsNashEquilibrium σ → σ = z) (h : IsReplicatorPath G y)
    (h₀ : ∀ i b, 0 < (y 0 i).weights b) :
    Tendsto y atTop (𝓝 (fun i => .single (z i) : G.mixedExtension.Profile)) :=
  h.tendsto_of_correlatedRationalizable_subset h₀
    (hG.correlatedRationalizable_subset_of_finite hz)

end

end GameTheoryLib.StrategicGame
