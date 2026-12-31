module

public import GameTheoryLib.Population.Replicator
public import GameTheoryLib.Population.Stability

import GameTheoryLib.MathlibExtras.RelativeEntropy
import GameTheoryLib.MathlibExtras.SimplexTopology
import GameTheoryLib.Population.Contractive
import GameTheoryLib.Population.Existence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Evolutionary stability and the replicator dynamics

Along the replicator dynamics, the relative entropy of a stable state `p` with respect to the
current state decreases, because `p` earns more than the average payoff. So a globally
evolutionarily stable state attracts every path that uses all of its actions. An evolutionarily
stable state is asymptotically stable: paths that start nearby stay nearby and converge to it. For
these results, payoffs only need to be continuous. A strictly contractive game with continuous
payoffs has exactly one Nash equilibrium, and it attracts all paths that use every action.

Conversely, suppose that paths that start close to a state stay close to it. For Lipschitz payoffs,
this state is a Nash equilibrium.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} {G : PopulationGame A} {x : ℝ → StdSimplex ℝ A} {p : StdSimplex ℝ A}

/-- **A path that is attracted by a set of states converges to one of them.** Suppose that a path
stays in a closed set `S`, and that the states in `Z` earn at least the average payoff everywhere in
`S`. Let `z₀ ∈ Z` only use actions of the path, and suppose that it earns more than the average
outside `Z`. Then the path converges to a state in `Z`. This may be another state than `z₀`. -/
theorem IsReplicatorSolution.exists_tendsto_of_forall_mem [Finite A]
    (hG : ∀ a, Continuous fun x => G.payoff x a) (h : G.IsReplicatorSolution x)
    {Z S : Set (StdSimplex ℝ A)} {z₀ : StdSimplex ℝ A} (hz₀ : z₀ ∈ Z)
    (h₀ : ∀ a, 0 < z₀.weights a → 0 < (x 0).weights a) (hS : IsClosed S)
    (hxS : ∀ t, 0 ≤ t → x t ∈ S)
    (hle : ∀ z ∈ Z, ∀ y ∈ S, G.groupPayoff y y ≤ G.groupPayoff z y)
    (heq : ∀ y ∈ S, G.groupPayoff y y = G.groupPayoff z₀ y → y ∈ Z) :
    ∃ z ∈ Z, Tendsto x atTop (𝓝 z) := by
  let := Fintype.ofFinite A
  have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).isInducing.firstCountableTopology
  have hpos {z : StdSimplex ℝ A} (hz : ∀ a, 0 < z.weights a → 0 < (x 0).weights a) (t : ℝ)
      (ht : 0 ≤ t) (a : A) (ha : 0 < z.weights a) : 0 < (x t).weights a :=
    h.weights_pos hG (hz a ha) ht
  have hanti {z : StdSimplex ℝ A} (hzZ : z ∈ Z)
      (hz : ∀ a, 0 < z.weights a → 0 < (x 0).weights a) :
      AntitoneOn (fun t => relEntropy z (x t)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun t => G.groupPayoff (x t) (x t) - G.groupPayoff z (x t))
      (fun t ht => (h.hasDerivWithinAt_relEntropy ht (hpos hz t ht)).continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    all_goals rw [interior_Ici] at ht
    · rw [interior_Ici]
      exact (h.hasDerivWithinAt_relEntropy ht.le (hpos hz t ht.le)).mono Ioi_subset_Ici_self
    · exact sub_nonpos.mpr (hle z hzZ _ (hxS t ht.le))
  have hcont : Continuous fun y => G.groupPayoff z₀ y - G.groupPayoff y y := by
    have hsum (y : StdSimplex ℝ A) : G.groupPayoff z₀ y - G.groupPayoff y y =
        ∑ a, z₀.weights a * (G.payoff y a - G.groupPayoff y y) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype,
        one_mul, ← groupPayoff_eq_sum]
    simp only [hsum]
    exact continuous_finsetSum _ fun a _ =>
      continuous_const.mul (continuous_payoff_sub_groupPayoff hG a)
  -- The advantage of `z₀` falls below every `c > 0`. If not, then the relative entropy decreases at
  -- least at the rate `c`, and becomes negative.
  have hsmall (c : ℝ) (hc : 0 < c) :
      ∃ T, 0 ≤ T ∧ G.groupPayoff z₀ (x T) - G.groupPayoff (x T) (x T) < c := by
    by_contra! hge
    have hanti' : AntitoneOn (fun t => relEntropy z₀ (x t) + c * t) (Ici 0) := by
      have hd (t : ℝ) (ht : 0 ≤ t) := (h.hasDerivWithinAt_relEntropy ht (hpos h₀ t ht)).add
        ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (f' := fun t => G.groupPayoff (x t) (x t) - G.groupPayoff z₀ (x t) + c * 1)
        (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
      all_goals rw [interior_Ici] at ht
      · rw [interior_Ici]
        exact (hd t ht.le).mono Ioi_subset_Ici_self
      · linarith [hge t ht.le]
    let T := (relEntropy z₀ (x 0) + 1) / c
    have hT : 0 ≤ T := div_nonneg (by linarith [relEntropy_nonneg (hpos h₀ 0 le_rfl)]) hc.le
    have h₁ : relEntropy z₀ (x T) + c * T ≤ relEntropy z₀ (x 0) + c * 0 :=
      hanti' self_mem_Ici hT hT
    have h₂ : c * T = relEntropy z₀ (x 0) + 1 := mul_div_cancel₀ _ hc.ne'
    linarith [relEntropy_nonneg (hpos h₀ T hT)]
  -- So a sequence of states on the path converges to a state in `Z`.
  choose T hT₀ hT using fun n : ℕ => hsmall (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hzS, φ, hφ, hlim⟩ := hS.isCompact.tendsto_subseq fun n => hxS (T n) (hT₀ n)
  have hzZ : z ∈ Z := by
    refine heq z hzS (le_antisymm (hle z₀ hz₀ z hzS) (sub_nonpos.1 ?_))
    exact le_of_tendsto_of_tendsto' ((hcont.tendsto z).comp hlim)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun n => (hT (φ n)).le
  have hz (a : A) (ha : 0 < z.weights a) : 0 < (x 0).weights a := by
    by_contra hne
    have hzero := le_antisymm (not_lt.1 hne) ((x 0).weights_nonneg a)
    refine ha.ne' (tendsto_nhds_unique
      (((StdSimplex.continuous_weights_apply ℝ a).tendsto z).comp hlim) ?_)
    exact tendsto_const_nhds.congr fun n => (h.weights_eq_zero hG hzero (hT₀ _)).symm
  -- The relative entropy of this state also decreases, and it is close to zero at these times.
  refine ⟨z, hzZ, (nhds_basis_weights z).tendsto_right_iff.mpr fun δ hδ => ?_⟩
  have hent : Tendsto (fun n => relEntropy z (x (T (φ n)))) atTop (𝓝 0) := by
    have h₁ := (continuousAt_relEntropy (p := z) fun _ => id).tendsto.comp hlim
    rwa [relEntropy_self] at h₁
  obtain ⟨n, hn⟩ := (hent.eventually_lt_const (show 0 < δ ^ 2 / 4 by positivity)).exists
  filter_upwards [eventually_ge_atTop (T (φ n))] with t ht a
  have ht₀ := (hT₀ _).trans ht
  have h₁ : relEntropy z (x t) ≤ relEntropy z (x (T (φ n))) := hanti hzZ hz (hT₀ _) ht₀ ht
  rw [abs_sub_comm]
  exact abs_lt_of_sq_lt_sq (by linarith [sq_weights_sub_le_relEntropy (hpos hz t ht₀) a]) hδ.le

/-- Suppose that a path stays in a closed set in which `p` earns more than the average payoff in
every other state. Then the path converges to `p`. -/
private theorem tendsto_of_forall_mem [Finite A] (hG : ∀ a, Continuous fun x => G.payoff x a)
    (h : G.IsReplicatorSolution x) (hp : ∀ a, 0 < p.weights a → 0 < (x 0).weights a)
    {S : Set (StdSimplex ℝ A)} (hS : IsClosed S) (hxS : ∀ t, 0 ≤ t → x t ∈ S)
    (hpS : ∀ y ∈ S, y ≠ p → G.groupPayoff y y < G.groupPayoff p y) :
    Tendsto x atTop (𝓝 p) := by
  obtain ⟨z, rfl, hz⟩ := h.exists_tendsto_of_forall_mem hG (Z := {p}) rfl hp hS hxS
    (fun z hz y hy => by
      rw [mem_singleton_iff.1 hz]
      by_cases hyp : y = p
      · rw [hyp]
      · exact (hpS y hy hyp).le)
    fun y hy heq => by_contra fun hyp => (hpS y hy hyp).ne heq
  exact hz

/-- Suppose that `p` earns at least the average payoff in every state at distance less than `δ`. If
the relative entropy is small at time `0`, then the path stays at distance less than `δ`. -/
theorem IsReplicatorSolution.abs_weights_sub_lt_of_relEntropy_lt [Fintype A]
    (hG : ∀ a, Continuous fun x => G.payoff x a) (h : G.IsReplicatorSolution x)
    (hp : ∀ a, 0 < p.weights a → 0 < (x 0).weights a) {δ : ℝ} (hδ : 0 < δ)
    (hpδ : ∀ y : StdSimplex ℝ A, (∀ a, |y.weights a - p.weights a| < δ) →
      G.groupPayoff y y ≤ G.groupPayoff p y)
    (h₀ : relEntropy p (x 0) < δ ^ 2 / 4) {t : ℝ} (ht : 0 ≤ t) (a : A) :
    |(x t).weights a - p.weights a| < δ := by
  have hpos (t : ℝ) (ht : 0 ≤ t) (a : A) (ha : 0 < p.weights a) : 0 < (x t).weights a :=
    h.weights_pos hG (hp a ha) ht
  have hnear (s : ℝ) (hs : 0 ≤ s) (hlt : relEntropy p (x s) < δ ^ 2 / 4) (a : A) :
      |(x s).weights a - p.weights a| < δ := by
    rw [abs_sub_comm]
    exact abs_lt_of_sq_lt_sq (by linarith [sq_weights_sub_le_relEntropy (hpos s hs) a]) hδ.le
  -- Compare the relative entropy with a line of small positive slope.
  let c := (δ ^ 2 / 4 - relEntropy p (x 0)) / (2 * (t + 1))
  have hc : 0 < c := div_pos (sub_pos.mpr h₀) (by positivity)
  have hct : c * (2 * (t + 1)) = δ ^ 2 / 4 - relEntropy p (x 0) :=
    div_mul_cancel₀ _ (by positivity)
  have hline (s : ℝ) (hs : s ≤ t) : relEntropy p (x 0) + c * s < δ ^ 2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le, mul_nonneg hc.le ht]
  have hB (s : ℝ) : HasDerivAt (fun s => relEntropy p (x 0) + c * s) c s := by
    simpa using ((hasDerivAt_id s).const_mul c).const_add (relEntropy p (x 0))
  have hle := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
    (f := fun s => relEntropy p (x s))
    (f' := fun s => G.groupPayoff (x s) (x s) - G.groupPayoff p (x s))
    (fun s hs => (h.hasDerivWithinAt_relEntropy hs.1 (hpos s hs.1)).continuousWithinAt.mono
      Icc_subset_Ici_self)
    (fun s hs => (h.hasDerivWithinAt_relEntropy hs.1 (hpos s hs.1)).mono (Ici_subset_Ici.mpr hs.1))
    (B := fun s => relEntropy p (x 0) + c * s) (B' := fun _ => c) (by simp) hB
    fun s hs heq => (sub_nonpos.mpr (hpδ _ (hnear s hs.1
      (heq.trans_lt (hline s hs.2.le))))).trans_lt hc
  exact hnear t ht ((hle ⟨ht, le_rfl⟩).trans_lt (hline t le_rfl)) a

variable [Finite A]

/-- A globally evolutionarily stable state `p` attracts every path of the replicator dynamics that
uses all actions of `p` at time `0`.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.5.1. -/
theorem IsGloballyEvolutionarilyStable.tendsto (hp : G.IsGloballyEvolutionarilyStable p)
    (hG : ∀ a, Continuous fun x => G.payoff x a) (h : G.IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < p.weights a → 0 < (x 0).weights a) : Tendsto x atTop (𝓝 p) :=
  tendsto_of_forall_mem hG h h₀ isClosed_univ (fun _ _ => mem_univ _) fun y _ => hp y

/-- In a strictly contractive game with continuous payoffs, all paths of the replicator dynamics
that use every action at time `0` converge to the same Nash equilibrium.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.5.1. There, it is enough that the actions of the equilibrium are in use, see
`IsGloballyEvolutionarilyStable.tendsto`. -/
theorem IsStrictlyContractive.exists_forall_tendsto [Nonempty A] (h : G.IsStrictlyContractive)
    (hG : ∀ a, Continuous fun x => G.payoff x a) :
    ∃ p, G.IsNashEquilibrium p ∧ ∀ x, G.IsReplicatorSolution x → (∀ a, 0 < (x 0).weights a) →
      Tendsto x atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := h.isContractive.exists_isNashEquilibrium hG
  exact ⟨p, hp, fun x hx hx₀ => (h.isGloballyEvolutionarilyStable hp).tendsto hG hx
    fun a _ => hx₀ a⟩

/-- Paths of the replicator dynamics that start close to an evolutionarily stable state stay close
to it.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.5.1. -/
theorem IsEvolutionarilyStable.eventually_forall_mem (hp : G.IsEvolutionarilyStable p)
    (hG : ∀ a, Continuous fun x => G.payoff x a) {U : Set (StdSimplex ℝ A)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 p, ∀ x, G.IsReplicatorSolution x → x 0 = y → ∀ t, 0 ≤ t → x t ∈ U := by
  let := Fintype.ofFinite A
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff] at hp
  obtain ⟨δ, hδ, hsub⟩ := (nhds_basis_weights p).eventually_iff.mp (hp.and hU)
  have hev : ∀ᶠ y in 𝓝 p, relEntropy p y < δ ^ 2 / 4 :=
    (continuousAt_relEntropy fun _ => id).eventually_lt continuousAt_const
      (by rw [relEntropy_self]; positivity)
  filter_upwards [hev, eventually_forall_weights_pos p] with y hy hpos x h hx t ht
  subst hx
  refine (hsub (h.abs_weights_sub_lt_of_relEntropy_lt hG hpos hδ (fun y hy => ?_) hy
    ht)).2
  by_cases hyp : y = p
  · rw [hyp]
  · exact ((hsub hy).1 hyp).le

/-- An evolutionarily stable state attracts all paths of the replicator dynamics that start close to
it. Together with `eventually_forall_mem`, this says that it is asymptotically stable.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.5.1. -/
theorem IsEvolutionarilyStable.eventually_tendsto (hp : G.IsEvolutionarilyStable p)
    (hG : ∀ a, Continuous fun x => G.payoff x a) :
    ∀ᶠ y in 𝓝 p, ∀ x, G.IsReplicatorSolution x → x 0 = y → Tendsto x atTop (𝓝 p) := by
  have hp' := hp
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff] at hp'
  obtain ⟨δ, hδ, hsub⟩ := (nhds_basis_weights p).eventually_iff.mp hp'
  let S : Set (StdSimplex ℝ A) := {y | ∀ a, |y.weights a - p.weights a| ≤ δ / 2}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le
      ((StdSimplex.continuous_weights_apply ℝ a).sub continuous_const).abs continuous_const
  have hSp : S ∈ 𝓝 p := (nhds_basis_weights p).mem_iff.mpr
    ⟨δ / 2, half_pos hδ, fun y hy a => (hy a).le⟩
  filter_upwards [hp.eventually_forall_mem hG hSp, eventually_forall_weights_pos p]
    with y hy hpos x h hx
  subst hx
  exact tendsto_of_forall_mem hG h hpos hS (hy x h rfl) fun y hy =>
    hsub fun a => (hy a).trans_lt (half_lt_self hδ)

/-- Let payoffs be Lipschitz. If paths of the replicator dynamics that start close to `p` stay close
to `p`, then `p` is a Nash equilibrium.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.5.1.3, for all imitative dynamics. -/
theorem IsLipschitz.isNashEquilibrium_of_forall_mem {A : Type*} [Fintype A] {G : PopulationGame A}
    {K : ℝ} (hK : G.IsLipschitz K) {p : StdSimplex ℝ A}
    (h : ∀ U ∈ 𝓝 p, ∀ᶠ y in 𝓝 p, ∀ x, G.IsReplicatorSolution x → x 0 = y →
      ∀ t, 0 ≤ t → x t ∈ U) : G.IsNashEquilibrium p := by
  rw [isNashEquilibrium_iff_forall_payoff_le]
  by_contra! hne
  obtain ⟨a, ha⟩ := hne
  obtain ⟨c, hc₀, hc⟩ := exists_between (sub_pos.mpr ha)
  -- Close to `p`, the action `a` earns more than the average payoff plus `c`.
  have hU : {y | c < G.payoff y a - G.groupPayoff y y} ∈ 𝓝 p :=
    (continuous_payoff_sub_groupPayoff hK.continuous_payoff a).continuousAt.eventually_const_lt hc
  -- Some state close to `p` uses `a`, and a path starts there.
  obtain ⟨s, hs, hs₀⟩ := (((tendsto_mix p (.single a)).eventually (h _ hU)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨x, hx, hx₀⟩ := hK.exists_isReplicatorSolution (mix p (.single a) s)
  have hpos : 0 < (x 0).weights a := by
    rw [hx₀, weights_mix p _ ⟨hs₀.1.le, hs₀.2.le⟩]
    have h₁ := mul_nonneg (sub_nonneg.mpr hs₀.2.le) (p.weights_nonneg a)
    simpa using add_pos_of_nonneg_of_pos h₁ hs₀.1
  obtain ⟨t, ht, hlt⟩ := hx.exists_payoff_sub_lt hpos hc₀
  exact absurd (hs x hx hx₀ t ht) (not_lt.mpr hlt.le)

end

end GameTheoryLib.PopulationGame
