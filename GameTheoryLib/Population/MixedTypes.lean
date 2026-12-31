module

public import GameTheoryLib.Population.Convergence

import GameTheoryLib.MathlibExtras.Mixture
import GameTheoryLib.MathlibExtras.RelativeEntropy
import GameTheoryLib.MathlibExtras.SimplexTopology
import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.Population.Existence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Populations of agents with mixed strategies

Two agents meet at random. There are finitely many *types*, and all agents of the type `i` use the
mixed strategy `r i`. The shares of the types follow the replicator dynamics. We only observe how
often each action is used in the whole population. This is the *mean strategy*.

Let `p` be a state that resists all mutants. For all types, if the mean strategy is close to `p` at
the start, then it stays close to `p` (`ResistsMutants.eventually_forall_mean_mem`) and converges to
`p`. The shares of the types also converge (`ResistsMutants.eventually_exists_tendsto`). Conversely,
if this holds for all sets of two types, then `p` resists all mutants
(`resistsMutants_iff_forall_attracts`).

So this is a dynamic description of evolutionary stability. If agents only use pure actions, then
there is no such description, see `GameTheoryLib.Examples.Population.StableWithoutBarrier`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §5.1, Result 10. There is no proof in the text.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A I : Type*} {u : A → A → ℝ} {p : StdSimplex ℝ A} {r : I → StdSimplex ℝ A}

/-- The game between the types. All agents of the type `i` use the mixed strategy `r i`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equations (19) and
(20). -/
@[expose] noncomputable def mixedTypes (u : A → A → ℝ) (r : I → StdSimplex ℝ A) :
    PopulationGame I :=
  matching fun i j => (matching u).groupPayoff (r i) (r j)

/-- A type earns the payoff of its strategy against the mean strategy. -/
theorem payoff_mixedTypes (x : StdSimplex ℝ I) (i : I) :
    (mixedTypes u r).payoff x i = (matching u).groupPayoff (r i) (x.iConvexComb r) := by
  change (x.iConvexComb fun j => (r i).iConvexComb fun a => (r j).iConvexComb (u a)) =
    (r i).iConvexComb fun a => (x.iConvexComb r).iConvexComb (u a)
  rw [iConvexComb_comm]
  exact congrArg _ (funext fun a => iConvexComb_assoc x r (u a))

/-- A group of types earns the payoff of its mean strategy. -/
theorem groupPayoff_mixedTypes (y x : StdSimplex ℝ I) :
    (mixedTypes u r).groupPayoff y x =
      (matching u).groupPayoff (y.iConvexComb r) (x.iConvexComb r) := by
  change y.iConvexComb ((mixedTypes u r).payoff x) = _
  rw [show (mixedTypes u r).payoff x = _ from funext (payoff_mixedTypes x)]
  exact iConvexComb_assoc y r ((matching u).payoff (x.iConvexComb r))

variable [Finite A] [Finite I]

/-- The mean strategy depends continuously on the shares of the types. -/
theorem continuous_iConvexComb_types (r : I → StdSimplex ℝ A) :
    Continuous fun x : StdSimplex ℝ I => x.iConvexComb r := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite I
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous_iff.2
    (continuous_pi fun a => ?_)
  refine Continuous.congr (f := fun x : StdSimplex ℝ I => ∑ i, x.weights i * (r i).weights a)
    (continuous_finsetSum _ fun i _ =>
      (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const) fun x => ?_
  exact ((weights_iConvexComb_apply x r a).trans (iConvexComb_eq_univ_sum x _)).symm

omit [Finite A] in
private theorem continuous_payoff_mixedTypes (i : I) :
    Continuous fun x => (mixedTypes u r).payoff x i := by
  have := Fintype.ofFinite I
  exact continuous_payoff_matching _ i

/-- If the mean strategy is close to `p`, then the state is close to a state with the mean strategy
`p` that only uses the same types. -/
private theorem eventually_exists_relEntropy_lt [Fintype I] (r : I → StdSimplex ℝ A)
    (p : StdSimplex ℝ A) {e : ℝ} (he : 0 < e) :
    ∀ᶠ q in 𝓝 p, ∀ x : StdSimplex ℝ I, x.iConvexComb r = q → ∃ z : StdSimplex ℝ I,
      z.iConvexComb r = p ∧ (∀ i, 0 < z.weights i → 0 < x.weights i) ∧ relEntropy z x < e := by
  have := Fintype.ofFinite A
  have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).t2Space
  let N : Set (StdSimplex ℝ I) := {x | ∃ z : StdSimplex ℝ I,
    z.iConvexComb r = p ∧ (∀ i, 0 < z.weights i → 0 < x.weights i) ∧ relEntropy z x < e}
  -- Each state with the mean strategy `p` is in the interior of `N`.
  have hN {z : StdSimplex ℝ I} (hz : z.iConvexComb r = p) : N ∈ 𝓝 z := by
    have h₁ : ∀ᶠ x in 𝓝 z, relEntropy z x < e :=
      (continuousAt_relEntropy fun _ => id).eventually_lt continuousAt_const
        (by rwa [relEntropy_self])
    filter_upwards [h₁, eventually_forall_weights_pos z] with x hx hpos
    exact ⟨z, hz, hpos, hx⟩
  have hfar : ∀ᶠ q in 𝓝 p, ∀ x ∈ (interior N)ᶜ, x.iConvexComb r ≠ q := by
    refine isOpen_interior.isClosed_compl.isCompact.eventually_forall_of_forall_eventually
      fun x hx => ?_
    have hopen : IsOpen {s : StdSimplex ℝ A × StdSimplex ℝ I | s.2.iConvexComb r ≠ s.1} :=
      isOpen_ne_fun ((continuous_iConvexComb_types r).comp continuous_snd) continuous_fst
    exact hopen.mem_nhds fun h => hx (mem_interior_iff_mem_nhds.2 (hN h))
  filter_upwards [hfar] with q hq x hx
  exact interior_subset (not_notMem.1 fun h => hq x h hx)

/-- States that are close have mean strategies that are close. The bound does not depend on the
state. -/
private theorem exists_forall_mean_mem (r : I → StdSimplex ℝ A) {U : Set (StdSimplex ℝ A)}
    (hU : U ∈ 𝓝 p) : ∃ δ > 0, ∀ z x : StdSimplex ℝ I, z.iConvexComb r = p →
      (∀ i, |x.weights i - z.weights i| < δ) → x.iConvexComb r ∈ U := by
  have := Fintype.ofFinite I
  obtain ⟨η, hη, hsub⟩ := (nhds_basis_weights p).mem_iff.1 hU
  refine ⟨η / (Fintype.card I + 1), by positivity, fun z x hz hx => hsub fun a => ?_⟩
  rw [← hz, weights_iConvexComb_apply, weights_iConvexComb_apply, iConvexComb_eq_univ_sum,
    iConvexComb_eq_univ_sum, ← Finset.sum_sub_distrib]
  calc |∑ i, (x.weights i * (r i).weights a - z.weights i * (r i).weights a)|
      ≤ ∑ i, |x.weights i * (r i).weights a - z.weights i * (r i).weights a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, η / (Fintype.card I + 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg ((r i).weights_nonneg a)]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((r i).weights_apply_le_one a)).trans (hx i).le
    _ = η * (Fintype.card I / (Fintype.card I + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ < η := mul_lt_of_lt_one_right hη ((div_lt_one (by positivity)).2 (lt_add_one _))

private theorem ResistsMutants.eventually_groupPayoff (hp : (matching u).ResistsMutants p) :
    ∀ᶠ q in 𝓝 p, (matching u).groupPayoff q q ≤ (matching u).groupPayoff p q ∧
      ((matching u).groupPayoff q q = (matching u).groupPayoff p q → q = p) := by
  have h := isEvolutionarilyStable_matching_iff.2 hp
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff] at h
  filter_upwards [h] with q hq
  by_cases hqp : q = p
  · exact ⟨by rw [hqp], fun _ => hqp⟩
  · exact ⟨(hq hqp).le, fun heq => absurd heq (hq hqp).ne⟩

/-- **The mean strategy stays close to a stable state.** Let `p` resist all mutants, and let agents
of finitely many types use mixed strategies. If the mean strategy is close to `p` at the start, then
it stays close to `p` under the replicator dynamics.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 10. -/
theorem ResistsMutants.eventually_forall_mean_mem (hp : (matching u).ResistsMutants p)
    (r : I → StdSimplex ℝ A) {U : Set (StdSimplex ℝ A)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, ∀ x, (mixedTypes u r).IsReplicatorSolution x → (x 0).iConvexComb r = q →
      ∀ t, 0 ≤ t → (x t).iConvexComb r ∈ U := by
  have := Fintype.ofFinite I
  obtain ⟨δ, hδ, hsub⟩ := exists_forall_mean_mem r (inter_mem hU hp.eventually_groupPayoff)
  filter_upwards [eventually_exists_relEntropy_lt r p (show 0 < δ ^ 2 / 4 by positivity)]
    with q hq x hx hxq t ht
  obtain ⟨z, hz, hpos, hent⟩ := hq (x 0) hxq
  refine (hsub z (x t) hz (hx.abs_weights_sub_lt_of_relEntropy_lt continuous_payoff_mixedTypes hpos
    hδ (fun y hy => ?_) hent ht)).1
  rw [groupPayoff_mixedTypes, groupPayoff_mixedTypes, hz]
  exact (hsub z y hz hy).2.1

/-- **The mean strategy converges to a stable state.** Let `p` resist all mutants, and let agents of
finitely many types use mixed strategies. If the mean strategy is close to `p` at the start, then
the shares of the types converge, and the mean strategy of the limit is `p`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 10, for the
convergence of the mean strategy. -/
theorem ResistsMutants.eventually_exists_tendsto (hp : (matching u).ResistsMutants p)
    (r : I → StdSimplex ℝ A) :
    ∀ᶠ q in 𝓝 p, ∀ x, (mixedTypes u r).IsReplicatorSolution x → (x 0).iConvexComb r = q →
      ∃ z, z.iConvexComb r = p ∧ Tendsto x atTop (𝓝 z) := by
  have := Fintype.ofFinite I
  obtain ⟨δ, hδ, hsub⟩ := (nhds_basis_weights p).mem_iff.1 hp.eventually_groupPayoff
  let S : Set (StdSimplex ℝ A) := {y | ∀ a, |y.weights a - p.weights a| ≤ δ / 2}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le
      ((StdSimplex.continuous_weights_apply ℝ a).sub continuous_const).abs continuous_const
  have hSp : S ∈ 𝓝 p := (nhds_basis_weights p).mem_iff.mpr
    ⟨δ / 2, half_pos hδ, fun y hy a => (hy a).le⟩
  have hSW {y : StdSimplex ℝ A} (hy : y ∈ S) := hsub fun a => (hy a).trans_lt (half_lt_self hδ)
  filter_upwards [hp.eventually_forall_mean_mem r hSp,
    eventually_exists_relEntropy_lt r p one_pos] with q hq hq' x hx hxq
  obtain ⟨z₀, hz₀, hpos, -⟩ := hq' (x 0) hxq
  exact hx.exists_tendsto_of_forall_mem continuous_payoff_mixedTypes
    (Z := {z | z.iConvexComb r = p}) (S := (fun x => x.iConvexComb r) ⁻¹' S) hz₀ hpos
    (hS.preimage (continuous_iConvexComb_types r)) (hq x hx hxq)
    (fun z hz y hy => by
      rw [groupPayoff_mixedTypes, groupPayoff_mixedTypes, show z.iConvexComb r = p from hz]
      exact (hSW hy).1)
    fun y hy heq => by
      rw [groupPayoff_mixedTypes, groupPayoff_mixedTypes, hz₀] at heq
      exact (hSW hy).2 heq

/-- If the agents use `p` or another strategy `q`, and `p` attracts the mean strategies close to it,
then `q` cannot enter the population. -/
private theorem resistsMutants_of_attracts
    (h : ∀ q, ∀ᶠ m in 𝓝 p, ∀ x, (mixedTypes u ![p, q]).IsReplicatorSolution x →
      (x 0).iConvexComb ![p, q] = m → Tendsto (fun t => (x t).iConvexComb ![p, q]) atTop (𝓝 p)) :
    (matching u).ResistsMutants p := by
  have := Fintype.ofFinite A
  -- If a strategy `q` can enter, then its share does not fall as long as it is small.
  have key (q : StdSimplex ℝ A) (hqp : q ≠ p) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hin : ∀ ε, 0 ≤ ε → ε < ε₀ →
      0 ≤ (1 - ε) * ((matching u).groupPayoff q p - (matching u).groupPayoff p p) +
        ε * ((matching u).groupPayoff q q - (matching u).groupPayoff p q)) : False := by
    obtain ⟨a, ha⟩ : ∃ a, q.weights a - p.weights a ≠ 0 := by
      by_contra! hall
      exact hqp (StdSimplex.weights_inj.1 (Finsupp.ext fun a => sub_eq_zero.1 (hall a)))
    have htotal (x : StdSimplex ℝ (Fin 2)) : x.weights 0 = 1 - x.weights 1 := by
      have := x.total_of_fintype
      rw [Fin.sum_univ_two] at this
      linarith
    have hmean (x : StdSimplex ℝ (Fin 2)) : (x.iConvexComb ![p, q]).weights a =
        p.weights a + x.weights 1 * (q.weights a - p.weights a) := by
      rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Fin.sum_univ_two, htotal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    -- Start close to `p` with a positive share of `q`.
    have hcont := (continuous_iConvexComb_types ![p, q]).tendsto (.single 0)
    rw [iConvexComb_single] at hcont
    obtain ⟨s, hs, hs₀, hs₁⟩ := (((hcont.comp (tendsto_mix (.single 0) (.single 1))).eventually
      (h q)).and (Ioo_mem_nhdsGT one_pos)).exists
    obtain ⟨K, hK⟩ := (Set.finite_range fun t : Fin 2 × Fin 2 =>
      |(matching u).groupPayoff (![p, q] t.1) (![p, q] t.2)|).bddAbove
    obtain ⟨x, hx, hx₀⟩ := (isLipschitz_matching (u := fun i j =>
      (matching u).groupPayoff (![p, q] i) (![p, q] j)) fun i j =>
        hK ⟨(i, j), rfl⟩).exists_isReplicatorSolution (mix (.single 0) (.single 1) s)
    change (mixedTypes u ![p, q]).IsReplicatorSolution x at hx
    have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < (x t).weights 1 := by
      refine hx.weights_pos continuous_payoff_mixedTypes ?_ ht
      rw [hx₀, weights_mix _ _ ⟨hs₀.le, hs₁.le⟩]
      simpa using hs₀
    -- The mean strategy converges to `p`, so the share of `q` goes to zero.
    have hlim : Tendsto (fun t => (x t).weights 1) atTop (𝓝 0) := by
      have h₁ := ((StdSimplex.continuous_weights_apply ℝ a).tendsto p).comp
        (hs x hx (congrArg (fun y => iConvexComb y ![p, q]) hx₀))
      have h₂ := (h₁.sub_const (p.weights a)).div_const (q.weights a - p.weights a)
      rw [sub_self, zero_div] at h₂
      refine h₂.congr fun t => ?_
      simp only [Function.comp_apply, hmean, add_sub_cancel_left]
      exact mul_div_cancel_right₀ _ ha
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε₀)
    have hT₀ : 0 ≤ max T 0 := le_max_right _ _
    have hmono : MonotoneOn (fun t => (x t).weights 1) (Ici (max T 0)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        ((hx.continuousOn_weights 1).mono (Ici_subset_Ici.2 hT₀))
        (fun t ht => (hx t (hT₀.trans (interior_subset ht)) 1).mono
          (interior_subset.trans (Ici_subset_Ici.2 hT₀))) fun t ht => ?_
      have ht₁ : max T 0 ≤ t := interior_subset ht
      have hw := (x t).weights_nonneg 1
      have h₁ := hin _ hw (hT t ((le_max_left _ _).trans ht₁))
      refine mul_nonneg hw ?_
      have h₂ : (mixedTypes u ![p, q]).payoff (x t) 1 -
          (mixedTypes u ![p, q]).groupPayoff (x t) (x t) = (1 - (x t).weights 1) *
            ((1 - (x t).weights 1) * ((matching u).groupPayoff q p - (matching u).groupPayoff p p) +
              (x t).weights 1 * ((matching u).groupPayoff q q - (matching u).groupPayoff p q)) := by
        rw [groupPayoff_eq_sum (mixedTypes u ![p, q])]
        simp only [mixedTypes,
          show ∀ (w : Fin 2 → Fin 2 → ℝ) i, (matching w).payoff (x t) i =
            ∑ j, (x t).weights j * w i j from fun w i => iConvexComb_eq_univ_sum _ _,
          Fin.sum_univ_two, htotal, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h₂]
      exact mul_nonneg (sub_nonneg.2 ((x t).weights_apply_le_one 1)) h₁
    refine (hpos _ hT₀).not_ge (ge_of_tendsto hlim ?_)
    filter_upwards [eventually_ge_atTop (max T 0)] with t ht
    exact hmono self_mem_Ici ht ht
  have hN : (matching u).IsNashEquilibrium p := by
    intro q
    by_contra! hlt
    refine key q (fun hqp => by rw [hqp] at hlt; exact hlt.false) (ε₀ :=
      ((matching u).groupPayoff q p - (matching u).groupPayoff p p) /
        (((matching u).groupPayoff q p - (matching u).groupPayoff p p) +
          |(matching u).groupPayoff q q - (matching u).groupPayoff p q| + 1)) ?_ fun ε hε hlt' => ?_
    · have := sub_pos.2 hlt
      positivity
    · have hα := sub_pos.2 hlt
      have hβ := neg_abs_le ((matching u).groupPayoff q q - (matching u).groupPayoff p q)
      rw [lt_div_iff₀ (by positivity)] at hlt'
      have h₁ := mul_le_mul_of_nonneg_left hβ hε
      linarith
  refine resistsMutants_matching_iff.2 ⟨hN, fun q hqp hq => ?_⟩
  by_contra! hge
  refine key q hqp one_pos fun ε hε _ => ?_
  rw [hq, sub_self, mul_zero, zero_add]
  exact mul_nonneg hε (sub_nonneg.2 hge)

/-- **Evolutionary stability means attraction for all sets of types.** A state resists all mutants
if and only if the following holds for all finite sets of types. If the mean strategy is close to
the state at the start, then it converges to the state under the replicator dynamics.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 10. There,
the state is a mixture of the types. -/
theorem resistsMutants_iff_forall_attracts :
    (matching u).ResistsMutants p ↔ ∀ (n : ℕ) (r : Fin n → StdSimplex ℝ A),
      (∃ z : StdSimplex ℝ (Fin n), z.iConvexComb r = p) →
      ∀ᶠ m in 𝓝 p, ∀ x, (mixedTypes u r).IsReplicatorSolution x → (x 0).iConvexComb r = m →
        Tendsto (fun t => (x t).iConvexComb r) atTop (𝓝 p) := by
  refine ⟨fun h n r _ => ?_, fun h => resistsMutants_of_attracts fun q =>
    h 2 ![p, q] ⟨.single 0, iConvexComb_single 0 _⟩⟩
  filter_upwards [h.eventually_exists_tendsto r] with m hm x hx hxm
  obtain ⟨z, hz, hlim⟩ := hm x hx hxm
  have h₁ := ((continuous_iConvexComb_types r).tendsto z).comp hlim
  rwa [hz] at h₁

end

end GameTheoryLib.PopulationGame
