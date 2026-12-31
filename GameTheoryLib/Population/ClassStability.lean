module

public import GameTheoryLib.MathlibExtras.Mixture
public import GameTheoryLib.Population.ClassReplicator

import GameTheoryLib.MathlibExtras.GrowthRate
import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable states with several classes

The agents of a large population belong to different classes, and each class has a positive weight.
A state is evolutionarily stable if it has a positive advantage in all other states close to it.
Then every small group of mutants from all classes does worse in total (`resistsMutants`), and the
state is an equilibrium (`ResistsMutants.isNashEquilibrium`).

For continuous payoffs, an evolutionarily stable state is asymptotically stable for the replicator
dynamics: paths that start nearby stay nearby and converge to it. If the advantage is positive in
all other states, then all paths that use its actions converge to it. Conversely, if paths that
start close to a state stay close to it, then it is an equilibrium
(`isNashEquilibrium_of_forall_mem`).

If all agents of a class use the same action, and all other actions are strictly worse for them,
then the state is evolutionarily stable for all weights
(`IsStrictEquilibrium.isEvolutionarilyStable`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Definition
135, where all weights are one. The proofs follow the case of one class in Sandholm, *Population
Games and Deterministic Evolutionary Dynamics* (2015), Section 13.7.5.1.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {Θ : Type*} [Fintype Θ] {A : Θ → Type*} {G : ClassGame Θ A} {w : Θ → ℝ}
  {p x : ∀ θ, StdSimplex ℝ (A θ)}

/-- In each other state close to `p`, the state `p` has a positive advantage. The class `θ` has the
weight `w θ`. -/
@[expose] def IsEvolutionarilyStable (G : ClassGame Θ A) (w : Θ → ℝ)
    (p : ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  ∀ᶠ y in 𝓝[≠] p, 0 < G.advantage w p y

/-- In each other state, the state `p` has a positive advantage. The class `θ` has the weight
`w θ`. -/
@[expose] def IsGloballyEvolutionarilyStable (G : ClassGame Θ A) (w : Θ → ℝ)
    (p : ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  ∀ y, y ≠ p → 0 < G.advantage w p y

/-- Groups of mutants enter all classes, with the same share `ε` in each class. If this share is
small enough, then in total, the mutants earn less than the others. The bound can depend on the
choices of the mutants.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Definition
135, where all weights are one. -/
@[expose] def ResistsMutants (G : ClassGame Θ A) (w : Θ → ℝ) (p : ∀ θ, StdSimplex ℝ (A θ)) :
    Prop :=
  ∀ y, y ≠ p → ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀,
    ∑ θ, w θ * (y θ).iConvexComb (G.payoff (fun ψ => mix (p ψ) (y ψ) ε) θ) <
      ∑ θ, w θ * (p θ).iConvexComb (G.payoff (fun ψ => mix (p ψ) (y ψ) ε) θ)

/-- All agents of a class use the same action, and all other actions are strictly worse for this
class. -/
@[expose] def IsStrictEquilibrium (G : ClassGame Θ A) (a : ∀ θ, A θ) : Prop :=
  ∀ θ b, b ≠ a θ →
    G.payoff (fun ψ => .single (a ψ)) θ b < G.payoff (fun ψ => .single (a ψ)) θ (a θ)

/-- A state that is stable against all states is stable against the states close to it. -/
theorem IsGloballyEvolutionarilyStable.isEvolutionarilyStable
    (h : G.IsGloballyEvolutionarilyStable w p) : G.IsEvolutionarilyStable w p :=
  eventually_nhdsWithin_of_forall h

/-- A state that is stable for all other states is the only equilibrium. -/
theorem IsGloballyEvolutionarilyStable.eq_of_isNashEquilibrium
    (h : G.IsGloballyEvolutionarilyStable w p) (hw : ∀ θ, 0 < w θ) {y : ∀ θ, StdSimplex ℝ (A θ)}
    (hy : G.IsNashEquilibrium y) : y = p := by
  by_contra hne
  exact (h y hne).not_ge ((isNashEquilibrium_iff_advantage_le hw).1 hy p)

/-- The advantage in a mixed state is the share of the mutants times the loss of the mutants. -/
theorem advantage_mix (y : ∀ θ, StdSimplex ℝ (A θ)) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    G.advantage w p (fun ψ => mix (p ψ) (y ψ) ε) =
      ε * (∑ θ, w θ * (p θ).iConvexComb (G.payoff (fun ψ => mix (p ψ) (y ψ) ε) θ) -
        ∑ θ, w θ * (y θ).iConvexComb (G.payoff (fun ψ => mix (p ψ) (y ψ) ε) θ)) := by
  rw [advantage, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [iConvexComb_mix (p θ) (y θ) hε]
  ring

omit [Fintype Θ] in
private theorem mix_ne {y : ∀ θ, StdSimplex ℝ (A θ)} (hy : y ≠ p) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : (fun ψ => mix (p ψ) (y ψ) ε) ≠ p := by
  refine fun heq => hy (funext fun θ => StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_))
  have h₁ := weights_mix (p θ) (y θ) (Ioc_subset_Icc_self hε) a
  rw [congrFun heq θ] at h₁
  have h₂ : ε * ((y θ).weights a - (p θ).weights a) = 0 := by linarith
  linarith [(mul_eq_zero.1 h₂).resolve_left hε.1.ne']

private theorem eq_single_of_forall {α : Type*} [Finite α] {q : StdSimplex ℝ α} {a : α}
    (h : ∀ b, b ≠ a → q.weights b = 0) : q = .single a := by
  classical
  have := Fintype.ofFinite α
  have h₁ := q.total_of_fintype
  rw [Finset.sum_eq_single a (fun b _ hb => h b hb) fun h => absurd (Finset.mem_univ a) h] at h₁
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun b => ?_)
  by_cases hb : b = a
  · rw [hb, h₁, StdSimplex.weights_single, Finsupp.single_eq_same]
  · rw [h b hb, StdSimplex.weights_single, Finsupp.single_eq_of_ne hb]

/-- A state that is stable against all states resists mutants of any share below one. -/
theorem IsGloballyEvolutionarilyStable.sum_lt_sum (h : G.IsGloballyEvolutionarilyStable w p)
    {y : ∀ θ, StdSimplex ℝ (A θ)} (hy : y ≠ p) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∑ θ, w θ * (y θ).iConvexComb (G.payoff (fun ψ => mix (p ψ) (y ψ) ε) θ) <
      ∑ θ, w θ * (p θ).iConvexComb (G.payoff (fun ψ => mix (p ψ) (y ψ) ε) θ) := by
  have h₁ := h _ (mix_ne hy hε)
  rw [advantage_mix y (Ioc_subset_Icc_self hε)] at h₁
  exact sub_pos.1 ((mul_pos_iff_of_pos_left hε.1).1 h₁)

section Topology

variable [∀ θ, Finite (A θ)]

omit [Fintype Θ] in
private theorem nhds_basis_class [Finite Θ] (p : ∀ θ, StdSimplex ℝ (A θ)) :
    (𝓝 p).HasBasis (fun δ : ℝ => 0 < δ)
      fun δ => {y | ∀ θ a, |(y θ).weights a - (p θ).weights a| < δ} := by
  have := Fintype.ofFinite Θ
  have := fun θ => Fintype.ofFinite (A θ)
  have hind : Topology.IsInducing fun (y : ∀ θ, StdSimplex ℝ (A θ)) θ => ⇑(y θ).weights :=
    .piMap fun θ => (StdSimplex.isEmbedding_toFun_comp_weights ℝ (A θ)).isInducing
  rw [hind.nhds_eq_comap]
  refine (Metric.nhds_basis_ball.comap _).congr (fun _ => Iff.rfl) fun δ hδ => ?_
  ext y
  simp [dist_pi_lt_iff hδ, Real.dist_eq]

omit [Fintype Θ] [∀ θ, Finite (A θ)] in
private theorem tendsto_mix_class (p y : ∀ θ, StdSimplex ℝ (A θ)) :
    Tendsto (fun ε ψ => mix (p ψ) (y ψ) ε) (𝓝[>] 0) (𝓝 p) :=
  tendsto_pi_nhds.2 fun ψ => tendsto_mix (p ψ) (y ψ)

omit [∀ θ, Finite (A θ)] in
/-- **Stable states resist mutants.** The converse is wrong already for one class, see
`GameTheoryLib.Examples.NoCommonBarrier`. -/
theorem IsEvolutionarilyStable.resistsMutants (h : G.IsEvolutionarilyStable w p) :
    G.ResistsMutants w p := by
  intro y hy
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff] at h
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one (α := ℝ))).1
    ((tendsto_mix_class p y).eventually h)
  refine ⟨min u 1, ⟨lt_min hu one_pos, min_le_right _ _⟩, fun ε hε => ?_⟩
  have hε₁ : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, (hε.2.trans_le (min_le_right _ _)).le⟩
  have h₁ := hsub ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ (mix_ne hy hε₁)
  rw [advantage_mix y (Ioc_subset_Icc_self hε₁)] at h₁
  exact sub_pos.1 ((mul_pos_iff_of_pos_left hε.1).1 h₁)

/-- **A state that resists mutants is an equilibrium**, if the payoffs are continuous and each class
has a positive weight. -/
theorem ResistsMutants.isNashEquilibrium (h : G.ResistsMutants w p)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 < w θ) :
    G.IsNashEquilibrium p := by
  rw [isNashEquilibrium_iff_sum_le hw]
  intro y
  by_cases hy : y = p
  · rw [hy]
  obtain ⟨ε₀, hε₀, hlt⟩ := h y hy
  have hlim (q : ∀ θ, StdSimplex ℝ (A θ)) : Tendsto
      (fun ε => ∑ θ, w θ * (q θ).iConvexComb (G.payoff (fun ψ => mix (p ψ) (y ψ) ε) θ)) (𝓝[>] 0)
      (𝓝 (∑ θ, w θ * (q θ).iConvexComb (G.payoff p θ))) :=
    tendsto_finsetSum _ fun θ _ => (((continuous_iConvexComb_payoff hG θ (q θ)).tendsto p).comp
      (tendsto_mix_class p y)).const_mul (w θ)
  exact le_of_tendsto_of_tendsto (hlim y) (hlim p)
    (mem_of_superset (Ioo_mem_nhdsGT hε₀.1) fun ε hε => (hlt ε hε).le)

omit [∀ θ, Finite (A θ)] in
/-- If in each class, the action `a θ` is strictly better than all others, then a different state
earns less in total. -/
private theorem sum_strict_pos [∀ θ, Finite (A θ)] (hw : ∀ θ, 0 < w θ) {F : ∀ θ, A θ → ℝ}
    {a : ∀ θ, A θ} (hF : ∀ θ b, b ≠ a θ → F θ b < F θ (a θ)) {y : ∀ θ, StdSimplex ℝ (A θ)}
    (hne : y ≠ fun θ => .single (a θ)) :
    0 < ∑ θ, w θ * ((StdSimplex.single (a θ) : StdSimplex ℝ (A θ)).iConvexComb (F θ) -
      (y θ).iConvexComb (F θ)) := by
  have := fun θ => Fintype.ofFinite (A θ)
  have hterm (θ : Θ) : (StdSimplex.single (a θ) : StdSimplex ℝ (A θ)).iConvexComb (F θ) -
      (y θ).iConvexComb (F θ) = ∑ b, (y θ).weights b * (F θ (a θ) - F θ b) := by
    rw [iConvexComb_single, iConvexComb_eq_univ_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype,
      one_mul]
  have hnonneg (θ : Θ) (b : A θ) : 0 ≤ (y θ).weights b * (F θ (a θ) - F θ b) := by
    refine mul_nonneg ((y θ).weights_nonneg b) (sub_nonneg.2 ?_)
    by_cases hb : b = a θ
    · rw [hb]
    · exact (hF θ b hb).le
  obtain ⟨θ, hθ⟩ : ∃ θ, y θ ≠ .single (a θ) := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨b, hb, hb₀⟩ : ∃ b, b ≠ a θ ∧ (y θ).weights b ≠ 0 := by
    by_contra! hall
    exact hθ (eq_single_of_forall hall)
  simp only [hterm]
  refine Finset.sum_pos' (fun ψ _ => mul_nonneg (hw ψ).le
    (Finset.sum_nonneg fun b _ => hnonneg ψ b)) ⟨θ, Finset.mem_univ θ, mul_pos (hw θ) ?_⟩
  exact Finset.sum_pos' (fun b _ => hnonneg θ b) ⟨b, Finset.mem_univ b,
    mul_pos (((y θ).weights_nonneg b).lt_of_ne hb₀.symm) (sub_pos.2 (hF θ b hb))⟩

/-- **Strict equilibria are stable**, for all positive weights of the classes. -/
theorem IsStrictEquilibrium.isEvolutionarilyStable {a : ∀ θ, A θ} (h : G.IsStrictEquilibrium a)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 < w θ) :
    G.IsEvolutionarilyStable w fun θ => .single (a θ) := by
  have hev : ∀ᶠ y in 𝓝 (fun θ => StdSimplex.single (a θ) : ∀ θ, StdSimplex ℝ (A θ)),
      ∀ θ b, b ≠ a θ → G.payoff y θ b < G.payoff y θ (a θ) := by
    refine eventually_all.2 fun θ => eventually_all.2 fun b => ?_
    by_cases hb : b = a θ
    · exact Eventually.of_forall fun _ h => absurd hb h
    · exact ((hG θ b).continuousAt.eventually_lt (hG θ (a θ)).continuousAt (h θ b hb)).mono
        fun _ hy _ => hy
  exact eventually_nhdsWithin_iff.2 (hev.mono fun y hy hne => sum_strict_pos hw hy hne)

omit [Fintype Θ] [∀ θ, Finite (A θ)] in
/-- **Strict equilibria of load games are stable against all states.** Let the payoff of a class at
a place be a common part that falls with the load, plus a number for the class and the place. -/
theorem IsStrictEquilibrium.isGloballyEvolutionarilyStable [Fintype Θ] {B : Type*} [Finite B]
    {w : StdSimplex ℝ Θ} {d : B → ℝ → ℝ} {e : Θ → B → ℝ} {a : Θ → B}
    (h : (loadGame w fun θ b s => d b s + e θ b).IsStrictEquilibrium a)
    (hd : ∀ b, AntitoneOn (d b) (Icc 0 1)) (hw : ∀ θ, 0 < w.weights θ) :
    (loadGame w fun θ b s => d b s + e θ b).IsGloballyEvolutionarilyStable w.weights
      fun θ => .single (a θ) := by
  have := Fintype.ofFinite B
  intro y hy
  rw [advantage_loadGame_eq]
  refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun b _ => load_mul_nonneg hd _ _ b)
  rw [advantage, ← Finset.sum_neg_distrib]
  refine (sum_strict_pos hw h hy).trans_eq (Finset.sum_congr rfl fun θ _ => ?_)
  ring

/-! ### Paths of the replicator dynamics -/

/-- **Global convergence.** If `p` has a positive advantage in all other states, then `p` attracts
each path that uses all actions of `p` at time `0`. -/
theorem IsGloballyEvolutionarilyStable.tendsto (hp : G.IsGloballyEvolutionarilyStable w p)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 ≤ w θ)
    {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} (h : G.IsReplicatorPath y)
    (h₀ : ∀ θ a, 0 < (p θ).weights a → 0 < (y 0 θ).weights a) : Tendsto y atTop (𝓝 p) := by
  refine h.tendsto_of_advantage hG hw h₀ isClosed_univ (fun _ _ => mem_univ _) (fun x _ => ?_)
    continuous_id fun x _ hx => ?_
  · by_cases hxp : x = p
    · rw [hxp, advantage_self]
    · exact (hp x hxp).le
  · by_contra hxp
    exact (hp x hxp).ne' hx

omit [Fintype Θ] in
private theorem eventually_weights_pos [Finite Θ] (p : ∀ θ, StdSimplex ℝ (A θ)) :
    ∀ᶠ y in 𝓝 p, ∀ θ a, 0 < (p θ).weights a → 0 < (y θ).weights a := by
  refine eventually_all.2 fun θ => eventually_all.2 fun a => ?_
  by_cases ha : 0 < (p θ).weights a
  · have hcont : Continuous fun y : ∀ θ, StdSimplex ℝ (A θ) => (y θ).weights a :=
      (StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ)
    exact (hcont.continuousAt.eventually_const_lt ha).mono fun _ hy _ => hy
  · exact Eventually.of_forall fun _ h => absurd h ha

/-- **Paths stay close.** Paths of the replicator dynamics that start close to an evolutionarily
stable state stay close to it. -/
theorem IsEvolutionarilyStable.eventually_forall_mem (hp : G.IsEvolutionarilyStable w p)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 < w θ)
    {U : Set (∀ θ, StdSimplex ℝ (A θ))} (hU : U ∈ 𝓝 p) :
    ∀ᶠ x in 𝓝 p, ∀ y, G.IsReplicatorPath y → y 0 = x → ∀ t, 0 ≤ t → y t ∈ U := by
  have := fun θ => Fintype.ofFinite (A θ)
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff] at hp
  obtain ⟨δ, hδ, hsub⟩ := (nhds_basis_class p).eventually_iff.1 (hp.and hU)
  obtain ⟨m, hm, hmw⟩ : ∃ m > 0, ∀ θ, m ≤ w θ := by
    rcases isEmpty_or_nonempty Θ with _ | _
    · exact ⟨1, one_pos, fun θ => isEmptyElim θ⟩
    · obtain ⟨θ₀, hθ₀⟩ := Finite.exists_min w
      exact ⟨w θ₀, hw θ₀, hθ₀⟩
  let V (x : ∀ θ, StdSimplex ℝ (A θ)) : ℝ := ∑ θ, w θ * relEntropy (p θ) (x θ)
  let η := m * (δ ^ 2 / 4)
  have hη : 0 < η := by positivity
  have hVp : V p = 0 := Finset.sum_eq_zero fun θ _ => by rw [relEntropy_self, mul_zero]
  have hV : ∀ᶠ x in 𝓝 p, V x < η := by
    have hcont : ContinuousAt V p := tendsto_finsetSum _ fun θ _ =>
      (((continuousAt_relEntropy fun _ => id).tendsto).comp
        ((continuous_apply θ).tendsto p)).const_mul (w θ)
    exact hcont.eventually_lt continuousAt_const (by rwa [hVp])
  filter_upwards [hV, eventually_weights_pos p] with x hx hpos y h hyx t ht
  subst hyx
  have hpos' (s : ℝ) (hs : 0 ≤ s) (θ : Θ) (a : A θ) (ha : 0 < (p θ).weights a) :
      0 < (y s θ).weights a := h.weights_pos hG (hpos θ a ha) hs
  -- A small value of `V` means that the state is close.
  have hnear (s : ℝ) (hs : 0 ≤ s) (hlt : V (y s) < η) (θ : Θ) (a : A θ) :
      |(y s θ).weights a - (p θ).weights a| < δ := by
    have h₁ : w θ * relEntropy (p θ) (y s θ) ≤ V (y s) :=
      Finset.single_le_sum (f := fun θ => w θ * relEntropy (p θ) (y s θ))
        (fun ψ _ => mul_nonneg (hw ψ).le (relEntropy_nonneg (hpos' s hs ψ))) (Finset.mem_univ θ)
    have h₂ := mul_le_mul_of_nonneg_right (hmw θ) (relEntropy_nonneg (hpos' s hs θ))
    have h₃ : relEntropy (p θ) (y s θ) < δ ^ 2 / 4 :=
      lt_of_mul_lt_mul_left (h₂.trans_lt (h₁.trans_lt hlt)) hm.le
    rw [abs_sub_comm]
    exact abs_lt_of_sq_lt_sq (by linarith [sq_weights_sub_le_relEntropy (hpos' s hs θ) a]) hδ.le
  have hadv (x : ∀ θ, StdSimplex ℝ (A θ))
      (hx : ∀ θ a, |(x θ).weights a - (p θ).weights a| < δ) : 0 ≤ G.advantage w p x := by
    by_cases hxp : x = p
    · rw [hxp, advantage_self]
    · exact ((hsub hx).1 hxp).le
  -- Compare `V` with a line of small positive slope.
  let c := (η - V (y 0)) / (2 * (t + 1))
  have hc : 0 < c := div_pos (sub_pos.2 hx) (by positivity)
  have hct : c * (2 * (t + 1)) = η - V (y 0) := div_mul_cancel₀ _ (by positivity)
  have hline (s : ℝ) (hs : s ≤ t) : V (y 0) + c * s < η := by
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le, mul_nonneg hc.le ht]
  have hB (s : ℝ) : HasDerivAt (fun s => V (y 0) + c * s) c s := by
    simpa using ((hasDerivAt_id s).const_mul c).const_add (V (y 0))
  have hle := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
    (f := fun s => V (y s)) (f' := fun s => -G.advantage w p (y s))
    (fun s hs => (h.hasDerivWithinAt_relEntropy hs.1 (hpos' s hs.1)).continuousWithinAt.mono
      Icc_subset_Ici_self)
    (fun s hs => (h.hasDerivWithinAt_relEntropy hs.1 (hpos' s hs.1)).mono
      (Ici_subset_Ici.2 hs.1))
    (B := fun s => V (y 0) + c * s) (B' := fun _ => c) (by simp) hB
    fun s hs heq => (neg_nonpos.2 (hadv _ (hnear s hs.1
      (heq.trans_lt (hline s hs.2.le))))).trans_lt hc
  exact (hsub (hnear t ht ((hle ⟨ht, le_rfl⟩).trans_lt (hline t le_rfl)))).2

/-- **Paths that start close converge.** An evolutionarily stable state attracts all paths of the
replicator dynamics that start close to it. Together with `eventually_forall_mem`, this says that it
is asymptotically stable. -/
theorem IsEvolutionarilyStable.eventually_tendsto (hp : G.IsEvolutionarilyStable w p)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 < w θ) :
    ∀ᶠ x in 𝓝 p, ∀ y, G.IsReplicatorPath y → y 0 = x → Tendsto y atTop (𝓝 p) := by
  have hp' := hp
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff] at hp'
  obtain ⟨δ, hδ, hsub'⟩ := (nhds_basis_class p).eventually_iff.1 hp'
  let S : Set (∀ θ, StdSimplex ℝ (A θ)) := {y | ∀ θ a, |(y θ).weights a - (p θ).weights a| ≤ δ / 2}
  have hS : S ∈ 𝓝 p := (nhds_basis_class p).mem_iff.2
    ⟨δ / 2, half_pos hδ, fun y hy θ a => (hy θ a).le⟩
  have hSc : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun θ => isClosed_iInter fun a => isClosed_le
      (((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ)).sub
        continuous_const).abs continuous_const
  have hsub {x : ∀ θ, StdSimplex ℝ (A θ)} (hx : x ∈ S) (hxp : x ≠ p) : 0 < G.advantage w p x :=
    hsub' (fun θ a => (hx θ a).trans_lt (half_lt_self hδ)) hxp
  filter_upwards [hp.eventually_forall_mem hG hw hS, eventually_weights_pos p] with x hx hpos y h hy
  subst hy
  refine h.tendsto_of_advantage hG (fun θ => (hw θ).le) hpos hSc (hx y h rfl) (fun x hx => ?_)
    continuous_id fun x hx hx₀ => ?_
  · by_cases hxp : x = p
    · rw [hxp, advantage_self]
    · exact (hsub hx hxp).le
  · by_contra hxp
    exact (hsub hx hxp).ne' hx₀

omit [Fintype Θ] in
/-- **Stable states are equilibria.** Suppose that the replicator dynamics have a path from each
start, and that the paths that start close to `p` stay close to `p`. Then `p` is an equilibrium. -/
theorem isNashEquilibrium_of_forall_mem [Finite Θ] (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (hex : ∀ x, ∃ y, G.IsReplicatorPath y ∧ y 0 = x)
    (h : ∀ U ∈ 𝓝 p, ∀ᶠ x in 𝓝 p, ∀ y, G.IsReplicatorPath y → y 0 = x → ∀ t, 0 ≤ t → y t ∈ U) :
    G.IsNashEquilibrium p := by
  classical
  by_contra hne
  obtain ⟨θ, a, ha⟩ : ∃ θ a, (p θ).iConvexComb (G.payoff p θ) < G.payoff p θ a := by
    by_contra! hle
    refine hne fun θ q => ?_
    rw [← iConvexComb_const q ((p θ).iConvexComb (G.payoff p θ))]
    exact iConvexComb_mono fun a _ => hle θ a
  obtain ⟨c, hc₀, hc⟩ := exists_between (sub_pos.2 ha)
  -- Close to `p`, the share of the action `a` grows at least with the rate `c`.
  have hU : {x | c < G.payoff x θ a - (x θ).iConvexComb (G.payoff x θ)} ∈ 𝓝 p :=
    ((hG θ a).sub (continuous_iConvexComb_payoff_self hG θ)).continuousAt.eventually_const_lt hc
  obtain ⟨ε, hx, hε⟩ := (((tendsto_mix_class p (Function.update p θ (.single a))).eventually
    (h _ hU)).and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  obtain ⟨y, hy, hy₀⟩ := hex fun ψ => mix (p ψ) (Function.update p θ (.single a) ψ) ε
  have hpos : 0 < (y 0 θ).weights a := by
    rw [hy₀]
    change 0 < (mix (p θ) (Function.update p θ (.single a) θ) ε).weights a
    rw [Function.update_self, weights_mix _ _ (Ioo_subset_Icc_self hε),
      StdSimplex.weights_single, Finsupp.single_eq_same, mul_one]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hε.2.le) ((p θ).weights_nonneg a)) hε.1
  obtain ⟨t, ht, hlt⟩ := exists_rate_lt (fun t ht => hy t ht θ a)
    (fun t _ => (y t θ).weights_nonneg a) (fun t _ => (y t θ).weights_apply_le_one a) hpos hc₀
  exact lt_asymm hlt (hx y hy hy₀ t ht)

end Topology

end

end GameTheoryLib.ClassGame
