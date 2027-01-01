module

public import GameTheoryLib.Coalitional.Nakamura
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import GameTheoryLib.MathlibExtras.FiniteMixture
import GameTheoryLib.MathlibExtras.KakutaniFan
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Bargaining in a parliament with a random proposer

A parliament has to choose a point of a compact convex set. In each period, chance selects a member
who makes a proposal. If the members of a winning coalition accept, then the proposal is the final
result. Otherwise, the next period starts. Member `i` discounts with the factor `δ i`.

We look at equilibria in which the strategies do not depend on the past and the first proposal is
accepted (`IsNoDelayEquilibrium`). The expected utility of a new period is the same in all periods.
Member `i` accepts a proposal if it is not worse than `δ i` times this number. Each proposer chooses
the best proposal that will be accepted. A proposer can choose at random.

Such an equilibrium always exists if the utilities are continuous, strictly concave and not negative
(`exists_isNoDelayEquilibrium`). There, each member uses only finitely many proposals.

**Proof.** Take a vector `v` of expected utilities. It gives the best proposals of all members, and
these give new expected utilities. A fixed point of this set-valued map is an equilibrium. We have
to show that the best proposals do not jump away if `v` changes a little. This is where strict
concavity is needed.

Reference: Banks, *Strategic Aspects of Political Systems*, in *Handbook of Game Theory* 3 (2002),
ch. 59, §4, Proposition 10 (a) (Banks and Duggan 2000).
-/

namespace GameTheoryLib.RandomProposer

public section

open MeasureTheory Set Filter
open scoped Topology

variable {N E : Type*}

section Defs

variable [MeasurableSpace E]

/-- The expected utility of member `i` in a new period. Member `j` makes the proposal with
probability `μ j` and chooses it with the distribution `π j`. -/
@[expose]
noncomputable def expectedUtility [Fintype N] (u : N → E → ℝ) (μ : N → ℝ) (π : N → Measure E)
    (i : N) : ℝ :=
  ∑ j, μ j * ∫ x, u i x ∂π j

/-- The proposals in `X` that are accepted by a winning coalition if each member `i` wants at least
the utility `r i`. -/
@[expose]
def acceptable (G : CoalitionalGame N ℝ) (X : Set E) (u : N → E → ℝ) (r : N → ℝ) : Set E :=
  {x ∈ X | ∃ S, G.worth S = 1 ∧ ∀ i ∈ S, r i ≤ u i x}

/-- A stationary equilibrium in which the first proposal is accepted. Member `i` accepts a proposal
if it is not worse than a new period, which starts later. Each proposal is the best one that is
accepted, and it is not worse for the proposer than a new period.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §4. -/
structure IsNoDelayEquilibrium [Fintype N] (G : CoalitionalGame N ℝ) (X : Set E) (u : N → E → ℝ)
    (δ μ : N → ℝ) (π : N → Measure E) : Prop where
  /-- Each member chooses proposals with a probability distribution. -/
  isProbabilityMeasure : ∀ i, IsProbabilityMeasure (π i)
  /-- The proposals are accepted. -/
  ae_mem : ∀ i, ∀ᵐ x ∂π i, x ∈ acceptable G X u fun k => δ k * expectedUtility u μ π k
  /-- No other proposal that is accepted is better for the proposer. -/
  ae_le : ∀ i, ∀ᵐ x ∂π i, ∀ y ∈ acceptable G X u fun k => δ k * expectedUtility u μ π k,
    u i y ≤ u i x
  /-- The proposer does not prefer to wait. -/
  ae_wait_le : ∀ i, ∀ᵐ x ∂π i, δ i * expectedUtility u μ π i ≤ u i x

end Defs

/-- The convex hulls of sets with a compact graph have a closed graph. -/
private theorem isClosed_graph_convexHull {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace Z] {V : Set F} (hV : IsClosed V) {T : Set (F × Z)}
    (hT : IsCompact T) {g : Z → F} (hg : Continuous g) :
    IsClosed {p : F × F | p.1 ∈ V ∧ p.2 ∈ convexHull ℝ (g '' {z | (p.1, z) ∈ T})} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨v, w⟩ hp
  by_cases hv : v ∈ V
  · have hw : w ∉ convexHull ℝ (g '' {z | (v, z) ∈ T}) := fun h => hp ⟨hv, h⟩
    have hS : IsCompact (g '' {z | (v, z) ∈ T}) := by
      have : g '' {z | (v, z) ∈ T} = (fun p : F × Z => g p.2) '' (T ∩ {p | p.1 = v}) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨(v, z), ⟨hz, rfl⟩, rfl⟩
        · rintro ⟨⟨a, z⟩, ⟨hz, rfl⟩, rfl⟩
          exact ⟨z, hz, rfl⟩
      rw [this]
      exact (hT.inter_right (isClosed_eq continuous_fst continuous_const)).image (by fun_prop)
    obtain ⟨f, s, hfw, hfs⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (MathlibExtras.isCompact_convexHull hS).isClosed hw
    have hB : IsClosed (Prod.fst '' (T ∩ {p | f (g p.2) ≤ s})) :=
      ((hT.inter_right (isClosed_le (by fun_prop) continuous_const)).image continuous_fst).isClosed
    have hvB : v ∉ Prod.fst '' (T ∩ {p | f (g p.2) ≤ s}) := by
      rintro ⟨⟨a, z⟩, ⟨hz, hle⟩, rfl⟩
      exact (hfs _ (subset_convexHull ℝ _ ⟨z, hz, rfl⟩)).not_ge hle
    filter_upwards [(hB.isOpen_compl.preimage continuous_fst).mem_nhds hvB,
      (isOpen_lt (f.continuous.comp continuous_snd) continuous_const).mem_nhds hfw]
    rintro ⟨v', w'⟩ h₁ h₂ ⟨-, h₃⟩
    have h₄ : convexHull ℝ (g '' {z | (v', z) ∈ T}) ⊆ {y | s < f y} := by
      refine convexHull_min ?_ (convex_halfSpace_gt f.isLinear s)
      rintro _ ⟨z, hz, rfl⟩
      change s < f (g z)
      by_contra h
      exact h₁ ⟨(v', z), ⟨hz, not_lt.1 h⟩, rfl⟩
    exact (h₄ h₃).not_gt h₂
  · filter_upwards [(hV.isOpen_compl.preimage continuous_fst).mem_nhds hv] with p hp' h
    exact hp' h.1

section Existence

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {u : N → E → ℝ}
  {G : CoalitionalGame N ℝ} {r : N → ℝ}

/-- Between two proposals that a coalition accepts, there are proposals near the first one that all
its members strictly prefer to waiting. -/
private theorem exists_strict (hX : Convex ℝ X) (hc : ∀ i, ContinuousOn (u i) X)
    (hu : ∀ i, StrictConcaveOn ℝ X (u i)) {S : Finset N} {y z : E} (hy : y ∈ X) (hz : z ∈ X)
    (hne : y ≠ z) (hyr : ∀ i ∈ S, r i ≤ u i y) (hzr : ∀ i ∈ S, r i ≤ u i z) {k : N} {c : ℝ}
    (hk : c < u k y) : ∃ x ∈ X, (∀ i ∈ S, r i < u i x) ∧ c < u k x := by
  let g (t : ℝ) : E := (1 - t) • y + t • z
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t ∈ X :=
    hX hy hz (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hg0 : g 0 = y := by simp [g]
  have hcont : ContinuousOn (fun t => u k (g t)) (Icc 0 1) :=
    (hc k).comp (by fun_prop) hg
  have h₁ : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), c < u k (g t) :=
    (hcont 0 ⟨le_rfl, zero_le_one⟩).eventually_const_lt (by simpa only [hg0] using hk)
  have h₂ : 𝓝[Ioo 0 1] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := nhdsWithin_mono _ Ioo_subset_Icc_self
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  obtain ⟨t, ht, ht'⟩ := (Filter.Eventually.and (h₂ h₁) self_mem_nhdsWithin).exists
  refine ⟨g t, hg t (Ioo_subset_Icc_self ht'), fun i hi => ?_, ht⟩
  have h₃ := (hu i).2 hy hz hne (sub_pos.2 ht'.2) ht'.1 (by ring)
  refine lt_of_le_of_lt ?_ h₃
  have h₄ := mul_le_mul_of_nonneg_left (hyr i hi) (sub_pos.2 ht'.2).le
  have h₅ := mul_le_mul_of_nonneg_left (hzr i hi) ht'.1.le
  simp only [smul_eq_mul]
  linarith

/-- If the demands change a little, then there is still an acceptable proposal which is almost as
good for member `k`. -/
private theorem eventually_exists (hX : Convex ℝ X) (hXc : IsCompact X)
    (hc : ∀ i, ContinuousOn (u i) X) (hu : ∀ i, StrictConcaveOn ℝ X (u i)) {δ : N → ℝ}
    {V : Set (N → ℝ)} (hV : ∀ v ∈ V, ∃ x ∈ X, ∀ i, δ i * v i ≤ u i x) {v : N → ℝ}
    {y : E} (hy : y ∈ acceptable G X u fun i => δ i * v i) {k : N} {c : ℝ} (hk : c < u k y) :
    ∀ᶠ v' in 𝓝[V] v, ∃ x ∈ acceptable G X u (fun i => δ i * v' i), c < u k x := by
  obtain ⟨hyX, S, hS, hyr⟩ := hy
  by_cases h : ∃ z ∈ X, z ≠ y ∧ ∀ i ∈ S, δ i * v i ≤ u i z
  · obtain ⟨z, hz, hne, hzr⟩ := h
    obtain ⟨x, hx, hxr, hxk⟩ := exists_strict hX hc hu hyX hz hne.symm hyr hzr hk
    have h₁ : ∀ᶠ v' in 𝓝 v, ∀ i ∈ S, δ i * v' i < u i x := by
      rw [eventually_all_finset]
      intro i hi
      have h₂ : Continuous fun v' : N → ℝ => δ i * v' i := by fun_prop
      exact (isOpen_lt h₂ continuous_const).mem_nhds (hxr i hi)
    filter_upwards [nhdsWithin_le_nhds h₁] with v' hv'
    exact ⟨x, ⟨hx, S, hS, fun i hi => (hv' i hi).le⟩, hxk⟩
  · push Not at h
    have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
    have hc' (i : N) : Continuous fun x : X => u i x := (hc i).domRestrict
    have hr (i : N) : Continuous fun p : (N → ℝ) × X => δ i * p.1 i := by fun_prop
    have hB : IsClosed {p : (N → ℝ) × X | (∀ i ∈ S, δ i * p.1 i ≤ u i p.2) ∧ u k p.2 ≤ c} := by
      have h₁ : IsClosed {p : (N → ℝ) × X | u k p.2 ≤ c} :=
        isClosed_le ((hc' k).comp continuous_snd) continuous_const
      have h₂ : IsClosed {p : (N → ℝ) × X | ∀ i ∈ S, δ i * p.1 i ≤ u i p.2} := by
        simp only [ofPred_forall]
        exact isClosed_biInter fun i _ => isClosed_le (hr i) ((hc' i).comp continuous_snd)
      exact h₂.inter h₁
    have hB' := isClosedMap_fst_of_compactSpace _ hB
    have hv : v ∉ Prod.fst '' {p : (N → ℝ) × X |
        (∀ i ∈ S, δ i * p.1 i ≤ u i p.2) ∧ u k p.2 ≤ c} := by
      rintro ⟨⟨a, z⟩, ⟨hz, hzc⟩, rfl⟩
      have : (z : E) = y := by
        by_contra hne
        obtain ⟨i, hi, hlt⟩ := h z z.2 hne
        exact hlt.not_ge (hz i hi)
      rw [this] at hzc
      exact hzc.not_gt hk
    filter_upwards [nhdsWithin_le_nhds (hB'.isOpen_compl.mem_nhds hv), self_mem_nhdsWithin]
      with v' h₁ h₂
    obtain ⟨x, hx, hxr⟩ := hV v' h₂
    refine ⟨x, ⟨hx, S, hS, fun i _ => hxr i⟩, not_le.1 fun hle => h₁ ?_⟩
    exact ⟨(v', ⟨x, hx⟩), ⟨fun i _ => hxr i, hle⟩, rfl⟩

/-- **The parliament has an equilibrium.** The utilities are continuous, strictly concave and not
negative on a nonempty compact convex set. Some coalition can win. Then there is a stationary
equilibrium in which the first proposal is accepted. The discount factors are at most one. They
can be equal to one.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 10 (a). -/
theorem exists_isNoDelayEquilibrium [Fintype N] [MeasurableSpace E] [MeasurableSingletonClass E]
    (hne : X.Nonempty) (hXc : IsCompact X) (hX : Convex ℝ X) (hc : ∀ i, ContinuousOn (u i) X)
    (hu : ∀ i, StrictConcaveOn ℝ X (u i)) (hpos : ∀ i, ∀ x ∈ X, 0 ≤ u i x)
    (hG : ∃ S, G.worth S = 1) {δ μ : N → ℝ} (hδ₁ : ∀ i, δ i ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i = 1) :
    ∃ π : N → Measure E, IsNoDelayEquilibrium G X u δ μ π := by
  classical
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  have : Nonempty X := hne.to_subtype
  have hc' (i : N) : Continuous fun x : X => u i x := (hc i).domRestrict
  let U (x : X) : N → ℝ := fun i => u i x
  have hU : Continuous U := continuous_pi hc'
  let V := convexHull ℝ (range U)
  have hVc : IsCompact V := MathlibExtras.isCompact_convexHull (isCompact_range hU)
  have hUV (x : X) : U x ∈ V := subset_convexHull ℝ _ ⟨x, rfl⟩
  -- Some outcome is at least as good as `v` for all members.
  have hV₀ (v) (hv : v ∈ V) : (∀ i, 0 ≤ v i) ∧ ∃ x ∈ X, ∀ i, v i ≤ u i x := by
    suffices h : V ⊆ {v | ∀ i, 0 ≤ v i} ∩ {v | ∃ x ∈ X, ∀ i, v i ≤ u i x} from h hv
    refine convexHull_min ?_ (Convex.inter ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      exact ⟨fun i => hpos i x x.2, x, x.2, fun i => le_rfl⟩
    · intro v hv w hw a b ha hb _ i
      exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))
    · rintro v ⟨x, hx, hv⟩ w ⟨y, hy, hw⟩ a b ha hb hab
      refine ⟨a • x + b • y, hX hx hy ha hb hab, fun i => ?_⟩
      refine le_trans ?_ ((hu i).concaveOn.2 hx hy ha hb hab)
      exact add_le_add (mul_le_mul_of_nonneg_left (hv i) ha) (mul_le_mul_of_nonneg_left (hw i) hb)
  have hV (v) (hv : v ∈ V) : ∃ x ∈ X, ∀ i, δ i * v i ≤ u i x := by
    obtain ⟨h₀, x, hx, h⟩ := hV₀ v hv
    exact ⟨x, hx, fun i => (mul_le_of_le_one_left (h₀ i) (hδ₁ i)).trans (h i)⟩
  let A (v : N → ℝ) : Set E := acceptable G X u fun i => δ i * v i
  have hA : IsClosed {p : (N → ℝ) × X | (p.2 : E) ∈ A p.1} := by
    have : {p : (N → ℝ) × X | (p.2 : E) ∈ A p.1} =
        ⋃ S : {S // G.worth S = 1}, ⋂ i ∈ S.1, {p | δ i * p.1 i ≤ u i p.2} := by
      ext p
      simp [A, acceptable]
    rw [this]
    exact isClosed_iUnion_of_finite fun S => isClosed_biInter fun i _ =>
      isClosed_le (by fun_prop) ((hc' i).comp continuous_snd)
  -- The best proposals have a compact graph.
  let T : Set ((N → ℝ) × (N → X)) :=
    {p | p.1 ∈ V ∧ ∀ i, (p.2 i : E) ∈ A p.1 ∧ ∀ y ∈ A p.1, u i y ≤ u i (p.2 i)}
  have hT : IsClosed T := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨v, z⟩ hp
    by_cases hv : v ∈ V
    · have : ∃ i, (z i : E) ∈ A v → ∃ y ∈ A v, u i (z i) < u i y := by
        by_contra! h
        exact hp ⟨hv, h⟩
      obtain ⟨i, hi⟩ := this
      by_cases hz : (z i : E) ∈ A v
      · obtain ⟨y, hy, hlt⟩ := hi hz
        obtain ⟨c, hc₁, hc₂⟩ := exists_between hlt
        have h₁ := eventually_nhdsWithin_iff.1 (eventually_exists hX hXc hc hu hV hy hc₂)
        filter_upwards [continuous_fst.continuousAt.eventually h₁,
          (isOpen_lt ((hc' i).comp ((continuous_apply i).comp continuous_snd))
            continuous_const).mem_nhds hc₁] with p hp₁ hp₂ hp₃
        obtain ⟨x, hx, hcx⟩ := hp₁ hp₃.1
        exact ((hp₃.2 i).2 x hx).not_gt (lt_trans hp₂ hcx)
      · have h₁ : IsOpen {p : (N → ℝ) × (N → X) | (p.2 i : E) ∉ A p.1} :=
          (hA.preimage (f := fun p : (N → ℝ) × (N → X) => (p.1, p.2 i)) (by fun_prop)).isOpen_compl
        filter_upwards [h₁.mem_nhds hz] with p hp₁ hp₂
        exact hp₁ (hp₂.2 i).1
    · filter_upwards [(hVc.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hv]
        with p hp₁ hp₂
      exact hp₁ hp₂.1
  have hTc : IsCompact T := (hVc.prod isCompact_univ).of_isClosed_subset hT
    fun p hp => ⟨hp.1, mem_univ _⟩
  let g (z : N → X) : N → ℝ := fun k => ∑ i, μ i * u k (z i)
  have hg : Continuous g := continuous_pi fun k => continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((hc' k).comp (continuous_apply i))
  obtain ⟨v, hv, hfix⟩ := MathlibExtras.exists_mem_of_isClosed_graph (C := V)
    (Φ := fun v => convexHull ℝ (g '' {z | (v, z) ∈ T})) ((range_nonempty U).convexHull) hVc
    (convex_convexHull ℝ _) (fun v _ => by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨z, -, rfl⟩
      have : g z = ∑ i, μ i • U (z i) := by
        ext k
        simp [g, U]
      rw [this]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => hμ i) hμ₁ fun i _ => hUV (z i))
    (fun v hv => by
      rw [convexHull_nonempty_iff]
      have hAv : IsClosed {x : X | (x : E) ∈ A v} := hA.preimage (Continuous.prodMk_right v)
      obtain ⟨x, hx, hxv⟩ := hV v hv
      obtain ⟨S, hS⟩ := hG
      have hAne : {x : X | (x : E) ∈ A v}.Nonempty := ⟨⟨x, hx⟩, hx, S, hS, fun i _ => hxv i⟩
      choose z hz hmax using fun i => hAv.isCompact.exists_isMaxOn hAne (hc' i).continuousOn
      exact ⟨g z, z, ⟨hv, fun i => ⟨hz i, fun y hy => hmax i (a := ⟨y, hy.1⟩) hy⟩⟩, rfl⟩)
    (fun v _ => convex_convexHull ℝ _) (isClosed_graph_convexHull hVc.isClosed hTc hg)
  obtain ⟨ι, hι, w, c, hw, -, hc₀, hc₁, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hfix
  choose z hz hzw using fun a => hw (mem_range_self a)
  let π (i : N) : Measure E := ∑ a, ENNReal.ofReal (c a) • Measure.dirac (z a i : E)
  have hint (f : E → ℝ) (i : N) : ∫ x, f x ∂π i = ∑ a, c a * f (z a i) := by
    rw [MathlibExtras.integral_sum_smul (fun a => (hc₀ a).le) fun a => integrable_dirac (by simp)]
    simp only [integral_dirac]
  have hval : expectedUtility u μ π = v := by
    ext k
    rw [← hsum, Finset.sum_apply]
    simp only [expectedUtility, hint, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, ← hzw, g]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  have hae {p : E → Prop} (i : N) (h : ∀ a, p (z a i)) : ∀ᵐ x ∂π i, p x := by
    refine MathlibExtras.ae_sum_smul_iff.2 fun a _ => ?_
    rw [ae_dirac_eq]
    exact h a
  refine ⟨π, ⟨fun i =>
    MathlibExtras.isProbabilityMeasure_sum_smul (fun a => (hc₀ a).le) hc₁, fun i => ?_,
    fun i => ?_, fun i => ?_⟩⟩
  · rw [hval]
    exact hae i fun a => ((hz a).2 i).1
  · rw [hval]
    exact hae i fun a => ((hz a).2 i).2
  · rw [hval]
    obtain ⟨x, hx, hxv⟩ := hV v hv
    obtain ⟨S, hS⟩ := hG
    exact hae i fun a => (hxv i).trans (((hz a).2 i).2 x ⟨hx, S, hS, fun i _ => hxv i⟩)

end Existence

end

end GameTheoryLib.RandomProposer
