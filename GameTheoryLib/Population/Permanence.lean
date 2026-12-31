module

public import GameTheoryLib.Population.TimeAverage

import GameTheoryLib.Population.Existence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Sets
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A test for permanent dynamics

The replicator dynamics are permanent if no action almost disappears in the long run
(`PopulationGame.IsPermanent`). To show this, one has to know all paths. Jansen's test needs much
less. It looks only at the rest points at the border, where at least one action is not in use. In
random matching, let one state `p` with all actions in use earn more against each of these rest
points than the rest point earns against itself. Then the dynamics are permanent
(`isPermanent_of_forall_groupPayoff_lt`).

The idea of the proof is a function that grows on average close to the border. This function is
minus the relative entropy of `p`. At first, we show for paths at the border that `p` earns more
than the average for some time. We do this for few actions first, and then for more. By continuity,
this also holds for all paths that start close to the border. So they are pushed away from it.

## References

* `[HaSe94]`, §5.2
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras MeasureTheory Set
open scoped Topology

variable {A : Type*} [Finite A] {u : A → A → ℝ} {x : ℝ → StdSimplex ℝ A} {p : StdSimplex ℝ A}

/-! ### The advantage over time -/

/-- What `p` earns more than the average in the state `y`. -/
private noncomputable def gain (u : A → A → ℝ) (p y : StdSimplex ℝ A) : ℝ :=
  (matching u).groupPayoff p y - (matching u).groupPayoff y y

private theorem continuous_groupPayoff_left :
    Continuous fun y => (matching u).groupPayoff p y := by
  let := Fintype.ofFinite A
  simp only [groupPayoff_eq_sum]
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_payoff_matching u a)

private theorem continuous_gain : Continuous (gain u p) := by
  let := Fintype.ofFinite A
  refine continuous_groupPayoff_left.sub ?_
  simp only [groupPayoff_eq_sum]
  exact continuous_finsetSum _ fun a _ =>
    (StdSimplex.continuous_weights_apply ℝ a).mul (continuous_payoff_matching u a)

/-- The advantage of `p`, added up until the time `T`. -/
private noncomputable def total (u : A → A → ℝ) (p : StdSimplex ℝ A) (x : ℝ → StdSimplex ℝ A)
    (T : ℝ) : ℝ :=
  ∫ t in 0..T, gain u p (x t)

omit [Finite A] in
private theorem total_zero : total u p x 0 = 0 := intervalIntegral.integral_same

private theorem continuousOn_path (hx : (matching u).IsReplicatorSolution x) :
    ContinuousOn x (Ici 0) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuousOn_iff, continuousOn_pi]
  exact hx.continuousOn_weights

private theorem continuousOn_gain (hx : (matching u).IsReplicatorSolution x) :
    ContinuousOn (fun t => gain u p (x t)) (Ici 0) :=
  continuous_gain.comp_continuousOn (continuousOn_path hx)

private theorem intervalIntegrable_gain (hx : (matching u).IsReplicatorSolution x) {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) : IntervalIntegrable (fun t => gain u p (x t)) volume S T :=
  ((continuousOn_gain hx).mono fun t (ht : t ∈ uIcc S T) =>
    (le_min hS hT).trans ht.1).intervalIntegrable

private theorem total_shift (hx : (matching u).IsReplicatorSolution x) {S T : ℝ} (hS : 0 ≤ S)
    (hT : 0 ≤ T) : total u p (fun t => x (t + S)) T = total u p x (T + S) - total u p x S := by
  rw [total, intervalIntegral.integral_comp_add_right (fun t => gain u p (x t)), zero_add, total,
    total, intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_gain hx le_rfl (add_nonneg hT hS))
      (intervalIntegrable_gain hx le_rfl hS)]

private theorem exists_abs_gain_le : ∃ M, 0 ≤ M ∧ ∀ y, |gain u p y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_gain (u := u) (p := p)).abs).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun y => (hM ⟨y, rfl⟩).trans (le_max_left _ _)⟩

private theorem exists_isLipschitz [Fintype A] : ∃ K, (matching u).IsLipschitz K := by
  obtain ⟨K, hK⟩ := (Set.finite_range fun s : A × A => |u s.1 s.2|).bddAbove
  exact ⟨K, isLipschitz_matching fun a b => hK ⟨(a, b), rfl⟩⟩

/-- There is one path from each state, and the advantage until `T` is continuous in the start. -/
private theorem exists_flow (u : A → A → ℝ) (p : StdSimplex ℝ A) :
    ∃ φ : StdSimplex ℝ A → ℝ → StdSimplex ℝ A,
      (∀ y, (matching u).IsReplicatorSolution (φ y)) ∧ (∀ y, φ y 0 = y) ∧
      (∀ x, (matching u).IsReplicatorSolution x → ∀ T, 0 ≤ T →
        total u p x T = total u p (φ (x 0)) T) ∧
      ∀ T, 0 ≤ T → Continuous fun y => total u p (φ y) T := by
  let := Fintype.ofFinite A
  obtain ⟨K, hK⟩ := exists_isLipschitz (u := u)
  choose φ hφ hφ₀ using hK.exists_isReplicatorSolution
  refine ⟨φ, hφ, hφ₀, fun x hx T hT => ?_, fun T hT => ?_⟩
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    simp only [hx.eqOn hK (hφ (x 0)) (hφ₀ _).symm ht.1]
  · obtain ⟨M, -, hM⟩ := exists_abs_gain_le (u := u) (p := p)
    obtain ⟨C, hC⟩ := hK.exists_abs_sub_le
    have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).isInducing.firstCountableTopology
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => M)
      (fun y => ?_) (fun y => .of_forall fun t _ => hM _) intervalIntegrable_const
      (.of_forall fun t ht => ?_)
    · exact (intervalIntegrable_gain (hφ y) le_rfl hT).def'.aestronglyMeasurable
    · rw [uIoc_of_le hT] at ht
      refine continuous_gain.comp
        ((StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous_iff.2
          (continuous_pi fun a => ?_))
      refine continuous_iff_continuousAt.2 fun y => tendsto_iff_dist_tendsto_zero.2 ?_
      have h₁ : Continuous fun z => l1Dist z y * Real.exp (C * t) :=
        (continuous_l1Dist.comp (continuous_id.prodMk continuous_const)).mul continuous_const
      have h₂ := h₁.tendsto y
      rw [show l1Dist y y = 0 by simp [l1Dist], zero_mul] at h₂
      refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) h₂
      have h₃ := hC _ _ (hφ z) (hφ y) t ht.1.le a
      rwa [hφ₀, hφ₀] at h₃

/-! ### Pushed away from a compact set -/

/-- If `p` has an advantage for some time on each path from a compact set, then this also holds for
the paths that start close to this set, with common bounds. -/
private theorem exists_isOpen {K : Set (StdSimplex ℝ A)} (hK : IsCompact K)
    (h : ∀ x, (matching u).IsReplicatorSolution x → x 0 ∈ K → ∃ T > 0, 0 < total u p x T) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ R δ : ℝ, 0 < δ ∧ ∀ x, (matching u).IsReplicatorSolution x →
      x 0 ∈ U → ∃ T > 0, T ≤ R ∧ δ ≤ total u p x T := by
  obtain ⟨φ, hφ, hφ₀, hφx, hφc⟩ := exists_flow u p
  refine hK.induction_on (p := fun s => ∃ U, IsOpen U ∧ s ⊆ U ∧ ∃ R δ : ℝ, 0 < δ ∧
    ∀ x, (matching u).IsReplicatorSolution x → x 0 ∈ U → ∃ T > 0, T ≤ R ∧ δ ≤ total u p x T)
    ?_ ?_ ?_ ?_
  · exact ⟨∅, isOpen_empty, le_rfl, 0, 1, one_pos, fun x _ hx => hx.elim⟩
  · rintro s t hst ⟨U, hU, htU, hR⟩
    exact ⟨U, hU, hst.trans htU, hR⟩
  · rintro s t ⟨U, hU, hsU, R, δ, hδ, hR⟩ ⟨U', hU', htU, R', δ', hδ', hR'⟩
    refine ⟨U ∪ U', hU.union hU', union_subset_union hsU htU, max R R', min δ δ',
      lt_min hδ hδ', fun x hx hx₀ => ?_⟩
    rcases hx₀ with hx₀ | hx₀
    · obtain ⟨T, hT, hTR, hle⟩ := hR x hx hx₀
      exact ⟨T, hT, hTR.trans (le_max_left _ _), (min_le_left _ _).trans hle⟩
    · obtain ⟨T, hT, hTR, hle⟩ := hR' x hx hx₀
      exact ⟨T, hT, hTR.trans (le_max_right _ _), (min_le_right _ _).trans hle⟩
  · intro y hy
    obtain ⟨T, hT, hpos⟩ := h (φ y) (hφ y) (by rwa [hφ₀])
    have hU : IsOpen {z | total u p (φ y) T / 2 < total u p (φ z) T} :=
      isOpen_lt continuous_const (hφc T hT.le)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (half_lt_self hpos)), _, hU, le_rfl, T,
      total u p (φ y) T / 2, half_pos hpos, fun x hx hx₀ => ⟨T, hT, le_rfl, ?_⟩⟩
    rw [hφx x hx T hT.le]
    exact le_of_lt hx₀

/-- While a path stays close to the set, the advantage grows without bound. -/
private theorem exists_add_mul_le {U : Set (StdSimplex ℝ A)} {R δ : ℝ}
    (hU : ∀ x, (matching u).IsReplicatorSolution x → x 0 ∈ U →
      ∃ T > 0, T ≤ R ∧ δ ≤ total u p x T)
    (hx : (matching u).IsReplicatorSolution x) {S : ℝ} (hS : 0 ≤ S) (h : ∀ t, S ≤ t → x t ∈ U)
    (n : ℕ) : ∃ T, S ≤ T ∧ total u p x S + n * δ ≤ total u p x T := by
  induction n with
  | zero => exact ⟨S, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨T, hST, hT⟩ := ih
    obtain ⟨T', hT', -, hle⟩ := hU _ (hx.shift (hS.trans hST)) (by simpa using h T hST)
    rw [total_shift hx (hS.trans hST) hT'.le] at hle
    refine ⟨T' + T, by linarith, ?_⟩
    push_cast
    linarith

/-! ### Paths at the border -/

/-- On each path at the border, `p` earns more than the average for some time. -/
private theorem exists_total_pos
    (h : ∀ z : StdSimplex ℝ A, (∃ a, z.weights a = 0) →
      (matching u).IsReplicatorSolution (fun _ => z) → 0 < gain u p z) (S : Finset A) :
    (∃ a, a ∉ S) → ∀ x, (matching u).IsReplicatorSolution x →
      (∀ a, 0 < (x 0).weights a ↔ a ∈ S) → ∃ T > 0, 0 < total u p x T := by
  classical
  let := Fintype.ofFinite A
  have hcw (a : A) := StdSimplex.continuous_weights_apply ℝ a
  induction S using Finset.strongInduction with
  | H S ih =>
  rintro ⟨b, hb⟩ x hx hS
  have hzero (t : ℝ) (ht : 0 ≤ t) (a : A) (ha : a ∉ S) : (x t).weights a = 0 :=
    hx.weights_eq_zero (continuous_payoff_matching u)
      (le_antisymm (not_lt.1 fun h => ha ((hS a).1 h)) ((x 0).weights_nonneg a)) ht
  -- The states that use fewer actions are a compact set.
  let F : Set (StdSimplex ℝ A) := ⋂ a ∈ (Sᶜ : Finset A), {w | w.weights a = 0}
  have hF : IsClosed F := isClosed_biInter fun a _ => isClosed_eq (hcw a) continuous_const
  have hxF (t : ℝ) (ht : 0 ≤ t) : x t ∈ F :=
    mem_iInter₂.2 fun a ha => hzero t ht a (Finset.mem_compl.1 ha)
  let K : Set (StdSimplex ℝ A) := F ∩ ⋃ a ∈ S, {w | w.weights a = 0}
  have hK : IsClosed K := hF.inter
    (S.finite_toSet.isClosed_biUnion fun a _ => isClosed_eq (hcw a) continuous_const)
  obtain ⟨U, hU, hKU, R, δ, hδ, hR⟩ := exists_isOpen (u := u) (p := p) hK.isCompact (by
    rintro y hy ⟨hyF, hyS⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hyS
    refine ih (Finset.univ.filter fun a => 0 < (y 0).weights a) ?_ ⟨c, ?_⟩ y hy fun a => by simp
    · refine (Finset.ssubset_iff_of_subset fun a ha => ?_).2 ⟨c, hc, ?_⟩
      · by_contra haS
        exact (Finset.mem_filter.1 ha).2.ne' (mem_iInter₂.1 hyF a (Finset.mem_compl.2 haS))
      · simpa using hyc.le
    · simpa using hyc.le)
  by_cases hstay : ∀ᶠ t in atTop, x t ∈ U
  · -- The path stays close to these states.
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hstay.and (eventually_ge_atTop 0))
    obtain ⟨n, hn⟩ := exists_nat_gt (-total u p x T₀ / δ)
    obtain ⟨T, hT, hle⟩ := exists_add_mul_le hR hx (hT₀ T₀ le_rfl).2 (fun t ht => (hT₀ t ht).1) n
    rw [div_lt_iff₀ hδ] at hn
    have hpos : 0 < total u p x T := by linarith
    refine ⟨T, ((hT₀ T₀ le_rfl).2.trans hT).lt_of_ne ?_, hpos⟩
    rintro rfl
    exact hpos.ne' total_zero
  · -- The path comes back again and again to states that use all actions in `S`.
    by_contra! hneg
    have : (atTop ⊓ 𝓟 {t | x t ∉ U} : Filter ℝ).NeBot :=
      frequently_mem_iff_neBot.1 (not_eventually.1 hstay)
    let l := Ultrafilter.of (atTop ⊓ 𝓟 {t | x t ∉ U} : Filter ℝ)
    have hl : (l : Filter ℝ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
    have hlU : ∀ᶠ t in l, x t ∈ Uᶜ :=
      (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)
    have hpos : ∀ᶠ t : ℝ in l, 0 < t := hl (eventually_gt_atTop 0)
    obtain ⟨w, -, hw⟩ := isCompact_univ.ultrafilter_le_nhds (l.map x) (by simp)
    obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (l.map hx.meanState) (by simp)
    replace hw : Tendsto x l (𝓝 w) := hw
    replace hz : Tendsto hx.meanState l (𝓝 z) := hz
    have hwU : w ∈ Uᶜ := hU.isClosed_compl.mem_of_tendsto hw hlU
    have hwF : w ∈ F := hF.mem_of_tendsto hw (hpos.mono fun t ht => hxF t ht.le)
    have hwpos (a : A) (ha : a ∈ S) : 0 < w.weights a := by
      refine (w.weights_nonneg a).lt_of_ne fun h₀ => hwU (hKU ⟨hwF, ?_⟩)
      exact mem_iUnion₂.2 ⟨a, ha, h₀.symm⟩
    have hz₀ (a : A) (ha : a ∉ S) : z.weights a = 0 := by
      refine tendsto_nhds_unique (((hcw a).tendsto z).comp hz)
        (tendsto_const_nhds.congr' (hpos.mono fun T hT => ?_))
      rw [Function.comp_apply, hx.meanState_weights hT]
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le hT.le] at ht
        exact hzero t ht.1 a ha
    have hinv : Tendsto (fun T : ℝ => T⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.mono_left hl
    -- In the average state, all actions in `S` have the same payoff.
    let c (T : ℝ) : ℝ := T⁻¹ * ∫ t in 0..T, (matching u).groupPayoff (x t) (x t)
    have hc (a : A) (ha : a ∈ S) : Tendsto c l (𝓝 ((matching u).payoff z a)) := by
      have h₁ : Tendsto (fun T => T⁻¹ * (Real.log ((x T).weights a) -
          Real.log ((x 0).weights a))) l (𝓝 0) := by
        have h₂ := ((((hcw a).tendsto w).comp hw).log (hwpos a ha).ne').sub_const
          (Real.log ((x 0).weights a))
        simpa using hinv.mul h₂
      have h₃ := (((continuous_payoff_matching u a).tendsto z).comp hz).sub h₁
      rw [sub_zero] at h₃
      refine h₃.congr' (hpos.mono fun T hT => ?_)
      rw [Function.comp_apply, ← hx.payoff_meanState_sub hT ((hS a).2 ha), sub_sub_cancel]
    obtain ⟨a₀, ha₀⟩ : S.Nonempty := by
      by_contra hne
      have h₁ := (x 0).total_of_fintype
      rw [Finset.sum_eq_zero fun a _ => hzero 0 le_rfl a (by simp_all)] at h₁
      exact zero_ne_one h₁
    have hza (a : A) (ha : a ∈ S) : (matching u).payoff z a = (matching u).payoff z a₀ :=
      tendsto_nhds_unique (hc a ha) (hc a₀ ha₀)
    have hzz : (matching u).groupPayoff z z = (matching u).payoff z a₀ := by
      rw [groupPayoff_eq_sum, ← one_mul ((matching u).payoff z a₀), ← z.total_of_fintype,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ S
      · rw [hza a ha]
      · rw [hz₀ a ha, zero_mul, zero_mul]
    have hrest : (matching u).IsReplicatorSolution fun _ => z := by
      refine isReplicatorSolution_const_iff.2 fun a ha => ?_
      rw [hzz]
      exact hza a (by_contra fun haS => Finsupp.mem_support_iff.1 ha (hz₀ a haS))
    -- So the average advantage converges to the advantage at a rest point at the border.
    have hlim : Tendsto (fun T => T⁻¹ * total u p x T) l (𝓝 (gain u p z)) := by
      have h₁ := (((continuous_groupPayoff_left (u := u) (p := p)).tendsto z).comp hz).sub
        (hc a₀ ha₀)
      rw [gain, hzz]
      refine h₁.congr' (hpos.mono fun T hT => ?_)
      have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) : IntervalIntegrable f volume 0 T :=
        (hf.mono fun t (ht : t ∈ Icc 0 T) => ht.1).intervalIntegrable_of_Icc hT.le
      have h₂ : ∫ t in 0..T, (matching u).groupPayoff p (x t) =
          ∑ a, p.weights a * ∫ t in 0..T, (matching u).payoff (x t) a := by
        simp only [groupPayoff_eq_sum]
        rw [intervalIntegral.integral_finsetSum fun a _ =>
          (hint (hx.continuousOn_payoff a)).const_mul _]
        simp only [intervalIntegral.integral_const_mul]
      have h₃ : ContinuousOn (fun t => (matching u).groupPayoff p (x t)) (Ici 0) := by
        simp only [groupPayoff_eq_sum]
        exact continuousOn_finsetSum _ fun a _ =>
          continuousOn_const.mul (hx.continuousOn_payoff a)
      change (matching u).groupPayoff p (hx.meanState T) - c T = _
      simp only [total, gain]
      rw [intervalIntegral.integral_sub (hint h₃) (hint hx.continuousOn_groupPayoff), h₂, mul_sub,
        Finset.mul_sum, groupPayoff_eq_sum]
      simp only [hx.payoff_meanState hT, mul_left_comm, c]
    obtain ⟨T, hT, hT₀⟩ := ((hlim.eventually_const_lt (h z ⟨b, hz₀ b hb⟩ hrest)).and hpos).exists
    exact absurd (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hT₀.le) (hneg T hT₀))
      (not_le.2 hT)

/-! ### Jansen's test -/

/-- The relative entropy of `p` changes by the advantage of `p`. -/
private theorem relEntropy_eq [Fintype A] (hx : (matching u).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) {T : ℝ} (hT : 0 ≤ T) :
    relEntropy p (x T) = relEntropy p (x 0) - total u p x T := by
  have hd (t : ℝ) (ht : 0 ≤ t) := hx.hasDerivWithinAt_relEntropy (p := p) ht fun a _ =>
    hx.weights_pos (continuous_payoff_matching u) (h₀ a) ht
  have h₁ : ∫ t in 0..T, -gain u p (x t) = relEntropy p (x T) - relEntropy p (x 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
      (f := fun t => relEntropy p (x t)) (fun t ht => ?_) (fun t ht => ?_)
      (intervalIntegrable_gain hx le_rfl hT).neg
    · exact (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    · exact ((hd t ht.1.le).mono (Ioi_subset_Ici ht.1.le)).congr_deriv (neg_sub _ _).symm
  rw [intervalIntegral.integral_neg] at h₁
  rw [total]
  linarith

/-- If the relative entropy of `p` is bounded, then the shares have a positive lower bound. -/
private theorem exists_forall_le_weights [Fintype A] (hp : ∀ a, 0 < p.weights a) (D : ℝ) :
    ∃ ε > (0 : ℝ), ∀ y : StdSimplex ℝ A, (∀ a, 0 < y.weights a) → relEntropy p y ≤ D →
      ∀ a, ε ≤ y.weights a := by
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨1, one_pos, fun _ _ _ a => isEmptyElim a⟩
  let E := ∑ a, p.weights a * Real.log (p.weights a)
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => Real.exp (-((D - E) / p.weights a))
  refine ⟨_, Real.exp_pos _, fun y hy hD a => (hb a).trans ?_⟩
  rw [← Real.le_log_iff_exp_le (hy a), neg_le, le_div_iff₀ (hp a)]
  have h₁ : relEntropy p y = E + ∑ a, p.weights a * -Real.log (y.weights a) := by
    rw [relEntropy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.log_div (hp a).ne' (hy a).ne']
    ring
  have h₂ := Finset.single_le_sum (f := fun a => p.weights a * -Real.log (y.weights a))
    (fun a _ => mul_nonneg (hp a).le (neg_nonneg.2
      (Real.log_nonpos (hy a).le (y.weights_apply_le_one a)))) (Finset.mem_univ a)
  linarith

/-- **Jansen's test for permanence.** Let `p` be a state that uses all actions. In random matching,
let `p` earn more against each rest point at the border than this rest point earns against itself.
Then the replicator dynamics are permanent. The border has the states in which some action is not in
use. A rest point is a state in which all actions in use earn the same.

Reference: Hammerstein & Selten, *Game theory and evolutionary biology*, in *Handbook of Game
Theory* 2 (1994), Result 13, after Jansen (1986). -/
theorem isPermanent_of_forall_groupPayoff_lt (hp : ∀ a, 0 < p.weights a)
    (h : ∀ z : StdSimplex ℝ A, (∃ a, z.weights a = 0) →
      (∀ a ∈ z.weights.support, (matching u).payoff z a = (matching u).groupPayoff z z) →
      (matching u).groupPayoff z z < (matching u).groupPayoff p z) :
    (matching u).IsPermanent := by
  classical
  let := Fintype.ofFinite A
  have hK : IsClosed (⋃ a, {w : StdSimplex ℝ A | w.weights a = 0}) :=
    isClosed_iUnion_of_finite fun a =>
      isClosed_eq (StdSimplex.continuous_weights_apply ℝ a) continuous_const
  obtain ⟨U, hU, hKU, R, δ, hδ, hR⟩ := exists_isOpen (u := u) (p := p) hK.isCompact (by
    intro y hy hy₀
    obtain ⟨a, ha⟩ := mem_iUnion.1 hy₀
    refine exists_total_pos (fun z hz hz' => sub_pos.2 (h z hz (isReplicatorSolution_const_iff.1
      hz'))) (Finset.univ.filter fun a => 0 < (y 0).weights a) ⟨a, ?_⟩ y hy fun a => by simp
    simpa using ha.le)
  have hUpos (w : StdSimplex ℝ A) (hw : w ∈ Uᶜ) (a : A) : 0 < w.weights a :=
    (w.weights_nonneg a).lt_of_ne fun h₀ => hw (hKU (mem_iUnion.2 ⟨a, h₀.symm⟩))
  obtain ⟨B, hB⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (f := relEntropy p) fun w hw => (continuousAt_relEntropy fun a _ =>
      hUpos w hw a).continuousWithinAt
  obtain ⟨M, hM₀, hM⟩ := exists_abs_gain_le (u := u) (p := p)
  let R' := max R 1
  have hR₁ : 1 ≤ R' := le_max_right _ _
  have hR' : 0 ≤ R' := zero_le_one.trans hR₁
  obtain ⟨ε, hε, hle⟩ := exists_forall_le_weights hp (B + 2 * (M * R'))
  refine ⟨ε, hε, fun x hx h₀ => ?_⟩
  have hxpos (t : ℝ) (ht : 0 ≤ t) (a : A) :=
    hx.weights_pos (continuous_payoff_matching u) (h₀ a) ht
  have hV (t : ℝ) (ht : 0 ≤ t) := relEntropy_eq (p := p) hx h₀ ht
  -- In a short time, the advantage changes only a little.
  have hshort {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htR : t ≤ s + R') :
      total u p x s - M * R' ≤ total u p x t := by
    have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (f := fun t => gain u p (x t)) fun t _ => hM (x t)
    rw [← intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_gain hx le_rfl (hs.trans hst)) (intervalIntegrable_gain hx le_rfl hs),
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at h₁
    have h₂ := (abs_le.1 h₁).1
    have h₃ : M * (t - s) ≤ M * R' := mul_le_mul_of_nonneg_left (by linarith) hM₀
    simp only [total]
    linarith
  -- The path does not stay close to the border.
  obtain ⟨S, hS, hSU⟩ : ∃ S, 0 ≤ S ∧ x S ∉ U := by
    by_contra! hall
    obtain ⟨n, hn⟩ := exists_nat_gt (relEntropy p (x 0) / δ)
    obtain ⟨T, hT, h₁⟩ := exists_add_mul_le hR hx le_rfl hall n
    rw [div_lt_iff₀ hδ] at hn
    rw [total_zero] at h₁
    have h₂ := relEntropy_nonneg (p := p) (x := x T) fun a _ => hxpos T hT a
    rw [hV T hT] at h₂
    linarith
  filter_upwards [eventually_ge_atTop S] with t ht
  refine hle _ (hxpos t (hS.trans ht)) ?_
  have hcont : ContinuousOn x (Icc S t) :=
    (continuousOn_path hx).mono fun s hs => hS.trans hs.1
  -- Take the last time before `t` at which the path is not close to the border.
  obtain ⟨s, ⟨⟨hSs, hst⟩, hsU⟩, hs⟩ := (isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl)
    inter_subset_left).exists_isGreatest ⟨S, ⟨le_rfl, ht⟩, hSU⟩
  have hs₀ : 0 ≤ s := hS.trans hSs
  have hBs : relEntropy p (x s) ≤ B := (le_abs_self _).trans (hB _ hsU)
  rw [hV s hs₀] at hBs
  rw [hV t (hS.trans ht)]
  have hMR : 0 ≤ M * R' := mul_nonneg hM₀ hR'
  rcases le_total t (s + R') with htR | htR
  · have := hshort hs₀ hst htR
    linarith
  -- After it, take the last time at which the advantage is not smaller than at the time `s + R'`.
  have hJ : ContinuousOn (total u p x) (Icc (s + R') t) := by
    have h₁ : ContinuousOn (fun T => relEntropy p (x 0) - relEntropy p (x T)) (Icc (s + R') t) := by
      refine continuousOn_const.sub fun r hr => ?_
      have hr₀ : 0 ≤ r := by linarith [hr.1]
      exact (continuousAt_relEntropy fun a _ => hxpos r hr₀ a).comp_continuousWithinAt
        ((continuousOn_path hx r hr₀).mono fun q hq => by
          have := hq.1
          change 0 ≤ q
          linarith)
    refine h₁.congr fun r hr => ?_
    simp only [hV r (by linarith [hr.1]), sub_sub_cancel]
  obtain ⟨r, ⟨⟨hsr, hrt⟩, hrJ⟩, hr⟩ := (isCompact_Icc.of_isClosed_subset
    (hJ.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := total u p x (s + R'))))
    inter_subset_left).exists_isGreatest ⟨s + R', ⟨le_rfl, htR⟩, le_rfl⟩
  replace hrJ : total u p x (s + R') ≤ total u p x r := hrJ
  have hr₀ : 0 ≤ r := by linarith
  have h₁ := hshort hs₀ (le_add_of_nonneg_right hR') le_rfl
  rcases le_total t (r + R') with htr | htr
  · have := hshort hr₀ hrt htr
    linarith
  exfalso
  have hrU : x r ∈ U := by
    by_contra hrU
    have h₂ := hs ⟨⟨by linarith, hrt⟩, hrU⟩
    linarith
  obtain ⟨T, hT, hTR, hTδ⟩ := hR _ (hx.shift hr₀) (by simpa using hrU)
  rw [total_shift hx hr₀ hT.le] at hTδ
  have h₂ := hr ⟨⟨by linarith, by linarith [le_max_left R 1]⟩,
    show total u p x (s + R') ≤ total u p x (T + r) by linarith⟩
  linarith

end

end GameTheoryLib.PopulationGame
