module

public import GameTheoryLib.Population.Replicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GameTheoryLib.Population.Existence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Averages over time in the replicator dynamics

The replicator dynamics do not always converge. For example, the shares can go around in circles.
But for random matching, their averages over time can still converge.

Let no share come close to zero in the long run. Then there is an equilibrium that uses all actions
(`exists_isNashEquilibrium`). If there is only one, then the averages over time converge to it
(`tendsto_timeAverage`). The average payoff over time converges to the payoff of this equilibrium
(`tendsto_timeAverage_payoff`).

The dynamics are *permanent* if there is one lower bound for the shares in the long run for all
paths that use all actions. Then there is exactly one equilibrium that uses all actions
(`IsPermanent.existsUnique_isNashEquilibrium`).

## References

* `[HaSe94]`, §5.2
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} [Finite A] {u : A → A → ℝ} {x : ℝ → StdSimplex ℝ A} {p q : StdSimplex ℝ A}
  {ε : ℝ}

/-- The dynamics are permanent if no action almost disappears in the long run: there is a number
`ε > 0` such that all shares are finally at least `ε`, for each path that uses all actions.

Reference: Hammerstein & Selten, *Game theory and evolutionary biology*, in *Handbook of Game
Theory* 2 (1994), §5.2. -/
@[expose]
def IsPermanent (G : PopulationGame A) : Prop :=
  ∃ ε > (0 : ℝ), ∀ x, G.IsReplicatorSolution x → (∀ a, 0 < (x 0).weights a) →
    ∀ᶠ t in atTop, ∀ a, ε ≤ (x t).weights a

/-! ### Equilibria that use all actions -/

omit [Finite A] in
private theorem payoff_matching [Fintype A] (y : StdSimplex ℝ A) (a : A) :
    (matching u).payoff y a = ∑ b, y.weights b * u a b :=
  iConvexComb_eq_univ_sum _ _

omit [Finite A] in
/-- If all actions have the same payoff, then the state is an equilibrium. -/
private theorem isNash_of_forall_eq {G : PopulationGame A} {c : ℝ} (h : ∀ a, G.payoff p a = c) :
    G.IsNashEquilibrium p := by
  have h₁ : G.payoff p = fun _ => c := funext h
  intro y
  rw [groupPayoff, groupPayoff, h₁, iConvexComb_const, iConvexComb_const]

omit [Finite A] in
private theorem payoff_eq_of_pos {G : PopulationGame A} (h : G.IsNashEquilibrium p)
    (hp : ∀ a, 0 < p.weights a) (a : A) : G.payoff p a = G.groupPayoff p p :=
  h.payoff_eq (Finsupp.mem_support_iff.2 (hp a).ne')

/-! ### The averages -/

namespace IsReplicatorSolution

omit [Finite A] in
private theorem intervalIntegrable_weights {G : PopulationGame A} (hx : G.IsReplicatorSolution x)
    (a : A) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    IntervalIntegrable (fun t => (x t).weights a) MeasureTheory.volume S T :=
  ((hx.continuousOn_weights a).mono
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hS))).intervalIntegrable_of_Icc hST

open Classical in
/-- The state with the average shares until the time `T`. If `T` is not positive, it is the state at
time `0`. -/
noncomputable def meanState {G : PopulationGame A} (hx : G.IsReplicatorSolution x) (T : ℝ) :
    StdSimplex ℝ A :=
  if hT : 0 < T then
    { weights := Finsupp.equivFunOnFinite.symm fun a => T⁻¹ * ∫ t in 0..T, (x t).weights a
      nonneg := fun a => mul_nonneg (inv_nonneg.2 hT.le)
        (intervalIntegral.integral_nonneg hT.le fun t _ => (x t).weights_nonneg a)
      total := by
        let := Fintype.ofFinite A
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ a, T⁻¹ * ∫ t in 0..T, (x t).weights a = 1
        rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun a _ =>
          intervalIntegrable_weights hx a le_rfl hT.le]
        simp only [StdSimplex.total_of_fintype]
        simp [hT.ne'] }
  else x 0

/-- The shares in the average state are the averages of the shares over time. -/
theorem meanState_weights {G : PopulationGame A} (hx : G.IsReplicatorSolution x) {T : ℝ}
    (hT : 0 < T) (a : A) :
    (hx.meanState T).weights a = T⁻¹ * ∫ t in 0..T, (x t).weights a := by
  rw [meanState, dite_eq_left hT]
  rfl

/-- In random matching, the payoff of an action changes continuously along a path. -/
theorem continuousOn_payoff (hx : (matching u).IsReplicatorSolution x) (a : A) :
    ContinuousOn (fun t => (matching u).payoff (x t) a) (Ici 0) := by
  let := Fintype.ofFinite A
  simp only [payoff_matching]
  exact continuousOn_finsetSum _ fun b _ => (hx.continuousOn_weights b).mul continuousOn_const

/-- In random matching, the average payoff changes continuously along a path. -/
theorem continuousOn_groupPayoff (hx : (matching u).IsReplicatorSolution x) :
    ContinuousOn (fun t => (matching u).groupPayoff (x t) (x t)) (Ici 0) := by
  let := Fintype.ofFinite A
  simp only [groupPayoff_eq_sum]
  exact continuousOn_finsetSum _ fun a _ =>
    (hx.continuousOn_weights a).mul (continuousOn_payoff hx a)

/-- In random matching, the payoff of an action in the average state is its average payoff over
time. -/
theorem payoff_meanState (hx : (matching u).IsReplicatorSolution x) {T : ℝ} (hT : 0 < T) (a : A) :
    (matching u).payoff (hx.meanState T) a = T⁻¹ * ∫ t in 0..T, (matching u).payoff (x t) a := by
  let := Fintype.ofFinite A
  simp only [payoff_matching, meanState_weights hx hT]
  rw [intervalIntegral.integral_finsetSum fun b _ =>
    (intervalIntegrable_weights hx b le_rfl hT.le).mul_const _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [intervalIntegral.integral_mul_const, mul_assoc]

/-- Until the time `T`, the average payoff of an action minus the average payoff of the population
is the average growth rate of the share of this action. The action must be in use. -/
theorem payoff_meanState_sub (hx : (matching u).IsReplicatorSolution x)
    {T : ℝ} (hT : 0 < T) {a : A} (ha : 0 < (x 0).weights a) :
    (matching u).payoff (hx.meanState T) a -
        T⁻¹ * ∫ t in 0..T, (matching u).groupPayoff (x t) (x t) =
      T⁻¹ * (Real.log ((x T).weights a) - Real.log ((x 0).weights a)) := by
  have hpos (t : ℝ) (ht : 0 ≤ t) := hx.weights_pos (continuous_payoff_matching u) ha ht
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
      IntervalIntegrable f MeasureTheory.volume 0 T :=
    (hf.mono fun t (ht : t ∈ Icc 0 T) => ht.1).intervalIntegrable_of_Icc hT.le
  have h₁ : ∫ t in 0..T, ((matching u).payoff (x t) a - (matching u).groupPayoff (x t) (x t)) =
      Real.log ((x T).weights a) - Real.log ((x 0).weights a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le
      (f := fun t => Real.log ((x t).weights a)) ?_ (fun t ht => ?_)
      (hint ((continuousOn_payoff hx a).sub (continuousOn_groupPayoff hx)))
    · exact ((hx.continuousOn_weights a).mono Icc_subset_Ici_self).log fun t ht => (hpos t ht.1).ne'
    · have h₂ := (hx t ht.1.le a).log (hpos t ht.1.le).ne'
      refine (h₂.mono (Ioi_subset_Ici ht.1.le)).congr_deriv ?_
      rw [mul_div_cancel_left₀ _ (hpos t ht.1.le).ne']
  rw [intervalIntegral.integral_sub (hint (continuousOn_payoff hx a))
    (hint (continuousOn_groupPayoff hx))] at h₁
  rw [← h₁, mul_sub, payoff_meanState hx hT]

end IsReplicatorSolution

/-- If the shares do not come close to zero, then in the long run each action earns on average as
much as the population. -/
private theorem tendsto_payoff_meanState_sub (hx : (matching u).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (hε : 0 < ε) (h : ∀ᶠ t in atTop, ∀ a, ε ≤ (x t).weights a)
    (a : A) : Tendsto (fun T => (matching u).payoff (hx.meanState T) a -
      T⁻¹ * ∫ t in 0..T, (matching u).groupPayoff (x t) (x t)) atTop (𝓝 0) := by
  have h₁ : ∀ᶠ T in atTop, T⁻¹ * (Real.log ((x T).weights a) - Real.log ((x 0).weights a)) =
      (matching u).payoff (hx.meanState T) a -
        T⁻¹ * ∫ t in 0..T, (matching u).groupPayoff (x t) (x t) :=
    (eventually_gt_atTop 0).mono fun T hT => (hx.payoff_meanState_sub hT (h₀ a)).symm
  refine Tendsto.congr' h₁ (tendsto_inv_atTop_zero.zero_mul_isBoundedUnder_le ?_)
  refine isBoundedUnder_of_eventually_le (a := |Real.log ε| + |Real.log ((x 0).weights a)|)
    (h.mono fun T hT => ?_)
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  have h₂ := Real.log_le_log hε (hT a)
  have h₃ := Real.log_nonpos (hε.le.trans (hT a)) ((x T).weights_apply_le_one a)
  rw [abs_of_nonpos h₃, abs_of_nonpos (h₂.trans h₃)]
  linarith

/-- The averages do not come close to zero. -/
private theorem eventually_le_meanState {G : PopulationGame A} (hx : G.IsReplicatorSolution x)
    (hε : 0 < ε) (h : ∀ᶠ t in atTop, ∀ a, ε ≤ (x t).weights a) :
    ∀ᶠ T in atTop, ∀ a, ε / 2 ≤ (hx.meanState T).weights a := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 h
  let S' := max S 1
  have hS' : 0 < S' := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (2 * S')] with T hT a
  have hT₀ : 0 < T := by linarith
  have hST : S' ≤ T := by linarith
  rw [hx.meanState_weights hT₀, ← div_eq_inv_mul, le_div_iff₀ hT₀,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hx.intervalIntegrable_weights a le_rfl hS'.le) (hx.intervalIntegrable_weights a hS'.le hST)]
  have h₁ : 0 ≤ ∫ t in 0..S', (x t).weights a :=
    intervalIntegral.integral_nonneg hS'.le fun t _ => (x t).weights_nonneg a
  have h₂ : ∫ _t in S'..T, ε ≤ ∫ t in S'..T, (x t).weights a :=
    intervalIntegral.integral_mono_on hST intervalIntegrable_const
      (hx.intervalIntegrable_weights a hS'.le hST)
      fun t ht => hS t ((le_max_left _ _).trans ht.1) a
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
  nlinarith

/-- Each limit of the averages is an equilibrium that uses all actions. -/
private theorem isNash_of_tendsto (hx : (matching u).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (hε : 0 < ε) (h : ∀ᶠ t in atTop, ∀ a, ε ≤ (x t).weights a)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop) (hz : Tendsto hx.meanState l (𝓝 p)) :
    (matching u).IsNashEquilibrium p ∧ ∀ a, 0 < p.weights a := by
  constructor
  · rcases isEmpty_or_nonempty A with _ | ⟨⟨b⟩⟩
    · exact isNash_of_forall_eq (c := 0) fun a => isEmptyElim a
    refine isNash_of_forall_eq (c := (matching u).payoff p b) fun a => ?_
    have h₁ := ((tendsto_payoff_meanState_sub hx h₀ hε h a).sub
      (tendsto_payoff_meanState_sub hx h₀ hε h b)).mono_left hl
    simp only [sub_sub_sub_cancel_right, sub_zero] at h₁
    have h₂ (a : A) := ((continuous_payoff_matching u a).tendsto p).comp hz
    exact sub_eq_zero.1 (tendsto_nhds_unique ((h₂ a).sub (h₂ b)) h₁)
  · intro a
    refine (half_pos hε).trans_le (ge_of_tendsto
      (((StdSimplex.continuous_weights_apply ℝ a).tendsto p).comp hz) ?_)
    exact ((eventually_le_meanState hx hε h).filter_mono hl).mono fun T hT => hT a

namespace IsReplicatorSolution

/-- **A path that keeps all actions shows an equilibrium.** If no share comes close to zero in the
long run, then there is an equilibrium that uses all actions. -/
theorem exists_isNashEquilibrium (hx : (matching u).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (hε : 0 < ε) (h : ∀ᶠ t in atTop, ∀ a, ε ≤ (x t).weights a) :
    ∃ p, (matching u).IsNashEquilibrium p ∧ ∀ a, 0 < p.weights a := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := hx.meanState) (by simp)
  obtain ⟨U, hU, hUp⟩ := mapClusterPt_iff_ultrafilter.1 hp
  exact ⟨p, isNash_of_tendsto hx h₀ hε h hU hUp⟩

private theorem tendsto_meanState (hx : (matching u).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (hε : 0 < ε) (h : ∀ᶠ t in atTop, ∀ a, ε ≤ (x t).weights a)
    (hp : ∀ q, (matching u).IsNashEquilibrium q → (∀ a, 0 < q.weights a) → q = p) :
    Tendsto hx.meanState atTop (𝓝 p) := by
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun q _ hq => ?_
  obtain ⟨U, hU, hUq⟩ := mapClusterPt_iff_ultrafilter.1 hq
  obtain ⟨h₁, h₂⟩ := isNash_of_tendsto hx h₀ hε h hU hUq
  exact hp q h₁ h₂

/-- **The averages over time converge.** Let `p` be the only equilibrium that uses all actions. If
no share comes close to zero in the long run, then the average of each share over time converges to
its share in `p`.

Reference: Hammerstein & Selten, *Game theory and evolutionary biology*, in *Handbook of Game
Theory* 2 (1994), Result 11, after Schuster et al. (1981). -/
theorem tendsto_timeAverage (hx : (matching u).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (hε : 0 < ε) (h : ∀ᶠ t in atTop, ∀ a, ε ≤ (x t).weights a)
    (hp : ∀ q, (matching u).IsNashEquilibrium q → (∀ a, 0 < q.weights a) → q = p) (a : A) :
    Tendsto (fun T => T⁻¹ * ∫ t in 0..T, (x t).weights a) atTop (𝓝 (p.weights a)) :=
  (((StdSimplex.continuous_weights_apply ℝ a).tendsto p).comp
    (tendsto_meanState hx h₀ hε h hp)).congr' ((eventually_gt_atTop 0).mono fun _ hT =>
      meanState_weights hx hT a)

/-- **The average payoff over time** converges to the payoff of the equilibrium. -/
theorem tendsto_timeAverage_payoff (hx : (matching u).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (hε : 0 < ε) (h : ∀ᶠ t in atTop, ∀ a, ε ≤ (x t).weights a)
    (hp : ∀ q, (matching u).IsNashEquilibrium q → (∀ a, 0 < q.weights a) → q = p) :
    Tendsto (fun T => T⁻¹ * ∫ t in 0..T, (matching u).groupPayoff (x t) (x t)) atTop
      (𝓝 ((matching u).groupPayoff p p)) := by
  have hlim := tendsto_meanState hx h₀ hε h hp
  obtain ⟨h₁, h₂⟩ := isNash_of_tendsto hx h₀ hε h le_rfl hlim
  obtain ⟨a⟩ : Nonempty A := by
    by_contra hA
    have := not_nonempty_iff.1 hA
    let := Fintype.ofFinite A
    simpa using (x 0).total_of_fintype
  have h₃ := (((continuous_payoff_matching u a).tendsto p).comp hlim).sub
    (tendsto_payoff_meanState_sub hx h₀ hε h a)
  rw [sub_zero, payoff_eq_of_pos h₁ h₂] at h₃
  exact h₃.congr fun T => sub_sub_cancel _ _

end IsReplicatorSolution

/-! ### Permanence -/

namespace IsPermanent

/-- Two equilibria that use all actions are on a line of such equilibria. The line comes close to
the border, so the dynamics are not permanent. -/
private theorem eq_of_isNash (h : (matching u).IsPermanent) (hp : (matching u).IsNashEquilibrium p)
    (hq : (matching u).IsNashEquilibrium q) (hp₀ : ∀ a, 0 < p.weights a)
    (hq₀ : ∀ a, 0 < q.weights a) : p = q := by
  let := Fintype.ofFinite A
  obtain ⟨ε, hε, h⟩ := h
  have key {y : StdSimplex ℝ A} (hy : (matching u).IsNashEquilibrium y)
      (hy₀ : ∀ a, 0 < y.weights a) (a : A) : ε ≤ y.weights a := by
    obtain ⟨t, ht⟩ := (h _ hy.isReplicatorSolution hy₀).exists
    exact ht a
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, q.weights a < p.weights a := by
    by_contra! hle
    have h₁ : ∑ a, p.weights a = ∑ a, q.weights a := by
      rw [StdSimplex.total_of_fintype, StdSimplex.total_of_fintype]
    exact hne (StdSimplex.weights_inj.1 (Finsupp.ext fun a =>
      (Finset.sum_eq_sum_iff_of_le fun a _ => hle a).1 h₁ a (Finset.mem_univ a)))
  have : Nonempty A := ⟨a⟩
  let w (s : ℝ) (b : A) : ℝ := p.weights b + s * (q.weights b - p.weights b)
  let f (s : ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (w s)
  have hf : Continuous f := Continuous.finset_inf'_apply _ fun b _ => by fun_prop
  have hd : 0 < p.weights a - q.weights a := sub_pos.2 ha
  have hS : f (p.weights a / (p.weights a - q.weights a)) ≤ 0 := by
    refine (Finset.inf'_le _ (Finset.mem_univ a)).trans_eq ?_
    simp only [w]
    field_simp
    ring
  have h₀ : ε ≤ f 0 := Finset.le_inf' _ _ fun b _ => by simpa [w] using key hp hp₀ b
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (div_nonneg (hp₀ a).le hd.le) hf.continuousOn
    (show ε / 2 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  have hw (b : A) : ε / 2 ≤ w s b := hs.symm.trans_le (Finset.inf'_le _ (Finset.mem_univ b))
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (w s)
  let y : StdSimplex ℝ A :=
    { weights := Finsupp.equivFunOnFinite.symm (w s)
      nonneg := fun b => (half_pos hε).le.trans (hw b)
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ b, (p.weights b + s * (q.weights b - p.weights b)) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          StdSimplex.total_of_fintype, StdSimplex.total_of_fintype]
        ring }
  have hy : (matching u).IsNashEquilibrium y := by
    refine isNash_of_forall_eq (c := (matching u).groupPayoff p p +
      s * ((matching u).groupPayoff q q - (matching u).groupPayoff p p)) fun c => ?_
    rw [← payoff_eq_of_pos hp hp₀ c, ← payoff_eq_of_pos hq hq₀ c]
    simp only [payoff_matching]
    change ∑ b, (p.weights b + s * (q.weights b - p.weights b)) * u c b = _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h₁ : ε ≤ w s b := key hy (fun b => (half_pos hε).trans_le (hw b)) b
  have h₂ : w s b = ε / 2 := hb.symm.trans hs
  linarith

/-- **Permanence gives exactly one equilibrium** that uses all actions.

Reference: Hammerstein & Selten, *Game theory and evolutionary biology*, in *Handbook of Game
Theory* 2 (1994), Result 12, after Hofbauer & Sigmund (1988). -/
theorem existsUnique_isNashEquilibrium [Nonempty A] (h : (matching u).IsPermanent) :
    ∃! p, (matching u).IsNashEquilibrium p ∧ ∀ a, 0 < p.weights a := by
  let := Fintype.ofFinite A
  obtain ⟨K, hK⟩ := (Set.finite_range fun s : A × A => |u s.1 s.2|).bddAbove
  have hK' : (matching u).IsLipschitz K := isLipschitz_matching fun a b => hK ⟨(a, b), rfl⟩
  obtain ⟨x, hx, hx₀⟩ := hK'.exists_isReplicatorSolution .barycenter
  have h₀ (a : A) : 0 < (x 0).weights a := by
    rw [hx₀, StdSimplex.weights_barycenter_apply]
    positivity
  obtain ⟨ε, hε, hall⟩ := id h
  obtain ⟨p, hp, hp₀⟩ := hx.exists_isNashEquilibrium h₀ hε (hall x hx h₀)
  exact ⟨p, ⟨hp, hp₀⟩, fun q hq => h.eq_of_isNash hq.1 hp hq.2 hp₀⟩

/-- **Permanence and averages.** If the dynamics are permanent and `p` is an equilibrium that uses
all actions, then the averages over time converge to `p`, for each path that uses all actions.

Reference: Hammerstein & Selten, *Game theory and evolutionary biology*, in *Handbook of Game
Theory* 2 (1994), Result 12, after Hofbauer & Sigmund (1988). -/
theorem tendsto_timeAverage (h : (matching u).IsPermanent) (hp : (matching u).IsNashEquilibrium p)
    (hp₀ : ∀ a, 0 < p.weights a) (hx : (matching u).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (a : A) :
    Tendsto (fun T => T⁻¹ * ∫ t in 0..T, (x t).weights a) atTop (𝓝 (p.weights a)) := by
  obtain ⟨ε, hε, hall⟩ := id h
  exact hx.tendsto_timeAverage h₀ hε (hall x hx h₀)
    (fun q hq hq₀ => h.eq_of_isNash hq hp hq₀ hp₀) a

end IsPermanent

end

end GameTheoryLib.PopulationGame
