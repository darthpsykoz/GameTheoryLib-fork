module

public import GameTheoryLib.MathlibExtras.SimplexFlow
public import GameTheoryLib.Population.ClassStability

import GameTheoryLib.MathlibExtras.GlobalSolution
import GameTheoryLib.MathlibExtras.ShearFlow
import GameTheoryLib.MathlibExtras.SimplexFlowStart
import GameTheoryLib.MathlibExtras.SimplexTopology
import GameTheoryLib.MathlibExtras.Tilt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Which states attract the paths of the replicator dynamics

The agents of a large population belong to different classes. If the payoffs are Lipschitz, then
exactly one path of the replicator dynamics starts at each state
(`exists_isReplicatorPath_and_forall_eq`). Two paths never meet (`IsReplicatorPath.eq_of_eq`). So a
path that does not start at a rest point never reaches one. For each fixed time, the present state
depends continuously on the start (`IsReplicatorPath.eventually_mem`).

A state is *asymptotically stable* if paths that start close to it stay close to it and converge to
it. Each strict equilibrium has this property. Now suppose that the payoffs of a class do not depend
on the choices in this class. Then the converse is true: an asymptotically stable state is a strict
equilibrium, and all agents of a class use the same action (`isAsymptoticallyStable_iff`).

The proof uses volumes. In the logarithms of the ratios of the shares, the speed of a coordinate
does not depend on the choices of the own class. Such a motion cannot shrink volume
(`MathlibExtras.volume_le_of_forall_mem`). But around a state that attracts all paths close to it,
the motion carries a cube into a smaller cube. So there can be no coordinates, and each class uses
only one action.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, page 949, for the definition of an asymptotically stable state. Lasaulce & Tembine,
*Game Theory and Learning for Wireless Networks* (2011), §3.5.4, for the first implication. The
proof of the converse is our own. The argument with volumes is well known.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras MeasureTheory Set
open scoped NNReal Topology

variable {Θ : Type*} {A : Θ → Type*} {G : ClassGame Θ A} {p : ∀ θ, StdSimplex ℝ (A θ)}
  {y z : ℝ → ∀ θ, StdSimplex ℝ (A θ)}

/-! ### One path from each start -/

/-- The rates of the replicator dynamics. -/
private noncomputable def rate (G : ClassGame Θ A) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
    ℝ := (x θ).weights a * (G.payoff x θ a - (x θ).iConvexComb (G.payoff x θ))

private theorem isReplicatorPath_iff : G.IsReplicatorPath y ↔ IsSimplexPath G.rate y := Iff.rfl

section Lipschitz

variable [Fintype Θ] [∀ θ, Fintype (A θ)]

private theorem isLipschitz_rate (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) (θ : Θ)
    (a : A θ) : IsLipschitzOnStates fun x => G.rate x θ a := by
  simp only [rate, iConvexComb_eq_univ_sum]
  exact (IsLipschitzOnStates.weights θ a).mul ((hG θ a).sub
    (IsLipschitzOnStates.sum _ fun b _ => (IsLipschitzOnStates.weights θ b).mul (hG θ b)))

/-- **Two paths move apart, or come closer, at most exponentially.** If the shares on two paths
differ by at most `δ` at the time `s`, then they differ by at most `δ * exp (L * |t - s|)` at the
time `t`. The constant `L` only depends on the game. -/
theorem exists_abs_weights_sub_le (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) :
    ∃ L : ℝ≥0, ∀ y z, G.IsReplicatorPath y → G.IsReplicatorPath z → ∀ s t δ, 0 ≤ s → 0 ≤ t →
      (∀ θ a, |(y s θ).weights a - (z s θ).weights a| ≤ δ) →
        ∀ θ a, |(y t θ).weights a - (z t θ).weights a| ≤ δ * Real.exp (L * |t - s|) :=
  IsSimplexPath.exists_abs_sub_le (isLipschitz_rate hG)

/-- **Paths do not meet.** If two paths of the replicator dynamics are in the same state at one
time, then they are in the same state at each time. -/
theorem IsReplicatorPath.eq_of_eq (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (hy : G.IsReplicatorPath y) (hz : G.IsReplicatorPath z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : y s = z s) : y t = z t :=
  IsSimplexPath.eq_of_eq (isLipschitz_rate hG) hy hz hs ht h

/-- **The present state depends continuously on the start.** A path that starts close to the start
of `y` is close to `y` at the time `t`. -/
theorem IsReplicatorPath.eventually_mem (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (hy : G.IsReplicatorPath y) {t : ℝ} (ht : 0 ≤ t) {U : Set (∀ θ, StdSimplex ℝ (A θ))}
    (hU : U ∈ 𝓝 (y t)) :
    ∀ᶠ x in 𝓝 (y 0), ∀ z, G.IsReplicatorPath z → z 0 = x → z t ∈ U :=
  IsSimplexPath.eventually_mem (isLipschitz_rate hG) hy ht hU

/-- **Existence and uniqueness.** For Lipschitz payoffs, a path of the replicator dynamics starts at
each state, and two such paths are equal at all nonnegative times.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.3, for one class. -/
theorem exists_isReplicatorPath_and_forall_eq
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) (x : ∀ θ, StdSimplex ℝ (A θ)) :
    ∃ y, G.IsReplicatorPath y ∧ y 0 = x ∧
      ∀ z, G.IsReplicatorPath z → z 0 = x → ∀ t, 0 ≤ t → z t = y t := by
  choose K hK using fun q : Σ θ, A θ => hG q.1 q.2
  obtain ⟨y, hy, rfl⟩ := exists_isReplicatorPath (K := ∑ q, |K q|) (fun x z θ a =>
    (hK ⟨θ, a⟩ x z).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun q => |K q|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (⟨θ, a⟩ : Σ θ, A θ))))
          (Finset.sum_nonneg fun _ _ => l1Dist_nonneg _ _))) x
  exact ⟨y, hy, rfl, fun z hz h t ht => hz.eq_of_eq hG hy le_rfl ht h⟩

/-- **Uniform attraction.** Paths that start close to `p` stay in `U`, and all paths that start in
the compact set `K` converge to `p`. Then there is one time after which all paths that start in `K`
are in `U`. -/
theorem exists_forall_mem_of_isCompact (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    {K U : Set (∀ θ, StdSimplex ℝ (A θ))} (hK : IsCompact K)
    (hp : ∀ᶠ x in 𝓝 p, ∀ y, G.IsReplicatorPath y → y 0 = x → ∀ t, 0 ≤ t → y t ∈ U)
    (h : ∀ x ∈ K, ∀ y, G.IsReplicatorPath y → y 0 = x → Tendsto y atTop (𝓝 p)) :
    ∃ T, 0 ≤ T ∧ ∀ y, G.IsReplicatorPath y → y 0 ∈ K → ∀ t, T ≤ t → y t ∈ U :=
  MathlibExtras.exists_forall_mem_of_isCompact (isLipschitz_rate hG) hK hp fun x hx => by
    obtain ⟨y, hy, hyx, -⟩ := exists_isReplicatorPath_and_forall_eq hG x
    exact ⟨y, hy, hyx, h x hx y hy hyx⟩

end Lipschitz

/-! ### Asymptotically stable states -/

/-- Paths of the replicator dynamics that start close to `p` stay close to `p` and converge to `p`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), page 949, for one
class. -/
@[expose] def IsAsymptoticallyStable (G : ClassGame Θ A) (p : ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  (∀ U ∈ 𝓝 p, ∀ᶠ x in 𝓝 p, ∀ y, G.IsReplicatorPath y → y 0 = x → ∀ t, 0 ≤ t → y t ∈ U) ∧
    ∀ᶠ x in 𝓝 p, ∀ y, G.IsReplicatorPath y → y 0 = x → Tendsto y atTop (𝓝 p)

/-- For continuous payoffs, evolutionarily stable states are asymptotically stable. -/
theorem IsEvolutionarilyStable.isAsymptoticallyStable [Fintype Θ] [∀ θ, Finite (A θ)] {w : Θ → ℝ}
    (hp : G.IsEvolutionarilyStable w p) (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (hw : ∀ θ, 0 < w θ) : G.IsAsymptoticallyStable p :=
  ⟨fun _ hU => hp.eventually_forall_mem hG hw hU, hp.eventually_tendsto hG hw⟩

/-- For continuous payoffs, strict equilibria are asymptotically stable. -/
theorem IsStrictEquilibrium.isAsymptoticallyStable [Finite Θ] [∀ θ, Finite (A θ)] {a : ∀ θ, A θ}
    (ha : G.IsStrictEquilibrium a) (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) :
    G.IsAsymptoticallyStable fun θ => .single (a θ) := by
  have := Fintype.ofFinite Θ
  exact (ha.isEvolutionarilyStable (w := fun _ => 1) hG fun _ => one_pos).isAsymptoticallyStable hG
    fun _ => one_pos

/-- A rest point that attracts the paths close to it is the only rest point close to it. -/
theorem IsAsymptoticallyStable.eventually_eq [∀ θ, Finite (A θ)] (h : G.IsAsymptoticallyStable p) :
    ∀ᶠ x in 𝓝 p, G.IsReplicatorPath (fun _ => x) → x = p := by
  have (θ : Θ) : T2Space (StdSimplex ℝ (A θ)) := by
    have := Fintype.ofFinite (A θ)
    exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ (A θ)).t2Space
  exact h.2.mono fun x hx hxr => tendsto_nhds_unique tendsto_const_nhds (hx _ hxr rfl)

section Converse

variable [Fintype Θ] [∀ θ, Fintype (A θ)]

/-- The scores of the actions in use, compared with one action `c θ` for each class. This action
has the score zero, and so do the actions that are not in use. -/
private noncomputable def score (p : ∀ θ, StdSimplex ℝ (A θ)) (c : ∀ θ, A θ)
    (S : {q : Σ θ, A θ // 0 < (p q.1).weights q.2 ∧ q.2 ≠ c q.1} → ℝ) (θ : Θ) (a : A θ) : ℝ := by
  classical exact if h : 0 < (p θ).weights a ∧ a ≠ c θ then S ⟨⟨θ, a⟩, h⟩ else 0

/-- **A stable state uses one action in each class**, if the payoffs of a class do not depend on the
choices in this class. -/
private theorem exists_eq_single (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (hown : ∀ x y θ, (∀ ψ ≠ θ, x ψ = y ψ) → G.payoff x θ = G.payoff y θ)
    (h : G.IsAsymptoticallyStable p) : ∃ a : ∀ θ, A θ, p = fun θ => .single (a θ) := by
  classical
  have hc (θ : Θ) : ∃ c, 0 < (p θ).weights c := by
    obtain ⟨c, hc⟩ := (p θ).support_weights_nonempty
    exact ⟨c, ((p θ).weights_nonneg c).lt_of_ne (Finsupp.mem_support_iff.1 hc).symm⟩
  choose c hc using hc
  let I := {q : Σ θ, A θ // 0 < (p q.1).weights q.2 ∧ q.2 ≠ c q.1}
  by_cases hI : IsEmpty I
  · refine ⟨c, funext fun θ => ?_⟩
    have h₀ (b : A θ) (hb : b ≠ c θ) : (p θ).weights b = 0 := by
      by_contra hne
      exact hI.elim ⟨⟨θ, b⟩, ((p θ).weights_nonneg b).lt_of_ne (Ne.symm hne), hb⟩
    have h₁ := (p θ).total_of_fintype
    rw [Finset.sum_eq_single (c θ) (fun b _ hb => h₀ b hb)
      fun h => absurd (Finset.mem_univ _) h] at h₁
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun b => ?_)
    by_cases hb : b = c θ
    · rw [hb, h₁, StdSimplex.weights_single, Finsupp.single_eq_same]
    · rw [h₀ b hb, StdSimplex.weights_single, Finsupp.single_eq_of_ne hb]
  exfalso
  have hI' : Nonempty I := not_isEmpty_iff.1 hI
  have hscore_le (S T : I → ℝ) (θ : Θ) : ‖score p c S θ - score p c T θ‖ ≤ ‖S - T‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
    simp only [Pi.sub_apply, score]
    split_ifs with ha
    · exact norm_le_pi_norm (S - T) ⟨⟨θ, a⟩, ha⟩
    · simp
  have hscore_c (S : I → ℝ) (θ : Θ) : score p c S θ (c θ) = 0 := dite_eq_right fun h => h.2 rfl
  have hscore (S : I → ℝ) (q : I) : score p c S q.1.1 q.1.2 = S q := dite_eq_left q.2
  -- The state with the scores `S`.
  let x (S : I → ℝ) (θ : Θ) : StdSimplex ℝ (A θ) := tilt (p θ) (score p c S θ)
  have hx₀ : x 0 = p := funext fun θ => by
    have : score p c 0 θ = 0 := funext fun a => by
      simp only [score, Pi.zero_apply]
      split_ifs <;> rfl
    simp only [x, this, tilt_zero]
  have hxd (S T : I → ℝ) : ∑ θ, l1Dist (x S θ) (x T θ) ≤ Fintype.card Θ * 4 * ‖S - T‖ := by
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun θ _ => (l1Dist_tilt_le _ _ _).trans
      (mul_le_mul_of_nonneg_left (hscore_le S T θ) zero_le_four)
  have hxc : Continuous x := continuous_pi fun θ => (continuous_tilt (p θ)).comp <| by
    change Continuous fun S : I → ℝ => score p c S θ
    refine continuous_pi fun a => ?_
    by_cases ha : 0 < (p θ).weights a ∧ a ≠ c θ
    · have h₁ (S : I → ℝ) : score p c S θ a = S ⟨⟨θ, a⟩, ha⟩ := dite_eq_left ha
      simpa only [h₁] using continuous_apply (⟨⟨θ, a⟩, ha⟩ : I)
    · have h₁ (S : I → ℝ) : score p c S θ a = 0 := dite_eq_right ha
      simpa only [h₁] using continuous_const
  -- The speed of the scores.
  let v (S : I → ℝ) (q : I) : ℝ := G.payoff (x S) q.1.1 q.1.2 - G.payoff (x S) q.1.1 (c q.1.1)
  have hL (q : I) : IsLipschitzOnStates fun x => G.payoff x q.1.1 q.1.2 -
      G.payoff x q.1.1 (c q.1.1) := (hG _ _).sub (hG _ _)
  choose C hC using fun q => (hL q).exists_bound
  choose K hK using hL
  let M : ℝ≥0 := ⟨∑ q, |C q|, by positivity⟩
  let L : ℝ≥0 := ⟨∑ q, |K q|, by positivity⟩
  have hM (S : I → ℝ) : ‖v S‖ ≤ M := (pi_norm_le_iff_of_nonneg M.coe_nonneg).2 fun q =>
    (hC q _).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun q => |C q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q)))
  have hv : LipschitzWith (L * (Fintype.card Θ * 4)) v := by
    refine LipschitzWith.of_dist_le_mul fun S T => ?_
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro q
    refine (hK q _ _).trans ?_
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
    rw [mul_assoc]
    exact mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun q => |K q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q))) (hxd S T)
        (Finset.sum_nonneg fun _ _ => l1Dist_nonneg _ _) L.coe_nonneg
  have hvown (S T : I → ℝ) (q : I) (hST : ∀ r ≠ q, S r = T r) : v S q = v T q := by
    have : G.payoff (x S) q.1.1 = G.payoff (x T) q.1.1 := hown _ _ _ fun ψ hψ => by
      have : score p c S ψ = score p c T ψ := funext fun a => by
        simp only [score]
        split_ifs with ha
        · exact hST _ fun heq => hψ (congrArg (fun r : I => r.1.1) heq)
        · rfl
      simp only [x, this]
    simp only [v, this]
  -- A path of the scores gives a path of the replicator dynamics.
  have hpath {s : ℝ → I → ℝ} (hs : ∀ t, 0 ≤ t → HasDerivWithinAt s (v (s t)) (Ici 0) t) :
      G.IsReplicatorPath fun t => x (s t) := by
    intro t ht θ a
    have hd (b : A θ) : HasDerivWithinAt (fun r => score p c (s r) θ b)
        (score p c (v (s t)) θ b) (Ici 0) t := by
      by_cases hb : 0 < (p θ).weights b ∧ b ≠ c θ
      · have h₁ (S : I → ℝ) : score p c S θ b = S ⟨⟨θ, b⟩, hb⟩ := dite_eq_left hb
        simp only [h₁]
        exact hasDerivWithinAt_pi.1 (hs t ht) (⟨⟨θ, b⟩, hb⟩ : I)
      · have h₁ (S : I → ℝ) : score p c S θ b = 0 := dite_eq_right hb
        simp only [h₁]
        exact hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    refine (hasDerivWithinAt_tilt (p θ) hd a).congr_deriv ?_
    have hval (b : A θ) (hb : 0 < (x (s t) θ).weights b) : score p c (v (s t)) θ b =
        G.payoff (x (s t)) θ b - G.payoff (x (s t)) θ (c θ) := by
      have hb' := (weights_tilt_pos_iff _ _ _).1 hb
      by_cases hbc : b = c θ
      · rw [hbc, hscore_c, sub_self]
      · exact dite_eq_left ⟨hb', hbc⟩
    change (x (s t) θ).weights a * (_ - (x (s t) θ).iConvexComb _) = _
    have havg : (x (s t) θ).iConvexComb (score p c (v (s t)) θ) =
        (x (s t) θ).iConvexComb (G.payoff (x (s t)) θ) - G.payoff (x (s t)) θ (c θ) := by
      generalize G.payoff (x (s t)) θ (c θ) = m at hval
      have hm : m = ∑ b, (x (s t) θ).weights b * m := by
        rw [← Finset.sum_mul, (x (s t) θ).total_of_fintype, one_mul]
      rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum, hm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases ((x (s t) θ).weights_nonneg b).eq_or_lt with hb | hb
      · rw [← hb]
        ring
      · rw [hval b hb]
        ring
    rcases ((x (s t) θ).weights_nonneg a).eq_or_lt with ha | ha
    · rw [← ha, zero_mul, zero_mul]
    · rw [havg, hval a ha]
      ring
  -- A cube around the state `p` from which all paths converge to `p`.
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hxc.continuousAt.preimage_mem_nhds (by rw [hx₀]; exact h.2) : _ ∈ 𝓝 (0 : I → ℝ))
  -- If the state is close to `p`, then the scores are small.
  let g (q : I) (z : ∀ θ, StdSimplex ℝ (A θ)) : ℝ :=
    Real.log ((z q.1.1).weights q.1.2 / (p q.1.1).weights q.1.2) -
      Real.log ((z q.1.1).weights (c q.1.1) / (p q.1.1).weights (c q.1.1))
  have hgx (S : I → ℝ) (q : I) : g q (x S) = S q := by
    refine (log_weights_tilt_sub _ _ q.2.1 (hc _)).trans ?_
    rw [hscore, hscore_c, sub_zero]
  have hU : {z | ∀ q, |g q z| < r / 2} ∈ 𝓝 p := by
    refine eventually_all.2 fun q => ?_
    have hw (θ : Θ) (a : A θ) (ha : 0 < (p θ).weights a) : ContinuousAt
        (fun z : ∀ θ, StdSimplex ℝ (A θ) => Real.log ((z θ).weights a / (p θ).weights a)) p :=
      ((((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ)).div_const
        _).continuousAt).log (div_pos ha ha).ne'
    have hg : ContinuousAt (fun z => |g q z|) p := ((hw _ _ q.2.1).sub (hw _ _ (hc _))).abs
    refine hg.eventually_lt_const ?_
    simp only [g, div_self q.2.1.ne', div_self (hc q.1.1).ne', sub_self, abs_zero]
    exact half_pos hr
  obtain ⟨T, hT, hTU⟩ := exists_forall_mem_of_isCompact hG
    ((isCompact_closedBall (0 : I → ℝ) r).image hxc) (h.1 _ hU) (by
      rintro _ ⟨S, hS, rfl⟩
      exact hball hS)
  -- So the motion carries the cube into a smaller cube.
  have hvol := volume_le_of_forall_mem hv hM hvown hT
    (B := Metric.closedBall 0 r) (C := Metric.closedBall 0 (r / 2))
    (isCompact_closedBall _ _) fun S hS => by
      obtain ⟨s, rfl, hs⟩ := exists_forall_hasDerivWithinAt_Ici hv hM S
      refine ⟨s, hs, rfl, ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (half_pos hr).le]
      intro q
      have h₁ := hTU _ (hpath hs) (mem_image_of_mem x hS) T le_rfl q
      rw [hgx] at h₁
      exact h₁.le
  rw [Real.volume_pi_closedBall _ hr.le, Real.volume_pi_closedBall _ (half_pos hr).le] at hvol
  have h₁ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol
  exact h₁.not_gt (pow_lt_pow_left₀ (by linarith) (by linarith) Fintype.card_ne_zero)

/-- **Only strict equilibria attract all paths close to them.** Suppose that the payoffs of each
class are Lipschitz and do not depend on the choices in this class. Then a state is asymptotically
stable for the replicator dynamics if and only if it is a strict equilibrium. -/
theorem isAsymptoticallyStable_iff (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (hown : ∀ x y θ, (∀ ψ ≠ θ, x ψ = y ψ) → G.payoff x θ = G.payoff y θ) :
    G.IsAsymptoticallyStable p ↔ ∃ a, G.IsStrictEquilibrium a ∧ p = fun θ => .single (a θ) := by
  classical
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := exists_eq_single hG hown h
    refine ⟨a, fun θ b hb => lt_of_le_of_ne ?_ fun heq => ?_, rfl⟩
    · have hN := isNashEquilibrium_of_forall_mem (fun θ a => (hG θ a).continuous) (fun x => by
        obtain ⟨y, hy, hyx, -⟩ := exists_isReplicatorPath_and_forall_eq hG x
        exact ⟨y, hy, hyx⟩) h.1 θ (.single b)
      rwa [iConvexComb_single, iConvexComb_single] at hN
    · -- If `b` is equally good, then all mixtures of both actions are rest points.
      let x (ε : ℝ) : ∀ θ, StdSimplex ℝ (A θ) := fun ψ =>
        mix (.single (a ψ))
          (Function.update (fun ψ => StdSimplex.single (a ψ)) θ (StdSimplex.single b) ψ) ε
      have hx : Tendsto x (𝓝[>] 0) (𝓝 fun θ => .single (a θ)) :=
        tendsto_pi_nhds.2 fun ψ => tendsto_mix _ _
      obtain ⟨ε, h₁, hε⟩ := ((hx.eventually h.eventually_eq).and
        (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
      have hε' := Ioo_subset_Icc_self hε
      have hne (ψ : Θ) (hψ : ψ ≠ θ) : x ε ψ = .single (a ψ) := by
        refine StdSimplex.weights_inj.1 (Finsupp.ext fun e => ?_)
        simp only [x]
        rw [Function.update_of_ne hψ, weights_mix _ _ hε']
        ring
      have hθ : x ε θ = mix (.single (a θ)) (.single b) ε := by
        simp only [x, Function.update_self]
      have hpay : G.payoff (x ε) θ = G.payoff (fun ψ => .single (a ψ)) θ := hown _ _ _ hne
      have h₂ := congrFun (h₁ fun t _ ψ e => ?_) θ
      · have h₃ := congrArg (fun q : StdSimplex ℝ (A θ) => q.weights b) h₂
        simp only [hθ, weights_mix _ _ hε', StdSimplex.weights_single, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hb] at h₃
        linarith [hε.1]
      · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_
        beta_reduce
        by_cases hψ : ψ = θ
        · subst hψ
          rw [hpay, hθ, iConvexComb_mix _ _ hε', iConvexComb_single, iConvexComb_single, heq,
            weights_mix _ _ hε', StdSimplex.weights_single, StdSimplex.weights_single]
          by_cases he : e = a ψ
          · rw [he]
            ring
          · by_cases he' : e = b
            · rw [he', heq]
              ring
            · rw [Finsupp.single_eq_of_ne he, Finsupp.single_eq_of_ne he']
              ring
        · rw [hne ψ hψ, iConvexComb_single]
          by_cases he : e = a ψ
          · rw [he, sub_self, mul_zero]
          · rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne he, zero_mul]
  · rintro ⟨a, ha, rfl⟩
    exact ha.isAsymptoticallyStable fun θ a => (hG θ a).continuous

end Converse

end

end GameTheoryLib.ClassGame
