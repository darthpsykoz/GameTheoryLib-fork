module

public import GameTheoryLib.Population.ClassRevision

import GameTheoryLib.MathlibExtras.Dissipation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice

/-!
# The best response dynamics

In the best response dynamics, some members of each class change their action at each time, and they
choose a best action for the present state. So the state of the class moves in the direction of a
best reply. There can be several best replies, and the best reply can jump. Therefore, a path only
needs to have this direction at almost all times (`IsBestResponsePath`).

A path rests at a state exactly if the state is an equilibrium (`isBestResponsePath_const_iff`). If
the payoffs are Lipschitz, then a path starts at each state (`exists_isBestResponsePath`). In a
potential game, all limit points of a path are equilibria
(`IsBestResponsePath.isNashEquilibrium_of_mapClusterPt`). In load games where the common part of the
payoff falls with the load, the loads converge from each start (`IsBestResponsePath.tendsto_loads`).

For the existence, let the agents also choose actions that are almost best. Then the rates are
continuous, and there are paths. Take a limit of these paths. If an action is not a best one at the
time `t`, then it is not chosen for a short time after `t` in the approximations. So its share falls
at the rate of its size, and this is also true in the limit.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.64). The book has no proofs.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras MeasureTheory Set
open scoped NNReal Topology

variable {Θ : Type*} {A : Θ → Type*} {G : ClassGame Θ A} {x z : ∀ θ, StdSimplex ℝ (A θ)}
  {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)}

/-- The choices `q` are a best reply of the class `θ` in the state `x`. -/
@[expose] def IsBestReply (G : ClassGame Θ A) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ)
    (q : StdSimplex ℝ (A θ)) : Prop :=
  ∀ p : StdSimplex ℝ (A θ), p.iConvexComb (G.payoff x θ) ≤ q.iConvexComb (G.payoff x θ)

/-- A best reply only uses actions with the highest payoff. -/
theorem isBestReply_iff_forall_mem_support {θ : Θ} {q : StdSimplex ℝ (A θ)} :
    G.IsBestReply x θ q ↔ ∀ a ∈ q.weights.support, ∀ b, G.payoff x θ b ≤ G.payoff x θ a :=
  iConvexComb_max_iff q (G.payoff x θ)

/-- A state is an equilibrium if and only if each class uses a best reply. -/
theorem isNashEquilibrium_iff_forall_isBestReply :
    G.IsNashEquilibrium x ↔ ∀ θ, G.IsBestReply x θ (x θ) :=
  Iff.rfl

/-- **The best response dynamics.** The path `y` is Lipschitz in time. At almost all times, the
state of each class moves in the direction of a best reply for the present state.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.64), with all masses equal to one. -/
@[expose] def IsBestResponsePath (G : ClassGame Θ A) (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  (∃ K : ℝ, ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → ∀ θ a,
    |(y s θ).weights a - (y t θ).weights a| ≤ K * |s - t|) ∧
  ∀ᵐ t : ℝ, 0 < t → ∀ θ, ∃ q, G.IsBestReply (y t) θ q ∧
    ∀ a, HasDerivAt (fun s => (y s θ).weights a) (q.weights a - (y t θ).weights a) t

/-- **Rest points.** A path can stay at a state if and only if this state is an equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), the
statement after equation (3.64). -/
theorem isBestResponsePath_const_iff :
    G.IsBestResponsePath (fun _ => x) ↔ G.IsNashEquilibrium x := by
  constructor
  · rintro ⟨-, h⟩
    have h₁ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ θ, ∃ q, G.IsBestReply x θ q ∧
        ∀ a, HasDerivAt (fun _ : ℝ => (x θ).weights a) (q.weights a - (x θ).weights a) t :=
      (ae_restrict_iff' measurableSet_Ioi).2 h
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := by
      rw [ae_neBot]
      simp [Measure.restrict_eq_zero]
    obtain ⟨t, ht⟩ := h₁.exists
    intro θ
    obtain ⟨q, hq, hd⟩ := ht θ
    have : q = x θ := StdSimplex.weights_inj.1 (Finsupp.ext fun a =>
      sub_eq_zero.1 ((hd a).unique (hasDerivAt_const t _)))
    exact this ▸ hq
  · intro h
    refine ⟨⟨0, by simp⟩, .of_forall fun t _ θ => ⟨x θ, h θ, fun a => ?_⟩⟩
    rw [sub_self]
    exact hasDerivAt_const t _

/-! ### Existence -/

section Existence

variable [∀ θ, Fintype (A θ)]

/-- This number is `δ` if `a` is a best action, and it is zero if `a` is worse by at least `δ`. -/
private def bump (G : ClassGame Θ A) (δ : ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) : ℝ :=
  max 0 (δ - ∑ b, max 0 (G.payoff x θ b - G.payoff x θ a))

private theorem bump_nonneg (δ : ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
    0 ≤ G.bump δ x θ a :=
  le_max_left _ _

private theorem bump_eq_zero {δ : ℝ} {θ : Θ} {a b : A θ}
    (h : δ ≤ G.payoff x θ b - G.payoff x θ a) : G.bump δ x θ a = 0 := by
  refine max_eq_left (sub_nonpos.2 (h.trans ((le_max_right 0 _).trans ?_)))
  exact Finset.single_le_sum (f := fun b => max 0 (G.payoff x θ b - G.payoff x θ a))
    (fun _ _ => le_max_left _ _) (Finset.mem_univ b)

private theorem le_sum_bump [∀ θ, Nonempty (A θ)] (δ : ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) :
    δ ≤ ∑ a, G.bump δ x θ a := by
  obtain ⟨m, hm⟩ := Finite.exists_max (G.payoff x θ)
  refine le_trans ?_ (Finset.single_le_sum (f := G.bump δ x θ) (fun a _ => bump_nonneg δ x θ a)
    (Finset.mem_univ m))
  rw [bump, Finset.sum_eq_zero fun b _ => max_eq_left (sub_nonpos.2 (hm b)), sub_zero]
  exact le_max_right _ _

/-- An almost best choice. It is continuous in the state. -/
private noncomputable def almostBest (G : ClassGame Θ A) (δ : ℝ) (x : ∀ θ, StdSimplex ℝ (A θ))
    (θ : Θ) (_b a : A θ) : ℝ :=
  G.bump δ x θ a * (∑ c, G.bump δ x θ c)⁻¹

private theorem almostBest_nonneg (δ : ℝ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (b a : A θ) :
    0 ≤ G.almostBest δ x θ b a :=
  mul_nonneg (bump_nonneg _ _ _ _)
    (inv_nonneg.2 (Finset.sum_nonneg fun _ _ => bump_nonneg _ _ _ _))

private theorem drift_almostBest [∀ θ, Nonempty (A θ)] {δ : ℝ} (hδ : 0 < δ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) : drift (G.almostBest δ) x θ a =
      G.bump δ x θ a * (∑ c, G.bump δ x θ c)⁻¹ - (x θ).weights a := by
  simp only [drift, PopulationGame.drift, almostBest]
  rw [← Finset.sum_mul, (x θ).total_of_fintype, one_mul, ← Finset.sum_mul,
    mul_inv_cancel₀ (hδ.trans_le (le_sum_bump δ x θ)).ne', mul_one]

variable [Fintype Θ]

private theorem isLipschitz_almostBest [∀ θ, Nonempty (A θ)]
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) {δ : ℝ} (hδ : 0 < δ) (θ : Θ)
    (b a : A θ) : IsLipschitzOnStates fun x => G.almostBest δ x θ b a := by
  have h₁ (a : A θ) : IsLipschitzOnStates fun x => G.bump δ x θ a :=
    ((IsLipschitzOnStates.const δ).sub (IsLipschitzOnStates.sum _ fun b _ =>
      ((hG θ b).sub (hG θ a)).max_zero)).max_zero
  refine (h₁ a).mul ((IsLipschitzOnStates.sum _ fun c _ => h₁ c).comp (h := fun r => r⁻¹)
    (C := (δ * δ)⁻¹) fun x y => ?_)
  have hx := le_sum_bump (G := G) δ x θ
  have hy := le_sum_bump (G := G) δ y θ
  rw [inv_sub_inv (hδ.trans_le hx).ne' (hδ.trans_le hy).ne', abs_div, abs_sub_comm, div_eq_inv_mul,
    abs_of_pos (mul_pos (hδ.trans_le hx) (hδ.trans_le hy))]
  have := hδ.le.trans hx
  gcongr

private theorem exp_mul_monotone {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (hf' : ∀ t, 0 ≤ t → -f t ≤ f' t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Real.exp s * f s ≤ Real.exp t * f t := by
  have h (r : ℝ) (hr : 0 ≤ r) := (Real.hasDerivAt_exp r).hasDerivWithinAt.fun_mul (hf r hr)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun r hr => (h r hr).continuousWithinAt)
    (fun r hr => (h r (interior_subset hr)).mono interior_subset) (fun r hr => ?_) hs
    (hs.trans hst) hst
  rw [← mul_add]
  exact mul_nonneg (Real.exp_pos r).le (by linarith [hf' r (interior_subset hr)])

/-- **Existence.** If the payoffs are Lipschitz in the state, then a path of the best response
dynamics starts at each state. -/
theorem exists_isBestResponsePath (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a)
    (p : ∀ θ, StdSimplex ℝ (A θ)) : ∃ y, G.IsBestResponsePath y ∧ y 0 = p := by
  have hne (θ : Θ) : Nonempty (A θ) := by
    by_contra hA
    have := not_nonempty_iff.1 hA
    simpa using (p θ).total_of_fintype
  -- Paths for almost best choices, and their limit.
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := Nat.one_div_pos_of_nat
  have hδ₀ : Tendsto δ (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  choose u hu hu₀ using fun n => exists_isRevisionPath
    (fun θ => isLipschitz_almostBest hG (hδ n) θ) (almostBest_nonneg (δ n)) p
  have hlim (t : ℝ) : ∃ q, Tendsto (fun n => u n t) (hyperfilter ℕ : Filter ℕ) (𝓝 q) := by
    obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun n => u n t) univ_mem
    exact ⟨q, hq⟩
  choose y hy using hlim
  have hyw (t : ℝ) (θ : Θ) (a : A θ) : Tendsto (fun n => (u n t θ).weights a)
      (hyperfilter ℕ : Filter ℕ) (𝓝 ((y t θ).weights a)) :=
    (((StdSimplex.continuous_weights_apply ℝ a).comp
      (continuous_apply (A := fun θ => StdSimplex ℝ (A θ)) θ)).tendsto _).comp (hy t)
  -- The speed is at most one.
  have hd (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (θ : Θ) (a : A θ) := by
    have := hu n t ht θ a
    rwa [drift_almostBest (hδ n)] at this
  have hc₀ (n : ℕ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
      0 ≤ G.bump (δ n) x θ a * (∑ c, G.bump (δ n) x θ c)⁻¹ := almostBest_nonneg (δ n) x θ a a
  have hc₁ (n : ℕ) (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
      G.bump (δ n) x θ a * (∑ c, G.bump (δ n) x θ c)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (Finset.single_le_sum (f := G.bump (δ n) x θ)
      (fun _ _ => bump_nonneg _ _ _ _) (Finset.mem_univ a))
        (Finset.sum_nonneg fun _ _ => bump_nonneg _ _ _ _)
  have hspeed (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) (θ : Θ) (a : A θ) :
      |(u n s θ).weights a - (u n t θ).weights a| ≤ 1 * |s - t| :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun s => (u n s θ).weights a) (fun r hr => hd n r hr θ a) (fun r _ => by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [hc₀ n (u n r) θ a, (u n r θ).weights_apply_le_one a]
        · linarith [hc₁ n (u n r) θ a, (u n r θ).weights_nonneg a]) (convex_Ici 0) ht hs
  have hlip (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) (θ : Θ) (a : A θ) :
      |(y s θ).weights a - (y t θ).weights a| ≤ 1 * |s - t| :=
    le_of_tendsto' ((hyw s θ a).sub (hyw t θ a)).abs fun n => hspeed n s hs t ht θ a
  refine ⟨y, ⟨⟨1, hlip⟩, ?_⟩, funext fun θ => StdSimplex.weights_inj.1 (Finsupp.ext fun a =>
    tendsto_nhds_unique (hyw 0 θ a) (by simp only [hu₀, tendsto_const_nhds_iff]))⟩
  -- Almost everywhere, all shares have a derivative.
  have hdiff : ∀ᵐ t : ℝ, ∀ q : Σ θ, A θ, 0 < t →
      DifferentiableAt ℝ (fun s => (y s q.1).weights q.2) t := by
    refine ae_all_iff.2 fun q => ?_
    have h₁ : LipschitzOnWith 1 (fun s => (y s q.1).weights q.2) (Ici 0) :=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht => hlip s hs t ht q.1 q.2
    filter_upwards [h₁.ae_differentiableWithinAt_of_mem_real] with t h ht
    exact (h ht.le).differentiableAt (Ici_mem_nhds ht)
  filter_upwards [hdiff] with t ht ht₀ θ
  have hv (a : A θ) := (ht ⟨θ, a⟩ ht₀).hasDerivAt
  let q (a : A θ) : ℝ := (y t θ).weights a + deriv (fun s => (y s θ).weights a) t
  -- The shares times `exp t` do not fall.
  have hmono (a : A θ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
      Real.exp r * (y r θ).weights a ≤ Real.exp s * (y s θ).weights a :=
    le_of_tendsto_of_tendsto' ((hyw r θ a).const_mul _) ((hyw s θ a).const_mul _) fun n =>
      exp_mul_monotone (fun r hr => hd n r hr θ a)
        (fun r _ => by linarith [hc₀ n (u n r) θ a]) hr hrs
  have hexp (a : A θ) : HasDerivAt (fun s => Real.exp s * (y s θ).weights a)
      (Real.exp t * q a) t :=
    ((Real.hasDerivAt_exp t).fun_mul (hv a)).congr_deriv (mul_add _ _ _).symm
  have hq₀ (a : A θ) : 0 ≤ q a := by
    have h₁ : 0 ≤ Real.exp t * q a := by
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
        (hexp a).hasDerivWithinAt) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 (hmono a ht₀.le (le_of_lt hs))) (sub_nonneg.2 (le_of_lt hs))
    exact nonneg_of_mul_nonneg_right h₁ (Real.exp_pos t)
  have hq₁ : ∑ a, q a = 1 := by
    have h₁ : HasDerivAt (fun s => ∑ a, (y s θ).weights a)
        (∑ a, deriv (fun s => (y s θ).weights a) t) t := HasDerivAt.fun_sum fun a _ => hv a
    simp only [StdSimplex.total_of_fintype] at h₁
    rw [Finset.sum_add_distrib, h₁.unique (hasDerivAt_const t _), add_zero,
      StdSimplex.total_of_fintype]
  let Q : StdSimplex ℝ (A θ) :=
    { weights := Finsupp.equivFunOnFinite.symm q
      nonneg := hq₀
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact hq₁ }
  refine ⟨Q, isBestReply_iff_forall_mem_support.2 fun a ha b => ?_, fun a =>
    (hv a).congr_deriv (show _ = q a - _ by simp only [q]; ring)⟩
  -- An action that is not a best one is not chosen for a short time after `t`.
  by_contra! hlt
  refine Finsupp.mem_support_iff.1 ha ?_
  change q a = 0
  let g (x : ∀ θ, StdSimplex ℝ (A θ)) : ℝ := G.payoff x θ b - G.payoff x θ a
  have hg : IsLipschitzOnStates g := (hG θ b).sub (hG θ a)
  let c := g (y t) / 4
  have hc : 0 < c := div_pos (sub_pos.2 hlt) four_pos
  obtain ⟨C, hC⟩ := hg
  let N : ℝ := ∑ ψ, (Fintype.card (A ψ) : ℝ)
  have hN : 0 ≤ N := by positivity
  let h := c / (|C| * N + 1)
  have hh : 0 < h := by positivity
  have hsmall : |C| * (N * h) ≤ c := by
    rw [← mul_assoc]
    simp only [h]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ s ∈ Icc t (t + h),
      G.bump (δ n) (u n s) θ a = 0 := by
    have h₁ : Tendsto (fun n => g (u n t)) (hyperfilter ℕ : Filter ℕ) (𝓝 (g (y t))) :=
      ((IsLipschitzOnStates.continuous ⟨C, hC⟩).tendsto _).comp (hy t)
    filter_upwards [h₁.eventually_const_lt (show 2 * c < g (y t) by simp only [c]; linarith),
      hδ₀.eventually_lt_const hc] with n hn hn' s hs
    refine bump_eq_zero (b := b) ?_
    have hs₀ : 0 ≤ s := ht₀.le.trans hs.1
    have h₂ : ∑ ψ, l1Dist (u n s ψ) (u n t ψ) ≤ N * h := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ψ _ => (Finset.sum_le_sum fun a _ =>
        hspeed n s hs₀ t ht₀.le ψ a).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul,
        abs_of_nonneg (sub_nonneg.2 hs.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) (Nat.cast_nonneg _)
    have h₃ : |g (u n s) - g (u n t)| ≤ c :=
      (hC _ _).trans ((mul_le_mul (le_abs_self C) h₂ (Finset.sum_nonneg fun _ _ =>
        l1Dist_nonneg _ _) (abs_nonneg C)).trans hsmall)
    change δ n ≤ g (u n s)
    linarith [(abs_le.1 h₃).1]
  have hconst (s : ℝ) (hs : s ∈ Icc t (t + h)) :
      Real.exp s * (y s θ).weights a = Real.exp t * (y t θ).weights a := by
    refine tendsto_nhds_unique_of_eventuallyEq ((hyw s θ a).const_mul _)
      ((hyw t θ a).const_mul _) ?_
    filter_upwards [hev] with n hn
    have h₁ (r : ℝ) (hr : r ∈ Icc t (t + h)) : HasDerivWithinAt
        (fun s => Real.exp s * (u n s θ).weights a) 0 (Icc t (t + h)) r := by
      refine (((Real.hasDerivAt_exp r).hasDerivWithinAt.fun_mul
        (hd n r (ht₀.le.trans hr.1) θ a)).congr_deriv ?_).mono
          fun s hs => ht₀.le.trans hs.1
      rw [hn r hr]
      ring
    have h₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := 0) h₁
      (fun _ _ => by simp) (convex_Icc _ _) ⟨le_rfl, by linarith⟩ hs
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h₂
  have hzero : HasDerivWithinAt (fun s => Real.exp s * (y s θ).weights a) 0 (Icc t (t + h)) t :=
    (hasDerivWithinAt_const t _ _).congr hconst rfl
  have := (uniqueDiffOn_Icc (by linarith) t ⟨le_rfl, by linarith⟩).eq_deriv _
    (hexp a).hasDerivWithinAt hzero
  exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos t).ne'

end Existence

/-! ### Potential games -/

section Potential

variable [Fintype Θ] [∀ θ, Fintype (A θ)] {w : Θ → ℝ} {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ}

omit [Fintype Θ] in
/-- The highest payoff of the class `θ` in the state `x`. -/
private noncomputable def top [∀ θ, Nonempty (A θ)] (G : ClassGame Θ A)
    (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (G.payoff x θ)

/-- This is what all classes together can gain in the state `x`, with the weights `w`. -/
private noncomputable def gain [∀ θ, Nonempty (A θ)] (G : ClassGame Θ A) (w : Θ → ℝ)
    (x : ∀ θ, StdSimplex ℝ (A θ)) : ℝ :=
  ∑ θ, w θ * (G.top x θ -
    (x θ).iConvexComb (G.payoff x θ))

omit [Fintype Θ] in
private theorem le_top [∀ θ, Nonempty (A θ)] (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
    G.payoff x θ a ≤ G.top x θ :=
  Finset.le_sup' (G.payoff x θ) (Finset.mem_univ a)

omit [Fintype Θ] in
private theorem iConvexComb_le_sup [∀ θ, Nonempty (A θ)] (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ)
    (q : StdSimplex ℝ (A θ)) : q.iConvexComb (G.payoff x θ) ≤
      G.top x θ := by
  rw [iConvexComb_eq_univ_sum]
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (le_top x θ a) (q.weights_nonneg a)).trans_eq ?_
  rw [← Finset.sum_mul, q.total_of_fintype, one_mul]

omit [Fintype Θ] in
private theorem IsBestReply.eq_sup [∀ θ, Nonempty (A θ)] {θ : Θ} {q : StdSimplex ℝ (A θ)}
    (hq : G.IsBestReply x θ q) : q.iConvexComb (G.payoff x θ) =
      G.top x θ := by
  refine (iConvexComb_le_sup x θ q).antisymm (Finset.sup'_le _ _ fun a _ => ?_)
  simpa using hq (.single a)

/-- **Limit points in potential games.** If a path of the best response dynamics comes close to a
state again and again, then this state is a Nash equilibrium. This holds for each start. -/
theorem IsBestResponsePath.isNashEquilibrium_of_mapClusterPt (hy : G.IsBestResponsePath y)
    (hw : ∀ θ, 0 < w θ) (hP : G.IsPotential w P) (hPl : IsLipschitzOnStates P)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hz : MapClusterPt z atTop y) :
    G.IsNashEquilibrium z := by
  have hne (θ : Θ) : Nonempty (A θ) := by
    by_contra hA
    have := not_nonempty_iff.1 hA
    simpa using (z θ).total_of_fintype
  obtain ⟨⟨K, hK⟩, hd⟩ := hy
  have hterm (x : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) :
      0 ≤ w θ * (G.top x θ -
        (x θ).iConvexComb (G.payoff x θ)) :=
    mul_nonneg (hw θ).le (sub_nonneg.2 (iConvexComb_le_sup x θ (x θ)))
  have hg : Continuous (G.gain w) := continuous_finsetSum _ fun θ _ => continuous_const.mul
    ((Continuous.finset_sup'_apply _ fun a _ => hG θ a).sub
      (continuous_iConvexComb_payoff_self hG θ))
  have hgy := uniformContinuousOn_comp_of_abs_sub_le hg hK
  -- Along the path, the potential grows at the rate of the possible gain.
  obtain ⟨L, hL⟩ := hPl
  let N : ℝ := ∑ ψ, (Fintype.card (A ψ) : ℝ)
  have hPy : LipschitzOnWith (|L| * (N * |K|)).toNNReal (fun t => P (y t)) (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => (hL _ _).trans ?_
    rw [Real.coe_toNNReal _ (by positivity), mul_assoc]
    refine mul_le_mul (le_abs_self L) ?_ (Finset.sum_nonneg fun _ _ => l1Dist_nonneg _ _)
      (abs_nonneg L)
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun ψ _ => (Finset.sum_le_sum fun a _ =>
      (hK s hs t ht ψ a).trans (mul_le_mul_of_nonneg_right (le_abs_self K)
        (abs_nonneg _))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hPd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => P (y s)) (G.gain w (y t)) (Ici 0) t := by
    refine hasDerivWithinAt_of_ae hPy hgy.continuousOn ?_ ht
    filter_upwards [hd] with t h ht
    choose q hq hq' using h ht
    refine ((hP y _ t fun θ a => (hq' θ a).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds ht)).congr_deriv ?_
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← (hq θ).eq_sup, iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum]
  have hPc : Continuous P := IsLipschitzOnStates.continuous ⟨L, hL⟩
  obtain ⟨B, hB⟩ := (isCompact_range hPc).bddAbove
  have hlim : Tendsto (fun t => G.gain w (y t)) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivWithinAt_neg (V := fun t => B - P (y t))
      (fun t ht => (hPd t ht).const_sub B) (fun t _ => sub_nonneg.2 (hB ⟨_, rfl⟩))
      (fun t _ => Finset.sum_nonneg fun θ _ => hterm _ θ) hgy
  have h₁ : MapClusterPt (G.gain w z) atTop fun t => G.gain w (y t) :=
    hz.continuousAt_comp hg.continuousAt
  have hgz : G.gain w z = 0 := eq_of_nhds_neBot (ClusterPt.mono h₁ hlim)
  intro θ p
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => hterm z θ).1 hgz θ (Finset.mem_univ θ)
  have h₃ := (mul_eq_zero.1 h₂).resolve_left (hw θ).ne'
  exact (iConvexComb_le_sup z θ p).trans_eq (sub_eq_zero.1 h₃)

/-- If a continuous function has the same value at all equilibria of a potential game, then it tends
to this value along each path of the best response dynamics. -/
theorem IsBestResponsePath.tendsto_of_forall_isNashEquilibrium {Y : Type*} [TopologicalSpace Y]
    (hy : G.IsBestResponsePath y) (hw : ∀ θ, 0 < w θ) (hP : G.IsPotential w P)
    (hPl : IsLipschitzOnStates P) (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    {φ : (∀ θ, StdSimplex ℝ (A θ)) → Y} {c : Y} (hφ : Continuous φ)
    (hc : ∀ x, G.IsNashEquilibrium x → φ x = c) : Tendsto (fun t => φ (y t)) atTop (𝓝 c) := by
  rw [tendsto_nhds]
  intro U hU hcU
  by_contra hev
  obtain ⟨x, hx, hcl⟩ := (hU.isClosed_compl.preimage hφ).isCompact.exists_mapClusterPt_of_frequently
    (l := atTop) (f := y) (not_eventually.1 hev)
  exact hx (show φ x ∈ U by
    rwa [hc x (hy.isNashEquilibrium_of_mapClusterPt hw hP hPl hG hcl)])

end Potential

/-! ### Load games -/

section Loads

variable [Finite Θ] {B : Type*} [Finite B] {w : StdSimplex ℝ Θ} {d : B → ℝ → ℝ} {e : Θ → B → ℝ}
  {y : ℝ → Θ → StdSimplex ℝ B}

/-- A load game has a path of the best response dynamics from each start, if the payoffs are
Lipschitz in the load. -/
theorem exists_isBestResponsePath_loadGame {c : Θ → B → ℝ → ℝ} {K : ℝ}
    (hc : ∀ θ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |c θ b s - c θ b t| ≤ K * |s - t|)
    (x : Θ → StdSimplex ℝ B) : ∃ y, (loadGame w c).IsBestResponsePath y ∧ y 0 = x := by
  have := Fintype.ofFinite Θ
  have := Fintype.ofFinite B
  exact exists_isBestResponsePath (isLipschitzOnStates_payoff_loadGame hc) x

/-- **A continuous function that is the same at all equilibria** of a load game tends to this value
along each path of the best response dynamics, for each start. The payoff is a common part, plus a
number for the class and the place. -/
theorem IsBestResponsePath.tendsto_of_loadGame {Y : Type*} [TopologicalSpace Y]
    (hd : ∀ b, ContinuousOn (d b) (Icc 0 1)) (hw : ∀ θ, 0 < w.weights θ)
    (hy : (loadGame w fun θ b s => d b s + e θ b).IsBestResponsePath y)
    {φ : (Θ → StdSimplex ℝ B) → Y} {c : Y} (hφ : Continuous φ)
    (hc : ∀ x, (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium x → φ x = c) :
    Tendsto (fun t => φ (y t)) atTop (𝓝 c) := by
  have := Fintype.ofFinite Θ
  have := Fintype.ofFinite B
  obtain ⟨P, hPl, hP⟩ := exists_isPotential_loadGame (w := w) (e := e) hd
  exact hy.tendsto_of_forall_isNashEquilibrium hw hP hPl
    (continuous_payoff_loadGame fun θ b => (hd b).add continuousOn_const) hφ hc

/-- **The loads converge from each start.** Let the common part of the payoff fall with the load.
Then along each path of the best response dynamics, the loads converge to the loads of the
equilibria. -/
theorem IsBestResponsePath.tendsto_loads (hd : ∀ b, StrictAntiOn (d b) (Icc 0 1))
    (hdc : ∀ b, ContinuousOn (d b) (Icc 0 1)) (hw : ∀ θ, 0 < w.weights θ)
    (hy : (loadGame w fun θ b s => d b s + e θ b).IsBestResponsePath y) {p : Θ → StdSimplex ℝ B}
    (hp : (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium p) :
    Tendsto (fun t => w.iConvexComb (y t)) atTop (𝓝 (w.iConvexComb p)) :=
  hy.tendsto_of_loadGame hdc hw continuous_iConvexComb_state
    fun _ hx => iConvexComb_eq_of_isNashEquilibrium hd hx hp

end Loads

end

end GameTheoryLib.ClassGame
