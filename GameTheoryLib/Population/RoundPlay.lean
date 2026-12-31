module

public import GameTheoryLib.Population.AlmostBestResponse

import GameTheoryLib.Population.FictitiousPlay
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyFinite

/-!
# Fictitious play in rounds with several classes

In each round, each class uses a best reply to the average state of the earlier rounds
(`IsRoundPlay`). There is such a play from each start (`exists_isRoundPlay`).

The change of the average gets smaller and smaller. If the time is measured on a logarithmic scale,
then the averages follow the best response dynamics with an error that tends to zero. So the set of
their limit points is *invariant* for these dynamics (`IsRoundPlay.exists_forall_mapClusterPt`):
through each limit point, there is a path of the best response dynamics that only consists of limit
points.

* In a contractive game with payoffs that are linear in the state, plus a constant, all limit points
  are equilibria (`IsRoundPlay.isNashEquilibrium_of_isContractive`). With two players, this includes
  Robinson's theorem for games in which the sum of the payoffs is constant.
* In a potential game, all limit points are equilibria
  (`IsRoundPlay.isNashEquilibrium_of_isPotential`).
* In a load game where the common part of the payoff falls with the load, the loads converge
  (`IsRoundPlay.tendsto_loads`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4,
equation (3.65) and page 109. The book states the invariance without a proof. The proofs here are
our own.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {Θ : Type*} {A : Θ → Type*} {G : ClassGame Θ A} {w : Θ → ℝ}
  {x : ℕ → ∀ θ, StdSimplex ℝ (A θ)} {z : ∀ θ, StdSimplex ℝ (A θ)}

/-- **Fictitious play in rounds.** The state `x t` is the average of the choices in the first
`t + 1` rounds. In the next round, each class uses a best reply for the state `x t`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.65), where our `x t` has the number `t + 1`. -/
@[expose] def IsRoundPlay (G : ClassGame Θ A) (x : ℕ → ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  ∀ t θ, ∃ q, G.IsBestReply (x t) θ q ∧ ∀ a, (x (t + 1) θ).weights a =
    (1 - 1 / ((t : ℝ) + 2)) * (x t θ).weights a + 1 / ((t : ℝ) + 2) * q.weights a

variable [∀ θ, Finite (A θ)]

/-- **Existence.** Fictitious play can start in each state. -/
theorem exists_isRoundPlay (p : ∀ θ, StdSimplex ℝ (A θ)) : ∃ x, G.IsRoundPlay x ∧ x 0 = p := by
  have hb (y : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) : ∃ q, G.IsBestReply y θ q := by
    have : Nonempty (A θ) := (p θ).support_weights_nonempty.to_subtype.map (·.1)
    obtain ⟨m, hm⟩ := Finite.exists_max (G.payoff y θ)
    refine ⟨.single m, fun q => ?_⟩
    rw [iConvexComb_single, ← iConvexComb_const q (G.payoff y θ m)]
    exact iConvexComb_mono fun a _ => hm a
  choose b hb using hb
  have hs (t : ℕ) : 0 ≤ 1 - 1 / ((t : ℝ) + 2) ∧ 0 ≤ 1 / ((t : ℝ) + 2) := by
    have h₁ : (0 : ℝ) < t + 2 := by positivity
    exact ⟨sub_nonneg.2 ((div_le_one h₁).2 (by linarith [Nat.cast_nonneg (α := ℝ) t])),
      by positivity⟩
  let step (t : ℕ) (y : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) : StdSimplex ℝ (A θ) :=
    convexCombPair (1 - 1 / ((t : ℝ) + 2)) (1 / ((t : ℝ) + 2)) (hs t).1 (hs t).2 (by ring)
      (y θ) (b y θ)
  refine ⟨Nat.rec p step, fun t θ => ⟨b _ θ, hb _ θ, fun a => ?_⟩, rfl⟩
  change (step t _ θ).weights a = _
  simp [step]

/-- The sum of the choices until the time `τ`, if a round has the length one and each class uses the
choices `q n` between the times `n + 1` and `n + 2`. -/
private noncomputable def cumulative (x q : ℕ → ∀ θ, StdSimplex ℝ (A θ)) (τ : ℝ) (θ : Θ) (a : A θ) :
    ℝ :=
  (⌊τ⌋₊ : ℝ) * (x (⌊τ⌋₊ - 1) θ).weights a + (τ - ⌊τ⌋₊) * (q (⌊τ⌋₊ - 1) θ).weights a

omit [∀ θ, Finite (A θ)] in
private theorem cumulative_eq {q : ℕ → ∀ θ, StdSimplex ℝ (A θ)}
    (hq : ∀ t θ a, (x (t + 1) θ).weights a =
      (1 - 1 / ((t : ℝ) + 2)) * (x t θ).weights a + 1 / ((t : ℝ) + 2) * (q t θ).weights a)
    {τ : ℝ} {n : ℕ} (h₁ : (n : ℝ) + 1 ≤ τ) (h₂ : τ ≤ n + 2) (θ : Θ) (a : A θ) :
    cumulative x q τ θ a =
      ((n : ℝ) + 1) * (x n θ).weights a + (τ - (n + 1)) * (q n θ).weights a := by
  rcases h₂.eq_or_lt with rfl | h₂
  · have h : ⌊(n : ℝ) + 2⌋₊ = n + 2 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 2)
    rw [cumulative, h, show n + 2 - 1 = n + 1 from rfl, hq]
    push_cast
    field_simp
    ring
  · have h : ⌊τ⌋₊ = n + 1 :=
      (Nat.floor_eq_iff ((by positivity : (0 : ℝ) ≤ n + 1).trans h₁)).2
        ⟨by exact_mod_cast h₁, by push_cast; linarith⟩
    rw [cumulative, h, Nat.add_sub_cancel]
    push_cast
    ring

private theorem exists_nat {τ : ℝ} (hτ : 1 ≤ τ) : ∃ n : ℕ, (n : ℝ) + 1 ≤ τ ∧ τ < n + 2 := by
  have h₁ : 1 ≤ ⌊τ⌋₊ := Nat.le_floor (by exact_mod_cast hτ)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h₁
  have h₂ := Nat.floor_le (zero_le_one.trans hτ)
  have h₃ := Nat.lt_floor_add_one τ
  rw [hn] at h₂ h₃
  push_cast at h₂ h₃
  exact ⟨n, h₂, by linarith⟩

omit [∀ θ, Finite (A θ)] in
private theorem continuousOn_cumulative {q : ℕ → ∀ θ, StdSimplex ℝ (A θ)}
    (hq : ∀ t θ a, (x (t + 1) θ).weights a =
      (1 - 1 / ((t : ℝ) + 2)) * (x t θ).weights a + 1 / ((t : ℝ) + 2) * (q t θ).weights a)
    (θ : Θ) (a : A θ) : ContinuousOn (fun τ => cumulative x q τ θ a) (Ici 1) := by
  have hf : LocallyFinite fun n : ℕ => Icc ((n : ℝ) + 1) (n + 2) := by
    intro τ
    refine ⟨Iio (τ + 1), Iio_mem_nhds (lt_add_one τ), (finite_Iic ⌈τ⌉₊).subset ?_⟩
    rintro n ⟨r, hr, hr'⟩
    have h₁ : (n : ℝ) ≤ ⌈τ⌉₊ := by linarith [hr.1, show r < τ + 1 from hr', Nat.le_ceil τ]
    exact_mod_cast h₁
  refine (hf.continuousOn_iUnion (fun _ => isClosed_Icc) fun n => ?_).mono fun τ hτ => ?_
  · refine ContinuousOn.congr (f := fun τ => ((n : ℝ) + 1) * (x n θ).weights a +
      (τ - (n + 1)) * (q n θ).weights a) (by fun_prop) fun τ hτ => ?_
    exact cumulative_eq hq hτ.1 hτ.2 θ a
  · obtain ⟨n, h₁, h₂⟩ := exists_nat hτ
    exact mem_iUnion.2 ⟨n, h₁, h₂.le⟩

/-- The state at the time `τ ≥ 1`. Between two rounds, the choices of the next round are added with
the weight of the time that has passed. -/
private noncomputable def interpolation (x q : ℕ → ∀ θ, StdSimplex ℝ (A θ)) (τ : ℝ) (θ : Θ) :
    StdSimplex ℝ (A θ) where
  weights := Finsupp.equivFunOnFinite.symm fun a => cumulative x q (max τ 1) θ a / max τ 1
  nonneg a := by
    have h₁ : (0 : ℝ) ≤ max τ 1 := zero_le_one.trans (le_max_right _ _)
    exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) ((x _ θ).weights_nonneg a))
      (mul_nonneg (sub_nonneg.2 (Nat.floor_le h₁)) ((q _ θ).weights_nonneg a))) h₁
  total := by
    have := Fintype.ofFinite (A θ)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, cumulative x q (max τ 1) θ a / max τ 1 = 1
    simp only [cumulative]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      StdSimplex.total_of_fintype, StdSimplex.total_of_fintype, mul_one, mul_one,
      add_sub_cancel, div_self (one_pos.trans_le (le_max_right _ _)).ne']

private theorem interpolation_weights (x q : ℕ → ∀ θ, StdSimplex ℝ (A θ)) {τ : ℝ} (hτ : 1 ≤ τ)
    (θ : Θ) (a : A θ) : (interpolation x q τ θ).weights a = cumulative x q τ θ a / τ := by
  change cumulative x q (max τ 1) θ a / max τ 1 = _
  rw [max_eq_left hτ]

private theorem interpolation_natCast {q : ℕ → ∀ θ, StdSimplex ℝ (A θ)} (n : ℕ) :
    interpolation x q (n + 1) = x n := by
  refine funext fun θ => StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
  have h : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
  rw [interpolation_weights x q (by simp), cumulative, h, Nat.add_sub_cancel]
  push_cast
  rw [sub_self, zero_mul, add_zero, mul_div_cancel_left₀ _ (by positivity)]

/-- Between two rounds, the state is close to the state at the start of the round. -/
private theorem abs_interpolation_sub_le {q : ℕ → ∀ θ, StdSimplex ℝ (A θ)}
    (hq : ∀ t θ a, (x (t + 1) θ).weights a =
      (1 - 1 / ((t : ℝ) + 2)) * (x t θ).weights a + 1 / ((t : ℝ) + 2) * (q t θ).weights a)
    {τ : ℝ} {n : ℕ} (h₁ : (n : ℝ) + 1 ≤ τ) (h₂ : τ ≤ n + 2) (θ : Θ) (a : A θ) :
    |(interpolation x q τ θ).weights a - (x n θ).weights a| ≤ τ⁻¹ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hτ : 0 < τ := by linarith
  have h : (interpolation x q τ θ).weights a - (x n θ).weights a =
      (τ - (n + 1)) * ((q n θ).weights a - (x n θ).weights a) / τ := by
    rw [interpolation_weights x q (by linarith), cumulative_eq hq h₁ h₂]
    field_simp
    ring
  rw [h, abs_div, abs_of_pos hτ, ← one_div]
  refine div_le_div_of_nonneg_right ?_ hτ.le
  rw [abs_mul, ← one_mul (1 : ℝ)]
  refine mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    zero_le_one
  · linarith [(q n θ).weights_nonneg a, (x n θ).weights_apply_le_one a]
  · linarith [(q n θ).weights_apply_le_one a, (x n θ).weights_nonneg a]

/-- **Fictitious play in rounds follows almost best responses**, if the time is measured on a
logarithmic scale. -/
private theorem IsRoundPlay.exists_path [Fintype Θ] [∀ θ, Fintype (A θ)] (h : G.IsRoundPlay x)
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) :
    ∃ (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) (C : ℝ), (∀ n : ℕ, y (n + 1) = x n) ∧
      (∀ (n : ℕ) (τ : ℝ), (n : ℝ) + 1 ≤ τ → τ ≤ n + 2 → ∀ θ a,
        |(y τ θ).weights a - (x n θ).weights a| ≤ τ⁻¹) ∧
      G.IsAlmostBestResponsePath (fun s => C * Real.exp (-s)) fun s => y (Real.exp s) := by
  choose q hb hq using h
  obtain ⟨K, hK₀, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ x y θ a,
      |G.payoff x θ a - G.payoff y θ a| ≤ K * ∑ ψ, l1Dist (x ψ) (y ψ) := by
    choose K hK using hG
    refine ⟨∑ p : Σ θ, A θ, |K p.1 p.2|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun x y θ a => (hK θ a x y).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ => l1Dist_nonneg _ _))⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun p : Σ θ, A θ => |K p.1 p.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨θ, a⟩ : Σ θ, A θ)))
  let N : ℝ := ∑ ψ, (Fintype.card (A ψ) : ℝ)
  refine ⟨interpolation x q, 2 * (K * N), interpolation_natCast,
    fun n τ h₁ h₂ => abs_interpolation_sub_le hq h₁ h₂, fun θ a => ?_, fun s hs θ => ?_⟩
  · have h₁ : ContinuousOn (fun s => cumulative x q (Real.exp s) θ a / Real.exp s) (Ici 0) :=
      ((continuousOn_cumulative hq θ a).comp Real.continuous_exp.continuousOn
        fun s hs => Real.one_le_exp hs).div Real.continuous_exp.continuousOn
          fun s _ => (Real.exp_pos s).ne'
    exact h₁.congr fun s hs => interpolation_weights x q (Real.one_le_exp hs) θ a
  obtain ⟨n, h₁, h₂⟩ := exists_nat (Real.one_le_exp hs)
  set τ := Real.exp s with hτ
  have hτ₀ : 0 < τ := Real.exp_pos s
  refine ⟨q n θ, ?_, fun a => ?_⟩
  · have hd (b : A θ) :
        |G.payoff (interpolation x q τ) θ b - G.payoff (x n) θ b| ≤ K * N * Real.exp (-s) := by
      refine (hK _ _ θ b).trans ?_
      rw [mul_assoc, Real.exp_neg, ← hτ]
      refine mul_le_mul_of_nonneg_left ?_ hK₀
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ψ _ => (Finset.sum_le_sum fun a _ =>
        abs_interpolation_sub_le hq h₁ h₂.le ψ a).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : Nonempty (A θ) := (q n θ).support_weights_nonempty.to_subtype.map (·.1)
    refine ciSup_le fun b => ?_
    have h₃ := hb n θ (.single b)
    rw [iConvexComb_single] at h₃
    have h₄ : (q n θ).iConvexComb (G.payoff (x n) θ) ≤
        (q n θ).iConvexComb (G.payoff (interpolation x q τ) θ) + K * N * Real.exp (-s) :=
      iConvexComb_le_add _ fun a _ => by linarith [(abs_le.1 (hd a)).1]
    linarith [(abs_le.1 (hd b)).2]
  · let g (σ : ℝ) : ℝ :=
      (((n : ℝ) + 1) * (x n θ).weights a + (σ - (n + 1)) * (q n θ).weights a) / σ
    have hg {r : ℝ} (hr : s ≤ r) (hr' : Real.exp r ≤ n + 2) :
        (interpolation x q (Real.exp r) θ).weights a = g (Real.exp r) := by
      rw [interpolation_weights x q (Real.one_le_exp (hs.trans hr)), cumulative_eq hq
        (h₁.trans (Real.exp_le_exp.2 hr)) hr']
    have h₃ : HasDerivAt g (((q n θ).weights a - g τ) / τ) τ := by
      refine ((((((hasDerivAt_id τ).sub_const _).mul_const _).const_add _).fun_div
        (hasDerivAt_id τ) hτ₀.ne')).congr_deriv ?_
      simp only [g, id]
      field_simp
    have h₄ : HasDerivAt (fun r => g (Real.exp r)) ((q n θ).weights a - g τ) s :=
      (HasDerivAt.comp s (h₂ := g) (h := Real.exp) h₃ (Real.hasDerivAt_exp s)).congr_deriv
        (div_mul_cancel₀ _ hτ₀.ne')
    rw [hg le_rfl h₂.le]
    refine h₄.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hg le_rfl h₂.le)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Real.continuous_exp.continuousAt.eventually_lt_const h₂)] with r hr hr'
    exact hg hr (le_of_lt hr')

/-- The continuous path and the states after the rounds have the same limit points. -/
private theorem mapClusterPt_iff {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)}
    (h₁ : ∀ n : ℕ, y (n + 1) = x n)
    (h₂ : ∀ (n : ℕ) (τ : ℝ), (n : ℝ) + 1 ≤ τ → τ ≤ n + 2 → ∀ θ a,
      |(y τ θ).weights a - (x n θ).weights a| ≤ τ⁻¹) :
    MapClusterPt z atTop y ↔ MapClusterPt z atTop x := by
  constructor
  · intro hz
    obtain ⟨F, hF, hFz⟩ := mapClusterPt_iff_ultrafilter.1 hz
    choose! n hn hn' using fun (τ : ℝ) (hτ : 1 ≤ τ) => exists_nat hτ
    have hlim : Tendsto n atTop atTop := by
      refine tendsto_atTop.2 fun m => ?_
      filter_upwards [eventually_ge_atTop ((m : ℝ) + 2)] with τ hτ
      have h₃ : (m : ℝ) < n τ + 1 := by linarith [hn' τ (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h₃)
    refine MapClusterPt.of_comp (hlim.mono_left hF) (Tendsto.mapClusterPt ?_)
    refine tendsto_pi_nhds.2 fun θ => ?_
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (A θ)).isInducing.tendsto_nhds_iff]
    refine tendsto_pi_nhds.2 fun a => ?_
    have h₃ : Tendsto (fun τ => (y τ θ).weights a) F (𝓝 ((z θ).weights a)) :=
      ((StdSimplex.continuous_weights_apply ℝ a).tendsto (z θ)).comp (tendsto_pi_nhds.1 hFz θ)
    have h₄ : Tendsto (fun τ => (y τ θ).weights a - (x (n τ) θ).weights a) F (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.mono_left hF)
      filter_upwards [hF (eventually_ge_atTop 1)] with τ hτ
      exact h₂ _ τ (hn τ hτ) (hn' τ hτ).le θ a
    simpa using h₃.sub h₄
  · intro hz
    refine MapClusterPt.of_comp (tendsto_atTop_add_const_right _ (1 : ℝ)
      tendsto_natCast_atTop_atTop) (p := atTop) ?_
    exact hz.congrFun (.of_forall fun n => (h₁ n).symm)

namespace IsRoundPlay

/-- **The limit points of fictitious play are invariant** for the best response dynamics. The
payoffs are Lipschitz in the state. If the states after the rounds come close to `z` again and
again, then there is a path `y` of the best response dynamics for all times, also the negative ones.
At the time `0`, it is in the state `z`. At each time, its state is a limit point of the play.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), page 109,
which claims this without a proof. -/
theorem exists_forall_mapClusterPt [Fintype Θ] [∀ θ, Fintype (A θ)] (h : G.IsRoundPlay x)
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) (hz : MapClusterPt z atTop x) :
    ∃ y : ℝ → ∀ θ, StdSimplex ℝ (A θ), y 0 = z ∧ (∀ s, MapClusterPt (y s) atTop x) ∧
      ∀ r, G.IsBestResponsePath fun s => y (s + r) := by
  obtain ⟨u, C, h₁, h₂, hu⟩ := h.exists_path hG
  have hC : Tendsto (fun s => C * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨y, hy₀, hy, hy'⟩ := hu.exists_forall_mapClusterPt hG hC
    (mapClusterPt_comp_exp_iff.2 ((mapClusterPt_iff h₁ h₂).2 hz))
  exact ⟨y, hy₀, fun s => (mapClusterPt_iff h₁ h₂).1 (mapClusterPt_comp_exp_iff.1 (hy s)), hy'⟩

/-- **Fictitious play finds equilibria in contractive games.** Let the payoffs be linear in the
state, plus a constant. If the states after the rounds come close to a state again and again, then
this state is a Nash equilibrium. -/
theorem isNashEquilibrium_of_isContractive [Fintype Θ] (h : G.IsRoundPlay x)
    (hG : G.HasAffinePayoffs) (hc : G.IsContractive w) (hw : ∀ θ, 0 < w θ)
    (hz : MapClusterPt z atTop x) : G.IsNashEquilibrium z := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨u, C, h₁, h₂, hu⟩ := h.exists_path hG.isLipschitzOnStates
  have hC : Tendsto (fun s => C * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact hu.isNashEquilibrium_of_isContractive hG hc hw hC
    (mapClusterPt_comp_exp_iff.2 ((mapClusterPt_iff h₁ h₂).2 hz))

/-- **Fictitious play finds equilibria in potential games.** The payoffs are Lipschitz in the state.
If the states after the rounds come close to a state again and again, then this state is a Nash
equilibrium. -/
theorem isNashEquilibrium_of_isPotential [Fintype Θ] [∀ θ, Fintype (A θ)] (h : G.IsRoundPlay x)
    {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hP : G.IsPotential w P) (hPc : Continuous P)
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) (hw : ∀ θ, 0 < w θ)
    (hz : MapClusterPt z atTop x) : G.IsNashEquilibrium z := by
  obtain ⟨u, C, h₁, h₂, hu⟩ := h.exists_path hG
  exact hu.isNashEquilibrium_of_isPotential hP hPc (fun θ a => (hG θ a).continuous) hw
    (fun _ _ => le_rfl) (mapClusterPt_comp_exp_iff.2 ((mapClusterPt_iff h₁ h₂).2 hz))

/-- If a continuous function has the same value at all equilibria of a potential game, then it tends
to this value along fictitious play. -/
theorem tendsto_of_forall_isNashEquilibrium [Fintype Θ] [∀ θ, Fintype (A θ)] (h : G.IsRoundPlay x)
    {P : (∀ θ, StdSimplex ℝ (A θ)) → ℝ} (hP : G.IsPotential w P) (hPc : Continuous P)
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) (hw : ∀ θ, 0 < w θ)
    {Y : Type*} [TopologicalSpace Y] {φ : (∀ θ, StdSimplex ℝ (A θ)) → Y} {c : Y}
    (hφ : Continuous φ) (hc : ∀ x, G.IsNashEquilibrium x → φ x = c) :
    Tendsto (fun t => φ (x t)) atTop (𝓝 c) := by
  rw [tendsto_nhds]
  intro U hU hcU
  by_contra hev
  obtain ⟨y, hy, hcl⟩ :=
    (hU.isClosed_compl.preimage hφ).isCompact.exists_mapClusterPt_of_frequently
    (l := atTop) (f := x) (not_eventually.1 hev)
  exact hy (show φ y ∈ U by
    rwa [hc y (h.isNashEquilibrium_of_isPotential hP hPc hG hw hcl)])

/-- **The loads converge in fictitious play.** Let the common part of the payoff fall with the load,
and let it be Lipschitz. Then the average loads after the rounds converge to the loads of the
equilibria. -/
theorem tendsto_loads [Finite Θ] {B : Type*} [Finite B] {v : StdSimplex ℝ Θ} {d : B → ℝ → ℝ}
    {e : Θ → B → ℝ} {K : ℝ} (hd : ∀ b, StrictAntiOn (d b) (Icc 0 1))
    (hdl : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |d b s - d b t| ≤ K * |s - t|)
    (hv : ∀ θ, 0 < v.weights θ) {x : ℕ → Θ → StdSimplex ℝ B}
    (h : (loadGame v fun θ b s => d b s + e θ b).IsRoundPlay x) {p : Θ → StdSimplex ℝ B}
    (hp : (loadGame v fun θ b s => d b s + e θ b).IsNashEquilibrium p) :
    Tendsto (fun t => v.iConvexComb (x t)) atTop (𝓝 (v.iConvexComb p)) := by
  have := Fintype.ofFinite Θ
  have := Fintype.ofFinite B
  have hdc (b : B) : ContinuousOn (d b) (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun s hs t ht =>
      (hdl b s hs t ht).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K)
        (abs_nonneg _))).continuousOn
  obtain ⟨P, hPl, hP⟩ := exists_isPotential_loadGame (w := v) (e := e) hdc
  exact h.tendsto_of_forall_isNashEquilibrium hP hPl.continuous
    (isLipschitzOnStates_payoff_loadGame (K := K) fun θ b s hs t ht => by
      rw [add_sub_add_right_eq_sub]
      exact hdl b s hs t ht) hv continuous_iConvexComb_state
        fun _ hx => iConvexComb_eq_of_isNashEquilibrium hd hx hp

end IsRoundPlay

end

end GameTheoryLib.ClassGame
