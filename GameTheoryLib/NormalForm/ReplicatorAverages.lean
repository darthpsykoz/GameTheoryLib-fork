module

public import GameTheoryLib.MathlibExtras.TimeMean
public import GameTheoryLib.NormalForm.Correlated
public import GameTheoryLib.NormalForm.ReplicatorPaths

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averages over time of the replicator dynamics

A path of the replicator dynamics of a finite game does not have to converge. Here we look at its
averages over time. At the start, each action has a probability of at least `δ > 0`.

* **No regret.** Until the time `T`, no fixed action would have been better on average by more than
  `log (1 / δ) / T` (`IsReplicatorPath.isApproxCCE_averagePlay`). So each limit of the average joint
  play is a coarse correlated equilibrium (`IsReplicatorPath.isApproxCCE_of_tendsto`).
* **Two players.** If the average strategies converge, then the limit is a Nash equilibrium
  (`IsReplicatorPath.isNashEquilibrium_of_tendsto_average`).
* **Two players with opposite interests.** The average strategies are an approximate equilibrium
  with the error `2 * log (1 / δ) / T` (`IsReplicatorPath.isApproxNashEquilibrium_average`). The
  average payoffs converge to the payoffs of the equilibria
  (`IsReplicatorPath.abs_average_payoff_sub_le`).
  If there is only one equilibrium, then the average strategies converge to it, although the path
  can go around in circles (`IsReplicatorPath.tendsto_averageStrategy`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4,
which states the first two results for two players without a proof.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- The average of the joint laws of play until the time `T`. At each time, the players choose
independently. But the average does not have to be independent. -/
@[expose] noncomputable def averagePlay [∀ i, Finite (G.strategy i)]
    (y : ℝ → G.mixedExtension.Profile) (T : ℝ) : StdSimplex ℝ G.Profile :=
  timeMean (fun t => independentProduct (y t)) T

/-- The average strategy of each player until the time `T`. -/
@[expose] noncomputable def averageStrategy [∀ i, Finite (G.strategy i)]
    (y : ℝ → G.mixedExtension.Profile) (T : ℝ) : G.mixedExtension.Profile :=
  fun i => timeMean (fun t => y t i) T

/-- With two players, the payoff of an action is an average over the actions of the other player. -/
private theorem exists_linear (hN : Fintype.card N = 2) (x₀ : G.mixedExtension.Profile) (i : N)
    (c : G.strategy i) : ∃ j, ∃ v : G.strategy j → ℝ, ∀ x : G.mixedExtension.Profile,
      G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i =
        (x j).iConvexComb v := by
  obtain ⟨j, hij, huniv⟩ : ∃ j, i ≠ j ∧ (Finset.univ : Finset N) = {i, j} := by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hN)
    have hi : i ∈ ({a, b} : Finset N) := h ▸ Finset.mem_univ i
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨b, hab, h⟩
    · obtain rfl := Finset.mem_singleton.1 hi
      exact ⟨a, hab.symm, h.trans (Finset.pair_comm _ _)⟩
  -- In the game `G'`, all players get the payoff of the player `i`.
  let G' : StrategicGame N ℝ := ⟨G.strategy, fun a _ => G.payoff a i⟩
  let x₁ : G'.mixedExtension.Profile :=
    deviate (G := G.mixedExtension) x₀ i (StdSimplex.single c)
  refine ⟨j, fun b => G'.expectedPayoff (deviate (G := G'.mixedExtension) x₁ j (.single b)) j,
    fun x => ?_⟩
  refine Eq.trans ?_ (G'.expectedPayoff_update x₁ j (x j))
  change G'.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) j = _
  congr 1
  funext l
  have hl : l ∈ ({i, j} : Finset N) := huniv ▸ Finset.mem_univ l
  rcases Finset.mem_insert.1 hl with rfl | hl
  · simp only [deviate, x₁, Function.update_self, Function.update_of_ne hij]
  · obtain rfl := Finset.mem_singleton.1 hl
    simp only [deviate, Function.update_self, Function.update_of_ne hij.symm]

namespace IsReplicatorPath

variable [∀ i, Finite (G.strategy i)] {y : ℝ → G.mixedExtension.Profile} {T δ k : ℝ} {i : N}
  {p z : G.mixedExtension.Profile}

omit [∀ i, Finite (G.strategy i)] in
/-- The probabilities change continuously along a path. -/
theorem continuousOn_weights (h : IsReplicatorPath G y) (i : N) (c : G.strategy i) :
    ContinuousOn (fun t => (y t i).weights c) (Ici 0) :=
  fun t ht => (h t ht i c).continuousWithinAt

omit [∀ i, Finite (G.strategy i)] in
private theorem continuousOn_product (h : IsReplicatorPath G y) (a : G.Profile) :
    ContinuousOn (fun t => (independentProduct (y t)).weights a) (Ici 0) := by
  simp only [independentProduct_weights]
  exact continuousOn_finsetProd _ fun i _ => h.continuousOn_weights i (a i)

/-- An average over the average joint play is an average over time. -/
theorem iConvexComb_averagePlay (h : IsReplicatorPath G y) (hT : 0 < T) (f : G.Profile → ℝ) :
    (averagePlay y T).iConvexComb f = T⁻¹ * ∫ t in 0..T, (independentProduct (y t)).iConvexComb f :=
  iConvexComb_timeMean hT (fun a => (h.continuousOn_product a).mono Icc_subset_Ici_self) f

/-- The payoff under the average joint play is the average payoff over time. -/
theorem iConvexComb_averagePlay_payoff (h : IsReplicatorPath G y) (hT : 0 < T) (i : N) :
    ((averagePlay y T).iConvexComb fun a => G.payoff a i) =
      T⁻¹ * ∫ t in 0..T, G.expectedPayoff (y t) i := by
  rw [h.iConvexComb_averagePlay hT]
  simp only [iConvexComb_independentProduct]
  rfl

/-- **The gain of an action.** Suppose that an action is in use at the start. Until the time `T`, it
would have been better on average than the play by the average growth rate of its probability. -/
theorem average_gain_eq (h : IsReplicatorPath G y) (hT : 0 < T) {c : G.strategy i}
    (hc : 0 < (y 0 i).weights c) :
    ((averagePlay y T).iConvexComb fun a => G.payoff (deviate a i c) i) -
      ((averagePlay y T).iConvexComb fun a => G.payoff a i) =
        T⁻¹ * (Real.log ((y T i).weights c) - Real.log ((y 0 i).weights c)) := by
  have hpos {t : ℝ} (ht : 0 ≤ t) := h.weights_pos hc ht
  have hcont (f : G.Profile → ℝ) :=
    continuousOn_iConvexComb (fun a => (h.continuousOn_product a)) f
  have hint (f : G.Profile → ℝ) : IntervalIntegrable
      (fun t => (independentProduct (y t)).iConvexComb f) MeasureTheory.volume 0 T :=
    ((hcont f).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  rw [h.iConvexComb_averagePlay hT, h.iConvexComb_averagePlay hT, ← mul_sub,
    ← intervalIntegral.integral_sub (hint _) (hint _)]
  congr 1
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le
    (f := fun t => Real.log ((y t i).weights c)) ?_ (fun t ht => ?_) ((hint _).sub (hint _))
  · exact ((h.continuousOn_weights i c).mono Icc_subset_Ici_self).log fun t ht =>
      (hpos ht.1).ne'
  · refine (((h t ht.1.le i c).log (hpos ht.1.le).ne').mono (Ioi_subset_Ici ht.1.le)).congr_deriv ?_
    rw [replicator, mul_div_cancel_left₀ _ (hpos ht.1.le).ne',
      iConvexComb_independentProduct_deviate, iConvexComb_independentProduct]
    rfl

private theorem average_gain_le (h : IsReplicatorPath G y) (hT : 0 < T) (hδ : 0 < δ)
    (h₀ : ∀ i c, δ ≤ (y 0 i).weights c) (i : N) (c : G.strategy i) :
    ((averagePlay y T).iConvexComb fun a => G.payoff (deviate a i c) i) ≤
      ((averagePlay y T).iConvexComb fun a => G.payoff a i) + Real.log (1 / δ) / T := by
  have h₁ := h.average_gain_eq hT (hδ.trans_le (h₀ i c))
  have h₂ := Real.log_nonpos ((y T i).weights_nonneg c) ((y T i).weights_apply_le_one c)
  have h₃ := Real.log_le_log hδ (h₀ i c)
  have h₄ : T⁻¹ * (Real.log ((y T i).weights c) - Real.log ((y 0 i).weights c)) ≤
      T⁻¹ * Real.log (1 / δ) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
    rw [one_div, Real.log_inv]
    linarith
  rw [div_eq_inv_mul]
  linarith

/-- **No regret.** Let each action have a probability of at least `δ > 0` at the start. Then the
average joint play until the time `T` is a coarse correlated equilibrium up to the error
`log (1 / δ) / T`. -/
theorem isApproxCCE_averagePlay (h : IsReplicatorPath G y) (hT : 0 < T) (hδ : 0 < δ)
    (h₀ : ∀ i c, δ ≤ (y 0 i).weights c) :
    G.IsApproxCCE (averagePlay y T) (Real.log (1 / δ) / T) :=
  h.average_gain_le hT hδ h₀

omit [∀ i, Finite (G.strategy i)] in
private theorem exists_le_weights [∀ i, Finite (G.strategy i)] {x : G.mixedExtension.Profile}
    (h₀ : ∀ i c, 0 < (x i).weights c) : ∃ δ > 0, ∀ i c, δ ≤ (x i).weights c := by
  rcases isEmpty_or_nonempty (Σ i, G.strategy i) with hE | _
  · exact ⟨1, one_pos, fun i c => hE.elim ⟨i, c⟩⟩
  · obtain ⟨q, hq⟩ := Finite.exists_min fun q : Σ i, G.strategy i => (x q.1).weights q.2
    exact ⟨_, h₀ q.1 q.2, fun i c => hq ⟨i, c⟩⟩

private theorem tendsto_error (δ : ℝ) :
    Tendsto (fun T : ℝ => Real.log (1 / δ) / T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- **Limits of the average joint play are coarse correlated equilibria**, if all actions are in use
at the start. The filter `l` can stand for a sequence of times that goes to infinity. -/
theorem isApproxCCE_of_tendsto (h : IsReplicatorPath G y) (h₀ : ∀ i c, 0 < (y 0 i).weights c)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop) {μ : StdSimplex ℝ G.Profile}
    (hμ : Tendsto (averagePlay y) l (𝓝 μ)) : G.IsApproxCCE μ 0 := by
  obtain ⟨δ, hδ, hle⟩ := exists_le_weights h₀
  intro i c
  have hcont (f : G.Profile → ℝ) : Tendsto (fun T => (averagePlay y T).iConvexComb f) l
      (𝓝 (μ.iConvexComb f)) := by
    have := Fintype.ofFinite G.Profile
    simp only [iConvexComb_eq_univ_sum]
    exact tendsto_finsetSum _ fun a _ =>
      (((StdSimplex.continuous_weights_apply ℝ a).tendsto μ).comp hμ).mul_const _
  exact le_of_tendsto_of_tendsto (hcont _) ((hcont _).add ((tendsto_error δ).mono_left hl))
    (((eventually_gt_atTop 0).filter_mono hl).mono fun T hT => h.average_gain_le hT hδ hle i c)

/-! ### Two players -/

/-- With two players, the payoff of an action against the average strategies is its average payoff
over time. -/
theorem expectedPayoff_averageStrategy (hN : Fintype.card N = 2) (h : IsReplicatorPath G y)
    (hT : 0 < T) (i : N) (c : G.strategy i) :
    G.expectedPayoff
        (deviate (G := G.mixedExtension) (averageStrategy y T) i (StdSimplex.single c)) i =
      (averagePlay y T).iConvexComb fun a => G.payoff (deviate a i c) i := by
  obtain ⟨j, v, hv⟩ := exists_linear hN (y 0) i c
  rw [hv, averageStrategy, iConvexComb_timeMean hT
    (fun b => (h.continuousOn_weights j b).mono Icc_subset_Ici_self), h.iConvexComb_averagePlay hT]
  simp only [iConvexComb_independentProduct_deviate, hv]

/-- **If the average strategies of two players converge, then the limit is an equilibrium.** All
actions have to be in use at the start. -/
theorem isNashEquilibrium_of_tendsto_average (hN : Fintype.card N = 2) (h : IsReplicatorPath G y)
    (h₀ : ∀ i c, 0 < (y 0 i).weights c) (hz : Tendsto (averageStrategy y) atTop (𝓝 z)) :
    G.mixedExtension.IsNashEquilibrium z := by
  obtain ⟨δ, hδ, hle⟩ := exists_le_weights h₀
  let V (x : G.mixedExtension.Profile) (i : N) (c : G.strategy i) : ℝ :=
    G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i
  have hlim (i : N) (c : G.strategy i) :
      Tendsto (fun T => V (averageStrategy y T) i c) atTop (𝓝 (V z i c)) := by
    obtain ⟨j, v, hv⟩ := exists_linear hN (y 0) i c
    have := Fintype.ofFinite (G.strategy j)
    simp only [V, hv, iConvexComb_eq_univ_sum]
    exact tendsto_finsetSum _ fun b _ => (((StdSimplex.continuous_weights_apply ℝ b).tendsto
      (z j)).comp (((continuous_apply j).tendsto z).comp hz)).mul_const _
  -- An action that is worse against `z` disappears, so its average probability is zero in `z`.
  have key (i : N) (c : G.strategy i) (hc : 0 < (z i).weights c) (b : G.strategy i) :
      V z i b ≤ V z i c := by
    by_contra! hlt
    obtain ⟨e, he₀, he⟩ := exists_between (sub_pos.2 hlt)
    let m := (z i).weights c
    have hzero : Tendsto (fun T => Real.exp (-(e / 2 * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos he₀))
    have hev : ∀ᶠ T in atTop, (y T i).weights c ≤ m / 4 := by
      filter_upwards [((hlim i b).sub (hlim i c)).eventually_const_lt he,
        (tendsto_const_nhds (x := Real.log (1 / δ) + Real.log (1 / δ))).div_atTop tendsto_id
          |>.eventually_lt_const (half_pos he₀), eventually_gt_atTop 0,
        hzero.eventually_lt_const (show 0 < m / 4 by positivity)] with T h₁ h₂ hT h₃
      have h₄ := h.average_gain_eq hT (hδ.trans_le (hle i c))
      have h₅ := h.average_gain_le hT hδ hle i b
      rw [← h.expectedPayoff_averageStrategy hN hT] at h₄ h₅
      have h₆ := Real.log_le_log hδ (hle i c)
      have h₇ : T⁻¹ * Real.log ((y T i).weights c) ≤ -(e / 2) := by
        have h₈ := Real.log_nonpos ((y 0 i).weights_nonneg c) ((y 0 i).weights_apply_le_one c)
        have h₉ := mul_nonneg (inv_nonneg.2 hT.le) (neg_nonneg.2 h₈)
        have h₁₀ : 0 ≤ Real.log (1 / δ) / T := by
          refine div_nonneg ?_ hT.le
          rw [one_div, Real.log_inv]
          linarith
        change _ / T < _ at h₂
        rw [add_div] at h₂
        change e < G.expectedPayoff _ i - G.expectedPayoff _ i at h₁
        rw [mul_sub] at h₄
        linarith
      have h₈ : Real.log ((y T i).weights c) ≤ -(e / 2 * T) := by
        have := mul_le_mul_of_nonneg_left h₇ hT.le
        rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at this
        linarith
      exact ((Real.log_le_iff_le_exp (h.weights_pos (h₀ i c) hT.le)).1 h₈).trans h₃.le
    obtain ⟨S, hS⟩ := eventually_atTop.1 hev
    let S' := max S 1
    have hS' : 0 < S' := one_pos.trans_le (le_max_right _ _)
    have havg : ∀ᶠ T in atTop, m / 2 < (averageStrategy y T i).weights c :=
      (((StdSimplex.continuous_weights_apply ℝ c).tendsto (z i)).comp
        (((continuous_apply i).tendsto z).comp hz)).eventually_const_lt (half_lt_self hc)
    obtain ⟨T, h₁, hT⟩ := (havg.and (eventually_ge_atTop (max S' (4 * S' / m)))).exists
    have hST : S' ≤ T := (le_max_left _ _).trans hT
    have hT₀ : 0 < T := hS'.trans_le hST
    have h₂ : 4 * S' ≤ T * m := (div_le_iff₀ hc).1 ((le_max_right _ _).trans hT)
    have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
        IntervalIntegrable (fun t => (y t i).weights c) MeasureTheory.volume a b :=
      ((h.continuousOn_weights i c).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))).intervalIntegrable_of_Icc hab
    rw [averageStrategy, timeMean_weights hT₀
      (fun b => (h.continuousOn_weights i b).mono Icc_subset_Ici_self), ← div_eq_inv_mul,
      lt_div_iff₀ hT₀, ← intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl hS'.le) (hint hS'.le hST)] at h₁
    have h₃ : ∫ t in 0..S', (y t i).weights c ≤ ∫ _t in 0..S', (1 : ℝ) :=
      intervalIntegral.integral_mono_on hS'.le (hint le_rfl hS'.le) intervalIntegrable_const
        fun t _ => (y t i).weights_apply_le_one c
    have h₄ : ∫ t in S'..T, (y t i).weights c ≤ ∫ _t in S'..T, m / 4 :=
      intervalIntegral.integral_mono_on hST (hint hS'.le hST) intervalIntegrable_const
        fun t ht => hS t ((le_max_left _ _).trans ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₃ h₄
    nlinarith [mul_pos hS' hc]
  intro i q
  have h₁ := (iConvexComb_max_iff (z i) (V z i)).2
    (fun c hc b => key i c (((z i).weights_nonneg c).lt_of_ne
      (Finsupp.mem_support_iff.1 hc).symm) b) q
  have h₂ := G.expectedPayoff_update z i (z i)
  rw [deviate_eq_self] at h₂
  exact ((G.expectedPayoff_update z i q).trans_le h₁).trans_eq h₂.symm

/-! ### Two players with opposite interests -/

private theorem sum_average (hk : ∀ a, ∑ i, G.payoff a i = k) (y : ℝ → G.mixedExtension.Profile)
    (T : ℝ) : ∑ i, ((averagePlay y T).iConvexComb fun a => G.payoff a i) = k := by
  rw [← iConvexComb_finsetSum, ← iConvexComb_const (averagePlay y T) k]
  exact iConvexComb_congr fun a _ => hk a

private theorem expectedPayoff_le_average (hN : Fintype.card N = 2) (h : IsReplicatorPath G y)
    (hT : 0 < T) (hδ : 0 < δ) (h₀ : ∀ i c, δ ≤ (y 0 i).weights c) (i : N)
    (q : MixedStrategy (G.strategy i)) :
    G.expectedPayoff (deviate (G := G.mixedExtension) (averageStrategy y T) i q) i ≤
      ((averagePlay y T).iConvexComb fun a => G.payoff a i) + Real.log (1 / δ) / T := by
  rw [expectedPayoff_update, ← iConvexComb_const q (_ + _)]
  exact iConvexComb_mono fun c _ => (h.expectedPayoff_averageStrategy hN hT i c).trans_le
    (h.average_gain_le hT hδ h₀ i c)

/-- **The average strategies are almost an equilibrium.** Let there be two players, and let the sum
of the payoffs be constant. If each action has a probability of at least `δ > 0` at the start, then
the error is at most `2 * (log (1 / δ) / T)` at the time `T`. -/
theorem isApproxNashEquilibrium_average (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (h : IsReplicatorPath G y) (hT : 0 < T) (hδ : 0 < δ)
    (h₀ : ∀ i c, δ ≤ (y 0 i).weights c) :
    G.mixedExtension.IsApproxNashEquilibrium (2 * (Real.log (1 / δ) / T))
      (averageStrategy y T) := by
  intro i q
  obtain ⟨j, hsum, hj⟩ := exists_opponent hN hk i
  let a := averageStrategy y T
  change G.expectedPayoff (deviate (G := G.mixedExtension) a i q) i ≤
    G.expectedPayoff a i + 2 * (Real.log (1 / δ) / T)
  have h₁ : G.expectedPayoff (deviate (G := G.mixedExtension) a i q) i ≤ _ :=
    h.expectedPayoff_le_average hN hT hδ h₀ i q
  have h₂ : G.expectedPayoff (deviate (G := G.mixedExtension) a j (a j)) j ≤ _ :=
    h.expectedPayoff_le_average hN hT hδ h₀ j (a j)
  rw [deviate_eq_self] at h₂
  have h₃ := (hsum _).symm.trans (sum_average hk y T)
  linarith [(hj a a).1]

private theorem payoff_le_average (hN : Fintype.card N = 2) (hk : ∀ a, ∑ i, G.payoff a i = k)
    (h : IsReplicatorPath G y) (hT : 0 < T) (hδ : 0 < δ) (h₀ : ∀ i c, δ ≤ (y 0 i).weights c)
    (hp : G.mixedExtension.IsNashEquilibrium p) (i : N) : G.expectedPayoff p i ≤
      ((averagePlay y T).iConvexComb fun a => G.payoff a i) + Real.log (1 / δ) / T := by
  obtain ⟨j, -, hj⟩ := exists_opponent hN hk i
  refine le_trans ?_ (h.expectedPayoff_le_average hN hT hδ h₀ i (p i))
  have h₁ : G.expectedPayoff (deviate (G := G.mixedExtension) p j (averageStrategy y T j)) j ≤
      G.expectedPayoff p j := hp j _
  rw [(hj p (averageStrategy y T)).2]
  linarith [(hj p p).1]

/-- **The average payoffs converge to the payoffs of the equilibria.** Let there be two players, and
let the sum of the payoffs be constant. If each action has a probability of at least `δ > 0` at the
start, then at the time `T`, the average payoff of a player over time differs from the payoff in an
equilibrium `p` by at most `log (1 / δ) / T`. -/
theorem abs_average_payoff_sub_le (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) (h : IsReplicatorPath G y) (hT : 0 < T) (hδ : 0 < δ)
    (h₀ : ∀ i c, δ ≤ (y 0 i).weights c) (hp : G.mixedExtension.IsNashEquilibrium p) (i : N) :
    |T⁻¹ * (∫ t in 0..T, G.expectedPayoff (y t) i) - G.expectedPayoff p i| ≤
      Real.log (1 / δ) / T := by
  obtain ⟨j, hsum, hj⟩ := exists_opponent hN hk i
  have h₁ := h.payoff_le_average hN hk hT hδ h₀ hp i
  have h₂ := h.payoff_le_average hN hk hT hδ h₀ hp j
  have h₃ := (hsum _).symm.trans (sum_average hk y T)
  rw [← h.iConvexComb_averagePlay_payoff hT, abs_le]
  constructor <;> linarith [(hj p p).1]

/-- **The average strategies converge.** Let there be two players, let the sum of the payoffs be
constant, and let `p` be the only equilibrium. If all actions are in use at the start, then the
average strategies converge to `p`. -/
theorem tendsto_averageStrategy (hN : Fintype.card N = 2) (hk : ∀ a, ∑ i, G.payoff a i = k)
    (h : IsReplicatorPath G y) (h₀ : ∀ i c, 0 < (y 0 i).weights c)
    (hp : ∀ q, G.mixedExtension.IsNashEquilibrium q → q = p) :
    Tendsto (averageStrategy y) atTop (𝓝 p) := by
  obtain ⟨δ, hδ, hle⟩ := exists_le_weights h₀
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun q _ hq => hp q ?_
  obtain ⟨U, hU, hUq⟩ := mapClusterPt_iff_ultrafilter.1 hq
  have key (i : N) (c : G.strategy i) :
      G.expectedPayoff (deviate (G := G.mixedExtension) q i (StdSimplex.single c)) i ≤
        G.expectedPayoff q i := by
    refine sub_nonpos.1 (le_of_tendsto_of_tendsto (((continuous_rate i c).tendsto q).comp hUq)
      (((tendsto_error δ).const_mul 2).mono_left hU |>.trans_eq (by rw [mul_zero])) ?_)
    exact ((eventually_gt_atTop 0).filter_mono hU).mono fun T hT =>
      sub_le_iff_le_add'.2 (h.isApproxNashEquilibrium_average hN hk hT hδ hle i (.single c))
  intro i q'
  change G.expectedPayoff (deviate (G := G.mixedExtension) q i q') i ≤ G.expectedPayoff q i
  rw [expectedPayoff_update, ← iConvexComb_const q' (G.expectedPayoff q i)]
  exact iConvexComb_mono fun c _ => key i c

end IsReplicatorPath

end

end GameTheoryLib.StrategicGame
