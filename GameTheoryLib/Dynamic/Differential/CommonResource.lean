module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common resource that runs out

Several players extract the same resource, for example oil, in continuous time. Nothing grows back.
Player `i` extracts at the rate `c` and gets the utility `c ^ α / α`, or `log c` for `α = 0`, with
`α < 1` and a discount rate `r > 0`. Both numbers can depend on the player.

If each player `j` always extracts the share `k j` of the stock, then the best reply of a player is
also a fixed share. So there is an equilibrium with the shares
`k i = r i + α i * (∑ j, r j) / (1 - ∑ j, α j)` (`isEquilibrium_share`). It starts from any stock,
so no player ever wants to change the plan.

What a player leaves in the ground can be taken by the others. So they extract too fast: identical
players all gain if they extract more slowly and share equally (`value_share_lt`).
-/

namespace GameTheoryLib.CommonResource

public section

open Filter MeasureTheory Set
open scoped Topology

/-- The utility of the extraction rate `c`. The marginal utility is `c ^ (α - 1)`. -/
@[expose]
noncomputable def utility (α c : ℝ) : ℝ := if α = 0 then Real.log c else c ^ α / α

/-- The discounted utility until the time `T`. -/
@[expose]
noncomputable def payoff (α r : ℝ) (c : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * utility α (c t)

/-- The stock `x` begins at `x₀`. All others together extract at the rate `s (x t)`, which depends
on the stock, and one player extracts at the rate `c t`. The rate may jump. It has to be positive if
the utility of zero is not finite. -/
structure IsPlay (s : ℝ → ℝ) (α r x₀ : ℝ) (x c : ℝ → ℝ) : Prop where
  /-- The stock at the beginning. -/
  start : x 0 = x₀
  /-- The stock has no jumps. -/
  continuousOn : ContinuousOn x (Ici 0)
  /-- There is no debt. -/
  stock_nonneg : ∀ t, 0 ≤ t → 0 ≤ x t
  /-- Nothing can be put back. -/
  rate_nonneg : ∀ t, 0 ≤ t → 0 ≤ c t
  /-- A player with infinitely bad utility for zero always extracts something. -/
  rate_pos : α ≤ 0 → ∀ t, 0 ≤ t → 0 < c t
  /-- The stock decreases by what the players extract. -/
  hasDerivWithinAt : ∀ t, 0 < t → HasDerivWithinAt x (-(s (x t) + c t)) (Ioi t) t
  /-- The extracted amount is finite. -/
  integrable_rate : ∀ T, 0 ≤ T → IntervalIntegrable c volume 0 T
  /-- The payoff until each time is finite. -/
  integrable_payoff : ∀ T, 0 ≤ T →
    IntervalIntegrable (fun t => Real.exp (-r * t) * utility α (c t)) volume 0 T

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The strategies `s` depend on the stock. They are an equilibrium with the values `V` if the
following is true for each player `i` and each stock `x₀` at the beginning. Some path follows all
strategies and gives the payoff `V i x₀` to player `i`. And no other behavior of `i` gives more in
the long run.

Reference: Clemhout & Wan, *Differential Games—Economic Applications* (1994), §3. -/
@[expose]
def IsEquilibrium (α r : N → ℝ) (s : N → ℝ → ℝ) (V : N → ℝ → ℝ) : Prop :=
  ∀ i x₀, 0 < x₀ →
    (∃ x, IsPlay (fun z => ∑ j ∈ Finset.univ.erase i, s j z) (α i) (r i) x₀ x (fun t => s i (x t)) ∧
      Tendsto (payoff (α i) (r i) fun t => s i (x t)) atTop (𝓝 (V i x₀))) ∧
    ∀ x c, IsPlay (fun z => ∑ j ∈ Finset.univ.erase i, s j z) (α i) (r i) x₀ x c →
      ∀ ε > 0, ∀ᶠ T in atTop, payoff (α i) (r i) c T ≤ V i x₀ + ε

/-- The share of the stock that player `i` extracts per unit of time.

Reference: Clemhout & Wan, *Differential Games—Economic Applications* (1994), (3.7) and (3.11). -/
@[expose]
noncomputable def share (α r : N → ℝ) (i : N) : ℝ :=
  r i + α i * ((∑ j, r j) / (1 - ∑ j, α j))

/-- The payoff of a player who extracts the share `l` of the stock `x₀`, if all players together
extract the share `S`. -/
@[expose]
noncomputable def value (α r l S x₀ : ℝ) : ℝ :=
  if α = 0 then Real.log (l * x₀) / r - S / r ^ 2 else (l * x₀) ^ α / (α * (r + α * S))

/-! ### One player -/

/-- The utility lies below its tangents. -/
theorem utility_le {α c d : ℝ} (hα : α < 1) (hc : 0 ≤ c) (hc' : α ≤ 0 → 0 < c) (hd : 0 < d) :
    utility α c ≤ utility α d + d ^ (α - 1) * (c - d) := by
  have hy : 0 ≤ c / d := div_nonneg hc hd.le
  have hcd : c = d * (c / d) := by field_simp
  unfold utility
  rcases lt_trichotomy α 0 with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_right h.ne]
    have hy' : 0 < c / d := div_pos (hc' h.le) hd
    have h₁ : 1 + α * (c / d - 1) ≤ (c / d) ^ α := by
      rw [Real.rpow_def_of_pos hy']
      have h₂ := Real.add_one_le_exp (Real.log (c / d) * α)
      have h₃ := mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hy') h.le
      linarith
    have h₂ : c ^ α = d ^ α * (c / d) ^ α := by
      rw [← Real.mul_rpow hd.le hy, ← hcd]
    have h₃ : d ^ (α - 1) * (c - d) = d ^ α * (c / d - 1) := by
      rw [Real.rpow_sub_one hd.ne']
      field_simp
    rw [h₂, h₃, div_le_iff_of_neg h]
    have h₄ := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hd.le α)
    have h₅ (z w : ℝ) : (z / α + z * w) * α = z * (1 + α * w) := by
      have := h.ne
      field_simp
    rw [h₅]
    linarith
  · rw [ite_eq_left rfl, ite_eq_left rfl, zero_sub, Real.rpow_neg_one]
    have hy' : 0 < c / d := div_pos (hc' le_rfl) hd
    have h₁ := Real.log_le_sub_one_of_pos hy'
    rw [Real.log_div (hc' le_rfl).ne' hd.ne'] at h₁
    have h₂ : d⁻¹ * (c - d) = c / d - 1 := by field_simp
    linarith
  · rw [ite_eq_right h.ne', ite_eq_right h.ne']
    have h₁ : (c / d) ^ α ≤ 1 + α * (c / d - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := c / d - 1) (by linarith) h.le hα.le
      rwa [add_sub_cancel] at this
    have h₂ : c ^ α = d ^ α * (c / d) ^ α := by
      rw [← Real.mul_rpow hd.le hy, ← hcd]
    have h₃ : d ^ (α - 1) * (c - d) = d ^ α * (c / d - 1) := by
      rw [Real.rpow_sub_one hd.ne']
      field_simp
    rw [h₂, h₃, div_le_iff₀ h]
    have h₄ := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hd.le α)
    have h₅ (z w : ℝ) : (z / α + z * w) * α = z * (1 + α * w) := by
      have := h.ne'
      field_simp
    rw [h₅]
    linarith

private theorem tendsto_exp_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ => Real.exp (-a * T)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 ha))

/-- The stock decreases at the rate `S`, and a player extracts the share `l` of it. -/
private theorem continuous_utility {α l S x₀ : ℝ} (hl : 0 < l) (hx : 0 < x₀) :
    Continuous fun t : ℝ => utility α (l * (x₀ * Real.exp (-S * t))) := by
  have hpos (t : ℝ) : 0 < l * (x₀ * Real.exp (-S * t)) := by positivity
  unfold utility
  split_ifs
  · exact (by fun_prop : Continuous fun t : ℝ => l * (x₀ * Real.exp (-S * t))).log
      fun t => (hpos t).ne'
  · exact ((by fun_prop : Continuous fun t : ℝ => l * (x₀ * Real.exp (-S * t))).rpow_const
      fun t => .inl (hpos t).ne').div_const α

/-- The payoff of a player who always extracts the share `l`. -/
theorem tendsto_payoff {α r l S x₀ : ℝ} (hr : 0 < r) (hl : 0 < l) (hx : 0 < x₀)
    (ha : 0 < r + α * S) :
    Tendsto (payoff α r fun t => l * (x₀ * Real.exp (-S * t))) atTop (𝓝 (value α r l S x₀)) := by
  have hlx : 0 < l * x₀ := mul_pos hl hx
  have hcont : Continuous fun t : ℝ =>
      Real.exp (-r * t) * utility α (l * (x₀ * Real.exp (-S * t))) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t)).mul (continuous_utility hl hx)
  by_cases hα : α = 0
  · subst hα
    let F (t : ℝ) := -(Real.exp (-r * t) * (Real.log (l * x₀) / r - S / r ^ 2)) +
      S / r * (t * Real.exp (-r * t))
    have hF (t : ℝ) : HasDerivAt F
        (Real.exp (-r * t) * utility 0 (l * (x₀ * Real.exp (-S * t)))) t := by
      have h₁ : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) (Real.exp (-r * t) * -r) t := by
        simpa using ((hasDerivAt_id t).const_mul (-r)).exp
      refine (((h₁.mul_const _).neg).add
        (((hasDerivAt_id t).mul h₁).const_mul (S / r))).congr_deriv ?_
      rw [utility, ite_eq_left rfl, ← mul_assoc l, Real.log_mul hlx.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      simp only [id_eq]
      field_simp
      ring
    have hint (T : ℝ) : payoff 0 r (fun t => l * (x₀ * Real.exp (-S * t))) T = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
        (hcont.intervalIntegrable 0 T)
    have h₂ : Tendsto (fun T : ℝ => T * Real.exp (-r * T)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr
    have h₃ : Tendsto F atTop (𝓝 0) := by
      have := ((tendsto_exp_neg hr).mul_const (Real.log (l * x₀) / r - S / r ^ 2)).neg.add
        (h₂.const_mul (S / r))
      rwa [zero_mul, neg_zero, mul_zero, add_zero] at this
    have h₄ : 0 - F 0 = value 0 r l S x₀ := by simp [F, value]
    rw [← h₄]
    exact (h₃.sub_const (F 0)).congr fun T => (hint T).symm
  · let F (t : ℝ) := -((l * x₀) ^ α / (α * (r + α * S)) * Real.exp (-(r + α * S) * t))
    have hF (t : ℝ) : HasDerivAt F
        (Real.exp (-r * t) * utility α (l * (x₀ * Real.exp (-S * t)))) t := by
      have h₁ : HasDerivAt (fun t : ℝ => Real.exp (-(r + α * S) * t))
          (Real.exp (-(r + α * S) * t) * -(r + α * S)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(r + α * S))).exp
      refine (h₁.const_mul _).neg.congr_deriv ?_
      have h₂ : Real.exp (-(r + α * S) * t) =
          Real.exp (-r * t) * Real.exp (-S * t) ^ α := by
        rw [← Real.exp_mul, ← Real.exp_add]
        congr 1
        ring
      rw [utility, ite_eq_right hα, ← mul_assoc l, Real.mul_rpow hlx.le (Real.exp_pos _).le, h₂]
      have := ha.ne'
      field_simp
    have hint (T : ℝ) : payoff α r (fun t => l * (x₀ * Real.exp (-S * t))) T = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
        (hcont.intervalIntegrable 0 T)
    have h₃ : Tendsto F atTop (𝓝 0) := by
      have := ((tendsto_exp_neg ha).const_mul ((l * x₀) ^ α / (α * (r + α * S)))).neg
      rwa [mul_zero, neg_zero] at this
    have h₄ : 0 - F 0 = value α r l S x₀ := by simp [F, value, hα]
    rw [← h₄]
    exact (h₃.sub_const (F 0)).congr fun T => (hint T).symm

/-- If all others extract the share `K`, then a player can only extract an amount with the value
`x₀`, for prices that grow at the rate `K`. -/
theorem IsPlay.integral_exp_mul_le {K α r x₀ T : ℝ} {x c : ℝ → ℝ}
    (h : IsPlay (fun z => K * z) α r x₀ x c) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.exp (K * t) * c t ≤ x₀ := by
  have hint : IntervalIntegrable (fun t => Real.exp (K * t) * c t) volume 0 T :=
    (h.integrable_rate T hT).continuousOn_mul (by fun_prop)
  have h₁ : ∫ t in (0 : ℝ)..T, -(Real.exp (K * t) * c t) =
      Real.exp (K * T) * x T - Real.exp (K * 0) * x 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun t => Real.exp (K * t) * x t)
      ?_ (fun t ht => ?_) hint.neg
    · rw [uIcc_of_le hT]
      exact (by fun_prop : Continuous fun t : ℝ => Real.exp (K * t)).continuousOn.mul
        (h.continuousOn.mono Icc_subset_Ici_self)
    · rw [min_eq_left hT] at ht
      have h₂ : HasDerivAt (fun t : ℝ => Real.exp (K * t)) (Real.exp (K * t) * K) t := by
        simpa using ((hasDerivAt_id t).const_mul K).exp
      refine (h₂.hasDerivWithinAt.mul (h.hasDerivWithinAt t ht.1)).congr_deriv ?_
      ring
  rw [intervalIntegral.integral_neg, h.start, mul_zero, Real.exp_zero, one_mul] at h₁
  have := mul_nonneg (Real.exp_pos (K * T)).le (h.stock_nonneg T hT)
  linarith

/-- **The best reply to fixed shares.** All others together extract the share `K`. Let the share `k`
satisfy `k = r + α (K + k)`. Then no behavior gives more than to extract the share `k`. -/
theorem IsPlay.eventually_payoff_le {K α r x₀ k : ℝ} {x c : ℝ → ℝ} (hα : α < 1) (hr : 0 < r)
    (hk : 0 < k) (hk' : k = r + α * (K + k)) (hx : 0 < x₀)
    (h : IsPlay (fun z => K * z) α r x₀ x c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, payoff α r c T ≤ value α r k (K + k) x₀ + ε := by
  let d (t : ℝ) := k * (x₀ * Real.exp (-(K + k) * t))
  have hd (t : ℝ) : 0 < d t := by positivity
  have hkx : 0 < k * x₀ := mul_pos hk hx
  let lam := (k * x₀) ^ (α - 1)
  -- The discounted marginal utility grows at the rate `K`.
  have hlam (t : ℝ) : Real.exp (-r * t) * d t ^ (α - 1) = lam * Real.exp (K * t) := by
    change _ * (k * (x₀ * Real.exp (-(K + k) * t))) ^ (α - 1) = _
    rw [← mul_assoc k, Real.mul_rpow hkx.le (Real.exp_pos _).le, ← Real.exp_mul, mul_left_comm,
      ← Real.exp_add]
    congr 2
    have : -(K + k) * t * (α - 1) = (K + k - α * (K + k)) * t := by ring
    rw [this]
    have h₁ : α * (K + k) = k - r := by linarith
    rw [h₁]
    ring
  have hbound (T : ℝ) (hT : 0 ≤ T) :
      payoff α r c T ≤ payoff α r d T + lam * (x₀ * Real.exp (-k * T)) := by
    have hdu : IntervalIntegrable (fun t => Real.exp (-r * t) * utility α (d t)) volume 0 T :=
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t)).mul
        (continuous_utility hk hx)).intervalIntegrable 0 T
    have hKc : IntervalIntegrable (fun t => Real.exp (K * t) * c t) volume 0 T :=
      (h.integrable_rate T hT).continuousOn_mul (by fun_prop)
    have hKd : IntervalIntegrable (fun t => Real.exp (K * t) * d t) volume 0 T :=
      (by fun_prop : Continuous fun t : ℝ =>
        Real.exp (K * t) * (k * (x₀ * Real.exp (-(K + k) * t)))).intervalIntegrable 0 T
    have h₁ : ∫ t in (0 : ℝ)..T, Real.exp (K * t) * d t = x₀ - x₀ * Real.exp (-k * T) := by
      have hF (t : ℝ) : HasDerivAt (fun t : ℝ => -(x₀ * Real.exp (-k * t)))
          (Real.exp (K * t) * d t) t := by
        have h₂ : HasDerivAt (fun t : ℝ => Real.exp (-k * t)) (Real.exp (-k * t) * -k) t := by
          simpa using ((hasDerivAt_id t).const_mul (-k)).exp
        refine (h₂.const_mul x₀).neg.congr_deriv ?_
        have h₃ : Real.exp (-k * t) = Real.exp (K * t) * Real.exp (-(K + k) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h₃]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hKd, mul_zero,
        Real.exp_zero]
      ring
    calc payoff α r c T ≤ ∫ t in (0 : ℝ)..T, (Real.exp (-r * t) * utility α (d t) +
          lam * (Real.exp (K * t) * c t - Real.exp (K * t) * d t)) := by
          refine intervalIntegral.integral_mono_on hT (h.integrable_payoff T hT)
            (hdu.add ((hKc.sub hKd).const_mul lam)) fun t ht => ?_
          have h₂ := mul_le_mul_of_nonneg_left (utility_le hα (h.rate_nonneg t ht.1)
            (fun h' => h.rate_pos h' t ht.1) (hd t)) (Real.exp_pos (-r * t)).le
          refine h₂.trans_eq ?_
          rw [mul_add, ← mul_assoc, hlam]
          ring
      _ = payoff α r d T + lam * ((∫ t in (0 : ℝ)..T, Real.exp (K * t) * c t) -
          (x₀ - x₀ * Real.exp (-k * T))) := by
          rw [intervalIntegral.integral_add hdu ((hKc.sub hKd).const_mul lam),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hKc hKd, h₁]
          rfl
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (h.integral_exp_mul_le hT)
            (Real.rpow_nonneg hkx.le (α - 1))
          linarith
  have hlim : Tendsto (fun T => payoff α r d T + lam * (x₀ * Real.exp (-k * T))) atTop
      (𝓝 (value α r k (K + k) x₀)) := by
    have h₁ : 0 < r + α * (K + k) := by rwa [← hk']
    have h₂ := ((tendsto_exp_neg hk).const_mul x₀).const_mul lam
    rw [mul_zero, mul_zero] at h₂
    have h₃ := (tendsto_payoff (α := α) hr hk hx h₁).add h₂
    rwa [add_zero] at h₃
  filter_upwards [hlim.eventually_lt_const (lt_add_of_pos_right _ hε), eventually_ge_atTop 0]
    with T h₁ h₂
  exact (hbound T h₂).trans h₁.le

/-! ### All players -/

omit [DecidableEq N] in
/-- The shares of all players together. -/
theorem sum_share {α r : N → ℝ} (hα : ∑ j, α j < 1) :
    ∑ i, share α r i = (∑ j, r j) / (1 - ∑ j, α j) := by
  have h : 1 - ∑ j, α j ≠ 0 := (sub_pos.2 hα).ne'
  simp only [share]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  field_simp
  ring

/-- **An equilibrium with fixed shares.** Let `α i < 1` and `r i > 0` for all players, let the sum
of the numbers `α i` be less than one, and let all shares be positive. Then the players are in
equilibrium if each player `i` always extracts the share `share α r i` of the stock.

Reference: Clemhout & Wan, *Differential Games—Economic Applications* (1994), (3.7) and (3.8) for
identical players, and (3.11) for two players. -/
theorem isEquilibrium_share {α r : N → ℝ} (hα : ∀ i, α i < 1) (hsum : ∑ j, α j < 1)
    (hr : ∀ i, 0 < r i) (hk : ∀ i, 0 < share α r i) :
    IsEquilibrium α r (fun i z => share α r i * z)
      fun i => value (α i) (r i) (share α r i) ((∑ j, r j) / (1 - ∑ j, α j)) := by
  intro i x₀ hx
  let k := share α r
  let S := (∑ j, r j) / (1 - ∑ j, α j)
  let K := ∑ j ∈ Finset.univ.erase i, k j
  have hKS : K + k i = S := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact sum_share hsum
  have hfix : k i = r i + α i * (K + k i) := by rw [hKS]; rfl
  have hs : (fun z => ∑ j ∈ Finset.univ.erase i, share α r j * z) = fun z => K * z :=
    funext fun z => (Finset.sum_mul _ _ _).symm
  have hpay := tendsto_payoff (hr i) (hk i) hx (S := S) (α := α i) (by
    rw [← hKS, ← hfix]; exact hk i)
  rw [hs]
  refine ⟨⟨fun t => x₀ * Real.exp (-S * t), ⟨by simp, by fun_prop, fun t _ => by positivity,
    fun t _ => ?_, fun _ t _ => ?_, fun t _ => ?_, fun T _ => ?_, fun T _ => ?_⟩, hpay⟩,
    fun x c hc ε hε => ?_⟩
  · exact mul_nonneg (hk i).le (by positivity)
  · exact mul_pos (hk i) (by positivity)
  · have h₁ : HasDerivAt (fun t : ℝ => Real.exp (-S * t)) (Real.exp (-S * t) * -S) t := by
      simpa using ((hasDerivAt_id t).const_mul (-S)).exp
    refine (h₁.const_mul x₀).hasDerivWithinAt.congr_deriv ?_
    change _ = -(K * (x₀ * Real.exp (-S * t)) + k i * (x₀ * Real.exp (-S * t)))
    rw [← add_mul, hKS]
    ring
  · exact (by fun_prop : Continuous _).intervalIntegrable 0 T
  · exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-r i * t)).mul
      (continuous_utility (hk i) hx)).intervalIntegrable 0 T
  · have := hc.eventually_payoff_le (hα i) (hr i) (hk i) hfix hx hε
    rwa [hKS] at this

/-! ### Cooperation -/

/-- **The players extract too fast.** Let there be `n ≥ 2` identical players with `n α < 1`. In the
equilibrium, each of them extracts the share `r / (1 - n α)`. Together they could act like one
player with the share `r / (1 - α)` and divide it equally. This is smaller, and it gives all of them
more.

Reference: Clemhout & Wan, *Differential Games—Economic Applications* (1994), §3, Case A. -/
theorem value_share_lt {α r x₀ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hα : α < 1) (hnα : n * α < 1)
    (hr : 0 < r) (hx : 0 < x₀) :
    value α r (r / (1 - n * α)) (n * (r / (1 - n * α))) x₀ <
      value α r (r / (1 - α) / n) (r / (1 - α)) x₀ := by
  have hn₀ : (0 : ℝ) < n := by positivity
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have h₁ : 0 < 1 - n * α := sub_pos.2 hnα
  have h₂ : 0 < 1 - α := sub_pos.2 hα
  have h₁' : 1 - α * n ≠ 0 := by rw [mul_comm]; exact h₁.ne'
  have h₂' : 1 - α ≠ 0 := h₂.ne'
  by_cases h₀ : α = 0
  · subst h₀
    have h₃ := Real.log_lt_sub_one_of_pos hn₀ hn₁.ne'
    rw [value, value, ite_eq_left rfl, ite_eq_left rfl, mul_zero, sub_zero, div_one,
      div_mul_eq_mul_div, Real.log_div (mul_pos hr hx).ne' hn₀.ne']
    have h₄ : Real.log (r * x₀) / r - n * r / r ^ 2 =
        (Real.log (r * x₀) - Real.log n) / r - r / r ^ 2 - (n - 1 - Real.log n) / r := by
      field_simp
      ring
    rw [h₄]
    linarith [div_pos (sub_pos.2 h₃) hr]
  · let y := n * (1 - α) / (1 - n * α)
    have hy : 1 < y := (one_lt_div h₁).2 (by nlinarith)
    have hy₀ : 0 < y := one_pos.trans hy
    let B := (r / (1 - α) / n * x₀) ^ α
    have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) α
    have e₁ : (r / (1 - n * α) * x₀) ^ α = y ^ α * B := by
      rw [← Real.mul_rpow hy₀.le (by positivity)]
      congr 1
      simp only [y]
      field_simp
    have e₂ : r + α * (n * (r / (1 - n * α))) = r / (1 - n * α) := by
      field_simp
      ring
    have e₃ : r + α * (r / (1 - α)) = r / (1 - α) := by
      field_simp
      ring
    have e₄ : 1 + α * (y - 1) = (1 - α) / (1 - n * α) := by
      simp only [y]
      field_simp
      ring
    rw [value, value, ite_eq_right h₀, ite_eq_right h₀, e₁, e₂, e₃]
    have e₅ : y ^ α * B / (α * (r / (1 - n * α))) =
        B * (1 - n * α) / r * (y ^ α / α) := by field_simp
    have e₆ : B / (α * (r / (1 - α))) = B * (1 - n * α) / r * ((1 + α * (y - 1)) / α) := by
      rw [e₄]
      field_simp
    change _ < B / (α * (r / (1 - α)))
    rw [e₅, e₆]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rcases lt_or_gt_of_ne h₀ with h | h
    · refine (div_lt_div_right_of_neg h).2 ?_
      rw [Real.rpow_def_of_pos hy₀]
      have h₅ := Real.add_one_le_exp (Real.log y * α)
      have h₆ := mul_lt_mul_of_neg_left (Real.log_lt_sub_one_of_pos hy₀ hy.ne') h
      linarith
    · refine (div_lt_div_iff_of_pos_right h).2 ?_
      have := rpow_one_add_lt_one_add_mul_self (s := y - 1) (by linarith) (by linarith) h hα
      rwa [add_sub_cancel] at this

end

end GameTheoryLib.CommonResource
