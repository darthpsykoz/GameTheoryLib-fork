module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common resource that grows back

Several players fish in the same lake in continuous time. Without them, the stock `x` grows at the
rate `x * (a - b * log x)`. For `b > 0`, this is the growth law of Gompertz: a large stock shrinks.
For `b = 0`, the stock grows by a fixed share. Each player gets the discounted logarithm of the
catch.

Suppose that each other player always catches a fixed share of the stock. Then the best reply of a
player is to catch the share `r + b`, where `r` is the discount rate. It does not depend on the
shares of the others. So these shares are an equilibrium (`isEquilibrium_share`).

For `b > 0`, the stock tends to a positive limit, and each new player makes it smaller
(`tendsto_stock`). Identical players all gain if they catch less and share equally
(`value_share_lt`).
-/

namespace GameTheoryLib.RenewableResource

public section

open Filter MeasureTheory Set
open scoped Topology

/-- The growth of the stock `x` without players, as in the law of Gompertz. -/
@[expose]
noncomputable def growth (a b x : ℝ) : ℝ := x * (a - b * Real.log x)

/-- The discounted logarithm of the catch until the time `T`. -/
@[expose]
noncomputable def payoff (r : ℝ) (c : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * Real.log (c t)

/-- The stock `x` begins at `x₀` and grows at the rate `g (x t)`. All others together catch
`s (x t)`, which depends on the stock, and one player catches `c t`. The catch may jump. -/
structure IsPlay (g s : ℝ → ℝ) (r x₀ : ℝ) (x c : ℝ → ℝ) : Prop where
  /-- The stock at the beginning. -/
  start : x 0 = x₀
  /-- The stock has no jumps. -/
  continuousOn : ContinuousOn x (Ici 0)
  /-- Something is always left. -/
  stock_pos : ∀ t, 0 ≤ t → 0 < x t
  /-- The player always catches something, because the logarithm of zero is not finite. -/
  rate_pos : ∀ t, 0 ≤ t → 0 < c t
  /-- The stock changes by the growth and by what the players catch. -/
  hasDerivWithinAt : ∀ t, 0 < t → HasDerivWithinAt x (g (x t) - s (x t) - c t) (Ioi t) t
  /-- The total catch until each time is finite. -/
  integrable_rate : ∀ T, 0 ≤ T → IntervalIntegrable c volume 0 T
  /-- The payoff until each time is finite. -/
  integrable_payoff : ∀ T, 0 ≤ T →
    IntervalIntegrable (fun t => Real.exp (-r * t) * Real.log (c t)) volume 0 T

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The strategies `s` depend on the stock. They are an equilibrium with the values `V` if the
following is true for each player `i` and each stock `x₀` at the beginning. Some path follows all
strategies and gives the payoff `V i x₀` to player `i`. And no other behavior of `i` gives more in
the long run.

Reference: Clemhout & Wan, *Differential Games—Economic Applications* (1994), §4. -/
@[expose]
def IsEquilibrium (g : ℝ → ℝ) (r : N → ℝ) (s : N → ℝ → ℝ) (V : N → ℝ → ℝ) : Prop :=
  ∀ i x₀, 0 < x₀ →
    (∃ x, IsPlay g (fun z => ∑ j ∈ Finset.univ.erase i, s j z) (r i) x₀ x (fun t => s i (x t)) ∧
      Tendsto (payoff (r i) fun t => s i (x t)) atTop (𝓝 (V i x₀))) ∧
    ∀ x c, IsPlay g (fun z => ∑ j ∈ Finset.univ.erase i, s j z) (r i) x₀ x c →
      ∀ ε > 0, ∀ᶠ T in atTop, payoff (r i) c T ≤ V i x₀ + ε

/-- The payoff of a player with the discount rate `r` who catches the share `l` of the stock, if
all players together catch the share `S`. -/
@[expose]
noncomputable def value (a b r l S x₀ : ℝ) : ℝ :=
  Real.log x₀ / (r + b) + (Real.log l + (a - S) / (r + b)) / r

/-- The sum of `exp (-b * u)` over the times `u` until `t`. -/
@[expose]
noncomputable def memory (b t : ℝ) : ℝ := if b = 0 then t else (1 - Real.exp (-b * t)) / b

/-- The stock at the time `t`, if all players together catch the share `S`. -/
@[expose]
noncomputable def stock (a b S x₀ t : ℝ) : ℝ :=
  Real.exp (Real.log x₀ * Real.exp (-b * t) + (a - S) * memory b t)

/-! ### Fixed shares -/

private theorem hasDerivAt_exp_mul (b t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (b * t)) (Real.exp (b * t) * b) t := by
  simpa using ((hasDerivAt_id t).const_mul b).exp

private theorem hasDerivAt_memory (b t : ℝ) : HasDerivAt (memory b) (Real.exp (-b * t)) t := by
  unfold memory
  split_ifs with h
  · simpa [h] using hasDerivAt_id' t
  · refine (((hasDerivAt_exp_mul (-b) t).const_sub 1).div_const b).congr_deriv ?_
    field_simp

private theorem mul_memory (b t : ℝ) : b * memory b t = 1 - Real.exp (-b * t) := by
  unfold memory
  split_ifs with h
  · simp [h]
  · field_simp

private theorem memory_zero (b : ℝ) : memory b 0 = 0 := by simp [memory]

/-- The stock follows its law. -/
theorem hasDerivAt_stock (a b S x₀ t : ℝ) :
    HasDerivAt (stock a b S x₀) (growth a b (stock a b S x₀ t) - S * stock a b S x₀ t) t := by
  refine (((hasDerivAt_exp_mul (-b) t).const_mul (Real.log x₀)).add
    ((hasDerivAt_memory b t).const_mul (a - S))).exp.congr_deriv ?_
  change stock a b S x₀ t * _ = _
  rw [growth, stock, Real.log_exp]
  have h := mul_memory b t
  have h' : Real.exp (-b * t) = 1 - b * memory b t := by linarith
  generalize Real.exp (Real.log x₀ * Real.exp (-b * t) + (a - S) * memory b t) = X
  rw [h']
  ring

/-- For `b > 0`, the stock tends to a positive limit. It does not depend on the stock at the
beginning. If the players together catch a larger share, then the limit is smaller. -/
theorem tendsto_stock {b : ℝ} (hb : 0 < b) (a S x₀ : ℝ) :
    Tendsto (stock a b S x₀) atTop (𝓝 (Real.exp ((a - S) / b))) := by
  have h₁ : Tendsto (fun t : ℝ => Real.exp (-b * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hb))
  have h₂ := (h₁.const_mul (Real.log x₀)).add (((h₁.const_sub 1).div_const b).const_mul (a - S))
  rw [mul_zero, zero_add, sub_zero, mul_one_div] at h₂
  refine ((Real.continuous_exp.tendsto _).comp h₂).congr fun t => ?_
  simp [stock, memory, hb.ne']

private theorem tendsto_exp_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ => Real.exp (-a * T)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 ha))

private theorem tendsto_mul_memory {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) :
    Tendsto (fun T => Real.exp (-r * T) * memory b T) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun T : ℝ => Real.exp (-r * T) * T) atTop (𝓝 0) := by
    simpa [mul_comm] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr
  refine squeeze_zero' ?_ ?_ h₁ <;> filter_upwards [eventually_ge_atTop 0] with T hT
  · refine mul_nonneg (Real.exp_pos _).le ?_
    unfold memory
    split_ifs with h
    · exact hT
    · refine div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) hb
      have := mul_nonneg hb hT
      linarith
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    unfold memory
    split_ifs with h
    · exact le_rfl
    · rw [div_le_iff₀ (hb.lt_of_ne' h)]
      linarith [Real.add_one_le_exp (-b * T)]

private theorem continuous_stock (a b S x₀ : ℝ) : Continuous (stock a b S x₀) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_stock a b S x₀ t).continuousAt

private theorem stock_pos (a b S x₀ t : ℝ) : 0 < stock a b S x₀ t := Real.exp_pos _

private theorem continuous_payoff {l : ℝ} (hl : 0 < l) (a b r S x₀ : ℝ) :
    Continuous fun t => Real.exp (-r * t) * Real.log (l * stock a b S x₀ t) :=
  (by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t)).mul
    ((continuous_const.mul (continuous_stock a b S x₀)).log
      fun t => (mul_pos hl (stock_pos a b S x₀ t)).ne')

/-- The payoff of a player who always catches the share `l`. -/
theorem tendsto_payoff {a b r l S x₀ : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (hl : 0 < l) :
    Tendsto (payoff r fun t => l * stock a b S x₀ t) atTop (𝓝 (value a b r l S x₀)) := by
  have hd : r + b ≠ 0 := by positivity
  let y (t : ℝ) := Real.log x₀ * Real.exp (-b * t) + (a - S) * memory b t
  let A := (Real.log l + (a - S) / (r + b)) / r
  let F (t : ℝ) := -(Real.exp (-r * t) * (y t / (r + b) + A))
  have hF (t : ℝ) : HasDerivAt F (Real.exp (-r * t) * Real.log (l * stock a b S x₀ t)) t := by
    have h₁ : HasDerivAt y (a - S - b * y t) t := by
      refine (((hasDerivAt_exp_mul (-b) t).const_mul (Real.log x₀)).add
        ((hasDerivAt_memory b t).const_mul (a - S))).congr_deriv ?_
      have h := mul_memory b t
      have h' : Real.exp (-b * t) = 1 - b * memory b t := by linarith
      simp only [y]
      rw [h']
      ring
    refine ((hasDerivAt_exp_mul (-r) t).mul ((h₁.div_const (r + b)).add_const A)).neg.congr_deriv ?_
    rw [Real.log_mul hl.ne' (stock_pos a b S x₀ t).ne', stock, Real.log_exp]
    change _ = _ * (_ + y t)
    simp only [A]
    field_simp
    ring
  have hint (T : ℝ) : payoff r (fun t => l * stock a b S x₀ t) T = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      ((continuous_payoff hl a b r S x₀).intervalIntegrable 0 T)
  have h₁ : Tendsto F atTop (𝓝 0) := by
    have h₂ := (((tendsto_exp_neg (by positivity : 0 < r + b)).const_mul (Real.log x₀)).add
      ((tendsto_mul_memory hb hr).const_mul (a - S))).div_const (r + b)
    have h₃ := (h₂.add ((tendsto_exp_neg hr).mul_const A)).neg
    simp only [mul_zero, zero_mul, add_zero, zero_div, neg_zero] at h₃
    refine h₃.congr fun T => ?_
    have h₄ : Real.exp (-(r + b) * T) = Real.exp (-r * T) * Real.exp (-b * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [F, y, h₄]
    ring
  have h₂ : 0 - F 0 = value a b r l S x₀ := by simp [F, y, A, value, memory_zero]
  rw [← h₂]
  exact (h₁.sub_const (F 0)).congr fun T => (hint T).symm

/-! ### The best reply -/

/-- The weight `u / √(1 - u)` for `u = exp (-k * (T - t))`. It is not bounded near `T`, but it has a
finite integral. -/
private noncomputable def weight (k T t : ℝ) : ℝ :=
  Real.exp (-k * (T - t)) / √(1 - Real.exp (-k * (T - t)))

private theorem weight_integral {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) :
    IntervalIntegrable (weight k T) volume 0 T ∧ ∫ t in (0 : ℝ)..T, weight k T t ≤ 2 / k := by
  let G (t : ℝ) := -(2 / k * √(1 - Real.exp (-k * (T - t))))
  have hcont : ContinuousOn G (Icc 0 T) := by fun_prop
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt G (weight k T t) t := fun t ht => by
    have h₁ : HasDerivAt (fun t : ℝ => Real.exp (-k * (T - t)))
        (Real.exp (-k * (T - t)) * k) t := by
      simpa using (((hasDerivAt_id t).const_sub T).const_mul (-k)).exp
    have h₂ : 0 < 1 - Real.exp (-k * (T - t)) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      have := mul_pos hk (sub_pos.2 ht.2)
      linarith
    refine (((h₁.const_sub 1).sqrt h₂.ne').const_mul (2 / k)).neg.congr_deriv ?_
    have := (Real.sqrt_pos.2 h₂).ne'
    rw [weight]
    field_simp
  have hint : IntervalIntegrable (weight k T) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun t _ =>
        div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hderiv hint]
  have h₁ : √(1 - Real.exp (-k * (T - 0))) ≤ 1 :=
    Real.sqrt_le_one.2 (by linarith [Real.exp_pos (-k * (T - 0))])
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 / k)
  simp only [G, sub_self, mul_zero, Real.exp_zero, Real.sqrt_zero]
  linarith

/-- The logarithm of `1 - u ^ 2` is not too small. -/
private theorem neg_log_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    -Real.log (1 - u ^ 2) ≤ 2 * (u * (u / √(1 - u))) := by
  have h₀ : 0 < 1 - u := sub_pos.2 hu'
  have h₁ : 1 - u ≤ 1 - u ^ 2 := by nlinarith
  have h₂ : 0 < √(1 - u) := Real.sqrt_pos.2 h₀
  have h₃ : √(1 - u) ≤ √(1 - u ^ 2) := Real.sqrt_le_sqrt h₁
  have h₄ : 0 < √(1 - u ^ 2) := h₂.trans_le h₃
  have h₅ : √(1 - u ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have h₆ : √(1 - u ^ 2) * √(1 - u ^ 2) = 1 - u ^ 2 := Real.mul_self_sqrt (h₀.trans_le h₁).le
  have h₇ := Real.log_le_sub_one_of_pos (inv_pos.2 h₄)
  rw [Real.log_inv, Real.log_sqrt (h₀.trans_le h₁).le] at h₇
  have h₈ : (√(1 - u ^ 2))⁻¹ - 1 ≤ u ^ 2 / √(1 - u ^ 2) := by
    rw [inv_eq_one_div, div_sub_one h₄.ne', div_le_div_iff_of_pos_right h₄]
    nlinarith
  have h₉ : u ^ 2 / √(1 - u ^ 2) ≤ u ^ 2 / √(1 - u) :=
    div_le_div_of_nonneg_left (sq_nonneg u) h₂ h₃
  have h₁₀ : u * (u / √(1 - u)) = u ^ 2 / √(1 - u) := by ring
  rw [h₁₀]
  linarith

/-- No behavior gives much more than the value until the time `T`, if `T` is large. -/
private theorem IsPlay.payoff_le {a b K r x₀ T : ℝ} {x c : ℝ → ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (h : IsPlay (growth a b) (fun z => K * z) r x₀ x c) (hT : 0 ≤ T) :
    payoff r c T ≤ (1 - Real.exp (-(r + b) * T)) / (r + b) * Real.log x₀ +
      (1 - Real.exp (-r * T)) / r * (Real.log (r + b) + (a - K - (r + b)) / (r + b)) +
      Real.exp (-(r / 2) * T) * ((|a - K| / (r + b) + 2) * (2 / ((r + b) / 2))) := by
  let d := r + b
  have hd : 0 < d := by positivity
  let p (t : ℝ) := (1 - Real.exp (-d * (T - t))) / d
  let A := Real.log d + (a - K - d) / d
  let C := |a - K| / d + 2
  let w := weight (d / 2) T
  have hC : 0 ≤ C := by positivity
  let y (t : ℝ) := Real.log (x t)
  let D (t : ℝ) := Real.exp (-r * t) * (-y t + p t * (a - K - c t / x t))
  have hsub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
  have hx : ContinuousOn x (uIcc 0 T) := h.continuousOn.mono hsub
  have hx₀ : ∀ t ∈ uIcc 0 T, x t ≠ 0 := fun t ht => (h.stock_pos t (hsub ht)).ne'
  have hy : ContinuousOn y (uIcc 0 T) := hx.log hx₀
  have hpc : Continuous p := by fun_prop
  have hec : Continuous fun t : ℝ => Real.exp (-r * t) := by fun_prop
  have hz : IntervalIntegrable (fun t => c t / x t) volume 0 T := by
    simp only [div_eq_mul_inv]
    exact (h.integrable_rate T hT).mul_continuousOn (hx.inv₀ hx₀)
  have hDint : IntervalIntegrable D volume 0 T := by
    refine IntervalIntegrable.continuousOn_mul ?_ hec.continuousOn
    exact hy.neg.intervalIntegrable.add
      ((intervalIntegrable_const.sub hz).continuousOn_mul hpc.continuousOn)
  have hD : ∫ t in (0 : ℝ)..T, D t = -(p 0 * Real.log x₀) := by
    have h₁ : ∫ t in (0 : ℝ)..T, D t =
        Real.exp (-r * T) * p T * y T - Real.exp (-r * 0) * p 0 * y 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (f := fun t => Real.exp (-r * t) * p t * y t)
        ((hec.mul hpc).continuousOn.mul hy) (fun t ht => ?_) hDint
      rw [min_eq_left hT] at ht
      have hxt := h.stock_pos t ht.1.le
      have h₂ : HasDerivAt p (d * p t - 1) t := by
        have h₃ : HasDerivAt (fun t : ℝ => Real.exp (-d * (T - t)))
            (Real.exp (-d * (T - t)) * d) t := by
          simpa using (((hasDerivAt_id t).const_sub T).const_mul (-d)).exp
        refine ((h₃.const_sub 1).div_const d).congr_deriv ?_
        simp only [p]
        field_simp
        ring
      refine ((((hasDerivAt_exp_mul (-r) t).mul h₂).hasDerivWithinAt).mul
        ((h.hasDerivWithinAt t ht.1).log hxt.ne')).congr_deriv ?_
      have h₃ : (growth a b (x t) - K * x t - c t) / x t = a - b * y t - K - c t / x t := by
        simp only [growth, y]
        field_simp
      rw [h₃]
      simp only [D, d, Pi.mul_apply]
      ring
    have h₂ : p T = 0 := by simp [p]
    rw [h₁, h₂, show y 0 = Real.log x₀ by simp only [y, h.start]]
    simp
  have hw := weight_integral (k := d / 2) (by positivity) hT
  have hpt : ∀ t ∈ Ioo 0 T, Real.exp (-r * t) * Real.log (c t) + D t ≤
      Real.exp (-r * t) * A + Real.exp (-(r / 2) * T) * (C * w t) := fun t ht => by
    have hxt := h.stock_pos t ht.1.le
    have hct := h.rate_pos t ht.1.le
    let u := Real.exp (-(d / 2) * (T - t))
    have hs : 0 < T - t := sub_pos.2 ht.2
    have hu : 0 < u := Real.exp_pos _
    have hu₁ : u < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hd hs; linarith)
    have hq : Real.exp (-d * (T - t)) = u ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hp : p t = (1 - u ^ 2) / d := by simp only [p, hq]
    have hq₁ : 0 < 1 - u ^ 2 := by nlinarith
    have hp₀ : 0 < p t := by rw [hp]; positivity
    have hwt : w t = u / √(1 - u) := rfl
    have hsq : 0 < √(1 - u) := Real.sqrt_pos.2 (sub_pos.2 hu₁)
    have hwu : u ≤ w t := by
      rw [hwt, le_div_iff₀ hsq]
      have : √(1 - u) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      nlinarith
    have hz₀ : 0 < c t / x t := div_pos hct hxt
    -- The logarithm of the share lies below its tangent.
    have h₁ : Real.log (c t) ≤ p t * (c t / x t) - Real.log (p t) - 1 + y t := by
      have h₂ := Real.log_le_sub_one_of_pos (mul_pos hp₀ hz₀)
      rw [Real.log_mul hp₀.ne' hz₀.ne', Real.log_div hct.ne' hxt.ne'] at h₂
      simp only [y]
      linarith
    have h₂ : -Real.log (p t) ≤ Real.log d + 2 * (u * w t) := by
      rw [hp, Real.log_div hq₁.ne' hd.ne', hwt]
      linarith [neg_log_le hu.le hu₁]
    have h₃ : p t * (a - K) ≤ (a - K) / d + |a - K| / d * (u * w t) := by
      have h₄ : p t * (a - K) = (a - K) / d + -(a - K) / d * u ^ 2 := by rw [hp]; ring
      have h₅ : -(a - K) / d ≤ |a - K| / d := div_le_div_of_nonneg_right (neg_le_abs _) hd.le
      have h₆ : u ^ 2 ≤ u * w t := by rw [sq]; exact mul_le_mul_of_nonneg_left hwu hu.le
      rw [h₄]
      have h₇ := mul_le_mul_of_nonneg_right h₅ (sq_nonneg u)
      have h₈ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ |a - K| / d)
      linarith
    have h₄ : Real.log (c t) + (-y t + p t * (a - K - c t / x t)) ≤ A + C * (u * w t) := by
      have h₅ : (a - K - d) / d = (a - K) / d - 1 := by field_simp
      simp only [A, C, h₅]
      linarith
    have h₅ : Real.exp (-r * t) * u ≤ Real.exp (-(r / 2) * T) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h₆ := mul_nonneg hb hs.le
      have h₇ := mul_pos hr ht.1
      simp only [d]
      linarith
    have h₆ : 0 ≤ C * w t := mul_nonneg hC (hu.le.trans hwu)
    calc Real.exp (-r * t) * Real.log (c t) + D t
        = Real.exp (-r * t) * (Real.log (c t) + (-y t + p t * (a - K - c t / x t))) := by
          simp only [D]
          ring
      _ ≤ Real.exp (-r * t) * (A + C * (u * w t)) :=
          mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le
      _ = Real.exp (-r * t) * A + Real.exp (-r * t) * u * (C * w t) := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h₅ h₆]
  have hexp : ∫ t in (0 : ℝ)..T, Real.exp (-r * t) = (1 - Real.exp (-r * T)) / r := by
    have h₁ (t : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-r * t) / r) (Real.exp (-r * t)) t := by
      refine ((hasDerivAt_exp_mul (-r) t).neg.div_const r).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h₁ t)
      (hec.intervalIntegrable 0 T), mul_zero, Real.exp_zero]
    ring
  have hmain := intervalIntegral.integral_mono_on_of_le_Ioo hT
    ((h.integrable_payoff T hT).add hDint)
    (((hec.intervalIntegrable 0 T).mul_const A).add
      ((hw.1.const_mul C).const_mul (Real.exp (-(r / 2) * T)))) hpt
  rw [intervalIntegral.integral_add (h.integrable_payoff T hT) hDint, hD,
    intervalIntegral.integral_add ((hec.intervalIntegrable 0 T).mul_const A)
      ((hw.1.const_mul C).const_mul (Real.exp (-(r / 2) * T))),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hexp] at hmain
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.2 hC)
    (Real.exp_pos (-(r / 2) * T)).le
  have h₂ : p 0 = (1 - Real.exp (-(r + b) * T)) / (r + b) := by simp only [p, d, sub_zero]
  rw [h₂] at hmain
  change payoff r c T + _ ≤ _ at hmain
  simp only [A, C, d] at hmain h₁
  linarith

/-- **The best reply to fixed shares.** All others together catch the share `K`. Then no behavior
gives more than to catch the share `r + b`. This share does not depend on `K`. -/
theorem IsPlay.eventually_payoff_le {a b K r x₀ : ℝ} {x c : ℝ → ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (h : IsPlay (growth a b) (fun z => K * z) r x₀ x c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, payoff r c T ≤ value a b r (r + b) (K + (r + b)) x₀ + ε := by
  have h₁ := ((((tendsto_exp_neg (by positivity : 0 < r + b)).const_sub 1).div_const
    (r + b)).mul_const (Real.log x₀)).add
      ((((tendsto_exp_neg hr).const_sub 1).div_const r).mul_const
        (Real.log (r + b) + (a - K - (r + b)) / (r + b)))
  have h₂ := h₁.add ((tendsto_exp_neg (half_pos hr)).mul_const
    ((|a - K| / (r + b) + 2) * (2 / ((r + b) / 2))))
  have h₃ : (1 - 0) / (r + b) * Real.log x₀ +
      (1 - 0) / r * (Real.log (r + b) + (a - K - (r + b)) / (r + b)) +
      0 * ((|a - K| / (r + b) + 2) * (2 / ((r + b) / 2))) =
      value a b r (r + b) (K + (r + b)) x₀ := by
    rw [value]
    ring
  rw [h₃] at h₂
  filter_upwards [h₂.eventually_lt_const (lt_add_of_pos_right _ hε), eventually_ge_atTop 0]
    with T h₄ h₅
  exact (h.payoff_le hb hr h₅).trans h₄.le

/-! ### All players -/

/-- **An equilibrium with fixed shares.** Let `b ≥ 0`, and let the discount rates be positive. Then
the players are in equilibrium if each player `i` always catches the share `r i + b` of the stock.

Reference: Clemhout & Wan, *Differential Games—Economic Applications* (1994), §4, without noise. -/
theorem isEquilibrium_share {a b : ℝ} {r : N → ℝ} (hb : 0 ≤ b) (hr : ∀ i, 0 < r i) :
    IsEquilibrium (growth a b) r (fun i z => (r i + b) * z)
      fun i => value a b (r i) (r i + b) (∑ j, (r j + b)) := by
  intro i x₀ hx
  let S := ∑ j, (r j + b)
  let K := ∑ j ∈ Finset.univ.erase i, (r j + b)
  have hKS : K + (r i + b) = S := Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hk : 0 < r i + b := add_pos_of_pos_of_nonneg (hr i) hb
  have hs : (fun z => ∑ j ∈ Finset.univ.erase i, (r j + b) * z) = fun z => K * z :=
    funext fun z => (Finset.sum_mul _ _ _).symm
  rw [hs]
  refine ⟨⟨stock a b S x₀, ⟨?_, (continuous_stock a b S x₀).continuousOn,
    fun t _ => stock_pos a b S x₀ t, fun t _ => mul_pos hk (stock_pos a b S x₀ t), fun t _ => ?_,
    fun T _ => ?_, fun T _ => ?_⟩, tendsto_payoff hb (hr i) hk⟩, fun x c hc ε hε => ?_⟩
  · simp [stock, memory_zero, Real.exp_log hx]
  · refine (hasDerivAt_stock a b S x₀ t).hasDerivWithinAt.congr_deriv ?_
    rw [← hKS]
    ring
  · exact (continuous_const.mul (continuous_stock a b S x₀)).intervalIntegrable 0 T
  · exact (continuous_payoff hk a b (r i) S x₀).intervalIntegrable 0 T
  · have := hc.eventually_payoff_le hb (hr i) hε
    rwa [hKS] at this

/-- **The players catch too much.** Let there be `n ≥ 2` identical players. In the equilibrium,
together they catch the share `n * (r + b)`. If they together only catch the share `r + b` and
divide it equally, then all of them get more.

Reference: Clemhout & Wan, *Differential Games—Economic Applications* (1994), §§3–4. -/
theorem value_share_lt {a b r : ℝ} {n : ℕ} (hn : 2 ≤ n) (hb : 0 ≤ b) (hr : 0 < r) (x₀ : ℝ) :
    value a b r (r + b) (n * (r + b)) x₀ < value a b r ((r + b) / n) (r + b) x₀ := by
  have hd : 0 < r + b := by positivity
  have hn₀ : (0 : ℝ) < n := by positivity
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have h₁ := Real.log_lt_sub_one_of_pos hn₀ hn₁.ne'
  have e₁ : (a - n * (r + b)) / (r + b) = a / (r + b) - n := by field_simp
  have e₂ : (a - (r + b)) / (r + b) = a / (r + b) - 1 := by field_simp
  rw [value, value, Real.log_div hd.ne' hn₀.ne', e₁, e₂]
  refine add_lt_add_right ?_ _
  rw [div_lt_div_iff_of_pos_right hr]
  linarith

end

end GameTheoryLib.RenewableResource
