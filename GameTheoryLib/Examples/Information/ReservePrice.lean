module

public import GameTheoryLib.Examples.Information.UniformAuction
public import GameTheoryLib.Information.Auctions.EntryFee

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The best reserve price for uniform values

There are `n ≥ 2` buyers, and their values have the uniform law on `[0, 1]`. The seller sets a
reserve price `ρ`. In the first-price auction and in the second-price auction, he earns on average
`(n - 1) / (n + 1) + ρ ^ n - 2 * n / (n + 1) * ρ ^ (n + 1)`.

The best reserve price is `1 / 2` for every number of buyers. The entry fee `(1 / 2) ^ n` gives the
same revenue. So the seller gains if he sometimes keeps the object. With two buyers, the revenue
grows from `1 / 3` to `5 / 12`.

## References

* `[MSZ20]`, Examples 12.28 and 12.34, Exercises 12.14 and 12.15
-/

namespace GameTheoryLib.Examples.ReservePrice

public section

open MeasureTheory SealedBidAuction Set UniformAuction

variable {N : Type*} [Fintype N]

omit [Fintype N] in
/-- The possible values form the interval `[0, 1]`. -/
theorem isValueSpace : IsValueSpace (fun _ : N => uniform) (Icc 0 1) where
  ordConnected := ordConnected_Icc
  zero_mem := by simp
  nonneg _ hv := hv.1
  ae_mem _ := ae_restrict_mem measurableSet_Icc

variable [Nontrivial N]

/-- All other values are at most `v` with probability `v ^ (n - 1)`. -/
theorem rivalLaw_real_Iic (i : N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (rivalLaw (fun _ => uniform) i).real (Iic v) = v ^ (Fintype.card N - 1) := by
  rw [measureReal_def, rivalLaw_const_Iic, ENNReal.toReal_pow, ← measureReal_def,
    uniform_real_Iic hv]

/-- The expected payment of a buyer with a value `v ≥ ρ`. -/
theorem reservePay_eq (i : N) {ρ v : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ v) (hv : v ≤ 1) :
    reservePay (fun _ => uniform) i ρ v =
      ((Fintype.card N - 1) * v ^ Fintype.card N + ρ ^ Fintype.card N) / Fintype.card N := by
  have h₁ := mul_sub_reservePay_eq (i := i) (isValueSpace (N := N)) hρv
  have h₂ : ∫ t in ρ..v, (rivalLaw (fun _ : N => uniform) i).real (Iic t) =
      ∫ t in ρ..v, t ^ (Fintype.card N - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hρv] at ht
    exact rivalLaw_real_Iic i ⟨hρ.trans ht.1, ht.2.trans hv⟩
  rw [h₂, integral_pow, rivalLaw_real_Iic i ⟨hρ.trans hρv, hv⟩] at h₁
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card N = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  rw [hm] at h₁ ⊢
  simp only [Nat.add_sub_cancel] at h₁
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp at h₁ ⊢
  linear_combination -h₁

/-- The bid of a buyer with a value `v ≥ ρ` in the first-price auction. With two buyers, it is
`v / 2 + ρ ^ 2 / (2 * v)`.

Reference: `[MSZ20]`, equation (12.101). -/
theorem reserveBid_eq (i : N) {ρ v : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ v) (hv0 : 0 < v) (hv : v ≤ 1) :
    reserveBid (fun _ => uniform) i ρ v =
      ((Fintype.card N - 1) * v ^ Fintype.card N + ρ ^ Fintype.card N) /
        (Fintype.card N * v ^ (Fintype.card N - 1)) := by
  have h₁ := measureReal_mul_reserveBid (fun _ : N => uniform) i hρv
  rw [reservePay_eq i hρ hρv hv, rivalLaw_real_Iic i ⟨hv0.le, hv⟩] at h₁
  have hn : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hp : v ^ (Fintype.card N - 1) ≠ 0 := (pow_pos hv0 _).ne'
  field_simp at h₁ ⊢
  linear_combination h₁

/-- The revenue of the seller with `n` buyers and the reserve price `ρ`. -/
@[expose]
noncomputable def revenueOf (n : ℕ) (ρ : ℝ) : ℝ :=
  (n - 1) / (n + 1) + ρ ^ n - 2 * n / (n + 1) * ρ ^ (n + 1)

variable {win : (N → ℝ) → N → ℝ}

/-- The revenue of the second-price auction with a reserve price.

Reference: `[MSZ20]`, Exercises 12.14 and 12.15 (c). -/
theorem revenue_secondPriceReserve_eq (hwin : IsHighestBidRule win) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (secondPriceReserve ρ win).revenue (fun _ => uniform) (fun _ v => v) =
      revenueOf (Fintype.card N) ρ := by
  rw [revenue_secondPriceReserve hwin isValueSpace hρ.1 fun _ => integrable_id_uniform]
  have hset : Ici ρ ∩ Icc 0 1 = Icc ρ 1 := by
    ext v
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hρ.1.trans h.1, h.2⟩⟩
  have hn : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hn' : (Fintype.card N : ℝ) + 1 ≠ 0 := by positivity
  have key (i : N) : ∫ v in Ici ρ, reservePay (fun _ : N => uniform) i ρ v ∂uniform =
      revenueOf (Fintype.card N) ρ / Fintype.card N := by
    rw [uniform, Measure.restrict_restrict measurableSet_Ici, hset, ← uniform,
      setIntegral_congr_fun measurableSet_Icc fun v hv => reservePay_eq i hρ.1 hv.1 hv.2,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hρ.2,
      intervalIntegral.integral_div, intervalIntegral.integral_add
        ((intervalIntegral.intervalIntegrable_pow _).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
      revenueOf]
    simp only [smul_eq_mul, one_pow]
    field_simp
    ring
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The revenue of the first-price auction with a reserve price.

Reference: `[MSZ20]`, equation (12.104) and Exercise 12.15 (a). -/
theorem revenue_firstPriceReserve_eq_revenueOf (hwin : IsHighestBidRule win) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (firstPrice (reserveRule ρ win)).revenue (fun _ => uniform)
      (fun i => reserveBid (fun _ => uniform) i ρ) = revenueOf (Fintype.card N) ρ := by
  rw [revenue_firstPriceReserve_eq hwin isValueSpace uniform_Ioo_pos hρ.1 integrable_id_uniform,
    revenue_secondPriceReserve_eq hwin hρ]

/-- A buyer with the value `1 / 2` expects to earn the fee `(1 / 2) ^ n`. So this fee gives the same
revenue as the reserve price `1 / 2`.

Reference: `[MSZ20]`, Example 12.28 and the end of Example 12.34. -/
theorem revenue_secondPriceFee_eq (hwin : IsHighestBidRule win) :
    (secondPriceFee ((1 / 2) ^ Fintype.card N) win).revenue (fun _ => uniform)
      (fun _ => feeBid (1 / 2)) = revenueOf (Fintype.card N) (1 / 2) := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  rw [revenue_secondPriceFee hwin isValueSpace hmem.1 (fun i => ?_) fun _ => integrable_id_uniform,
    revenue_secondPriceReserve_eq hwin hmem]
  rw [rivalLaw_real_Iic i hmem, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

private theorem pow_lt_of_ne {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≠ 1) (n : ℕ) :
    (n + 2) * t ^ (n + 1) < 1 + (n + 1) * t ^ (n + 2) := by
  have hsq : 0 < (t - 1) ^ 2 := by positivity [sub_ne_zero.2 ht1]
  induction n with
  | zero => norm_num; nlinarith
  | succ n ih =>
    have h₁ : 0 ≤ ((n : ℝ) + 2) * t ^ (n + 1) * (t - 1) ^ 2 := by positivity
    have h₂ : ((n : ℝ) + 2) * t ^ (n + 1) * (t - 1) ^ 2 =
      (1 + (n + 2) * t ^ (n + 3) - (n + 3) * t ^ (n + 2)) -
        (1 + (n + 1) * t ^ (n + 2) - (n + 2) * t ^ (n + 1)) := by ring
    push_cast
    have h₃ : ((n : ℝ) + 1 + 2) * t ^ (n + 1 + 1) = (n + 3) * t ^ (n + 2) := by ring
    have h₄ : 1 + ((n : ℝ) + 1 + 1) * t ^ (n + 1 + 2) = 1 + (n + 2) * t ^ (n + 3) := by ring
    rw [h₃, h₄]
    linarith

/-- **The best reserve price** is `1 / 2`. It does not depend on the number of buyers.

Reference: `[MSZ20]`, Example 12.34 and Exercise 12.15 (b). -/
theorem revenueOf_lt {n : ℕ} (hn : n ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hne : ρ ≠ 1 / 2) :
    revenueOf n ρ < revenueOf n (1 / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := pow_lt_of_ne (t := 2 * ρ) (by linarith) (fun h => hne (by linarith)) m
  have h2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hm : (0 : ℝ) < m + 2 := by positivity
  have key : revenueOf (m + 1) (1 / 2) - revenueOf (m + 1) ρ =
      (1 + (m + 1) * (2 * ρ) ^ (m + 2) - (m + 2) * (2 * ρ) ^ (m + 1)) /
        ((m + 2) * 2 ^ (m + 1)) := by
    simp only [revenueOf, mul_pow, div_pow, one_pow]
    push_cast
    have hm' : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have : 0 < revenueOf (m + 1) (1 / 2) - revenueOf (m + 1) ρ := by
    rw [key]
    exact div_pos (by linarith) (by positivity)
  exact sub_pos.1 this

/-- With two buyers, the best reserve price raises the revenue from `1 / 3` to `5 / 12`.

Reference: `[MSZ20]`, end of Example 12.34. -/
theorem revenueOf_two : revenueOf 2 0 = 1 / 3 ∧ revenueOf 2 (1 / 2) = 5 / 12 := by
  norm_num [revenueOf]

end

end GameTheoryLib.Examples.ReservePrice
