module

public import GameTheoryLib.Examples.Information.UniformAuction
public import GameTheoryLib.Information.Auctions.RiskAversion

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two buyers who avoid risk

Two buyers have uniform values on `[0, 1]`, and a gain of `x` has the utility `x ^ c`. In the
first-price auction, a buyer with value `v` bids `v / (1 + c)`. For `c = 1`, this is `v / 2`. The
seller earns `2 / (3 * (1 + c))` on average. This is more than `1 / 3` if and only if `c < 1`, that
is, if the buyers avoid risk.

## References

* `[MSZ20]`, Exercise 12.27
-/

namespace GameTheoryLib.Examples.CautiousBidders

public section

open MeasureTheory SealedBidAuction Set UniformAuction

variable {c : ℝ} {win : (Fin 2 → ℝ) → Fin 2 → ℝ}

/-- The utility `x ^ c` of a gain, extended by `x` for losses. -/
@[expose]
noncomputable def utility (c x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ c else x

/-- For `0 < c < 1`, the buyers avoid risk. -/
theorem strictConcaveOn_utility (hc : 0 < c) (hc1 : c < 1) :
    StrictConcaveOn ℝ (Ici 0) (utility c) :=
  (Real.strictConcaveOn_rpow hc hc1).congr fun x hx => by
    simp [utility, mem_Ici.1 hx]

/-- The bid of a buyer with value `v` is `v / (1 + c)`. -/
theorem powerBid_eq (hc : 0 < c) (i : Fin 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    powerBid c (fun _ => uniform) i v = v / (1 + c) := by
  have hF {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (rivalLaw (fun _ => uniform) i).real (Iic t) = t := by
    rw [rivalLaw_eq, uniform_real_Iic ht]
  rcases hv.1.eq_or_lt with rfl | hv0
  · simp [powerBid]
  have hint : ∫ t in (0)..v, (rivalLaw (fun _ => uniform) i).real (Iic t) ^ c⁻¹ =
      ∫ t in (0)..v, t ^ c⁻¹ :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hv.1] at ht
      simp only [hF ⟨ht.1, ht.2.trans hv.2⟩]
  have hinv : 0 < c⁻¹ := inv_pos.2 hc
  have hpow := Real.rpow_pos_of_pos hv0 c⁻¹
  rw [powerBid, hint, hF hv, integral_rpow (.inl (by linarith)), Real.zero_rpow (by positivity),
    Real.rpow_add_one hv0.ne']
  field_simp
  ring

/-- **The equilibrium.** Both buyers bid their value divided by `1 + c`.

Reference: `[MSZ20]`, Exercise 12.27(d). -/
theorem isUtilityEquilibrium (hwin : IsHighestBidRule win) (hc : 0 < c) :
    IsUtilityEquilibrium win ownBid (utility c) (fun _ => uniform) (Icc 0 1)
      (powerBid c fun _ => uniform) :=
  isUtilityEquilibrium_powerBid hwin hc isValueSpace uniform_Ioo_pos
    (fun x hx => by simp [utility, hx]) fun x hx => by simp [utility, hx.not_ge, hx.le]

/-- **The revenue** is `2 / (3 * (1 + c))`.

Reference: `[MSZ20]`, Exercise 12.27(f). -/
theorem revenue_eq (hwin : IsHighestBidRule win) (hc : 0 < c) :
    (firstPrice win).revenue (fun _ => uniform) (powerBid c fun _ => uniform) =
      2 / (3 * (1 + c)) := by
  have hβ : (powerBid c fun _ : Fin 2 => uniform) = fun _ : Fin 2 =>
      powerBid c (fun _ : Fin 2 => uniform) 0 :=
    funext₂ fun j v => by simp only [powerBid, rivalLaw_eq]
  rw [hβ, revenue_firstPrice_eq_sum hwin isValueSpace
    (strictMonoOn_powerBid hc isValueSpace uniform_Ioo_pos 0)
    (fun v hv => powerBid_mem hc isValueSpace uniform_Ioo_pos 0 hv) fun _ => integrable_id_uniform]
  have (i : Fin 2) : ∫ v, (rivalLaw (fun _ : Fin 2 => uniform) i).real (Iic v) *
      powerBid c (fun _ : Fin 2 => uniform) 0 v ∂uniform = 1 / (3 * (1 + c)) := by
    have h₁ : ∫ v, (rivalLaw (fun _ : Fin 2 => uniform) i).real (Iic v) *
        powerBid c (fun _ : Fin 2 => uniform) 0 v ∂uniform =
          ∫ v in Icc (0 : ℝ) 1, v ^ 2 / (1 + c) :=
      setIntegral_congr_fun measurableSet_Icc fun v hv => by
        simp only [powerBid_eq hc 0 hv, rivalLaw_eq, uniform_real_Iic hv]
        ring
    rw [h₁, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div, integral_pow]
    field_simp
    norm_num
  simp only [this, Fin.sum_univ_two]
  ring

/-- The first-price auction earns more than the second-price auction if and only if `c < 1`. -/
theorem revenue_secondPrice_lt_iff (hwin : IsHighestBidRule win) (hc : 0 < c) :
    (secondPrice win).revenue (fun _ => uniform) (fun _ v => v) <
      (firstPrice win).revenue (fun _ => uniform) (powerBid c fun _ => uniform) ↔ c < 1 := by
  rw [(revenue_eq_third hwin).1, revenue_eq hwin hc, div_lt_div_iff₀ (by norm_num) (by positivity)]
  constructor <;> intro h <;> linarith

end

end GameTheoryLib.Examples.CautiousBidders
