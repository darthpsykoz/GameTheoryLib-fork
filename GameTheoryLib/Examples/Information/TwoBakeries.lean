module

public import GameTheoryLib.Information.Search.PrivateCosts

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two bakeries

A loaf costs 1 to bake, and each buyer pays at most 4. Each of the two bakeries has one regular
buyer. Two more buyers compare the prices each morning.

* No pair of fixed prices is stable (`not_isNashEquilibrium`).
* In the only equilibrium with the same law for both, the prices are between 2 and 4. On half of the
  days, a bakery asks at least 5 / 2 (`law_median`).
* Each bakery earns 3, as much as it could earn from its regular buyer alone (`profit_eq`).
* If the cost `t` of a bakery is private and uniform between 0 and 1, then the bakery asks
  `(5 - t ^ 2) / (3 - 2 * t)` and makes no random choice (`privatePrice_eq`).
-/

namespace GameTheoryLib.Examples

public section

open MeasureTheory Search Set

namespace TwoBakeries

/-- No pair of fixed prices is an equilibrium. -/
theorem not_isNashEquilibrium (x : (salesGame (Fin 2) 1 4 1 2).Profile) :
    ¬ (salesGame (Fin 2) 1 4 1 2).IsNashEquilibrium x :=
  not_isNashEquilibrium_salesGame (by norm_num) one_pos two_pos x

/-- The law of the prices of each bakery. -/
noncomputable def law : ProbabilityMeasure (Icc (1 : ℝ) 4) := salesLaw (Fin 2) (by norm_num) 1 2

/-- There is no other equilibrium in which both bakeries have the same law. -/
theorem isNashEquilibrium_iff (μ : ProbabilityMeasure (Icc (1 : ℝ) 4)) :
    (salesGame (Fin 2) 1 4 1 2).measureExtension.IsNashEquilibrium (fun _ => μ) ↔ μ = law :=
  isNashEquilibrium_salesGame_iff (by norm_num) one_pos two_pos μ

/-- No bakery asks less than 2. -/
theorem law_lt_two : (law : Measure (Icc (1 : ℝ) 4)) {x | (x : ℝ) < 2} = 0 := by
  have h := salesLaw_lt_eq_zero (N := Fin 2) (c := 1) (v := 4) (by norm_num) one_pos two_pos
  norm_num at h
  exact h

/-- The chance that the other bakery is more expensive than the price `p`. -/
theorem law_gt {p : ℝ} (h₁ : 2 ≤ p) (h₂ : p ≤ 4) :
    (law : Measure (Icc (1 : ℝ) 4)).real {x | p < (x : ℝ)} = (4 - p) / (2 * (p - 1)) := by
  have h := mul_add_mul_salesLaw_pow (N := Fin 2) (c := 1) (v := 4) (p := p) (by norm_num) one_pos
    two_pos (by linarith) h₂
  rw [Fintype.card_fin, pow_one] at h
  rw [eq_div_iff (by linarith)]
  change (p - 1) * (1 + 2 * (law : Measure (Icc (1 : ℝ) 4)).real {x | p < (x : ℝ)}) = _ at h
  linarith

/-- On half of the days, a bakery asks more than 5 / 2. -/
theorem law_median : (law : Measure (Icc (1 : ℝ) 4)).real {x | 5 / 2 < (x : ℝ)} = 1 / 2 := by
  rw [law_gt (by norm_num) (by norm_num)]
  norm_num

/-- All prices between 2 and 4 give the profit 3: one regular buyer and, if the other bakery is more
expensive, two more buyers. -/
theorem profit_eq {p : ℝ} (h₁ : 2 ≤ p) (h₂ : p ≤ 4) :
    (p - 1) * (1 + 2 * (law : Measure (Icc (1 : ℝ) 4)).real {x | p < (x : ℝ)}) = 3 := by
  rw [law_gt h₁ h₂]
  have : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The price of a bakery with the private cost `t`. -/
theorem privatePrice_eq (t : ℝ) :
    privatePrice 1 id 4 1 2 t = (5 - t ^ 2) / (3 - 2 * t) := by
  have h : ∫ x in t..1, id x * (2 * (((1 : ℕ) : ℝ) * (1 - x) ^ (1 - 1))) = 1 - t ^ 2 := by
    simp only [id, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [privatePrice, h]
  congr 1 <;> ring

/-- A bakery with the private cost `t` loses if it asks another price. -/
theorem profit_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 2) {p : ℝ} (hp : p ≤ 4)
    (hne : p ≠ (5 - t ^ 2) / (3 - 2 * t)) :
    ∫ τ : Fin 2 → ℝ, salesProfit t 1 2
        (Function.update (fun j => privatePrice 1 id 4 1 2 (τ j)) i p) i
        ∂(Measure.pi fun _ => volume.restrict (Icc 0 1)) <
      ∫ τ : Fin 2 → ℝ, salesProfit t 1 2
        (Function.update (fun j => privatePrice 1 id 4 1 2 (τ j)) i ((5 - t ^ 2) / (3 - 2 * t))) i
        ∂(Measure.pi fun _ => volume.restrict (Icc 0 1)) := by
  rw [← privatePrice_eq t] at hne ⊢
  exact integral_salesProfit_lt_privatePrice (N := Fin 2) (k := id) (strictMono_id.strictMonoOn _)
    (fun _ ht => by simpa using ht.2.trans_lt (by norm_num)) one_pos two_pos ht i hp hne

end TwoBakeries

end

end GameTheoryLib.Examples
