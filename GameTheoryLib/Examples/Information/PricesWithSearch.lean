module

public import GameTheoryLib.Information.Search.Market

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two shops, and buyers who search

A buyer who sees the price `p` buys the amount `1 - p`. So the utility is `(1 - p) ^ 2 / 2`, and a
seller with the production cost `c` earns `(p - c) * (1 - p)`. The monopoly price is `(1 + c) / 2`.

* If all sellers have the cost zero, then all of them ask `1 / 2` for each positive cost of the
  search, also if it is tiny (`isEquilibrium_equalSellers_iff`). If buyers knew all prices, then
  competition would push the price to zero.
* Now half of the sellers have the cost `0`, and the others have the cost `1 / 4`. The search costs
  `9 / 400`. In an equilibrium, the first sellers ask their monopoly price `1 / 2`. The others would
  like to ask `5 / 8`, but then the buyers go away. So they ask `3 / 5`
  (`isEquilibrium_twoCosts`).

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, §3, describes
such markets. The numbers here are our own.
-/

namespace GameTheoryLib.Examples.PricesWithSearch

open GameTheoryLib.Search MeasureTheory Set

public section

/-- The demand at the price `p` is `1 - p`. The type of a seller gives the production cost. -/
@[expose] noncomputable def market {T : Type*} (productionCost : T → ℝ) (k : ℝ) :
    SearchMarket T where
  prices := Icc 0 1
  utility p := (1 - p) ^ 2 / 2
  profit c p := (p - productionCost c) * (1 - p)
  cost := k

variable {T : Type*} {a : T → ℝ} {k x : ℝ}

/-- The utility falls strictly with the price. -/
theorem strictAntiOn_utility : StrictAntiOn (market a k).utility (market a k).prices := by
  intro p hp q hq hpq
  have : q ≤ 1 := hq.2
  simp only [market]
  nlinarith

/-- **Equal sellers ask the monopoly price**, for each positive cost of the search. -/
theorem isEquilibrium_equalSellers_iff [MeasurableSpace T] {G : Measure T}
    [IsProbabilityMeasure G] (hk : 0 < k) {P : T → ℝ} :
    (market (fun _ : T => 0) k).IsEquilibrium G P x ↔
      P =ᵐ[G] (fun _ => 1 / 2) ∧ x = 1 / 8 - k := by
  have h := SearchMarket.isEquilibrium_iff_monopoly (M := market (fun _ : T => 0) k) (G := G)
    (P := P) (x := x) (pₘ := 1 / 2) (π := fun p => p * (1 - p)) (fun c => by simp [market]) hk
    ordConnected_Icc strictAntiOn_utility (Continuous.continuousOn (by
      simp only [market]
      fun_prop)) ⟨by norm_num, by norm_num⟩ ?_ ?_ (by norm_num)
  · rw [h]
    norm_num [market]
  · rintro p ⟨-, hp⟩ q ⟨-, hq⟩ hpq
    have : q ≤ 1 / 2 := hq
    dsimp only
    nlinarith
  · intro p _ hp
    have := pow_pos (abs_pos.2 (sub_ne_zero.2 hp)) 2
    rw [sq_abs] at this
    nlinarith

/-- The two types of sellers have the production costs `0` and `1 / 4`. -/
@[expose] noncomputable def twoCosts : Bool → ℝ
  | false => 0
  | true => 1 / 4

/-- Both types of sellers have the probability one half. -/
@[expose] noncomputable def half : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac false + (2⁻¹ : ENNReal) • Measure.dirac true

instance : IsProbabilityMeasure half := ⟨by simp [half, ENNReal.inv_two_add_inv_two]⟩

/-- **Different costs lead to different prices.** The sellers with the cost `0` ask `1 / 2`, and the
sellers with the cost `1 / 4` ask `3 / 5`. This is less than their monopoly price `5 / 8`. -/
theorem isEquilibrium_twoCosts : (market twoCosts (9 / 400)).IsEquilibrium half
    (fun | false => 1 / 2 | true => 3 / 5) (2 / 25) := by
  have h := SearchMarket.isEquilibrium_min (M := market twoCosts (9 / 400)) (G := half)
    (m := fun c => (1 + twoCosts c) / 2) (pₛ := 3 / 5) strictAntiOn_utility ?_
    ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_ .of_finite ?_
  · convert h using 1
    · funext c
      cases c <;> norm_num [twoCosts]
    · norm_num [market]
  · rintro (_ | _) <;> norm_num [market, twoCosts]
  · rintro c p ⟨-, hp⟩ q ⟨-, hq⟩ hpq
    have : q ≤ (1 + twoCosts c) / 2 := hq
    simp only [market]
    nlinarith
  · intro c p _
    simp only [market]
    nlinarith [sq_nonneg (p - (1 + twoCosts c) / 2)]
  · rintro (_ | _) <;> norm_num [market, twoCosts]
  · have (b : Bool) : IsFiniteMeasure ((2⁻¹ : ENNReal) • Measure.dirac b) :=
      Measure.smul_finite _ (by simp)
    rw [SearchMarket.isReservationValue_map_iff (Measurable.of_discrete).aemeasurable, half,
      integral_add_measure .of_finite .of_finite, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num [market, twoCosts]

end

end GameTheoryLib.Examples.PricesWithSearch
