module

public import GameTheoryLib.Information.Search.ReservationValue
public import Mathlib.MeasureTheory.Measure.Map

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Prices in a market where buyers search

There are many sellers and many buyers. Each seller asks one price. A buyer knows the law of the
prices, but not which seller asks which price. To see the price of one more seller, the buyer pays
the cost `k`. In an equilibrium, the buyers use the best reservation rule for the law of the prices,
and each seller asks the best price for this rule.

* **Diamond's paradox** (`isEquilibrium_iff_monopoly`): if all sellers are equal and the search has
  a positive cost, then all of them ask the monopoly price. The size of the cost does not matter.
* **Different prices** (`isEquilibrium_min`, `ae_eq_const_of_min_ae_eq_const`): let the sellers have
  different costs of production. Then there is an equilibrium in which each seller asks the own
  monopoly price or the highest price that buyers accept. If the monopoly prices are different, then
  the prices in this equilibrium are also different.

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, §3.
-/

namespace GameTheoryLib.Search

public section

open Filter MeasureTheory Set
open scoped Topology

/-- A market where buyers search for a good price. The sellers have types in `T`, for example their
costs of production. -/
structure SearchMarket (T : Type*) where
  /-- The prices that sellers can ask. -/
  prices : Set ℝ
  /-- The utility of a buyer who buys at this price. -/
  utility : ℝ → ℝ
  /-- The profit of a seller from one buyer who buys at this price. -/
  profit : T → ℝ → ℝ
  /-- The cost of the search for one more price. -/
  cost : ℝ

namespace SearchMarket

variable {T : Type*} {M : SearchMarket T} {P m : T → ℝ} {x pₘ pₛ : ℝ}

open Classical in
/-- The profit of a seller from one buyer who only buys if the utility is at least `x`. -/
@[expose] noncomputable def visitProfit (M : SearchMarket T) (x : ℝ) (c : T) (p : ℝ) : ℝ :=
  if x ≤ M.utility p then M.profit c p else 0

variable [MeasurableSpace T] {G : Measure T}

/-- The sellers of type `c` ask the price `P c`, and the buyers accept a price if its utility is at
least `x`. This is an *equilibrium* if `x` is the reservation value for the prices, and almost no
seller earns more with another price. Here `G` is the law of the types. The payoffs are not
discounted.

A buyer who rejects a price goes to another seller, and one seller does not change the law of the
prices. So each seller only looks at the profit from one visit. -/
structure IsEquilibrium (M : SearchMarket T) (G : Measure T) (P : T → ℝ) (x : ℝ) : Prop where
  /-- Sellers only ask possible prices. -/
  mem_prices : ∀ᵐ c ∂G, P c ∈ M.prices
  /-- The utility of the buyers has a finite mean. -/
  integrable : Integrable (fun c => M.utility (P c)) G
  /-- The buyers use the best reservation rule. -/
  isReservationValue : IsReservationValue (G.map fun c => M.utility (P c)) 1 M.cost x
  /-- The sellers ask the best prices. -/
  optimal : ∀ᵐ c ∂G, ∀ p ∈ M.prices, M.visitProfit x c p ≤ M.visitProfit x c (P c)

/-- The reservation value, written with the types of the sellers. -/
theorem isReservationValue_map_iff {f : T → ℝ} (hf : AEMeasurable f G) {k : ℝ} :
    IsReservationValue (G.map f) 1 k x ↔ ∫ c, max (f c - x) 0 ∂G = k := by
  rw [isReservationValue_one_iff, expectedGain, integral_map hf]
  exact (Measurable.aestronglyMeasurable (by fun_prop))

/-- If the search has a positive cost, then some sellers offer strictly more than the reservation
value. -/
private theorem frequently_lt {f : T → ℝ} {k : ℝ} (hk : 0 < k)
    (h : ∫ c, max (f c - x) 0 ∂G = k) : ∃ᵐ c ∂G, x < f c := by
  intro hle
  refine hk.ne' (h ▸ integral_eq_zero_of_ae (hle.mono fun c hc => ?_))
  exact max_eq_right (sub_nonpos.2 (not_lt.1 hc))

/-- **Diamond's paradox.** Let all sellers have the same profit function `π`, with the monopoly
price `pₘ`, and let the search have a positive cost. Then the only equilibrium is that all sellers
ask the monopoly price. This does not depend on the size of the cost.

The utility of the buyers is a continuous function of the price and falls strictly. The profit rises
strictly up to the monopoly price, and it is lower at all other prices.

Reference: McMillan & Rothschild, *Search* (1994), §§1 and 3, who explain the result of Diamond
(1971) for buyers who want one unit of a good. We allow all demand functions, with our own proof. -/
theorem isEquilibrium_iff_monopoly [IsProbabilityMeasure G] {π : ℝ → ℝ}
    (hπ : ∀ c, M.profit c = π) (hk : 0 < M.cost) (hS : M.prices.OrdConnected)
    (hU : StrictAntiOn M.utility M.prices) (hUc : ContinuousOn M.utility M.prices)
    (hm : pₘ ∈ M.prices) (hmono : StrictMonoOn π (M.prices ∩ Iic pₘ))
    (hmax : ∀ p ∈ M.prices, p ≠ pₘ → π p < π pₘ) (hpos : 0 < π pₘ) :
    M.IsEquilibrium G P x ↔ P =ᵐ[G] (fun _ => pₘ) ∧ x = M.utility pₘ - M.cost := by
  constructor
  · intro h
    have hgain := (isReservationValue_map_iff h.integrable.aemeasurable).1 h.isReservationValue
    -- Some seller offers more than the reservation value. This seller asks the monopoly price.
    obtain ⟨c, hcx, hcS, hc⟩ := ((frequently_lt hk hgain).and_eventually
      (h.mem_prices.and h.optimal)).exists
    have hxm : x < M.utility pₘ := by
      rcases lt_trichotomy (P c) pₘ with hlt | heq | hgt
      · exfalso
        have h₁ : ∀ᶠ p in 𝓝[>] P c, p ∈ Ioo (P c) pₘ := Ioo_mem_nhdsGT hlt
        have h₂ : ∀ᶠ p in 𝓝[>] P c, x < M.utility p := by
          have hsub : 𝓝[>] P c ≤ 𝓝[M.prices] P c := by
            refine le_inf inf_le_left (le_principal_iff.2 ?_)
            filter_upwards [h₁] with p hp
            exact hS.out hcS hm (Ioo_subset_Icc_self hp)
          exact ((hUc _ hcS).mono_left hsub).eventually_const_lt hcx
        obtain ⟨p, hp, hpx⟩ := (h₁.and h₂).exists
        have hpS := hS.out hcS hm (Ioo_subset_Icc_self hp)
        have h₃ := hc p hpS
        rw [visitProfit, visitProfit, ite_eq_left hpx.le, ite_eq_left hcx.le, hπ] at h₃
        exact h₃.not_gt (hmono ⟨hcS, hlt.le⟩ ⟨hpS, hp.2.le⟩ hp.1)
      · rwa [← heq]
      · exact hcx.trans (hU hm hcS hgt)
    have hP : P =ᵐ[G] fun _ => pₘ := by
      filter_upwards [h.mem_prices, h.optimal] with c hcS hc
      by_contra hne
      have h₁ := hc pₘ hm
      rw [visitProfit, visitProfit, ite_eq_left hxm.le, hπ] at h₁
      split_ifs at h₁
      · exact h₁.not_gt (hmax _ hcS hne)
      · exact h₁.not_gt hpos
    refine ⟨hP, ?_⟩
    have h₁ : ∫ c, max (M.utility (P c) - x) 0 ∂G = M.utility pₘ - x := by
      rw [integral_congr_ae (g := fun _ => M.utility pₘ - x) (hP.mono fun c hc => ?_)]
      · simp
      · dsimp only at hc ⊢
        rw [hc, max_eq_left (by linarith)]
    linarith
  · rintro ⟨hP, rfl⟩
    have hint : Integrable (fun c => M.utility (P c)) G :=
      (integrable_const (M.utility pₘ)).congr (hP.mono fun c hc => by simp only [hc])
    refine ⟨hP.mono fun c hc => hc ▸ hm, hint, ?_, ?_⟩
    · rw [isReservationValue_map_iff hint.aemeasurable,
        integral_congr_ae (g := fun _ => M.cost) (hP.mono fun c hc => ?_)]
      · simp
      · dsimp only at hc ⊢
        rw [hc, sub_sub_cancel, max_eq_left hk.le]
    · filter_upwards [hP] with c hc p hp
      rw [hc, visitProfit, visitProfit, ite_eq_left (sub_le_self _ hk.le), hπ]
      split_ifs
      · by_cases hpm : p = pₘ
        · rw [hpm]
        · exact (hmax p hp hpm).le
      · exact hpos.le

/-- **An equilibrium with sellers of different types.** Let `m c` be the monopoly price of the type
`c`. Suppose that all sellers ask their monopoly prices, and let `pₛ` be the highest price that
buyers accept for these prices. Now all sellers with a higher monopoly price ask `pₛ`. This is an
equilibrium: the best rule of the buyers does not change.

Reference: McMillan & Rothschild, *Search* (1994), §3, for the model of Reinganum (1979). There, the
demand has a constant elasticity. -/
theorem isEquilibrium_min (hU : StrictAntiOn M.utility M.prices) (hm : ∀ c, m c ∈ M.prices)
    (hs : pₛ ∈ M.prices) (hmono : ∀ c, MonotoneOn (M.profit c) (M.prices ∩ Iic (m c)))
    (hmax : ∀ c, ∀ p ∈ M.prices, M.profit c p ≤ M.profit c (m c))
    (hpos : ∀ c, 0 ≤ M.profit c (min (m c) pₛ)) [IsFiniteMeasure G]
    (hint : Integrable (fun c => M.utility (m c)) G)
    (hres : IsReservationValue (G.map fun c => M.utility (m c)) 1 M.cost (M.utility pₛ)) :
    M.IsEquilibrium G (fun c => min (m c) pₛ) (M.utility pₛ) := by
  have hmem (c : T) : min (m c) pₛ ∈ M.prices := by
    rcases min_choice (m c) pₛ with h | h <;> rw [h]
    exacts [hm c, hs]
  have hUmin (c : T) : M.utility (min (m c) pₛ) = max (M.utility (m c)) (M.utility pₛ) := by
    rcases le_total (m c) pₛ with h | h
    · rw [min_eq_left h, max_eq_left (hU.antitoneOn (hm c) hs h)]
    · rw [min_eq_right h, max_eq_right (hU.antitoneOn hs (hm c) h)]
  have hint' : Integrable (fun c => M.utility (min (m c) pₛ)) G := by
    simp only [hUmin]
    exact hint.sup (integrable_const _)
  refine ⟨Eventually.of_forall hmem, hint', ?_, Eventually.of_forall fun c p hp => ?_⟩
  · rw [isReservationValue_map_iff hint'.aemeasurable]
    rw [isReservationValue_map_iff hint.aemeasurable] at hres
    rw [← hres]
    congr 1
    funext c
    rw [hUmin]
    rcases le_total (M.utility pₛ) (M.utility (m c)) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, sub_self, max_self, max_eq_right (sub_nonpos.2 h)]
  · have hacc : M.utility pₛ ≤ M.utility (min (m c) pₛ) := by
      rw [hUmin]
      exact le_max_right _ _
    rw [visitProfit, visitProfit, ite_eq_left hacc]
    split_ifs with h
    · have hle : p ≤ pₛ := (hU.le_iff_ge hs hp).1 h
      rcases le_total (m c) pₛ with h' | h'
      · rw [min_eq_left h']
        exact hmax c p hp
      · rw [min_eq_right h']
        exact hmono c ⟨hp, hle.trans h'⟩ ⟨hs, h'⟩ hle
    · exact hpos c

/-- **The prices are different.** In this equilibrium, let the search have a positive cost. If
almost all sellers ask the same price, then almost all sellers have the same monopoly price. -/
theorem ae_eq_const_of_min_ae_eq_const (hU : StrictAntiOn M.utility M.prices)
    (hm : ∀ c, m c ∈ M.prices) (hs : pₛ ∈ M.prices) (hk : 0 < M.cost)
    (hint : Integrable (fun c => M.utility (m c)) G)
    (hres : IsReservationValue (G.map fun c => M.utility (m c)) 1 M.cost (M.utility pₛ))
    {p : ℝ} (hp : (fun c => min (m c) pₛ) =ᵐ[G] fun _ => p) : m =ᵐ[G] fun _ => p := by
  rw [isReservationValue_map_iff hint.aemeasurable] at hres
  obtain ⟨c, hc, hcp⟩ := ((frequently_lt hk hres).and_eventually hp).exists
  have hlt : m c < pₛ := (hU.lt_iff_gt hs (hm c)).1 hc
  have hps : p < pₛ := by
    rw [← show min (m c) pₛ = p from hcp, min_eq_left hlt.le]
    exact hlt
  filter_upwards [hp] with c hc
  rcases min_choice (m c) pₛ with h | h
  · exact h.symm.trans hc
  · exact absurd (h.symm.trans hc) hps.ne'

end SearchMarket

end

end GameTheoryLib.Search
