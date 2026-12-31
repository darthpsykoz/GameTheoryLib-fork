module

public import GameTheoryLib.Information.Auctions.Rivals

import GameTheoryLib.MathlibExtras.ProductMeasure
import GameTheoryLib.MathlibExtras.SmallIncrements
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The revenue equivalence theorem

Consider an equilibrium in which the object goes to the buyer with the highest value and a buyer
with value zero pays nothing. Let `Y` be the highest value of the others. A buyer with value `v`
then pays on average the integral of `Y` over the event that `Y` is at most `v`. This does not
depend on the rules of the auction. So all such auctions give the seller the same expected
revenue.

## Notes

The source assumes equal distributions with a positive density and equal strategies. The proof here
needs no density, because the payment formula follows from small increments. Distributions and
strategies can differ between buyers.

## References

* `[MSZ20]`, §12.5.3
-/

namespace GameTheoryLib.SealedBidAuction

public section

open Function MathlibExtras MeasureTheory Set

variable {N : Type*} [Fintype N] [DecidableEq N] [Nontrivial N] {A : SealedBidAuction N}
  {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] {V : Set ℝ}
  {β : N → ℝ → ℝ}

omit [Fintype N] [Nontrivial N] in
private theorem update_bids (β : N → ℝ → ℝ) (w : N → ℝ) (i : N) (z : ℝ) :
    update (fun j => β j (w j)) i (β i z) = fun j => β j (update w i z j) := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- In an efficient profile, a buyer who bids like a buyer with value `z` wins if and only if the
other values are below `z`. -/
private theorem IsEfficient.ae_win (h : IsValueSpace μ V) (heff : A.IsEfficient V β) (i : N)
    {z : ℝ} (hz : z ∈ V) :
    ∀ᵐ w ∂Measure.pi μ, A.win (update (fun j => β j (w j)) i (β i z)) i =
      (rivalMax i ⁻¹' Iic z).indicator 1 w := by
  filter_upwards [h.ae_pi, ae_pi_ne (μ := μ) z] with w hw hne
  have hmem : ∀ j, update w i z j ∈ V := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hz
    · simpa [hj] using hw j
  rw [update_bids]
  obtain ⟨h₁, h₂⟩ := heff _ hmem i
  by_cases hle : rivalMax i w ≤ z
  · rw [indicator_of_mem (by exact hle)]
    refine h₁ fun j hj => ?_
    rw [update_self, update_of_ne hj]
    exact lt_of_le_of_ne ((le_rivalMax hj).trans hle) (hne j)
  · rw [indicator_of_notMem (by exact hle)]
    obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
    refine h₂ ⟨j, ?_⟩
    rw [update_self, update_of_ne hj, he]
    exact not_le.1 hle

/-- The payoff of a buyer with value `v` who bids like a buyer with value `z`. -/
private theorem IsEfficient.interimPayoff_eq (h : IsValueSpace μ V) (heff : A.IsEfficient V β)
    (i : N) {z : ℝ} (hz : z ∈ V) (v : ℝ)
    (hint : Integrable (fun w => A.pay (update (fun j => β j (w j)) i (β i z)) i)
      (Measure.pi μ)) :
    A.interimPayoff μ β i v (β i z) =
      v * (rivalLaw μ i).real (Iic z) - A.expectedPayment μ β i z := by
  have hae := heff.ae_win h i hz
  have hmeas : MeasurableSet (rivalMax i ⁻¹' Iic z : Set (N → ℝ)) :=
    measurable_rivalMax i measurableSet_Iic
  have hwin : Integrable (fun w => A.win (update (fun j => β j (w j)) i (β i z)) i)
      (Measure.pi μ) := by
    refine Integrable.congr ?_ (Filter.EventuallyEq.symm hae)
    exact (integrable_const (1 : ℝ)).indicator hmeas
  rw [interimPayoff, integral_sub (hwin.const_mul v) hint, integral_const_mul,
    integral_congr_ae hae, integral_indicator_one hmeas, expectedPayment, rivalLaw,
    map_measureReal_apply (measurable_rivalMax i) measurableSet_Iic]

/-- **Payment formula.** In an equilibrium in which the highest value wins, the expected payment of
a buyer with value `v` is her payment at value zero plus the integral of the highest value of the
others up to `v`.

Reference: `[MSZ20]`, Theorem 12.23. -/
theorem IsEquilibrium.expectedPayment_eq (heq : A.IsEquilibrium μ V β) (h : IsValueSpace μ V)
    (heff : A.IsEfficient V β) (i : N)
    (hint : ∀ z ∈ V, Integrable (fun w => A.pay (update (fun j => β j (w j)) i (β i z)) i)
      (Measure.pi μ)) {v : ℝ} (hv : v ∈ V) :
    A.expectedPayment μ β i v =
      A.expectedPayment μ β i 0 + ∫ y in Iic v, y ∂rivalLaw μ i := by
  set e := A.expectedPayment μ β i
  set F : ℝ → ℝ := fun z => (rivalLaw μ i).real (Iic z)
  set G : ℝ → ℝ := fun z => ∫ y in Iic z, y ∂rivalLaw μ i
  have hG0 : G 0 = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h.ae_rivalLaw] with y hy hy0
    exact le_antisymm hy0 (h.nonneg y hy)
  -- a buyer with value `x` does not gain if she bids like a buyer with value `y`
  have hdev {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V) : x * F y - e y ≤ x * F x - e x := by
    have := (heq i x hx).2 (β i y) (heq i y hy).1
    rwa [heff.interimPayoff_eq h i hy x (hint y hy), heff.interimPayoff_eq h i hx x (hint x hx)]
      at this
  have key := eq_of_abs_sub_le_sub_mul_sub (D := fun z => e z - G z) (F := F) (h.nonneg v hv)
    fun x hx y hy hxy => by
      have hxV := h.mem_of_le hv hx.1 hx.2
      have hyV := h.mem_of_le hv hy.1 hy.2
      have h₁ := hdev hxV hyV
      have h₂ := hdev hyV hxV
      obtain ⟨h₃, h₄⟩ := h.mul_sub_le_integral (i := i) hxy
      rw [abs_le]
      constructor <;> simp only [F, G] at * <;> nlinarith
  simp only [hG0] at key
  linarith

omit [Nontrivial N] [∀ i, NullSingletonClass (μ i)] in
/-- The expected revenue is the sum of the expected payments of the buyers.

Reference: `[MSZ20]`, proof of Corollary 12.22. -/
theorem revenue_eq_sum_integral
    (hint : ∀ i, Integrable (fun w => A.pay (fun j => β j (w j)) i) (Measure.pi μ)) :
    A.revenue μ β = ∑ i, ∫ v, A.expectedPayment μ β i v ∂μ i := by
  rw [revenue, integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := integral_pi_update (μ := μ) (i := i) (ν := μ i)
    (f := fun w => A.pay (fun j => β j (w j)) i) (by simpa using hint i)
  rw [update_eq_self] at this
  simp only [this, expectedPayment, update_bids]

/-- **Expected revenue.** Suppose that the highest value wins in equilibrium and that a buyer with
value zero pays nothing on average. The revenue then depends only on the distributions of the
values.

Reference: `[MSZ20]`, Corollary 12.24. -/
theorem IsEquilibrium.revenue_eq (heq : A.IsEquilibrium μ V β) (h : IsValueSpace μ V)
    (heff : A.IsEfficient V β) (h0 : ∀ i, A.expectedPayment μ β i 0 = 0)
    (hint : ∀ i, ∀ z ∈ V, Integrable (fun w => A.pay (update (fun j => β j (w j)) i (β i z)) i)
      (Measure.pi μ))
    (hint' : ∀ i, Integrable (fun w => A.pay (fun j => β j (w j)) i) (Measure.pi μ)) :
    A.revenue μ β = ∑ i, ∫ v, ∫ y in Iic v, y ∂rivalLaw μ i ∂μ i := by
  rw [revenue_eq_sum_integral hint']
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [h.ae_mem i] with v hv
  rw [heq.expectedPayment_eq h heff i (hint i) hv, h0, zero_add]

/-- **The revenue equivalence theorem.** Two auctions have equilibria in which the highest value
wins and a buyer with value zero pays nothing on average. Then they give the same expected revenue.

Reference: `[MSZ20]`, Corollary 12.24. -/
theorem IsEquilibrium.revenue_eq_revenue {A' : SealedBidAuction N} {β' : N → ℝ → ℝ}
    (h : IsValueSpace μ V) (heq : A.IsEquilibrium μ V β) (heq' : A'.IsEquilibrium μ V β')
    (heff : A.IsEfficient V β) (heff' : A'.IsEfficient V β')
    (h0 : ∀ i, A.expectedPayment μ β i 0 = 0) (h0' : ∀ i, A'.expectedPayment μ β' i 0 = 0)
    (hint : ∀ i, ∀ z ∈ V, Integrable (fun w => A.pay (update (fun j => β j (w j)) i (β i z)) i)
      (Measure.pi μ))
    (hint' : ∀ i, ∀ z ∈ V, Integrable (fun w => A'.pay (update (fun j => β' j (w j)) i (β' i z)) i)
      (Measure.pi μ))
    (hrev : ∀ i, Integrable (fun w => A.pay (fun j => β j (w j)) i) (Measure.pi μ))
    (hrev' : ∀ i, Integrable (fun w => A'.pay (fun j => β' j (w j)) i) (Measure.pi μ)) :
    A.revenue μ β = A'.revenue μ β' :=
  (heq.revenue_eq h heff h0 hint hrev).trans (heq'.revenue_eq h heff' h0' hint' hrev').symm

end

end GameTheoryLib.SealedBidAuction
