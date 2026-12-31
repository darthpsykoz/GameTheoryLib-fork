module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A seller who can always make a new offer

A seller has a good without value to the seller. A buyer knows the own value of the good. At each
date, the seller names a price, and the buyer accepts or waits. Money at the date `n` is worth
`δ ^ n` today. The seller cannot promise that the price will not fall.

We only look at simple strategies. A buyer with the value `v` accepts each price up to `accept v`.
If no price was accepted so far, then the seller believes that the value is at most `w`. We call `w`
the state. The next price `price w` depends only on the state.

`IsStationaryEquilibrium` says that the seller has a best answer in each state, and each remaining
type of the buyer has a best answer for each price. Both compare with all other plans, not only with
simple ones. We say nothing about a buyer with a value above `w`, who must have made a mistake.

## References

* `[ACD02]`, §3, the seller-offer game
-/

namespace GameTheoryLib

@[expose] public section

open MeasureTheory Set

/-- The state after the price `p` was not accepted. Then the value is at most this number. -/
noncomputable def nextState (accept : ℝ → ℝ) (w p : ℝ) : ℝ :=
  sSup (insert 0 {v ∈ Icc 0 w | accept v < p})

/-- The states if the seller names the prices `q 0`, `q 1`, … and nobody accepts. -/
noncomputable def stateAfter (accept : ℝ → ℝ) (w : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => w
  | n + 1 => nextState accept (stateAfter accept w q n) (q n)

/-- The states if the seller uses the own rule for the prices and nobody accepts. -/
noncomputable def ownState (accept price : ℝ → ℝ) (w : ℝ) : ℕ → ℝ
  | 0 => w
  | n + 1 => nextState accept (ownState accept price w n) (price (ownState accept price w n))

/-- **A simple equilibrium.** In each state, the seller has a best answer. For each price, each type
of the buyer up to the state `w` has a best answer. The function `value` is the best discounted
profit of the seller. It counts a buyer only with the probability of the type, so it is not divided
by the probability of the state. The law `ν` has no atoms, and all values are between `0` and `b`.

Reference: Ausubel, Cramton & Deneckere (2002), §3, stationary equilibrium. -/
structure IsStationaryEquilibrium (ν : Measure ℝ) (b δ : ℝ) (accept price value : ℝ → ℝ) :
    Prop where
  /-- No list of prices gives the seller more than `value`. -/
  seller_le : ∀ w ∈ Icc 0 b, ∀ (q : ℕ → ℝ) (n : ℕ),
    ∑ k ∈ Finset.range n, δ ^ k * (q k *
      ν.real (Ioc (stateAfter accept w q (k + 1)) (stateAfter accept w q k))) ≤ value w
  /-- The own prices give the seller exactly `value`. -/
  seller_eq : ∀ w ∈ Icc 0 b, HasSum (fun k => δ ^ k * (price (ownState accept price w k) *
    ν.real (Ioc (ownState accept price w (k + 1)) (ownState accept price w k)))) (value w)
  /-- If the buyer accepts, then no later date is better, and it is not better to never buy. -/
  buyer_accept : ∀ w ∈ Icc 0 b, ∀ v ∈ Icc 0 w, ∀ p ≤ accept v, 0 ≤ v - p ∧ ∀ n,
    δ ^ (n + 1) * (v - price (ownState accept price (nextState accept w p) n)) ≤ v - p
  /-- If the buyer waits, then some later date is at least as good, or never to buy. -/
  buyer_wait : ∀ w ∈ Icc 0 b, ∀ v ∈ Icc 0 w, ∀ p, accept v < p → v - p ≤ 0 ∨ ∃ n,
    v - p ≤ δ ^ (n + 1) * (v - price (ownState accept price (nextState accept w p) n))

variable {accept price value : ℝ → ℝ} {w p : ℝ}

private theorem bddAbove_waiting (hw : 0 ≤ w) :
    ∀ v ∈ insert 0 {v ∈ Icc 0 w | accept v < p}, v ≤ w := by
  rintro v (rfl | hv)
  · exact hw
  · exact hv.1.2

/-- The state never grows. -/
theorem nextState_mem (hw : 0 ≤ w) : nextState accept w p ∈ Icc 0 w :=
  ⟨le_csSup ⟨w, bddAbove_waiting hw⟩ (mem_insert _ _),
    csSup_le ⟨0, mem_insert _ _⟩ (bddAbove_waiting hw)⟩

/-- Who waits has a value of at most the next state. -/
theorem le_nextState {v : ℝ} (hv : v ∈ Icc 0 w) (h : accept v < p) : v ≤ nextState accept w p :=
  le_csSup ⟨w, bddAbove_waiting (hv.1.trans hv.2)⟩ (mem_insert_of_mem _ ⟨hv, h⟩)

/-- If buyers with higher values accept higher prices, then all values below the next state wait. So
the state describes exactly who is left, up to one value. -/
theorem accept_lt_of_lt_nextState (hmono : Monotone accept) {v : ℝ} (hv : 0 ≤ v)
    (h : v < nextState accept w p) : accept v < p := by
  obtain ⟨z, hz, hvz⟩ := exists_lt_of_lt_csSup ⟨0, mem_insert _ _⟩ h
  rcases hz with rfl | hz
  · exact absurd hv hvz.not_ge
  · exact (hmono hvz.le).trans_lt hz.2

theorem stateAfter_mem {b : ℝ} (hw : w ∈ Icc 0 b) (q : ℕ → ℝ) (n : ℕ) :
    stateAfter accept w q n ∈ Icc 0 b := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    have h₁ := nextState_mem (accept := accept) (p := q n) ih.1
    exact ⟨h₁.1, h₁.2.trans ih.2⟩

/-- **It is enough to check one price.** If no single price is better than `value`, then no list of
prices is better.

Reference: Ausubel, Cramton & Deneckere (2002), §3.1.1, the equation (2). -/
theorem sum_le_of_forall_nextState {ν : Measure ℝ} {b δ : ℝ} (hδ : 0 ≤ δ)
    (hvalue : ∀ w ∈ Icc 0 b, 0 ≤ value w)
    (hstep : ∀ w ∈ Icc 0 b, ∀ p, p * ν.real (Ioc (nextState accept w p) w) +
      δ * value (nextState accept w p) ≤ value w)
    (hw : w ∈ Icc 0 b) (q : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, δ ^ k * (q k *
      ν.real (Ioc (stateAfter accept w q (k + 1)) (stateAfter accept w q k))) ≤ value w := by
  have key : ∑ k ∈ Finset.range n, δ ^ k * (q k *
      ν.real (Ioc (stateAfter accept w q (k + 1)) (stateAfter accept w q k))) +
        δ ^ n * value (stateAfter accept w q n) ≤ value w := by
    induction n with
    | zero => simp [stateAfter]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h₁ := mul_le_mul_of_nonneg_left
        (hstep _ (stateAfter_mem (accept := accept) hw q n) (q n)) (pow_nonneg hδ n)
      change δ ^ n * (q n * ν.real (Ioc (stateAfter accept w q (n + 1)) (stateAfter accept w q n)) +
        δ * value (stateAfter accept w q (n + 1))) ≤ _ at h₁
      rw [pow_succ]
      linarith
  linarith [mul_nonneg (pow_nonneg hδ n) (hvalue _ (stateAfter_mem (accept := accept) hw q n))]

end

end GameTheoryLib
