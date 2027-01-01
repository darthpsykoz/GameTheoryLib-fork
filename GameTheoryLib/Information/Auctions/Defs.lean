module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Sealed-bid auctions with independent private values

One object is for sale. Buyer `i` knows her own value for it, drawn from `μ i` independently of the
other values, and sends a bid. The auction gives the probability that each buyer wins and the
payment of each buyer. Buyers are risk neutral.

Three auctions are defined: the winner pays her own bid (first price), the winner pays the highest
bid of the others (second price), or everybody pays the own bid (all pay). In each of them the
highest bid wins, and ties can be broken by any rule.

## Notes

The strategy of buyer `i` is a function from values to bids. The expected payoff averages over the
values of all buyers and then replaces the bid of `i`, so her own coordinate does not matter.

The averages are Bochner integrals, which are `0` by convention if the function is not integrable.
So `interimPayoff`, `expectedPayment` and `revenue` are averages only for strategies with
integrable payoffs, such as bounded measurable bids.
-/

namespace GameTheoryLib

public section

open Function MeasureTheory

variable {N : Type*}

/-- A sealed-bid auction of one object. `win b i` is the probability that buyer `i` wins when the
bids are `b`, and `pay b i` is her expected payment.

Reference: `[MSZ20]`, Definition 12.1. -/
structure SealedBidAuction (N : Type*) where
  /-- The probability that a buyer wins. -/
  win : (N → ℝ) → N → ℝ
  /-- The expected payment of a buyer. -/
  pay : (N → ℝ) → N → ℝ

/-- The highest bid wins. The rule for ties is free, but there is only one object: the winning
probabilities of any group of buyers add up to at most one. -/
structure IsHighestBidRule (win : (N → ℝ) → N → ℝ) : Prop where
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ b i, 0 ≤ win b i
  /-- At most one buyer gets the object. -/
  sum_le_one : ∀ b (s : Finset N), ∑ i ∈ s, win b i ≤ 1
  /-- A bid above all others wins. -/
  eq_one : ∀ b i, (∀ j, j ≠ i → b j < b i) → win b i = 1
  /-- A bid below another one loses. -/
  eq_zero : ∀ b i j, b i < b j → win b i = 0

/-- Probabilities are at most one. -/
theorem IsHighestBidRule.le_one {win : (N → ℝ) → N → ℝ} (h : IsHighestBidRule win) (b : N → ℝ)
    (i : N) : win b i ≤ 1 := by
  simpa using h.sum_le_one b {i}

open Classical in
/-- The object goes to one of the highest bidders, with equal probabilities. -/
@[expose]
noncomputable def equalTieRule [Fintype N] (b : N → ℝ) (i : N) : ℝ :=
  if ∀ j, b j ≤ b i then ((Finset.univ.filter fun k => ∀ j, b j ≤ b k).card : ℝ)⁻¹ else 0

/-- Under equal tie-breaking, the highest bid wins. -/
theorem isHighestBidRule_equalTieRule [Fintype N] : IsHighestBidRule (equalTieRule (N := N)) where
  nonneg b i := by unfold equalTieRule; split_ifs <;> positivity
  sum_le_one b s := by
    classical
    calc ∑ i ∈ s, equalTieRule b i ≤ ∑ i, equalTieRule b i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => by
            unfold equalTieRule; split_ifs <;> positivity
      _ ≤ 1 := by
          simp only [equalTieRule, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_inv_le_one
  eq_one b i h := by
    classical
    have hi : ∀ j, b j ≤ b i := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rfl
      · exact (h j hj).le
    have : (Finset.univ.filter fun k => ∀ j, b j ≤ b k) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hk => by_contra fun hne => (h k hne).not_ge (hk i), ?_⟩
      rintro rfl
      exact hi
    unfold equalTieRule
    simp [hi, this]
  eq_zero b i j h := by
    unfold equalTieRule
    exact ite_eq_right fun hi => absurd (hi j) h.not_ge

/-- The highest value among the other buyers.

Reference: `[MSZ20]`, equation (12.23). -/
@[expose]
noncomputable def rivalMax (i : N) (w : N → ℝ) : ℝ :=
  ⨆ j : {j // j ≠ i}, w j

namespace SealedBidAuction

/-- In a first-price auction, the winner pays her own bid. -/
@[expose]
def firstPrice (win : (N → ℝ) → N → ℝ) : SealedBidAuction N where
  win := win
  pay b i := win b i * b i

/-- In a second-price auction, the winner pays the highest bid of the others. -/
@[expose]
noncomputable def secondPrice (win : (N → ℝ) → N → ℝ) : SealedBidAuction N where
  win := win
  pay b i := win b i * rivalMax i b

/-- In an all-pay auction, all buyers pay their own bids. -/
@[expose]
def allPay (win : (N → ℝ) → N → ℝ) : SealedBidAuction N where
  win := win
  pay b i := b i

/-- The winning probabilities of a first-price auction. -/
@[simp]
theorem firstPrice_win (win : (N → ℝ) → N → ℝ) : (firstPrice win).win = win := rfl

/-- The payments of a first-price auction. -/
@[simp]
theorem firstPrice_pay (win : (N → ℝ) → N → ℝ) (b : N → ℝ) (i : N) :
    (firstPrice win).pay b i = win b i * b i := rfl

/-- The winning probabilities of a second-price auction. -/
@[simp]
theorem secondPrice_win (win : (N → ℝ) → N → ℝ) : (secondPrice win).win = win := rfl

/-- The payments of a second-price auction. -/
@[simp]
theorem secondPrice_pay (win : (N → ℝ) → N → ℝ) (b : N → ℝ) (i : N) :
    (secondPrice win).pay b i = win b i * rivalMax i b := rfl

/-- The winning probabilities of an all-pay auction. -/
@[simp]
theorem allPay_win (win : (N → ℝ) → N → ℝ) : (allPay win).win = win := rfl

/-- The payments of an all-pay auction. -/
@[simp]
theorem allPay_pay (win : (N → ℝ) → N → ℝ) (b : N → ℝ) (i : N) : (allPay win).pay b i = b i := rfl

variable [Fintype N] [DecidableEq N]

/-- The expected payoff of buyer `i` with value `v` when she bids `x` and the others follow `β`. -/
@[expose]
noncomputable def interimPayoff (A : SealedBidAuction N) (μ : N → Measure ℝ) (β : N → ℝ → ℝ) (i : N)
    (v x : ℝ) : ℝ :=
  ∫ w, (v * A.win (update (fun j => β j (w j)) i x) i - A.pay (update (fun j => β j (w j)) i x) i)
    ∂Measure.pi μ

/-- The expected payment of buyer `i` when she bids like a buyer with value `v`.

Reference: `[MSZ20]`, equation (12.44). -/
@[expose]
noncomputable def expectedPayment (A : SealedBidAuction N) (μ : N → Measure ℝ) (β : N → ℝ → ℝ)
    (i : N) (v : ℝ) : ℝ :=
  ∫ w, A.pay (update (fun j => β j (w j)) i (β i v)) i ∂Measure.pi μ

/-- The expected revenue of the seller. -/
@[expose]
noncomputable def revenue (A : SealedBidAuction N) (μ : N → Measure ℝ) (β : N → ℝ → ℝ) : ℝ :=
  ∫ w, ∑ i, A.pay (fun j => β j (w j)) i ∂Measure.pi μ

/-- The strategies `β` form an equilibrium for values in `V`: bids are nonnegative, and no buyer
with a value in `V` gains with another nonnegative bid. -/
@[expose]
def IsEquilibrium (A : SealedBidAuction N) (μ : N → Measure ℝ) (V : Set ℝ) (β : N → ℝ → ℝ) :
    Prop :=
  ∀ i, ∀ v ∈ V, 0 ≤ β i v ∧
    ∀ x, 0 ≤ x → A.interimPayoff μ β i v x ≤ A.interimPayoff μ β i v (β i v)

omit [Fintype N] [DecidableEq N] in
/-- With the strategies `β`, the object goes to the buyer with the highest value in `V`.

Reference: `[MSZ20]`, property (a) in Theorem 12.23. -/
@[expose]
def IsEfficient (A : SealedBidAuction N) (V : Set ℝ) (β : N → ℝ → ℝ) : Prop :=
  ∀ w : N → ℝ, (∀ j, w j ∈ V) → ∀ i,
    ((∀ j, j ≠ i → w j < w i) → A.win (fun j => β j (w j)) i = 1) ∧
      ((∃ j, w i < w j) → A.win (fun j => β j (w j)) i = 0)

end SealedBidAuction

end

end GameTheoryLib
