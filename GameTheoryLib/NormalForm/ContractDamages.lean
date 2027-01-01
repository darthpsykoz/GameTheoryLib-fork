module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.Linarith

/-!
# Damages for a broken contract

A seller promises to deliver a part to a buyer. The seller spends `x` on care, and the delivery
fails with the probability `p x`. At the same time, the buyer invests `y`. The part is then worth
`v y` to the buyer, but the investment is lost if the part does not arrive. The law can ask the
seller to pay damages:

* *Expectation damages* are the lost value `v y`.
* *Reliance damages* are the investment `y`.

In both cases, the buyer is insured, and invests as if the delivery were certain
(`isNashEquilibrium_expectation_iff`, `isNashEquilibrium_reliance_iff`). This is too much
(`investment_le_of_isMaxOn_welfare`). With expectation damages, the care of the seller is efficient
for this investment (`isMaxOn_welfare_of_expectation`). With reliance damages, the seller takes less
care (`reliance_care_le`), and the sum of both payoffs is not larger (`welfare_reliance_le`).

The chapter says that the buyer invests too little with reliance damages. This is a mistake, because
its own condition for the investment is the same in both cases.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions*, in:
*Handbook of Game Theory* 3 (2002), ch. 60, §2.3, after Shavell (1980).
-/

namespace GameTheoryLib

public section

open scoped NNReal

/-- A contract that can fail. -/
structure DeliveryContract where
  /-- The probability that the delivery fails if the seller spends `x` on care. -/
  failure : ℝ≥0 → ℝ
  /-- The value of the part for the buyer after the investment `y`. -/
  value : ℝ≥0 → ℝ
  /-- The price, paid in advance. -/
  price : ℝ
  /-- The probability is not negative. -/
  failure_nonneg : ∀ x, 0 ≤ failure x
  /-- A delivery is always possible. -/
  failure_lt_one : ∀ x, failure x < 1

namespace DeliveryContract

variable (K : DeliveryContract) {damages : ℝ≥0 → ℝ} {x y x' y' : ℝ≥0}

/-- The game for a rule of law. The seller is the first player, and pays `damages y` if the delivery
fails.

Reference: Benoît & Kornhauser (2002), §2.3, equations (5) and (6). -/
@[expose] def game (damages : ℝ≥0 → ℝ) : TwoPlayerGame ℝ≥0 ℝ≥0 ℝ where
  payoff₁ x y := K.price - x - K.failure x * damages y
  payoff₂ x y := -K.price - y + (1 - K.failure x) * K.value y + K.failure x * damages y

/-- The sum of both payoffs. The damages do not matter here. -/
@[expose] def welfare (x y : ℝ≥0) : ℝ := (1 - K.failure x) * K.value y - x - y

/-- The sum of both payoffs is the welfare. -/
theorem payoff_add_payoff (damages : ℝ≥0 → ℝ) (x y : ℝ≥0) :
    (K.game damages).payoff₁ x y + (K.game damages).payoff₂ x y = K.welfare x y := by
  simp only [game, welfare]
  ring

/-- **Expectation damages.** The buyer invests as if the delivery were certain. The seller minimizes
the sum of the care and the expected loss.

Reference: Benoît & Kornhauser (2002), §2.3. -/
theorem isNashEquilibrium_expectation_iff :
    (K.game K.value).toStrategicGame.IsNashEquilibrium ((K.game K.value).profile x y) ↔
      IsMinOn (fun x : ℝ≥0 => x + K.failure x * K.value y) Set.univ x ∧
        IsMaxOn (fun y : ℝ≥0 => K.value y - y) Set.univ y := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  simp only [game, isMinOn_iff, isMaxOn_iff, Set.mem_univ, true_implies]
  refine and_congr (forall_congr' fun x' => ?_) (forall_congr' fun y' => ?_) <;>
    constructor <;> intro h <;> linarith

/-- **Reliance damages.** The buyer invests as if the delivery were certain. The seller minimizes
the sum of the care and the expected loss of the investment.

Reference: Benoît & Kornhauser (2002), §2.3. -/
theorem isNashEquilibrium_reliance_iff :
    (K.game fun y => y).toStrategicGame.IsNashEquilibrium ((K.game fun y => y).profile x y) ↔
      IsMinOn (fun x : ℝ≥0 => x + K.failure x * y) Set.univ x ∧
        IsMaxOn (fun y : ℝ≥0 => K.value y - y) Set.univ y := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  simp only [game, isMinOn_iff, isMaxOn_iff, Set.mem_univ, true_implies]
  refine and_congr (forall_congr' fun x' => ?_) (forall_congr' fun y' => ?_)
  · constructor <;> intro h <;> linarith
  · have h₁ : 0 < 1 - K.failure x := sub_pos.2 (K.failure_lt_one x)
    have h₂ : (-K.price - y' + (1 - K.failure x) * K.value y' + K.failure x * y' ≤
        -K.price - y + (1 - K.failure x) * K.value y + K.failure x * y) ↔
          (1 - K.failure x) * (K.value y' - y') ≤ (1 - K.failure x) * (K.value y - y) := by
      constructor <;> intro h <;> linarith
    rw [h₂, mul_le_mul_iff_right₀ h₁]

variable {K}

/-- **The buyer invests too much.** Let `y'` be an efficient investment for some care `x` that does
not exclude a failure. Then it is not larger than the investment of an insured buyer.

Reference: Benoît & Kornhauser (2002), §2.3, for both kinds of damages, corrected. -/
theorem investment_le_of_isMaxOn_welfare (hv : StrictMono K.value) (hx : 0 < K.failure x)
    (hy' : IsMaxOn (K.welfare x) Set.univ y')
    (hy : IsMaxOn (fun y : ℝ≥0 => K.value y - y) Set.univ y) : y' ≤ y := by
  have h₁ := isMaxOn_iff.1 hy' y (Set.mem_univ y)
  have h₂ := isMaxOn_iff.1 hy y' (Set.mem_univ y')
  simp only [welfare] at h₁ h₂
  have h₃ : 0 ≤ K.failure x * (K.value y - K.value y') := by linarith
  exact hv.le_iff_le.1 (sub_nonneg.1 (nonneg_of_mul_nonneg_right h₃ hx))

/-- With expectation damages, the care of the seller is efficient for the investment of the buyer.

Reference: Benoît & Kornhauser (2002), §2.3. -/
theorem isMaxOn_welfare_of_expectation
    (h : (K.game K.value).toStrategicGame.IsNashEquilibrium ((K.game K.value).profile x y)) :
    IsMaxOn (fun x => K.welfare x y) Set.univ x := by
  refine isMaxOn_iff.2 fun x' hx' => ?_
  have h₁ := isMinOn_iff.1 (K.isNashEquilibrium_expectation_iff.1 h).1 x' hx'
  simp only [welfare] at h₁ ⊢
  linarith

/-- **With reliance damages, the seller takes less care.** Here both equilibria have the same
investment, and the investment is worth more than it costs.

Reference: Benoît & Kornhauser (2002), §2.3. -/
theorem reliance_care_le (hp : StrictAnti K.failure) (hy : y < K.value y)
    (h : (K.game K.value).toStrategicGame.IsNashEquilibrium ((K.game K.value).profile x y))
    (h' : (K.game fun y => y).toStrategicGame.IsNashEquilibrium
      ((K.game fun y => y).profile x' y)) : x' ≤ x := by
  have h₁ := isMinOn_iff.1 (K.isNashEquilibrium_expectation_iff.1 h).1 x' (Set.mem_univ x')
  have h₂ := isMinOn_iff.1 (K.isNashEquilibrium_reliance_iff.1 h').1 x (Set.mem_univ x)
  have h₃ : 0 ≤ (K.value y - y) * (K.failure x' - K.failure x) := by linarith
  exact hp.le_iff_ge.1 (sub_nonneg.1 (nonneg_of_mul_nonneg_right h₃ (sub_pos.2 hy)))

/-- For the same investment, reliance damages do not give a larger sum of both payoffs than
expectation damages. -/
theorem welfare_reliance_le
    (h : (K.game K.value).toStrategicGame.IsNashEquilibrium ((K.game K.value).profile x y))
    (x' : ℝ≥0) : K.welfare x' y ≤ K.welfare x y :=
  isMaxOn_iff.1 (isMaxOn_welfare_of_expectation h) x' (Set.mem_univ x')

end DeliveryContract

end

end GameTheoryLib
