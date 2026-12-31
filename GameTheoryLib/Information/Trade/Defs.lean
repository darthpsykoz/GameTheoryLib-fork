module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import GameTheoryLib.MathlibExtras.SmallIncrements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Trade when all players only know their own values

Each player `i` knows the own value `w i` for one unit of a good. The values are independent. A
mechanism asks all players for their values. The answer decides how much of the good and how much
money each player gets. Both can be negative. The payoff is the value times the amount, plus the
money.

Two mechanisms with the same amounts can pay differently. But if nobody wants to lie, then the
payoffs of a player differ only by a constant (`IsIncentiveCompatible.exists_payoff_eq_add`).

Integrals run over the values of all players. The value of player `i` is then replaced by the
report, so the own coordinate does not matter.

## References

* `[ACD02]`, §2, equation (IC)
-/

namespace GameTheoryLib

@[expose] public section

open Function MeasureTheory Set

variable {N : Type*}

/-- A mechanism that asks for the values. `amount w i` is the amount of the good that player `i`
gets for the reports `w`, and `money w i` is the money that player `i` gets. -/
structure TradingMechanism (N : Type*) where
  /-- The amount of the good for each player. -/
  amount : (N → ℝ) → N → ℝ
  /-- The money for each player. -/
  money : (N → ℝ) → N → ℝ

namespace TradingMechanism

variable [Fintype N] [DecidableEq N]

/-- The mean amount for player `i`, who reports `z`. -/
noncomputable def meanAmount (M : TradingMechanism N) (μ : N → Measure ℝ) (i : N) (z : ℝ) : ℝ :=
  ∫ w, M.amount (update w i z) i ∂Measure.pi μ

/-- The mean money for player `i`, who reports `z`. -/
noncomputable def meanMoney (M : TradingMechanism N) (μ : N → Measure ℝ) (i : N) (z : ℝ) : ℝ :=
  ∫ w, M.money (update w i z) i ∂Measure.pi μ

/-- The mean payoff of player `i` with the value `v`, who reports `z`. -/
noncomputable def payoff (M : TradingMechanism N) (μ : N → Measure ℝ) (i : N) (v z : ℝ) : ℝ :=
  v * M.meanAmount μ i z + M.meanMoney μ i z

/-- The money has a finite mean, for all values and also if a player knows the own value. -/
structure HasFiniteMoney (M : TradingMechanism N) (μ : N → Measure ℝ) (lo hi : N → ℝ) : Prop where
  /-- The mean before the players know their values. -/
  integrable : ∀ i, Integrable (fun w => M.money w i) (Measure.pi μ)
  /-- The mean for a player who knows the own value. -/
  integrable_update : ∀ i, ∀ z ∈ Icc (lo i) (hi i),
    Integrable (fun w => M.money (update w i z) i) (Measure.pi μ)

/-- **Nobody wants to lie.** The value of player `i` lies between `lo i` and `hi i`. If the others
report their values, then the own value is a best report.

Reference: Ausubel, Cramton & Deneckere (2002), §2. -/
def IsIncentiveCompatible (M : TradingMechanism N) (μ : N → Measure ℝ) (lo hi : N → ℝ) : Prop :=
  ∀ i, ∀ v ∈ Icc (lo i) (hi i), ∀ z ∈ Icc (lo i) (hi i), M.payoff μ i v z ≤ M.payoff μ i v v

/-- **Everybody wants to take part.** Without the mechanism, the payoff is zero.

Reference: Ausubel, Cramton & Deneckere (2002), condition (IR). -/
def IsIndividuallyRational (M : TradingMechanism N) (μ : N → Measure ℝ) (lo hi : N → ℝ) : Prop :=
  ∀ i, ∀ v ∈ Icc (lo i) (hi i), 0 ≤ M.payoff μ i v v

/-- **No money from outside.** On average, the players together do not get money.

Reference: Ausubel, Cramton & Deneckere (2002), condition (BB). -/
def IsBudgetBalanced (M : TradingMechanism N) (μ : N → Measure ℝ) : Prop :=
  ∑ i, ∫ w, M.money w i ∂Measure.pi μ ≤ 0

variable {M M' : TradingMechanism N} {μ : N → Measure ℝ} {lo hi : N → ℝ}

/-- If nobody wants to lie, then the amount grows with the value. -/
theorem IsIncentiveCompatible.monotoneOn_meanAmount (h : M.IsIncentiveCompatible μ lo hi) (i : N) :
    MonotoneOn (M.meanAmount μ i) (Icc (lo i) (hi i)) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · rfl
  have h₁ := h i x hx y hy
  have h₂ := h i y hy x hx
  unfold payoff at h₁ h₂
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hlt)
  linarith

/-- **The payoffs depend on the amounts only.** Two mechanisms give the same amounts, and nobody
wants to lie. Then the payoffs of a player differ by a constant.

Reference: Ausubel, Cramton & Deneckere (2002), equation (IC). There, the values have a density. -/
theorem IsIncentiveCompatible.exists_payoff_eq_add (h : M.IsIncentiveCompatible μ lo hi)
    (h' : M'.IsIncentiveCompatible μ lo hi) (hamount : M.amount = M'.amount) (i : N) :
    ∃ c, ∀ v ∈ Icc (lo i) (hi i), M.payoff μ i v v = M'.payoff μ i v v + c := by
  have hA : M'.meanAmount μ i = M.meanAmount μ i := by
    unfold meanAmount
    rw [hamount]
  refine ⟨M.payoff μ i (lo i) (lo i) - M'.payoff μ i (lo i) (lo i), fun v hv => ?_⟩
  have key := MathlibExtras.eq_of_abs_sub_le_sub_mul_sub
    (D := fun x => M.payoff μ i x x - M'.payoff μ i x x) (F := M.meanAmount μ i) hv.1
    fun x hx y hy hxy => by
      have hx' : x ∈ Icc (lo i) (hi i) := ⟨hx.1, hx.2.trans hv.2⟩
      have hy' : y ∈ Icc (lo i) (hi i) := ⟨hy.1, hy.2.trans hv.2⟩
      have h₁ := h i x hx' y hy'
      have h₂ := h i y hy' x hx'
      have h₃ := h' i x hx' y hy'
      have h₄ := h' i y hy' x hx'
      simp only [payoff, hA] at h₁ h₂ h₃ h₄ ⊢
      rw [abs_le]
      constructor <;> linarith
  linarith

end TradingMechanism

end

end GameTheoryLib
