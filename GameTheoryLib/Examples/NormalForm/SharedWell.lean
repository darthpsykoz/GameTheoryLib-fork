module

public import GameTheoryLib.Information.Bayesian.GlobalGame
public import GameTheoryLib.NormalForm.RiskDominance
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two farmers and a shared well

Two farmers can dig a well together, or each can stay with the own old well. If both dig, each gets
`4`. A farmer who digs alone gets nothing. A farmer with an old well gets `x`, and `1` more if the
other farmer digs. For `0 < x < 3`, both pairs of equal actions are strict equilibria.

For `x = 2` this is the stag hunt. Both farmers prefer the new well, but it is risky. A farmer only
digs if the other one digs with a probability of at least `2 / 3`. So the old wells are
risk-dominant. In general, the new well is risk-dominant exactly if `x < 3 / 2`.

Now each farmer only sees `x` with a small error. Then the new well is only possible for numbers up
to `3 / 2`, also if the error is very small.

The last part is about the axioms of risk dominance. If games with the same best responses only
need to agree when the first equilibrium dominates, then the axioms have a second solution.
-/

namespace GameTheoryLib.Examples.SharedWell

open MeasureTheory Set TwoPlayerGame

@[expose] public section

/-- The action `true` is to dig the new well.

Reference: van Damme, *Strategic Equilibrium* (2002), Figure 10. -/
noncomputable def well (x : ℝ) : TwoPlayerGame Bool Bool ℝ where
  payoff₁ a b := if a then (if b then 4 else 0) else if b then 1 + x else x
  payoff₂ a b := if b then (if a then 4 else 0) else if a then 1 + x else x

theorem loss_well (x : ℝ) : (well x).loss₁ true = 3 - x ∧ (well x).loss₂ true = 3 - x ∧
    (well x).loss₁ false = x ∧ (well x).loss₂ false = x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [well, loss₁, loss₂] <;> ring

/-- For `0 < x < 3`, both pairs of equal actions are strict equilibria. -/
theorem isCoordination_well {x : ℝ} (h₀ : 0 < x) (h₃ : x < 3) : (well x).IsCoordination := by
  obtain ⟨h₁, h₂, h₄, h₅⟩ := loss_well x
  rintro (_ | _)
  · rw [h₄, h₅]
    exact ⟨h₀, h₀⟩
  · rw [h₁, h₂]
    exact ⟨sub_pos.2 h₃, sub_pos.2 h₃⟩

/-- The new well has the larger product of losses exactly if `x < 3 / 2`. -/
theorem riskDominates_well_iff {x : ℝ} :
    (well x).RiskDominates true ↔ x < 3 / 2 := by
  obtain ⟨h₁, h₂, h₄, h₅⟩ := loss_well x
  rw [RiskDominates, h₁, h₂, Bool.not_true, h₄, h₅]
  constructor <;> intro h <;> nlinarith

/-- **The stag hunt.** For `x = 2`, both farmers prefer the new well, but the old wells are
risk-dominant. A farmer only digs if the other one digs with a probability of at least `2 / 3`.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2 and Figure 10. -/
theorem stagHunt : (well 2).payoff₁ false false < (well 2).payoff₁ true true ∧
    (well 2).payoff₂ false false < (well 2).payoff₂ true true ∧
    (well 2).threshold₁ true = 2 / 3 ∧ (well 2).threshold₂ true = 2 / 3 ∧
    (well 2).RiskDominates false := by
  obtain ⟨h₁, h₂, h₄, h₅⟩ := loss_well 2
  refine ⟨by norm_num [well], by norm_num [well], ?_, ?_, ?_⟩
  · rw [threshold₁, h₁, Bool.not_true, h₄]
    norm_num
  · rw [threshold₂, h₂, Bool.not_true, h₅]
    norm_num
  · rw [RiskDominates, h₄, h₅, Bool.not_false, h₁, h₂]
    norm_num

/-- The difference between the two actions of the first farmer is `3 q - x`, if the other farmer
digs with the probability `q`. So this is the investment game with the payoff `3` and the cost
`x`. -/
theorem gain_well (x q : ℝ) :
    (q * (well x).payoff₁ true true + (1 - q) * (well x).payoff₁ true false) -
      (q * (well x).payoff₁ false true + (1 - q) * (well x).payoff₁ false false) = 3 * q - x := by
  simp only [well, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- An error that is uniform between `-ε` and `ε`. -/
noncomputable def noise (ε : ℝ) : Measure ℝ :=
  (volume (Icc (-ε) ε))⁻¹ • volume.restrict (Icc (-ε) ε)

theorem isProbabilityMeasure_noise {ε : ℝ} (hε : 0 < ε) : IsProbabilityMeasure (noise ε) := by
  constructor
  rw [noise, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (by simpa using by linarith) ENNReal.ofReal_ne_top

/-- **A little noise decides.** In each equilibrium with uniform errors, a farmer who sees a number
below `3 / 2` digs, and a farmer who sees a number above `3 / 2` keeps the old well. This is true
for all sizes `ε > 0` of the errors.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2, p. 1579. -/
theorem eq_one_and_eq_zero {ε : ℝ} (hε : 0 < ε) {s : Bool → ℝ → ℝ}
    (hs : IsNoisyEquilibrium (noise ε) 3 s) (i : Bool) :
    (∀ y < 3 / 2, s i y = 1) ∧ ∀ y, 3 / 2 < y → s i y = 0 := by
  have := isProbabilityMeasure_noise hε
  have hnull : NullSingletonClass (noise ε) := ⟨fun x => by simp [noise]⟩
  have hint : Integrable id (noise ε) :=
    (continuous_id.integrableOn_Icc (μ := volume)).smul_measure (by simpa using by linarith)
  refine hs.eq_one_and_eq_zero hint ?_ (by norm_num) i
  rw [noise, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_id]
  simp

/-- A second rule. It changes the order of Harsanyi and Selten if none of the equilibria dominates
and the symmetry axiom does not apply. Then it says that `(false, false)` dominates. -/
noncomputable def otherOrder (G : TwoPlayerGame Bool Bool ℝ) : SignType :=
  open Classical in
  if G.riskOrder = 0 ∧ ¬ (G.IsSymmetric ∧ G.payoff₁ true true ≠ G.payoff₁ false false) then -1
  else G.riskOrder

private theorem otherOrder_eq_one_iff (G : TwoPlayerGame Bool Bool ℝ) :
    otherOrder G = 1 ↔ G.riskOrder = 1 := by
  rw [otherOrder]
  split_ifs with h
  · rw [h.1]
    decide
  · rfl

/-- The two farmers only want to do the same. -/
def sameAction : TwoPlayerGame Bool Bool ℝ where
  payoff₁ a b := if a = b then 1 else 0
  payoff₂ a b := if a = b then 1 else 0

/-- **The axioms need equal orders for equal best responses.** The chapter only asks that
`(true, true)` dominates in both games or in none of them. The second rule satisfies this, and also
the two other axioms. But it is not the order of Harsanyi and Selten: it says that
`(false, false)` dominates in the game in which both actions are equally good.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2, axioms 1 to 4. -/
theorem weaker_axioms_not_enough :
    (∀ G : TwoPlayerGame Bool Bool ℝ, G.IsCoordination → G.IsSymmetric →
      G.payoff₁ true true ≠ G.payoff₁ false false → otherOrder G = 0) ∧
    (∀ G H : TwoPlayerGame Bool Bool ℝ, G.IsCoordination → H.IsCoordination →
      G.toStrategicGame.IsMixedBestResponseEquiv H.toStrategicGame.payoff →
      (otherOrder G = 1 ↔ otherOrder H = 1)) ∧
    (∀ (G : TwoPlayerGame Bool Bool ℝ) i c, G.IsCoordination → 0 < c → 0 ≤ otherOrder G →
      otherOrder (G.improve i c) = 1) ∧
    sameAction.IsCoordination ∧ otherOrder sameAction = -1 ∧ sameAction.riskOrder = 0 := by
  have h0 : sameAction.riskOrder = 0 := by
    rw [riskOrder_eq_zero_iff]
    simp [sameAction, loss₁, loss₂]
  refine ⟨fun G hG hs hne => ?_, fun G H hG hH h => ?_, fun G i c hG hc h => ?_, ?_, ?_, h0⟩
  · rw [otherOrder, ite_eq_right (fun h => h.2 ⟨hs, hne⟩)]
    exact isRiskOrder_riskOrder.symmetric G hG hs hne
  · rw [otherOrder_eq_one_iff, otherOrder_eq_one_iff, isRiskOrder_riskOrder.invariant G H hG hH h]
  · rw [otherOrder_eq_one_iff]
    refine isRiskOrder_riskOrder.monotone G i c hG hc ?_
    rw [otherOrder] at h
    split_ifs at h with h'
    · exact h'.1.ge
    · exact h
  · rintro (_ | _) <;> simp [sameAction, loss₁, loss₂]
  · rw [otherOrder, ite_eq_left]
    exact ⟨h0, fun h => h.2 (by simp [sameAction])⟩

end

end GameTheoryLib.Examples.SharedWell
