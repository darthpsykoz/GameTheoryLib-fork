module

public import GameTheoryLib.Examples.Repeated.PrisonersDilemma
public import GameTheoryLib.Repeated.Discounted.Renegotiation

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Forgiveness after a penance

In the prisoners' dilemma, both players get `2` if they work and `0` if they shirk. Who shirks alone
gets `3`, and the other player gets `-1`. A threat to shirk forever is bad for both players, so they
would rather start again. In a better plan, a player who shirked has to work once while the other
player shirks. Then all is forgiven. The other player likes this penance, so nobody wants to skip
it.

In the product-choice game, such a penance does not exist. A firm chooses high or low quality, and a
customer chooses the expensive or the cheap product. High quality and the expensive product are the
best outcome for the customer. So each punishment of the firm also hurts the customer.
-/

namespace GameTheoryLib.Examples.PaidPenance

@[expose] public section

open PotentialPrisonersDilemma RepeatedPrisonersDilemma

variable {δ : ℝ}

/-- The prisoners' dilemma of the book, where `false` means to work and `true` means to shirk.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 4.6.6. -/
abbrev dilemma (h₀ : 0 ≤ δ) (h₁ : δ < 1) : RepeatedGame Bool := repeated 3 2 0 (-1) h₀ h₁

private abbrev stage : StrategicGame Bool ℝ := game 3 2 0 (-1)

private theorem payoff_eq (x : Bool → Bool) (i : Bool) :
    stage.payoff x i = pairPayoff 3 2 0 (-1) (x i) (x !i) := by
  cases i <;> rfl

private theorem payoff_deviate (x : Bool → Bool) (i b : Bool) :
    stage.payoff (StrategicGame.deviate (G := stage) x i b) i =
      pairPayoff 3 2 0 (-1) b (x !i) := by
  cases i <;> rfl

/-- To shirk forever after a deviation is not renegotiation proof, for each discount factor.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.6.3. -/
theorem not_isWeaklyRenegotiationProof_grimTrigger (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    ¬ (dilemma h₀ h₁).IsWeaklyRenegotiationProof (grimTrigger 3 2 0 (-1) h₀ h₁) :=
  RepeatedGame.not_isWeaklyRenegotiationProof_nashReversion fun i => by
    change stage.payoff (fun _ => true) i < stage.payoff (fun _ => false) i
    rw [payoff_eq, payoff_eq]
    norm_num [pairPayoff]

/-- Both players work. A player who shirks alone has to work in the next round while the other
player shirks. For `1 / 3 ≤ δ`, this is weakly renegotiation proof. The book takes the plan from
van Damme (1989).

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.6.3. -/
theorem isWeaklyRenegotiationProof_penance (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hδ : 1 / 3 ≤ δ) :
    (dilemma h₀ h₁).IsWeaklyRenegotiationProof
        (RepeatedGame.penance (fun _ => false) (fun i j => j != i) 1) ∧
      ∀ t, (dilemma h₀ h₁).outcome
        (RepeatedGame.penance (fun _ => false) (fun i j => j != i) 1) t = fun _ => false := by
  let : Finite (dilemma h₀ h₁).stage.Profile := inferInstanceAs (Finite (Bool → Bool))
  have h₂ : 0 ≤ (3 * δ - 1) * (1 - δ) := mul_nonneg (by linarith) (by linarith)
  refine ⟨RepeatedGame.isWeaklyRenegotiationProof_penance
    (dilemma h₀ h₁).boundedPayoff_of_finite (fun i => ?_) (fun i j hij => ?_) (fun i x => ?_)
    (fun i x => ?_) fun i j hij x => ?_, RepeatedGame.outcome_penance _ _ _⟩
  · change stage.payoff (fun j => j != i) i < stage.payoff (fun _ => false) i
    rw [payoff_eq, payoff_eq]
    cases i <;> norm_num [pairPayoff]
  · change stage.payoff (fun _ => false) j ≤ stage.payoff (fun j => j != i) j
    rw [payoff_eq, payoff_eq]
    cases i <;> cases j <;> simp at hij <;> norm_num [pairPayoff]
  · change Bool at x
    change (1 - δ) * stage.payoff (StrategicGame.deviate (G := stage) (fun _ => false) i x) i +
      δ * ((1 - δ ^ 1) * stage.payoff (fun j => j != i) i +
        δ ^ 1 * stage.payoff (fun _ => false) i) ≤ stage.payoff (fun _ => false) i
    rw [payoff_deviate, payoff_eq, payoff_eq]
    cases i <;> cases x <;> norm_num [pairPayoff] <;> nlinarith
  · change Bool at x
    change stage.payoff (StrategicGame.deviate (G := stage) (fun j => j != i) i x) i ≤
      (1 - δ ^ 1) * stage.payoff (fun j => j != i) i + δ ^ 1 * stage.payoff (fun _ => false) i
    rw [payoff_deviate, payoff_eq, payoff_eq]
    cases i <;> cases x <;> norm_num [pairPayoff] <;> linarith
  · change Bool at x
    change (1 - δ) * stage.payoff (StrategicGame.deviate (G := stage) (fun j => j != i) j x) j +
      δ * ((1 - δ ^ 1) * stage.payoff (fun k => k != j) j +
        δ ^ 1 * stage.payoff (fun _ => false) j) ≤ stage.payoff (fun _ => false) j
    rw [payoff_deviate, payoff_eq, payoff_eq]
    cases i <;> cases j <;> simp at hij <;> cases x <;> norm_num [pairPayoff] <;> nlinarith

/-- The product-choice game. Player `false` is the firm and chooses high quality (`true`) or low
quality. Player `true` is the customer and chooses the expensive product (`true`) or the cheap one.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 4.6.8. -/
def productChoice : StrategicGame Bool ℝ where
  strategy _ := Bool
  payoff a i := if i then (if a false then (if a true then 3 else 2) else if a true then 0 else 1)
    else if a true then (if a false then 2 else 3) else if a false then 0 else 1

/-- No weakly renegotiation-proof equilibrium always plays high quality and the expensive product,
for each discount factor.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.6.4. -/
theorem not_always_high (h₀ : 0 ≤ δ) (h₁ : δ < 1) {σ : (productChoice.repeated δ h₀ h₁).Profile}
    (hσ : (productChoice.repeated δ h₀ h₁).IsWeaklyRenegotiationProof σ) :
    ¬ ∀ t, (productChoice.repeated δ h₀ h₁).outcome σ t = fun _ => true := by
  intro h
  let : Finite (productChoice.repeated δ h₀ h₁).stage.Profile :=
    inferInstanceAs (Finite (Bool → Bool))
  have hv (i : Bool) : (productChoice.repeated δ h₀ h₁).payoffAt δ σ i =
      productChoice.payoff (fun _ => true) i := by
    unfold RepeatedGame.payoffAt RepeatedGame.pathPayoff
    simp only [h]
    exact MathlibExtras.discountedAverage_const h₀ h₁ (productChoice.payoff (fun _ => true) i)
  obtain ⟨a, h₂, h₃⟩ := hσ.exists_punishment (i := false) (j := true) (by decide)
  have h₂ := (h₂ false).trans_eq (hv false)
  have h₃ := (hv true).symm.trans_le h₃
  change Bool → Bool at a
  change (if a true then (3 : ℝ) else 1) ≤ 2 at h₂
  change (3 : ℝ) ≤ if a false then (if a true then 3 else 2) else if a true then 0 else 1 at h₃
  split_ifs at h₂ h₃ <;> linarith

end

end GameTheoryLib.Examples.PaidPenance
