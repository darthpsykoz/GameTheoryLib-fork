module

public import GameTheoryLib.Examples.Repeated.HonestShop
public import GameTheoryLib.Repeated.IncompleteInformation.NoisyReputation

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A shop with reviews

The shop and the customers have the payoffs of `HonestShop`, but now the customers only see one
review of each earlier order. A review is good with the probability `r` after good work and with the
probability `s < r` after bad work. So a bad review does not prove bad work.

Let some type of the shop do good work with the probability `x > 1 / 2` at each date, independently.
Then a patient normal shop gets almost `3 - x` in each equilibrium (`exists_forall_le_longPayoff`).
For `x` close to `1 / 2`, this is almost `5 / 2`. It is more than the payoff `2` of a shop that
promises to do good work only.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 15.4.1.
-/

namespace GameTheoryLib.Examples.ShopReviews

public section

open Convexity MathlibExtras NoisyReputationGame

/-- A random review, which is good with the probability `r`. -/
@[expose] noncomputable def review (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : StdSimplex ℝ Bool :=
  .duple true false (s := r) (t := 1 - r) hr (sub_nonneg.2 hr') (add_sub_cancel r 1)

/-- The game with reviews. They are good with the probability `r` after good work, and with the
probability `s` after bad work. -/
@[expose] noncomputable def game {Ω : Type*} (p : StdSimplex ℝ Ω) {r s : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) : NoisyReputationGame Ω Bool Bool Bool where
  toReputationGame := HonestShop.game p
  signal u _ := if u then review r hr hr' else review s hs hs'

variable {Ω : Type*} {p : StdSimplex ℝ Ω} {r s : ℝ} {hr : 0 ≤ r} {hr' : r ≤ 1} {hs : 0 ≤ s}
  {hs' : s ≤ 1}

private theorem weights_false (α : StdSimplex ℝ Bool) : α.weights false = 1 - α.weights true := by
  have := α.total
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool] at this
  linarith

/-- The probability of a good review. -/
theorem signalLaw_weights_true (α β : StdSimplex ℝ Bool) :
    ((game p hr hr' hs hs').signalLaw α β).weights true =
      s + (r - s) * α.weights true := by
  simp only [signalLaw, game, iConvexComb_const, weights_iConvexComb_apply,
    iConvexComb_eq_univ_sum, Fintype.sum_bool, weights_false α]
  simp [review]
  ring

/-- If the customers predict the reviews correctly, then they know how often the work is good. If
this is in more than half of the cases, then all orders are large, and the shop gets `3 - x`. -/
theorem le_mean (hrs : s < r) {α α' β : StdSimplex ℝ Bool} (hα : 1 / 2 < α.weights true)
    (hR : (game p hr hr' hs hs').IsReply α' β)
    (hlaw : (game p hr hr' hs hs').signalLaw α' β = (game p hr hr' hs hs').signalLaw α β) :
    3 - α.weights true ≤ mean (game p hr hr' hs hs').payoff α β := by
  have h₁ := congrArg (fun π => π.weights true) hlaw
  simp only [signalLaw_weights_true] at h₁
  have h₂ : α'.weights true = α.weights true :=
    mul_left_cancel₀ (sub_pos.2 hrs).ne' (by linarith)
  have h₃ := hR true
  simp only [mean, iConvexComb_eq_univ_sum, Fintype.sum_bool, weights_false, h₂, game,
    HonestShop.game] at h₃
  simp at h₃
  have h₄ : β.weights true = 1 := by
    have h₅ : β.weights true ≤ 1 := β.weights_apply_le_one true
    refine le_antisymm h₅ ?_
    by_contra h₆
    nlinarith [mul_pos (sub_pos.2 (not_le.1 h₆)) (sub_pos.2 hα)]
  simp only [mean, iConvexComb_eq_univ_sum, Fintype.sum_bool, weights_false, h₄, game,
    HonestShop.game]
  simp
  linarith

/-- **Reviews are enough for a reputation.** Let some type of the shop do good work with the
probability `x > 1 / 2` at each date. Then a patient normal shop gets at least `3 - x - ε` in each
equilibrium.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 15.4.1. -/
theorem exists_forall_le_longPayoff (hrs : s < r) {ω : Ω} (hp : 0 < p.weights ω)
    {α : StdSimplex ℝ Bool} (hα : 1 / 2 < α.weights true) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∀ (ω₀ : Ω)
      (σ : Ω → Strategy Bool Bool) (τ : Strategy Bool Bool), σ ω = always α →
        (game p hr hr' hs hs').IsNashEquilibrium δ ω₀ σ τ →
          3 - α.weights true - ε ≤ (game p hr hr' hs hs').longPayoff δ (σ ω₀) τ :=
  (game p hr hr' hs hs').exists_forall_le_longPayoff hp α hε fun _ _ hR hlaw =>
    le_mean hrs hα hR hlaw

end

end GameTheoryLib.Examples.ShopReviews
