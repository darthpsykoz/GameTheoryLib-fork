module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Contracts with an agent whose action is hidden

A principal hires an agent. The agent chooses an action, and the action determines the probabilities
of the outputs. The principal sees only the output, so the pay of the agent can only depend on it.
The agent accepts the contract if it is at least as good as an outside option.

A first-best contract would be the best one if the principal could choose the action. A second-best
contract is the best one among those in which the agent wants to choose the action.

- If the agent is neutral to risk, then the principal can sell the output to the agent for a fixed
  fee. This is as good as a first-best contract.
- If the agent does not like risk, but the principal is neutral to it, then a first-best contract
  pays a constant wage. If the agent then wants another action, the principal loses something.
-/

namespace GameTheoryLib

public section

/-- A principal and an agent with the actions `A`. The outputs have the labels `S`. -/
structure ContractProblem (A S : Type*) [Fintype S] where
  /-- The value of each output for the principal. -/
  output : S → ℝ
  /-- The probabilities of the outputs for each action. -/
  law : A → S → ℝ
  /-- The probabilities are nonnegative. -/
  law_nonneg : ∀ a s, 0 ≤ law a s
  /-- The probabilities have the sum one. -/
  sum_law : ∀ a, ∑ s, law a s = 1
  /-- The utility of the agent for an action and a payment. -/
  agentUtility : A → ℝ → ℝ
  /-- The utility of the principal for the output minus the payment. -/
  principalUtility : ℝ → ℝ
  /-- The utility of the agent without a contract. -/
  outside : ℝ

namespace ContractProblem

variable {A S : Type*} [Fintype S] (P : ContractProblem A S)

/-- The expected utility of the agent if output `s` gives the payment `pay s`. -/
@[expose]
def agentPayoff (a : A) (pay : S → ℝ) : ℝ := ∑ s, P.law a s * P.agentUtility a (pay s)

/-- The expected utility of the principal. -/
@[expose]
def principalPayoff (a : A) (pay : S → ℝ) : ℝ :=
  ∑ s, P.law a s * P.principalUtility (P.output s - pay s)

/-- The agent chooses the action `a` under the contract, because no other action is better. -/
@[expose]
def IsIncentiveCompatible (a : A) (pay : S → ℝ) : Prop :=
  ∀ a', P.agentPayoff a' pay ≤ P.agentPayoff a pay

/-- The best contract for the principal among all that the agent accepts, if the principal can
choose the action. -/
@[expose]
def IsFirstBest (a : A) (pay : S → ℝ) : Prop :=
  P.outside ≤ P.agentPayoff a pay ∧
    ∀ a' pay', P.outside ≤ P.agentPayoff a' pay' →
      P.principalPayoff a' pay' ≤ P.principalPayoff a pay

/-- The best contract for the principal among all that the agent accepts, if the agent chooses the
action.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994), (2.1)–(2.3). -/
@[expose]
def IsSecondBest (a : A) (pay : S → ℝ) : Prop :=
  (P.outside ≤ P.agentPayoff a pay ∧ P.IsIncentiveCompatible a pay) ∧
    ∀ a' pay', P.outside ≤ P.agentPayoff a' pay' → P.IsIncentiveCompatible a' pay' →
      P.principalPayoff a' pay' ≤ P.principalPayoff a pay

variable {P} {a a' : A} {pay pay' : S → ℝ}

/-- A second-best contract is not better than a first-best one. -/
theorem IsFirstBest.principalPayoff_le (h : P.IsFirstBest a pay) (h' : P.IsSecondBest a' pay') :
    P.principalPayoff a' pay' ≤ P.principalPayoff a pay :=
  h.2 _ _ h'.1.1

/-- A first-best contract in which the agent wants to choose the action is also second-best. -/
theorem IsFirstBest.isSecondBest (h : P.IsFirstBest a pay) (hc : P.IsIncentiveCompatible a pay) :
    P.IsSecondBest a pay :=
  ⟨⟨h.1, hc⟩, fun _ _ h' _ => h.2 _ _ h'⟩

/-- **Sell the output to the agent.** Let the agent be neutral to risk, so that the utility is
`H a + K a * x` for the payment `x`, with `K a > 0`. Let the utility of the principal be concave and
strictly increasing. Take a first-best contract, and let `fee` be the expected income of the
principal in it. If the agent gets the whole output and pays this fee, then the contract is
second-best, and both have the same expected utility as in the first-best contract.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994),
Proposition 3.1(i). -/
theorem IsFirstBest.isSecondBest_fee (h : P.IsFirstBest a pay) {H K : A → ℝ} (hK : ∀ a, 0 < K a)
    (hU : ∀ a x, P.agentUtility a x = H a + K a * x)
    (hW : ConcaveOn ℝ Set.univ P.principalUtility) (hmono : StrictMono P.principalUtility) {fee : ℝ}
    (hfee : fee = ∑ s, P.law a s * (P.output s - pay s)) :
    P.IsSecondBest a (fun s => P.output s - fee) ∧
      P.agentPayoff a (fun s => P.output s - fee) = P.agentPayoff a pay ∧
      P.principalPayoff a (fun s => P.output s - fee) = P.principalPayoff a pay := by
  have hagent (a : A) (pay : S → ℝ) : P.agentPayoff a pay = H a + K a * ∑ s, P.law a s * pay s := by
    simp only [agentPayoff, hU, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_law,
      one_mul, Finset.mul_sum, mul_left_comm]
  have hconst (a : A) (c : ℝ) :
      P.principalPayoff a (fun s => P.output s - c) = P.principalUtility c := by
    simp only [principalPayoff, sub_sub_cancel, ← Finset.sum_mul, P.sum_law, one_mul]
  have hsub (a : A) (c : ℝ) :
      ∑ s, P.law a s * (P.output s - c) = ∑ s, P.law a s * P.output s - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_law, one_mul]
  have hsame : P.agentPayoff a (fun s => P.output s - fee) = P.agentPayoff a pay := by
    rw [hagent, hagent, hsub, hfee]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hge : P.principalPayoff a pay ≤ P.principalUtility fee := by
    have := hW.le_map_sum (t := Finset.univ) (w := P.law a) (p := fun s => P.output s - pay s)
      (fun s _ => P.law_nonneg a s) (P.sum_law a) fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul, ← hfee] at this
    exact this
  have heq : P.principalPayoff a (fun s => P.output s - fee) = P.principalPayoff a pay :=
    le_antisymm (h.2 _ _ (hsame ▸ h.1)) (by rwa [hconst])
  refine ⟨IsFirstBest.isSecondBest ⟨hsame ▸ h.1, fun a' pay' h' => heq ▸ h.2 a' pay' h'⟩
    fun a' => ?_, hsame, heq⟩
  -- If another action is better for the agent, then the principal can ask for a higher fee.
  by_contra! hlt
  let ε := (P.agentPayoff a' (fun s => P.output s - fee) -
    P.agentPayoff a fun s => P.output s - fee) / K a'
  have hε : 0 < ε := div_pos (sub_pos.2 hlt) (hK a')
  have hacc : P.agentPayoff a' (fun s => P.output s - (fee + ε)) =
      P.agentPayoff a fun s => P.output s - fee := by
    have : K a' * ε = P.agentPayoff a' (fun s => P.output s - fee) -
        P.agentPayoff a fun s => P.output s - fee := mul_div_cancel₀ _ (hK a').ne'
    rw [hagent a', hsub] at this ⊢
    linarith
  have := h.2 a' _ (hacc ▸ hsame ▸ h.1)
  rw [hconst, ← heq, hconst] at this
  exact this.not_gt (hmono (lt_add_of_pos_right _ hε))

/-- **A constant wage.** Let the principal be neutral to risk, and let the agent not like risk. If
all outputs are possible for the action of a first-best contract, then the payment is the same for
all outputs. -/
theorem IsFirstBest.pay_eq (h : P.IsFirstBest a pay)
    (hU : StrictConcaveOn ℝ Set.univ (P.agentUtility a))
    {k d : ℝ} (hk : 0 < k) (hW : ∀ x, P.principalUtility x = k * x + d) (hpos : ∀ s, 0 < P.law a s)
    (s t : S) : pay s = pay t := by
  by_contra hst
  let m := ∑ s, P.law a s * pay s
  have hlt : P.agentPayoff a pay < P.agentUtility a m :=
    hU.lt_map_sum (t := Finset.univ) (w := P.law a) (p := pay) (fun s _ => hpos s) (P.sum_law a)
      (fun _ _ => Set.mem_univ _) ⟨s, Finset.mem_univ _, t, Finset.mem_univ _, hst⟩
  -- The agent still accepts a constant wage that is a little below the average payment.
  have hcont : Continuous (P.agentUtility a) :=
    continuousOn_univ.1 (hU.concaveOn.continuousOn isOpen_univ)
  obtain ⟨c, hc, hcm⟩ : ∃ c, P.agentPayoff a pay < P.agentUtility a c ∧ c < m := by
    have h₁ := (hcont.tendsto m).eventually (lt_mem_nhds hlt)
    exact ((h₁.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := nhdsWithin m (Set.Iio m))
  have hconst : P.agentPayoff a (fun _ => c) = P.agentUtility a c := by
    simp only [agentPayoff, ← Finset.sum_mul, P.sum_law, one_mul]
  have hprincipal (pay : S → ℝ) : P.principalPayoff a pay =
      k * ∑ s, P.law a s * P.output s - k * ∑ s, P.law a s * pay s + d := by
    simp only [principalPayoff, hW, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_law,
      one_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
  have := h.2 a (fun _ => c) (by rw [hconst]; exact h.1.trans hc.le)
  rw [hprincipal, hprincipal] at this
  simp only [← Finset.sum_mul, P.sum_law, one_mul] at this
  exact (mul_lt_mul_of_pos_left hcm hk).not_ge (by linarith)

/-- **Hidden actions are costly.** Let the principal be neutral to risk, and let the agent not like
risk. For the action of each first-best contract, let all outputs be possible, and let the agent
prefer some other action at each constant wage. Then a second-best contract gives the principal less
than a first-best one.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994),
Proposition 3.1(ii). -/
theorem IsSecondBest.principalPayoff_lt (h' : P.IsSecondBest a' pay') (h : P.IsFirstBest a pay)
    (hU : ∀ a, StrictConcaveOn ℝ Set.univ (P.agentUtility a)) {k d : ℝ} (hk : 0 < k)
    (hW : ∀ x, P.principalUtility x = k * x + d)
    (hpos : ∀ a pay, P.IsFirstBest a pay → ∀ s, 0 < P.law a s)
    (hother : ∀ a pay, P.IsFirstBest a pay → ∀ c, ∃ b, P.agentUtility a c < P.agentUtility b c) :
    P.principalPayoff a' pay' < P.principalPayoff a pay := by
  refine (h.principalPayoff_le h').lt_of_ne fun heq => ?_
  have hfirst : P.IsFirstBest a' pay' := ⟨h'.1.1, fun b q hb => heq ▸ h.2 b q hb⟩
  have : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    simpa using P.sum_law a
  obtain ⟨s⟩ := this
  have hpay : pay' = fun _ => pay' s :=
    funext fun t => hfirst.pay_eq (hU a') hk hW (hpos _ _ hfirst) t s
  obtain ⟨b, hb⟩ := hother _ _ hfirst (pay' s)
  have := h'.1.2 b
  rw [hpay] at this
  simp only [agentPayoff, ← Finset.sum_mul, P.sum_law, one_mul] at this
  exact this.not_gt hb

end ContractProblem

end

end GameTheoryLib
