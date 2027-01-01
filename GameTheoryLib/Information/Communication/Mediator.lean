module

public import GameTheoryLib.Information.Bayesian.Mediation
public import GameTheoryLib.Information.Communication.CheapTalk

import GameTheoryLib.Information.Experiments.Blackwell
import GameTheoryLib.Information.Experiments.Posterior
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# A sender, a receiver and a mediator

The sender knows the state and has no action. The receiver chooses an action and knows nothing. They
talk through a mediator, who asks the sender for the state and recommends an action to the receiver.
Then there are only two conditions: the sender does not gain by another report, and the receiver
does not gain by another action than the recommended one (`IsMediated`). These are the general
conditions of `GameTheoryLib.Information.Bayesian.Mediation` for this game (`isMediated_iff`).

The players can also talk through a noisy channel. Each equilibrium of this game leads to a mediated
plan (`IsNoisyTalkEquilibrium.isMediated`). Cheap talk is the case of a channel without noise
(`isNoisyTalkEquilibrium_single_iff`).

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*, in:
*Handbook of Game Theory* 2 (1994), ch. 24, §3.
-/

namespace GameTheoryLib.PersuasionGame

public section

open Convexity Function MathlibExtras

variable {Ω A M M' : Type*} (G : PersuasionGame Ω A) (μ : StdSimplex ℝ Ω)

/-- The plan `π` gives an action for each reported state. The sender does not gain by another
report, and the receiver does not gain by another action than the recommended one.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §3, (6) and (7). -/
@[expose]
def IsMediated (π : Experiment Ω A) : Prop :=
  (∀ ω, μ.weights ω ≠ 0 → ∀ ω',
    (π ω').iConvexComb (G.senderPayoff ω) ≤ (π ω).iConvexComb (G.senderPayoff ω)) ∧
  G.IsOptimalRule μ π id

/-- The sender uses the rule `σ`, the channel `κ` changes the message at random, and the receiver
uses the rule `ρ`. Neither player gains by another rule. -/
@[expose]
def IsNoisyTalkEquilibrium (κ : Experiment M M') (σ : Experiment Ω M) (ρ : Experiment M' A) :
    Prop :=
  (∀ σ' : Experiment Ω M, (μ.iConvexComb fun ω => ((σ'.postprocess κ).postprocess ρ ω).iConvexComb
      (G.senderPayoff ω)) ≤ μ.iConvexComb fun ω => ((σ.postprocess κ).postprocess ρ ω).iConvexComb
      (G.senderPayoff ω)) ∧
    ∀ ρ' : Experiment M' A, (μ.iConvexComb fun ω => ((σ.postprocess κ).postprocess ρ' ω).iConvexComb
      (G.receiverPayoff ω)) ≤ μ.iConvexComb fun ω => ((σ.postprocess κ).postprocess ρ ω).iConvexComb
      (G.receiverPayoff ω)

variable {G μ}

/-- Cheap talk is talk through a channel without noise. -/
theorem isNoisyTalkEquilibrium_single_iff {σ : Experiment Ω M} {ρ : Experiment M A} :
    G.IsNoisyTalkEquilibrium μ .single σ ρ ↔ G.IsCheapTalkEquilibrium μ σ ρ := by
  have h (σ : Experiment Ω M) : σ.postprocess .single = σ :=
    funext fun ω => StdSimplex.iConvexComb_single _
  simp only [IsNoisyTalkEquilibrium, IsCheapTalkEquilibrium, h]

/-- In an equilibrium, each message that the sender uses in a possible state is as good as each
other message. -/
theorem IsNoisyTalkEquilibrium.sender_le {κ : Experiment M M'} {σ : Experiment Ω M}
    {ρ : Experiment M' A} (h : G.IsNoisyTalkEquilibrium μ κ σ ρ) {ω : Ω} (hω : μ.weights ω ≠ 0)
    {m : M} (hm : (σ ω).weights m ≠ 0) (m' : M) :
    (κ.postprocess ρ m').iConvexComb (G.senderPayoff ω) ≤
      (κ.postprocess ρ m).iConvexComb (G.senderPayoff ω) := by
  classical
  refine (iConvexComb_max_iff (σ ω) fun m => (κ.postprocess ρ m).iConvexComb
    (G.senderPayoff ω)).1 (fun q => ?_) m (Finsupp.mem_support_iff.2 hm) m'
  have h₁ := h.1 (update σ ω q)
  have h₂ (σ : Experiment Ω M) (ω' : Ω) : ((σ.postprocess κ).postprocess ρ ω').iConvexComb
      (G.senderPayoff ω') = (σ ω').iConvexComb fun m => (κ.postprocess ρ m).iConvexComb
        (G.senderPayoff ω') := by
    rw [← Experiment.postprocess_assoc, Experiment.postprocess, ← iConvexComb_assoc]
  simp only [h₂] at h₁
  rw [← sub_nonpos, ← iConvexComb_sub] at h₁
  let c := (q.iConvexComb fun m => (κ.postprocess ρ m).iConvexComb (G.senderPayoff ω)) -
    (σ ω).iConvexComb fun m => (κ.postprocess ρ m).iConvexComb (G.senderPayoff ω)
  have h₃ : (μ.iConvexComb fun ω' => if ω' = ω then c else 0) ≤ 0 := by
    refine le_of_eq_of_le (iConvexComb_congr fun ω' _ => ?_) h₁
    split_ifs with hω'
    · subst hω'
      rw [update_self]
    · rw [update_of_ne hω', sub_self]
  rw [iConvexComb_ite] at h₃
  have h₄ : c ≤ 0 := by
    by_contra hc
    have := mul_pos ((μ.weights_nonneg ω).lt_of_ne' hω) (not_le.1 hc)
    linarith
  exact sub_nonpos.1 h₄

/-- In an equilibrium, each action that the receiver chooses after a message is a best action.
Messages of probability zero do not matter. -/
theorem IsNoisyTalkEquilibrium.receiver_le {κ : Experiment M M'} {σ : Experiment Ω M}
    {ρ : Experiment M' A} (h : G.IsNoisyTalkEquilibrium μ κ σ ρ) {m : M'} {a : A}
    (ha : (ρ m).weights a ≠ 0) (b : A) :
    (μ.iConvexComb fun ω => (σ.postprocess κ ω).weights m * G.receiverPayoff ω b) ≤
      μ.iConvexComb fun ω => (σ.postprocess κ ω).weights m * G.receiverPayoff ω a := by
  classical
  refine (iConvexComb_max_iff (ρ m) fun b => μ.iConvexComb fun ω =>
    (σ.postprocess κ ω).weights m * G.receiverPayoff ω b).1 (fun q => ?_) a
      (Finsupp.mem_support_iff.2 ha) b
  have h₁ := h.2 (update ρ m q)
  generalize σ.postprocess κ = P at h₁ ⊢
  rw [← sub_nonpos, ← iConvexComb_sub] at h₁
  rw [iConvexComb_comm q μ, iConvexComb_comm (ρ m) μ, ← sub_nonpos, ← iConvexComb_sub]
  refine le_of_eq_of_le (iConvexComb_congr fun ω _ => ?_) h₁
  rw [iConvexComb_const_mul, iConvexComb_const_mul, ← mul_sub, ← iConvexComb_ite,
    Experiment.postprocess, Experiment.postprocess, ← iConvexComb_assoc, ← iConvexComb_assoc,
    ← iConvexComb_sub]
  refine iConvexComb_congr fun s _ => ?_
  split_ifs with hs
  · subst hs
    rw [update_self]
  · rw [update_of_ne hs, sub_self]

/-- **A criterion.** The conditions on the messages and on the actions are also sufficient. -/
theorem isNoisyTalkEquilibrium_of_forall {κ : Experiment M M'} {σ : Experiment Ω M}
    {ρ : Experiment M' A}
    (hs : ∀ ω, μ.weights ω ≠ 0 → ∀ m, (σ ω).weights m ≠ 0 → ∀ m',
      (κ.postprocess ρ m').iConvexComb (G.senderPayoff ω) ≤
        (κ.postprocess ρ m).iConvexComb (G.senderPayoff ω))
    (hr : ∀ m a, (ρ m).weights a ≠ 0 → ∀ b,
      (μ.iConvexComb fun ω => (σ.postprocess κ ω).weights m * G.receiverPayoff ω b) ≤
        μ.iConvexComb fun ω => (σ.postprocess κ ω).weights m * G.receiverPayoff ω a) :
    G.IsNoisyTalkEquilibrium μ κ σ ρ := by
  constructor
  · intro σ'
    refine iConvexComb_mono fun ω hω => ?_
    rw [← Experiment.postprocess_assoc, ← Experiment.postprocess_assoc,
      Experiment.postprocess, ← iConvexComb_assoc, Experiment.postprocess, ← iConvexComb_assoc]
    exact (iConvexComb_max_iff (σ ω) _).2
      (fun m hm => hs ω (Finsupp.mem_support_iff.1 hω) m (Finsupp.mem_support_iff.1 hm)) (σ' ω)
  · intro ρ'
    generalize σ.postprocess κ = P at hr ⊢
    have h (ρ : Experiment M' A) :
        (μ.iConvexComb fun ω => (P.postprocess ρ ω).iConvexComb (G.receiverPayoff ω)) =
          ∑ m ∈ (μ.iConvexComb P).weights.support, (ρ m).iConvexComb fun b =>
            μ.iConvexComb fun ω => (P ω).weights m * G.receiverPayoff ω b := by
      simp_rw [Experiment.postprocess, ← iConvexComb_assoc]
      rw [Experiment.iConvexComb_iConvexComb_eq_sum μ P fun ω m =>
        (ρ m).iConvexComb (G.receiverPayoff ω)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [iConvexComb_comm (ρ m) μ]
      exact iConvexComb_congr fun ω _ => (iConvexComb_const_mul _ _ _).symm
    rw [h, h]
    exact Finset.sum_le_sum fun m _ => (iConvexComb_max_iff (ρ m) _).2
      (fun a ha => hr m a (Finsupp.mem_support_iff.1 ha)) (ρ' m)

/-- **The revelation principle** for a sender and a receiver. Each equilibrium with a noisy channel
leads to a mediated plan.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §3. -/
theorem IsNoisyTalkEquilibrium.isMediated {κ : Experiment M M'} {σ : Experiment Ω M}
    {ρ : Experiment M' A} (h : G.IsNoisyTalkEquilibrium μ κ σ ρ) :
    G.IsMediated μ ((σ.postprocess κ).postprocess ρ) := by
  refine ⟨fun ω hω ω' => ?_, ?_⟩
  · have h₂ (ω' : Ω) : ((σ.postprocess κ).postprocess ρ ω').iConvexComb (G.senderPayoff ω) =
        (σ ω').iConvexComb fun m => (κ.postprocess ρ m).iConvexComb (G.senderPayoff ω) := by
      rw [← Experiment.postprocess_assoc, Experiment.postprocess, ← iConvexComb_assoc]
    rw [h₂, h₂, ← iConvexComb_const (σ ω') ((σ ω).iConvexComb _)]
    refine iConvexComb_mono fun m' _ => ?_
    rw [← iConvexComb_const (σ ω) ((κ.postprocess ρ m').iConvexComb _)]
    exact iConvexComb_mono fun m hm => h.sender_le hω (Finsupp.mem_support_iff.1 hm) m'
  · -- The payoff of the sender does not matter for the receiver.
    have h₁ : IsCheapTalkEquilibrium ⟨0, G.receiverPayoff⟩ μ (σ.postprocess κ) ρ :=
      ⟨fun σ' => by simp, h.2⟩
    exact h₁.isOptimalRule

/-! ### The game as a Bayesian game -/

section General

universe v

variable {Ω A : Type v} {G : PersuasionGame Ω A} {μ : StdSimplex ℝ Ω}

/-- The types of the sender `true` and of the receiver `false`. The receiver has only one type. -/
abbrev TypeOf (Ω : Type v) (i : Bool) : Type v := cond i Ω PUnit

/-- The actions of the sender `true` and of the receiver `false`. The sender has only one action. -/
abbrev ActionOf (A : Type v) (i : Bool) : Type v := cond i PUnit A

/-- The types of the players in the state `ω`. -/
@[expose] def typesAt (ω : Ω) : ∀ i, TypeOf Ω i
  | true => ω
  | false => PUnit.unit

/-- The actions of the players if the receiver chooses `a`. -/
@[expose] def actionsAt (a : A) : ∀ i, ActionOf A i
  | true => PUnit.unit
  | false => a

/-- The payoffs as functions of all types and all actions. -/
@[expose] def payoffOf (G : PersuasionGame Ω A) (t : ∀ i, TypeOf Ω i) (c : ∀ i, ActionOf A i)
    (i : Bool) : ℝ :=
  if i then G.senderPayoff (t true) (c false) else G.receiverPayoff (t true) (c false)

private theorem planPayoff_sender (π : Experiment Ω A) (τ s : Ω) (δ : PUnit → PUnit) :
    BayesianGame.planPayoff (μ.map typesAt) (payoffOf G) (fun t => (π (t true)).map actionsAt)
      true τ s δ = μ.weights τ * (π s).iConvexComb (G.senderPayoff τ) := by
  classical
  rw [← iConvexComb_ite, BayesianGame.planPayoff, iConvexComb_map]
  refine iConvexComb_congr fun ω _ => ?_
  by_cases h : ω = τ
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by rfl), update_self, iConvexComb_map]
    rfl
  · rw [ite_eq_right h, ite_eq_right (by exact h)]

private theorem planPayoff_receiver (π : Experiment Ω A) (τ s : PUnit) (δ : A → A) :
    BayesianGame.planPayoff (μ.map typesAt) (payoffOf G) (fun t => (π (t true)).map actionsAt)
      false τ s δ = μ.iConvexComb fun ω => (π ω).iConvexComb fun a => G.receiverPayoff ω (δ a) := by
  rw [BayesianGame.planPayoff, iConvexComb_map]
  refine iConvexComb_congr fun ω _ => ?_
  rw [ite_eq_left (by rfl), update_of_ne (by decide), iConvexComb_map]
  rfl

/-- **A special case.** The two conditions for a sender and a receiver are the general conditions
for a plan of a mediator.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §3. -/
theorem isMediated_iff {π : Experiment Ω A} : G.IsMediated μ π ↔
    BayesianGame.IsIncentiveCompatiblePlan (μ.map typesAt) (payoffOf G)
      fun t => (π (t true)).map actionsAt := by
  classical
  constructor
  · rintro ⟨h₁, h₂⟩ (_ | _) τ s δ
    · refine (planPayoff_receiver π τ s δ).trans_le
        (le_of_le_of_eq ?_ (planPayoff_receiver π τ τ id).symm)
      rw [Experiment.iConvexComb_iConvexComb_eq_sum μ π fun ω a => G.receiverPayoff ω (δ a),
        Experiment.iConvexComb_iConvexComb_eq_sum μ π fun ω a => G.receiverPayoff ω (id a)]
      exact Finset.sum_le_sum fun a _ => h₂ a (δ a)
    · refine (planPayoff_sender π τ s δ).trans_le
        (le_of_le_of_eq ?_ (planPayoff_sender π τ τ id).symm)
      by_cases hτ : μ.weights τ = 0
      · rw [hτ, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h₁ τ hτ s) (μ.weights_nonneg τ)
  · intro h
    refine ⟨fun ω hω ω' => ?_, fun a b => ?_⟩
    · have h₁ := (planPayoff_sender π ω ω' id).symm.trans_le
        ((h true ω ω' id).trans_eq (planPayoff_sender π ω ω id))
      exact le_of_mul_le_mul_left h₁ ((μ.weights_nonneg ω).lt_of_ne' hω)
    · let δ (x : A) : A := if x = a then b else x
      have h₁ := (planPayoff_receiver π PUnit.unit PUnit.unit δ).symm.trans_le
        ((h false PUnit.unit PUnit.unit δ).trans_eq
          (planPayoff_receiver π PUnit.unit PUnit.unit id))
      rw [← sub_nonpos, ← iConvexComb_sub] at h₁
      rw [← sub_nonpos, ← iConvexComb_sub]
      refine le_of_eq_of_le (iConvexComb_congr fun ω _ => ?_) h₁
      rw [← iConvexComb_sub, ← mul_sub, ← iConvexComb_ite]
      refine iConvexComb_congr fun x _ => ?_
      by_cases hx : x = a
      · simp [δ, hx]
      · simp [δ, hx]

end General

end

end GameTheoryLib.PersuasionGame
