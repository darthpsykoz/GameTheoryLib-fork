module

public import GameTheoryLib.Information.Bayesian.Defs
public import GameTheoryLib.NormalForm.Correlated

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import GameTheoryLib.MathlibExtras.ProductLaw
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Bayesian games with communication

Each player knows the own type. Before the players choose their actions, they can communicate: each
player sends a report to a machine, and the machine sends a message to each player. The machine can
use random numbers. Letters, phones and noisy channels are all machines of this kind.

A special machine is an honest mediator, who asks each player for the type and recommends an action
to each player. The rule of the mediator is a *plan*. It is incentive compatible if no player gains
by a wrong report, by another action than the recommended one, or by both.

* A plan is incentive compatible if and only if it is an equilibrium that all players are honest and
  obey (`isBayesianEquilibrium_honest_iff`).
* **The revelation principle:** each equilibrium of each game with communication has the same result
  as an incentive compatible plan (`isIncentiveCompatiblePlan_simulate`). All types expect the same
  payoffs (`interimPayoff_eq_simulate`).
* Mixtures of incentive compatible plans are incentive compatible
  (`IsIncentiveCompatiblePlan.iConvexComb`).
* If there is no private information, then these plans are the correlated equilibria
  (`isIncentiveCompatiblePlan_iff_isCorrelatedEquilibrium`).

Here the types have a common prior, and the sets of actions do not depend on the types.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*, in:
*Handbook of Game Theory* 2 (1994), ch. 24, §2.
-/

namespace GameTheoryLib.BayesianGame

public section

open Convexity Function MathlibExtras StrategicGame

variable {N : Type*} {T A R M : N → Type*}

/-- The game in which the players use the machine `ν` before they choose an action. The machine gets
a report from each player, and it sends a message to each player. So each player chooses a report
and an action for each message.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §2. -/
@[expose]
noncomputable def withMachine (p : StdSimplex ℝ (∀ i, T i))
    (u : (∀ i, T i) → (∀ i, A i) → N → ℝ) (ν : (∀ i, R i) → StdSimplex ℝ (∀ i, M i)) :
    BayesianGame N T where
  action i _ := R i × (M i → A i)
  prior := p
  payoff t b i := (ν fun j => (b j).1).iConvexComb fun m => u t (fun j => (b j).2 (m j)) i

variable [DecidableEq N] (p : StdSimplex ℝ (∀ i, T i)) (u : (∀ i, T i) → (∀ i, A i) → N → ℝ)

open Classical in
/-- What player `i` with the type `τ` expects from the plan `μ`, multiplied by the probability of
the type. The player reports `s` and plays `δ a` if `a` is recommended. The other players are honest
and obey.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §2. -/
@[expose]
noncomputable def planPayoff (μ : (∀ i, T i) → StdSimplex ℝ (∀ i, A i)) (i : N) (τ s : T i)
    (δ : A i → A i) : ℝ :=
  p.iConvexComb fun t => if t i = τ then
    (μ (update t i s)).iConvexComb fun a => u t (update a i (δ (a i))) i else 0

/-- No type of a player gains by a wrong report or by another action than the recommended one. Such
a plan is also called a *communication equilibrium*.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §2, (5). -/
@[expose]
def IsIncentiveCompatiblePlan (μ : (∀ i, T i) → StdSimplex ℝ (∀ i, A i)) : Prop :=
  ∀ i (τ s : T i) (δ : A i → A i), planPayoff p u μ i τ s δ ≤ planPayoff p u μ i τ τ id

variable {p u}

/-- Mixtures of incentive compatible plans are incentive compatible. -/
theorem IsIncentiveCompatiblePlan.iConvexComb {K : Type*}
    {μ : K → (∀ i, T i) → StdSimplex ℝ (∀ i, A i)} (q : StdSimplex ℝ K)
    (h : ∀ k, IsIncentiveCompatiblePlan p u (μ k)) :
    IsIncentiveCompatiblePlan p u fun t => q.iConvexComb fun k => μ k t := by
  have key (i : N) (τ s : T i) (δ : A i → A i) :
      planPayoff p u (fun t => q.iConvexComb fun k => μ k t) i τ s δ =
        q.iConvexComb fun k => planPayoff p u (μ k) i τ s δ := by
    refine (iConvexComb_congr fun t _ => ?_).trans (iConvexComb_comm p q _)
    split_ifs
    · exact (iConvexComb_assoc _ _ _).symm
    · exact (iConvexComb_const q _).symm
  intro i τ s δ
  rw [key, key]
  exact iConvexComb_mono fun k _ => h k i τ s δ

/-- **Correlated equilibria.** If each player has only one type, then the incentive compatible plans
are the correlated equilibria.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §2. -/
theorem isIncentiveCompatiblePlan_iff_isCorrelatedEquilibrium [∀ i, Unique (T i)]
    {μ : (∀ i, T i) → StdSimplex ℝ (∀ i, A i)} :
    IsIncentiveCompatiblePlan p u μ ↔
      (StrategicGame.mk A (u default)).IsCorrelatedEquilibrium (μ default) := by
  have key (i : N) (τ s : T i) (δ : A i → A i) : planPayoff p u μ i τ s δ =
      (μ default).iConvexComb fun a => u default (update a i (δ (a i))) i := by
    refine (iConvexComb_congr fun t _ => ?_).trans (iConvexComb_const p _)
    rw [ite_eq_left (Subsingleton.elim _ _), Subsingleton.elim (update t i s) default,
      Subsingleton.elim t default]
  simp only [IsIncentiveCompatiblePlan, key, id, update_eq_self]
  constructor
  · intro h i δ
    rw [add_zero]
    exact h i default default δ
  · intro h i _ _ δ
    exact (h i δ).trans_eq (add_zero _)

variable [Fintype N]


/-- Nothing changes if a type moves to the mixture that it already uses. -/
private theorem iConvexComb_deviateAt_self [∀ i, DecidableEq (T i)] (G : BayesianGame N T)
    (σ : G.Profile) (i : N) (τ : T i) {q : MixedStrategy (G.action i τ)} (hq : q = σ i τ) :
    G.prior.iConvexComb ({t | t i = τ}.indicator (G.statePayoff (G.deviateAt σ i τ q) i)) =
      G.prior.iConvexComb ({t | t i = τ}.indicator (G.statePayoff σ i)) := by
  rw [hq, deviateAt, update_eq_self, update_eq_self]

/-- **Honest players.** In the game with the mediator `μ`, it is an equilibrium that all players
report their types and obey if and only if the plan `μ` is incentive compatible.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §2. -/
theorem isBayesianEquilibrium_honest_iff [∀ i, DecidableEq (T i)]
    {μ : (∀ i, T i) → StdSimplex ℝ (∀ i, A i)} :
    (withMachine p u μ).IsBayesianEquilibrium ((withMachine p u μ).pure fun _ τ => (τ, id)) ↔
      IsIncentiveCompatiblePlan p u μ := by
  have hdev (i : N) (τ s : T i) (δ : A i → A i) :
      p.iConvexComb ({t | t i = τ}.indicator ((withMachine p u μ).statePayoff
        ((withMachine p u μ).deviateAt ((withMachine p u μ).pure fun _ τ => (τ, id)) i τ
          (.single (s, δ))) i)) = planPayoff p u μ i τ s δ := by
    refine iConvexComb_congr fun t _ => ?_
    by_cases ht : t i = τ
    · subst ht
      rw [Set.indicator_of_mem (by exact rfl), ite_eq_left rfl]
      refine ((withMachine p u μ).statePayoff_deviateAt_pure _ i t (s, δ)).trans ?_
      change (μ fun j => (update (fun j => ((t j, id) : T j × (A j → A j))) i (s, δ)
        j).1).iConvexComb (fun a => u t (fun j => (update (fun j => ((t j, id) :
          T j × (A j → A j))) i (s, δ) j).2 (a j)) i) = _
      have h₁ : (fun j => (update (fun j => ((t j, id) : T j × (A j → A j))) i (s, δ) j).1) =
          update t i s := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      have h₂ (a : ∀ i, A i) : (fun j => (update (fun j => ((t j, id) : T j × (A j → A j))) i (s, δ)
          j).2 (a j)) = update a i (δ (a i)) := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      simp only [h₁, h₂]
    · rw [Set.indicator_of_notMem (by exact ht), ite_eq_right ht]
  have hhon (i : N) (τ : T i) :
      p.iConvexComb ({t | t i = τ}.indicator ((withMachine p u μ).statePayoff
        ((withMachine p u μ).pure fun _ τ => (τ, id)) i)) = planPayoff p u μ i τ τ id := by
    rw [← hdev]
    exact (iConvexComb_deviateAt_self (withMachine p u μ)
      ((withMachine p u μ).pure fun _ τ => (τ, id)) i τ rfl).symm
  refine forall_congr' fun i => forall_congr' fun τ => ?_
  have h (b : T i × (A i → A i)) := (interimPayoff_le_iff _).trans
    (iff_of_eq (congrArg₂ (· ≤ ·) (hdev i τ b.1 b.2) (hhon i τ)))
  exact ⟨fun hσ s δ => (h (s, δ)).1 (hσ (s, δ)), fun hμ b => (h b).2 (hμ b.1 b.2)⟩

/-- The mediator asks for the types, simulates the strategies `σ` of the players and the machine
`ν`, and recommends the actions that result.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §2. -/
@[expose]
noncomputable def simulate (ν : (∀ i, R i) → StdSimplex ℝ (∀ i, M i))
    (σ : ∀ i, T i → StdSimplex ℝ (R i × (M i → A i))) (t : ∀ i, T i) :
    StdSimplex ℝ (∀ i, A i) :=
  (independentProduct fun i => σ i (t i)).iConvexComb fun b =>
    (ν fun j => (b j).1).map fun m j => (b j).2 (m j)

variable {ν : (∀ i, R i) → StdSimplex ℝ (∀ i, M i)}
  {σ : ∀ i, T i → StdSimplex ℝ (R i × (M i → A i))}

/-- A wrong report to the simulating mediator, and another action, can be copied in the game with
the machine: use the strategy of the reported type, and then change the action. -/
private theorem planPayoff_simulate [∀ i, DecidableEq (T i)] (i : N) (τ s : T i)
    (δ : A i → A i) : planPayoff p u (simulate ν σ) i τ s δ =
      p.iConvexComb ({t | t i = τ}.indicator ((withMachine p u ν).statePayoff
        ((withMachine p u ν).deviateAt σ i τ ((σ i s).map fun b => (b.1, δ ∘ b.2))) i)) := by
  refine iConvexComb_congr fun t _ => ?_
  by_cases ht : t i = τ
  swap
  · rw [Set.indicator_of_notMem (by exact ht), ite_eq_right ht]
  subst ht
  rw [Set.indicator_of_mem (by exact rfl), ite_eq_left rfl]
  let P (j : N) := σ j (t j)
  let F (b : ∀ j, R j × (M j → A j)) : ℝ :=
    (ν fun j => (b j).1).iConvexComb fun m => u t (fun j => (b j).2 (m j)) i
  have h₁ : (fun j => σ j (update t i s j)) = update P i (σ i s) := by
    ext1 j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj, P]
  have h₂ : (withMachine p u ν).statePayoff ((withMachine p u ν).deviateAt σ i (t i)
      ((σ i s).map fun b => (b.1, δ ∘ b.2))) i t =
        (independentProduct (update P i ((σ i s).map fun b => (b.1, δ ∘ b.2)))).iConvexComb F := by
    refine Eq.trans ?_ (iConvexComb_independentProduct _ F).symm
    refine congrArg (fun q => ((withMachine p u ν).stateGame t).expectedPayoff q i) ?_
    have h (q : StdSimplex ℝ (R i × (M i → A i))) (j : N) :
        update σ i (update (σ i) (t i) q) j (t j) = update P i q j := by
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, update_self, update_self]
      · rw [update_of_ne hj, update_of_ne hj]
    exact funext (h _)
  rw [h₂, iConvexComb_independentProduct_update, iConvexComb_map, simulate, h₁,
    ← iConvexComb_assoc, iConvexComb_independentProduct_update]
  refine iConvexComb_congr fun b _ => iConvexComb_congr fun x _ => ?_
  rw [iConvexComb_map]
  have h₃ : (fun j => (update x i (b.1, δ ∘ b.2) j).1) = fun j => (update x i b j).1 := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  simp only [F]
  rw [h₃]
  refine iConvexComb_congr fun m _ => congrArg (u t · i) (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

private theorem planPayoff_simulate_self (i : N) (τ : T i) :
    planPayoff p u (simulate ν σ) i τ τ id =
      p.iConvexComb ({t | t i = τ}.indicator ((withMachine p u ν).statePayoff σ i)) := by
  classical
  have h : (σ i τ).map (fun b => (b.1, id ∘ b.2)) = σ i τ := StdSimplex.map_id _
  exact (planPayoff_simulate i τ τ id).trans
    (iConvexComb_deviateAt_self (withMachine p u ν) σ i τ h)

/-- All types expect the same payoffs from the simulating mediator as in the game with the machine.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §2. -/
theorem interimPayoff_eq_simulate (i : N) (τ : T i) :
    (withMachine p u ν).interimPayoff σ i τ =
      planPayoff p u (simulate ν σ) i τ τ id / (withMachine p u ν).typeWeight i τ := by
  classical
  rw [planPayoff_simulate_self]
  rfl

/-- **The revelation principle** for games with communication. Let the players communicate by any
machine, and take any equilibrium. If a mediator asks for the types and simulates the machine and
the strategies, then it is incentive compatible to be honest and to obey.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §2. -/
theorem isIncentiveCompatiblePlan_simulate [∀ i, DecidableEq (T i)]
    (hσ : (withMachine p u ν).IsBayesianEquilibrium σ) :
    IsIncentiveCompatiblePlan p u (simulate ν σ) := by
  intro i τ s δ
  have h := (interimPayoff_le_iff _).1
    (hσ.interimPayoff_le i τ ((σ i s).map fun b => (b.1, δ ∘ b.2)))
  exact (planPayoff_simulate i τ s δ).trans_le (h.trans_eq (planPayoff_simulate_self i τ).symm)

end

end GameTheoryLib.BayesianGame
