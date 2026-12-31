module

public import GameTheoryLib.ExtensiveForm.Sequential
public import GameTheoryLib.NormalForm.Perfect

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

/-!
# The agent form and the existence of sequential equilibria

In the agent form of a finite extensive game, every information set has its own agent, who chooses
one action and gets the payoff of the player. A perfect equilibrium of the agent form is robust
against small mistakes at every information set. With perfect recall, it is part of a sequential
equilibrium. So every finite game with perfect recall has a sequential equilibrium.
-/

open Convexity Filter
open scoped Topology

namespace GameTheoryLib

@[expose] public section

open MathlibExtras

universe u v w

variable {N : Type u}

namespace GameTree

variable {I : InformationSets.{u, v, w} N}

/-- The behavioral profile in which every agent uses the given mixed action. -/
def ofAgents (σ : ∀ k : Σ i, I.label i, MixedStrategy (I.action k.1 k.2)) : I.BehavioralProfile :=
  fun i h => σ ⟨i, h⟩

/-- A change of one agent changes one mixed action of the player. -/
theorem ofAgents_update [DecidableEq N] [∀ i, DecidableEq (I.label i)]
    [DecidableEq (Σ i, I.label i)] (σ : ∀ k : Σ i, I.label i, MixedStrategy (I.action k.1 k.2))
    {i : N} (h : I.label i) (p : MixedStrategy (I.action i h)) :
    ofAgents (Function.update σ ⟨i, h⟩ p) =
      Function.update (ofAgents σ) i (Function.update (ofAgents σ i) h p) := by
  funext j k
  rw [ofAgents]
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    by_cases hk : k = h
    · subst hk
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne fun h => hk (by cases h; rfl)]
      rfl
  · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (congrArg Sigma.fst h)]
    rfl

/-- Without absent-mindedness, it does not matter whether the actions are drawn before play or
during play. -/
theorem iConvexComb_expectedPayoff [Fintype (Σ i, I.label i)] [DecidableEq (Σ i, I.label i)]
    (σ : ∀ k : Σ i, I.label i, MixedStrategy (I.action k.1 k.2)) {t : GameTree I}
    (ht : ∀ i, t.NoAbsentMindedness i) (i : N) :
    ((independentProduct σ).iConvexComb fun s => t.expectedPayoff (fun i h => s ⟨i, h⟩) i) =
      t.behavioralPayoff (ofAgents σ) i := by
  classical
  induction t with
  | terminal u => exact iConvexComb_const _ _
  | chance p next ih =>
    simp only [expectedPayoff, behavioralPayoff, ← fun c => ih c fun i => ht i c]
    exact iConvexComb_comm _ _ _
  | decision j k next ih =>
    let := Fintype.ofFinite (I.action j k)
    simp only [behavioralPayoff, ← fun a => ih a fun i => (ht i a).2]
    have h (s : ∀ k : Σ i, I.label i, I.action k.1 k.2) :
        (decision j k next).expectedPayoff (fun i h => s ⟨i, h⟩) i =
          ∑ a, (if s ⟨j, k⟩ = a then 1 else 0) *
            (next a).expectedPayoff (fun i h => s ⟨i, h⟩) i := by
      simp [expectedPayoff]
    simp only [h, iConvexComb_finsetSum]
    rw [iConvexComb_eq_univ_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iConvexComb_independentProduct_mul σ ⟨j, k⟩ (fun b => if b = a then 1 else 0)
      (fun s => (next a).expectedPayoff (fun i h => s ⟨i, h⟩) i) fun s b => ?_]
    · rw [iConvexComb_ite, mul_one]
      rfl
    · refine (next a).expectedPayoff_congr (fun i h hocc => ?_) i
      refine Function.update_of_ne (fun hk => ?_) _ _
      cases hk
      exact (ht _ a).1 rfl hocc

end GameTree

namespace ExtensiveGame

variable (G : ExtensiveGame N)

/-- The **agent form**: every information set has its own agent, who gets the payoff of the
player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 4.51. -/
noncomputable def agentForm : StrategicGame (Σ i, G.info.label i) ℝ where
  strategy k := G.info.action k.1 k.2
  payoff s k := G.tree.expectedPayoff (fun i h => s ⟨i, h⟩) k.1

instance (k : Σ i, G.info.label i) : Finite (G.agentForm.strategy k) :=
  inferInstanceAs (Finite (G.info.action k.1 k.2))

instance (k : Σ i, G.info.label i) : Nonempty (G.agentForm.strategy k) :=
  inferInstanceAs (Nonempty (G.info.action k.1 k.2))

/-- The behavioral profile of a mixed profile of the agent form. -/
abbrev ofAgentForm (σ : ∀ k, MixedStrategy (G.agentForm.strategy k)) :
    G.BehavioralProfile :=
  GameTree.ofAgents σ

variable {G}

/-- Bayesian beliefs exist if all actions and all branches of chance moves have positive
probabilities. -/
theorem exists_isBayesian {b : G.BehavioralProfile} (hb : ∀ i h a, 0 < (b i h).weights a)
    (hchance : G.tree.HasFullChance) : ∃ μ, IsBayesian b μ := by
  have h (i : N) (h : G.info.label i) : ∃ p : StdSimplex ℝ (G.tree.Node i h), ∀ x,
      (G.tree.visitSum b i h fun _ => 1) * p.weights x = G.tree.reachProb b x := by
    let := Fintype.ofFinite (G.tree.Node i h)
    have hpos := GameTree.visitSum_one_pos hb hchance (G.occurs i h)
    let R := G.tree.visitSum b i h fun _ => 1
    refine ⟨⟨Finsupp.equivFunOnFinite.symm fun x => G.tree.reachProb b x / R, fun x => ?_, ?_⟩,
      fun x => mul_div_cancel₀ _ hpos.ne'⟩
    · exact div_nonneg (GameTree.reachProb_nonneg _ _ _) hpos.le
    · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
      exact ((G.tree.visitSum_eq_sum b fun _ => 1).trans (by simp)).symm
  choose μ hμ using h
  exact ⟨μ, hμ⟩

variable [DecidableEq N]

/-- **Perfect equilibria of the agent form are sequential.** With perfect recall, there are beliefs
for every such profile that make it a sequential equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.57, for limits of
equilibria of perturbed extensive games. -/
theorem exists_isSequentialEquilibrium_of_isPerfectEquilibrium [Finite N]
    [Fintype (Σ i, G.info.label i)] [DecidableEq (Σ i, G.info.label i)]
    (hrecall : ∀ i, G.PerfectRecall i) (hchance : G.tree.HasFullChance)
    {σ : G.agentForm.mixedExtension.Profile} (hσ : G.agentForm.IsPerfectEquilibrium σ) :
    ∃ μ, IsSequentialEquilibrium (G.ofAgentForm σ) μ := by
  classical
  obtain ⟨τ, hpos, hτ, hbest⟩ := StrategicGame.isPerfectEquilibrium_iff.1 hσ
  have hbayes (n : ℕ) : ∃ μ, IsBayesian (G.ofAgentForm (τ n)) μ :=
    exists_isBayesian (fun i h a => hpos n ⟨i, h⟩ a) hchance
  choose ν hν using hbayes
  -- The beliefs have a convergent subsequence.
  have (i : N) (h : G.info.label i) : FirstCountableTopology (StdSimplex ℝ (G.tree.Node i h)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).firstCountableTopology
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq ν
  have hlim : Tendsto (fun n => G.ofAgentForm (τ (φ n))) atTop (𝓝 (G.ofAgentForm σ)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun h => ?_
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).tendsto_nhds_iff]
    exact tendsto_pi_nhds.2 fun a => (hτ ⟨i, h⟩ a).comp hφ.tendsto_atTop
  have hcons : IsConsistent (G.ofAgentForm σ) μ :=
    ⟨_, _, fun n i h a => hpos (φ n) ⟨i, h⟩ a, fun n => hν (φ n), hlim, hμ⟩
  refine ⟨μ, hcons, (hcons.isSequentiallyRational_iff hrecall hchance).2 fun i h β => ?_⟩
  have habs (i : N) := (hrecall i).noAbsentMindedness
  -- The payoff of an agent after a change of the own action.
  have hpay (n : ℕ) (p : MixedStrategy (G.info.action i h)) :
      G.agentForm.mixedExtension.payoff
          (StrategicGame.deviate (G := G.agentForm.mixedExtension) (τ n) ⟨i, h⟩ p) ⟨i, h⟩ =
        G.tree.behavioralPayoff (G.ofAgentForm (τ n)) i +
          (G.tree.visitSum (G.ofAgentForm (τ n)) i h fun _ => 1) *
            ((ν n).average i h (fun t => t.oneShotPayoff (Function.update (G.ofAgentForm (τ n)) i
              (Function.update (G.ofAgentForm (τ n) i) h p)) (G.ofAgentForm (τ n)) i) -
            (ν n).average i h fun t => t.behavioralPayoff (G.ofAgentForm (τ n)) i) := by
    let b := G.ofAgentForm (τ n)
    let b' := Function.update b i (Function.update (b i) h p)
    have hb' : GameTree.ofAgents
        (StrategicGame.deviate (G := G.agentForm.mixedExtension) (τ n) ⟨i, h⟩ p) = b' :=
      GameTree.ofAgents_update (I := G.info) (τ n) h p
    refine ((iConvexComb_independentProduct _ _).symm.trans
      (GameTree.iConvexComb_expectedPayoff _ habs i)).trans ?_
    rw [hb', ← sub_eq_iff_eq_add']
    let := Fintype.ofFinite (G.info.label i)
    rw [mul_sub, (hν n).mul_average, (hν n).mul_average, ← GameTree.visitSum_sub,
      ← GameTree.visitSum_update_self (habs i) b p, GameTree.behavioralPayoff_update_sub]
    refine Finset.sum_eq_single h (fun g _ hg => ?_) fun h' => absurd (Finset.mem_univ h) h'
    rw [GameTree.visitSum_congr (F' := fun _ => 0 * 0) fun next => ?_, GameTree.visitSum_const_mul,
      zero_mul]
    simp only [GameTree.oneShotPayoff, GameTree.behavioralPayoff, Function.update_self,
      Function.update_of_ne hg, sub_self, zero_mul]
  -- So an agent maximizes the average payoff for the beliefs.
  have hle (n : ℕ) : (ν n).average i h (fun t => t.oneShotPayoff (Function.update
      (G.ofAgentForm (τ n)) i (Function.update (G.ofAgentForm (τ n) i) h (β h)))
        (G.ofAgentForm (τ n)) i) ≤
      (ν n).average i h (fun t => t.oneShotPayoff (Function.update (G.ofAgentForm (τ n)) i
        (Function.update (G.ofAgentForm (τ n) i) h (σ ⟨i, h⟩))) (G.ofAgentForm (τ n)) i) := by
    have := hbest n ⟨i, h⟩ (β h)
    rw [hpay n (β h), hpay n (σ ⟨i, h⟩)] at this
    have hreach := GameTree.visitSum_one_pos (fun i h a => hpos n ⟨i, h⟩ a) hchance (G.occurs i h)
    have := le_of_mul_le_mul_left (le_of_add_le_add_left this) hreach
    linarith
  have htend (p : MixedStrategy (G.info.action i h)) := tendsto_average hμ (i := i) (h := h)
    (F := fun n t => t.oneShotPayoff (Function.update (G.ofAgentForm (τ (φ n))) i
      (Function.update (G.ofAgentForm (τ (φ n)) i) h p)) (G.ofAgentForm (τ (φ n))) i)
    (F₀ := fun t => t.oneShotPayoff (Function.update (G.ofAgentForm σ) i
      (Function.update (G.ofAgentForm σ i) h p)) (G.ofAgentForm σ) i) fun t => by
    have hcont : Continuous fun b : G.BehavioralProfile =>
        (Function.update b i (Function.update (b i) h p), b) :=
      (continuous_id.update i ((continuous_apply i).update h continuous_const)).prodMk
        continuous_id
    exact (((t.continuous_oneShotPayoff i).comp hcont).tendsto _).comp hlim
  have := le_of_tendsto_of_tendsto' (htend (β h)) (htend (σ ⟨i, h⟩)) fun n => hle (φ n)
  have heq (b : G.BehavioralProfile) (β : G.BehavioralStrategy i) :
      (μ.average i h fun t => t.oneShotPayoff (Function.update b i β) b i) =
        μ.average i h fun t =>
          t.oneShotPayoff (Function.update b i (Function.update (b i) h (β h))) b i := by
    refine congrArg (μ i h).iConvexComb (funext fun x => ?_)
    obtain ⟨next, hx, -⟩ := GameTree.exists_subtree_eq (habs i) x
    rw [hx]
    simp only [GameTree.oneShotPayoff, Function.update_self]
  rw [heq]
  refine this.trans_eq ?_
  have hself : Function.update (G.ofAgentForm σ) i
      (Function.update (G.ofAgentForm σ i) h (σ ⟨i, h⟩)) = G.ofAgentForm σ := by
    rw [show σ ⟨i, h⟩ = G.ofAgentForm σ i h from rfl, Function.update_eq_self,
      Function.update_eq_self]
  simp only [hself, GameTree.oneShotPayoff_self]

/-- **Every finite extensive game with perfect recall has a sequential equilibrium.** Every branch
of a chance move has to have a positive probability.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Corollary 7.58. -/
theorem exists_isSequentialEquilibrium [Finite N] (hrecall : ∀ i, G.PerfectRecall i)
    (hchance : G.tree.HasFullChance) :
    ∃ (b : G.BehavioralProfile) (μ : G.BeliefSystem), IsSequentialEquilibrium b μ := by
  classical
  let := Fintype.ofFinite (Σ i, G.info.label i)
  obtain ⟨σ, hσ⟩ := G.agentForm.exists_isPerfectEquilibrium
  exact ⟨_, exists_isSequentialEquilibrium_of_isPerfectEquilibrium hrecall hchance hσ⟩

end ExtensiveGame

end

end GameTheoryLib
