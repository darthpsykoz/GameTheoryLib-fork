module

public import GameTheoryLib.ExtensiveForm.SequentialSubgame

import Mathlib.Tactic.Linarith

/-!
# Sequential equilibria are subgame perfect

A subgame keeps whole information sets. So the probabilities of the nodes in one of its information
sets are the probabilities in the subgame, multiplied by the probability that play reaches the
subgame. If this probability is positive, then the conditional probabilities are the same. By
consistency, this also holds in the limit, if play never reaches the subgame.

So a sequential equilibrium also gives a Nash equilibrium in every subgame. This needs perfect
recall, but not perfect information. In particular, each finite game with perfect recall has a
subgame-perfect equilibrium in behavioral strategies.
-/

open Convexity Filter
open scoped Topology

namespace GameTheoryLib

@[expose] public section

open MathlibExtras

universe u v w

variable {N : Type u}

namespace GameTree

variable {I : InformationSets.{u, v, w} N} {t r : GameTree I} {i : N} {g : I.label i}
  {b : I.BehavioralProfile}

private theorem iConvexComb_eq_mul {ι : Type*} (p : StdSimplex ℝ ι) {f : ι → ℝ} {c : ι}
    (hf : ∀ a, a ≠ c → f a = 0) : p.iConvexComb f = p.weights c * f c := by
  classical
  rw [← iConvexComb_ite]
  refine congrArg p.iConvexComb (funext fun a => ?_)
  split_ifs with h
  · rw [h]
  · exact hf a h

/-- **Visits in a subgame.** Suppose that all actions and all branches of chance moves have positive
probabilities. Then the sums over the visits to the information sets of a subgame are the sums in
the subgame, multiplied by the probability to reach it. -/
theorem Path.IsSubgame.exists_visitSum_eq {p : Path t r} (hp : p.IsSubgame)
    (hb : ∀ i h a, 0 < (b i h).weights a) (ht : t.HasFullChance) :
    ∃ c, 0 < c ∧ ∀ {i} {g : I.label i} (F : GameTree I → ℝ), r.Occurs ⟨i, g⟩ →
      t.visitSum b i g F = c * r.visitSum b i g F := by
  induction p with
  | root => exact ⟨1, one_pos, fun F _ => (one_mul _).symm⟩
  | chance a p ih =>
    obtain ⟨c, hc, h⟩ := ih hp.1 (ht a).2
    refine ⟨_, mul_pos (ht a).1 hc, fun F hg => ?_⟩
    rw [visitSum, iConvexComb_eq_mul _ fun c hca =>
      visitSum_of_not_occurs fun h' => hca (hp.2 hg h'), h F hg, mul_assoc]
  | decision a p ih =>
    obtain ⟨c, hc, h⟩ := ih hp.1 (ht a)
    refine ⟨_, mul_pos (hb _ _ a) hc, fun F hg => ?_⟩
    rw [visitSum, ite_eq_right fun h' => hp.2.1 (by rwa [h']), zero_add,
      iConvexComb_eq_mul _ fun c hca => visitSum_of_not_occurs fun h' => hca (hp.2.2 hg h'),
      h F hg, mul_assoc]

variable [DecidableEq N]

private theorem Path.exists_experience (p : Path t r) (i : N) (e : List (I.Move i)) :
    ∃ e', ∀ g e₁, r.Experience i g e' e₁ → t.Experience i g e e₁ := by
  induction p generalizing e with
  | root => exact ⟨e, fun _ _ h => h⟩
  | chance a p ih =>
    obtain ⟨e', h⟩ := ih e
    exact ⟨e', fun g e₁ h₁ => ⟨a, h g e₁ h₁⟩⟩
  | @decision j k _ _ a p ih =>
    obtain ⟨e', h⟩ := ih (I.record i k a e)
    exact ⟨e', fun g e₁ h₁ => Or.inr ⟨a, h g e₁ h₁⟩⟩

/-- Perfect recall passes to every subtree. -/
theorem PerfectRecall.subtree (ht : t.PerfectRecall i) (p : Path t r) : r.PerfectRecall i := by
  obtain ⟨e, he⟩ := p.exists_experience i []
  intro g e₁ e₂ h₁ h₂
  have h (e₁) (h₁ : r.Experience i g [] e₁) : t.Experience i g [] (e ++ e₁) :=
    he g _ (by simpa using h₁.of_append (p := e))
  exact List.append_cancel_left (ht g _ _ (h e₁ h₁) (h e₂ h₂))

end GameTree

namespace ExtensiveGame

variable {G : ExtensiveGame.{u, v, w} N} {b : G.BehavioralProfile} {μ : G.BeliefSystem} {i : N}
  {r : GameTree G.info} [DecidableEq N]

/-- **Consistent beliefs are right in every subgame.** Let play start in a subgame, and let a player
use a new strategy. If play reaches an information set of the player in this subgame, then the
belief there is the conditional probability. -/
theorem IsConsistent.visitSum_update_subgame (hμ : IsConsistent b μ) (hi : G.PerfectRecall i)
    (hchance : G.tree.HasFullChance) {p : GameTree.Path G.tree r} (hp : p.IsSubgame)
    (β : G.BehavioralStrategy i) (g : G.info.label i) (F : GameTree G.info → ℝ) :
    r.visitSum (Function.update b i β) i g F =
      (r.visitSum (Function.update b i β) i g fun _ => 1) * μ.average i g F := by
  by_cases hg : r.Occurs ⟨i, g⟩
  swap
  · rw [GameTree.visitSum_of_not_occurs hg, GameTree.visitSum_of_not_occurs hg, zero_mul]
  obtain ⟨b', ν, hpos, hbayes, hb', hν⟩ := hμ
  have hlim (F : GameTree G.info → ℝ) := ((r.continuous_visitSum (h := g) F).comp
    (continuous_id.update i continuous_const (f := id) (g := fun _ => β))).tendsto b |>.comp hb'
  refine tendsto_nhds_unique (hlim F) (((hlim _).mul (tendsto_average hν (i := i) (h := g)
    (F := fun _ => F) fun t => tendsto_const_nhds)).congr fun n => ?_)
  obtain ⟨c, hc⟩ := (hi.subtree p).exists_visitSum_update (hpos n i) β g
  obtain ⟨d, hd, hd'⟩ := hp.exists_visitSum_eq (hpos n) hchance
  have h₁ : (r.visitSum (b' n) i g fun _ => 1) * (ν n).average i g F =
      r.visitSum (b' n) i g F := by
    refine mul_left_cancel₀ hd.ne' ?_
    rw [← mul_assoc, ← hd' _ hg, ← hd' _ hg, (hbayes n).mul_average]
  change r.visitSum (Function.update (b' n) i β) i g (fun _ => 1) * _ =
    r.visitSum (Function.update (b' n) i β) i g F
  rw [hc, hc, mul_assoc, h₁]

/-- With perfect recall and consistent beliefs, let no player gain by changing one move at one
information set. Then no player can gain with a new strategy in any subgame. -/
theorem IsConsistent.isBehavioralSubgamePerfect (hμ : IsConsistent b μ)
    (hrecall : ∀ i, G.PerfectRecall i) (hchance : G.tree.HasFullChance)
    (h : IsOneShotRational b μ) : G.tree.IsBehavioralSubgamePerfect b := by
  intro r p hp i β
  let := Fintype.ofFinite (G.info.label i)
  rw [← sub_nonpos, GameTree.behavioralPayoff_update_sub]
  refine Finset.sum_nonpos fun k _ => ?_
  rw [hμ.visitSum_update_subgame (hrecall i) hchance hp]
  refine mul_nonpos_of_nonneg_of_nonpos (GameTree.visitSum_nonneg (fun _ => zero_le_one) _) ?_
  rw [BeliefSystem.average, iConvexComb_sub]
  exact sub_nonpos.2 (h i k β)

/-- **Sequential equilibria are subgame perfect.** This needs perfect recall, but not perfect
information. -/
theorem IsSequentialEquilibrium.isBehavioralSubgamePerfect (h : IsSequentialEquilibrium b μ)
    (hrecall : ∀ i, G.PerfectRecall i) (hchance : G.tree.HasFullChance) :
    G.tree.IsBehavioralSubgamePerfect b :=
  h.1.isBehavioralSubgamePerfect hrecall hchance
    ((h.1.isSequentiallyRational_iff hrecall hchance).1 h.2)

/-- With perfect recall, the perfect equilibria of the agent form are subgame perfect.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.33, for perfect
equilibria that are defined with perturbed extensive games. -/
theorem isBehavioralSubgamePerfect_of_isPerfectEquilibrium [Finite N]
    [Fintype (Σ i, G.info.label i)] [DecidableEq (Σ i, G.info.label i)]
    (hrecall : ∀ i, G.PerfectRecall i) (hchance : G.tree.HasFullChance)
    {σ : G.agentForm.mixedExtension.Profile} (hσ : G.agentForm.IsPerfectEquilibrium σ) :
    G.tree.IsBehavioralSubgamePerfect (G.ofAgentForm σ) :=
  let ⟨_, h⟩ := exists_isSequentialEquilibrium_of_isPerfectEquilibrium hrecall hchance hσ
  h.isBehavioralSubgamePerfect hrecall hchance

/-- **Subgame-perfect equilibria exist.** With finitely many players and perfect recall, there is a
profile of behavioral strategies that is a Nash equilibrium in every subgame.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.37. -/
theorem exists_isBehavioralSubgamePerfect [Finite N] (hrecall : ∀ i, G.PerfectRecall i)
    (hchance : G.tree.HasFullChance) :
    ∃ b : G.BehavioralProfile, G.tree.IsBehavioralSubgamePerfect b :=
  let ⟨b, _, h⟩ := exists_isSequentialEquilibrium hrecall hchance
  ⟨b, h.isBehavioralSubgamePerfect hrecall hchance⟩

end ExtensiveGame

end

end GameTheoryLib
