module

public import GameTheoryLib.ExtensiveForm.Kuhn
public import GameTheoryLib.ExtensiveForm.Visits
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Sequential equilibria

A Nash equilibrium can contain empty threats, because it says nothing about the information sets
that are not reached. An assessment also contains beliefs: at every information set, the player has
a probability distribution over its nodes. In a sequential equilibrium, every player acts optimally
at every information set, given these beliefs. The beliefs have to be limits of the conditional
probabilities for behavioral strategies that use every action.

With perfect recall, it is enough to check that nobody can gain with a single move. Then a
sequential equilibrium is a Nash equilibrium.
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

/-- The nodes of the information set `h` of player `i`. -/
def Node (i : N) (h : I.label i) : GameTree I → Type w
  | .terminal _ => PEmpty
  | .chance (B := B) (finite := _) _ next => Σ c : B, (next c).Node i h
  | .decision j k next => {_x : PUnit.{w + 1} // (⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩} ⊕
      Σ a : I.action j k, (next a).Node i h

variable {i : N} {h : I.label i}

instance (t : GameTree I) : Finite (t.Node i h) := by
  induction t with
  | terminal => exact inferInstanceAs (Finite PEmpty)
  | chance p next ih => exact inferInstanceAs (Finite (Σ c, (next c).Node i h))
  | decision j k next ih =>
    exact inferInstanceAs (Finite ({_x : PUnit.{w + 1} // (⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩} ⊕
      Σ a, (next a).Node i h))

/-- The tree that starts at a node. -/
def subtree : (t : GameTree I) → t.Node i h → GameTree I
  | .terminal _, x => x.elim
  | .chance (finite := _) _ next, x => (next x.1).subtree x.2
  | .decision j k next, x => x.elim (fun _ => .decision j k next) fun x => (next x.1).subtree x.2

/-- The probability that play reaches a node. -/
noncomputable def reachProb (b : I.BehavioralProfile) : (t : GameTree I) → t.Node i h → ℝ
  | .terminal _, _ => 0
  | .chance (finite := _) p next, x => p.weights x.1 * (next x.1).reachProb b x.2
  | .decision j k next, x =>
      x.elim (fun _ => 1) fun x => (b j k).weights x.1 * (next x.1).reachProb b x.2

theorem reachProb_nonneg (b : I.BehavioralProfile) (t : GameTree I) (x : t.Node i h) :
    0 ≤ t.reachProb b x := by
  induction t with
  | terminal => exact x.elim
  | chance p next ih => exact mul_nonneg (StdSimplex.weights_nonneg _) (ih _ _)
  | decision j k next ih =>
    obtain x | x := x
    · exact zero_le_one
    · exact mul_nonneg (StdSimplex.weights_nonneg _) (ih _ _)

/-- Sums over the visits to an information set are sums over its nodes. -/
theorem visitSum_eq_sum (b : I.BehavioralProfile) (F : GameTree I → ℝ) (t : GameTree I)
    [Fintype (t.Node i h)] :
    t.visitSum b i h F = ∑ x : t.Node i h, t.reachProb b x * F (t.subtree x) := by
  rw [← finsum_eq_sum_of_fintype]
  induction t with
  | terminal => exact (finsum_of_isEmpty (α := PEmpty) _).symm
  | @chance B _ p next ih =>
    let := Fintype.ofFinite B
    let (c : B) := Fintype.ofFinite ((next c).Node i h)
    refine Eq.trans ?_ (finsum_eq_sum_of_fintype (α := Σ c, (next c).Node i h) _).symm
    rw [Fintype.sum_sigma, visitSum, iConvexComb_eq_univ_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  | decision j k next ih =>
    classical
    let := Fintype.ofFinite (I.action j k)
    let (a : I.action j k) := Fintype.ofFinite ((next a).Node i h)
    refine Eq.trans ?_ (finsum_eq_sum_of_fintype (α := {_x : PUnit.{w + 1} //
      (⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩} ⊕ Σ a, (next a).Node i h) _).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, visitSum, iConvexComb_eq_univ_sum]
    congr 1
    · split_ifs with hk
      · rw [Fintype.sum_eq_single ⟨PUnit.unit, hk⟩ fun x hx => absurd (Subsingleton.elim _ _) hx]
        exact (one_mul _).symm
      · have : IsEmpty {_x : PUnit.{w + 1} // (⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩} :=
          ⟨fun x => hk x.2⟩
        rw [Fintype.sum_empty]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih, finsum_eq_sum_of_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

/-- The tree at a node starts with a decision at the information set. Without absent-mindedness, the
information set does not occur again. -/
theorem exists_subtree_eq {t : GameTree I} (ht : t.NoAbsentMindedness i) (x : t.Node i h) :
    ∃ next, t.subtree x = .decision i h next ∧ ∀ a, ¬ (next a).Occurs ⟨i, h⟩ := by
  induction t with
  | terminal => exact x.elim
  | chance p next ih => exact ih _ (ht _) x.2
  | decision j k next ih =>
    obtain ⟨-, hk⟩ | x := x
    · cases hk
      exact ⟨next, rfl, fun a => (ht a).1 rfl⟩
    · exact ih _ (ht _).2 x.2

/-- Only the strategies at information sets that occur matter for the payoffs. -/
theorem behavioralPayoff_congr {b b' : I.BehavioralProfile} {t : GameTree I}
    (hb : ∀ j k, t.Occurs ⟨j, k⟩ → b j k = b' j k) (i : N) :
    t.behavioralPayoff b i = t.behavioralPayoff b' i := by
  induction t with
  | terminal => rfl
  | chance p next ih =>
    simp only [behavioralPayoff, fun c => ih c fun j k hk => hb j k ⟨c, hk⟩]
  | decision j k next ih =>
    simp only [behavioralPayoff, fun a => ih a fun j k hk => hb j k (Or.inr ⟨a, hk⟩),
      hb j k (Or.inl rfl)]

section Continuity

private theorem continuous_iConvexComb {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {p : X → StdSimplex ℝ ι} {f : X → ι → ℝ} (hp : Continuous p)
    (hf : ∀ i, Continuous fun x => f x i) : Continuous fun x => (p x).iConvexComb (f x) := by
  let := Fintype.ofFinite ι
  simp only [iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun i _ =>
    ((StdSimplex.continuous_weights_apply (R := ℝ) i).comp hp).mul (hf i)

private theorem continuous_eval (j : N) (k : I.label j) :
    Continuous fun b : I.BehavioralProfile => b j k :=
  (continuous_apply k).comp (continuous_apply j)

theorem continuous_behavioralPayoff (t : GameTree I) (i : N) :
    Continuous fun b : I.BehavioralProfile => t.behavioralPayoff b i := by
  induction t with
  | terminal => exact continuous_const
  | chance p next ih => exact continuous_iConvexComb continuous_const ih
  | decision j k next ih => exact continuous_iConvexComb (continuous_eval j k) ih

theorem continuous_oneShotPayoff (t : GameTree I) (i : N) :
    Continuous fun b : I.BehavioralProfile × I.BehavioralProfile =>
      t.oneShotPayoff b.1 b.2 i := by
  cases t with
  | terminal => exact continuous_const
  | chance p next => exact (continuous_behavioralPayoff _ i).comp continuous_snd
  | decision j k next =>
    exact continuous_iConvexComb ((continuous_eval j k).comp continuous_fst)
      fun a => (continuous_behavioralPayoff _ i).comp continuous_snd

theorem continuous_visitSum (F : GameTree I → ℝ) (t : GameTree I) :
    Continuous fun b : I.BehavioralProfile => t.visitSum b i h F := by
  induction t with
  | terminal => exact continuous_const
  | chance p next ih => exact continuous_iConvexComb continuous_const ih
  | decision j k next ih =>
    exact continuous_const.add (continuous_iConvexComb (continuous_eval j k) ih)

end Continuity

end GameTree

namespace ExtensiveGame

variable (G : ExtensiveGame N)

/-- A belief system gives a probability distribution over the nodes of every information set.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 7.39. -/
abbrev BeliefSystem := ∀ i h, StdSimplex ℝ (G.tree.Node i h)

variable {G}

/-- The average of `F` over the nodes of an information set. Here `F` is a function of the tree that
starts at the node. -/
noncomputable def BeliefSystem.average (μ : G.BeliefSystem) (i : N) (h : G.info.label i)
    (F : GameTree G.info → ℝ) : ℝ :=
  (μ i h).iConvexComb fun x => F (G.tree.subtree x)

/-- The beliefs are the conditional probabilities of the nodes, for all information sets that are
reached with a positive probability.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 7.41. -/
def IsBayesian (b : G.BehavioralProfile) (μ : G.BeliefSystem) : Prop :=
  ∀ i h x, (G.tree.visitSum b i h fun _ => 1) * (μ i h).weights x = G.tree.reachProb b x

/-- An assessment is **consistent** if it is a limit of assessments with Bayesian beliefs in which
the players use all actions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 7.49. -/
def IsConsistent (b : G.BehavioralProfile) (μ : G.BeliefSystem) : Prop :=
  ∃ (β : ℕ → G.BehavioralProfile) (ν : ℕ → G.BeliefSystem),
    (∀ n i h a, 0 < (β n i h).weights a) ∧ (∀ n, IsBayesian (β n) (ν n)) ∧
      Tendsto β atTop (𝓝 b) ∧ Tendsto ν atTop (𝓝 μ)

variable [DecidableEq N]

/-- A strategy profile is **sequentially rational** for given beliefs if no player can gain with a
new strategy from any information set on.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 7.43. -/
def IsSequentiallyRational (b : G.BehavioralProfile) (μ : G.BeliefSystem) : Prop :=
  ∀ i h (β : G.BehavioralStrategy i),
    (μ.average i h fun t => t.behavioralPayoff (Function.update b i β) i) ≤
      μ.average i h fun t => t.behavioralPayoff b i

/-- No player can gain by changing one move at one information set. -/
def IsOneShotRational (b : G.BehavioralProfile) (μ : G.BeliefSystem) : Prop :=
  ∀ i h (β : G.BehavioralStrategy i),
    (μ.average i h fun t => t.oneShotPayoff (Function.update b i β) b i) ≤
      μ.average i h fun t => t.behavioralPayoff b i

/-- A **sequential equilibrium** is a consistent and sequentially rational assessment.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 7.52. -/
def IsSequentialEquilibrium (b : G.BehavioralProfile) (μ : G.BeliefSystem) : Prop :=
  IsConsistent b μ ∧ IsSequentiallyRational b μ

/-- No player can gain with another behavioral strategy. -/
def IsBehavioralNashEquilibrium (b : G.BehavioralProfile) : Prop :=
  ∀ i (β : G.BehavioralStrategy i),
    G.tree.behavioralPayoff (Function.update b i β) i ≤ G.tree.behavioralPayoff b i

variable {b : G.BehavioralProfile} {μ : G.BeliefSystem} {i : N}

omit [DecidableEq N] in
/-- Bayesian beliefs turn sums over the visits into averages. -/
theorem IsBayesian.mul_average (hμ : IsBayesian b μ) (i : N) (h : G.info.label i)
    (F : GameTree G.info → ℝ) :
    (G.tree.visitSum b i h fun _ => 1) * μ.average i h F = G.tree.visitSum b i h F := by
  let := Fintype.ofFinite (G.tree.Node i h)
  rw [G.tree.visitSum_eq_sum b F, BeliefSystem.average, iConvexComb_eq_univ_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, hμ i h x]

omit [DecidableEq N] in
/-- Averages over convergent beliefs converge. -/
theorem tendsto_average {ν : ℕ → G.BeliefSystem} (hν : Tendsto ν atTop (𝓝 μ))
    {F : ℕ → GameTree G.info → ℝ} {F₀ : GameTree G.info → ℝ}
    (hF : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (F₀ t))) (h : G.info.label i) :
    Tendsto (fun n => (ν n).average i h (F n)) atTop (𝓝 (μ.average i h F₀)) := by
  let := Fintype.ofFinite (G.tree.Node i h)
  simp only [BeliefSystem.average, iConvexComb_eq_univ_sum]
  have hcont : Continuous fun μ : G.BeliefSystem => μ i h :=
    (continuous_apply h).comp (continuous_apply i)
  exact tendsto_finsetSum _ fun x _ => ((((StdSimplex.continuous_weights_apply (R := ℝ) x).comp
    hcont).tendsto μ).comp hν).mul (hF _)

/-- With consistent beliefs, let the player use a new strategy from the information set `h` on. If
play then reaches the information set `g`, then the belief at `g` is still right. -/
theorem IsConsistent.average_visitSum (hμ : IsConsistent b μ) (hi : G.PerfectRecall i)
    (hchance : G.tree.HasFullChance) (β : G.BehavioralStrategy i) (h g : G.info.label i)
    (F : GameTree G.info → ℝ) :
    μ.average i h (GameTree.visitSum (Function.update b i β) i g F) =
      μ.average i h (GameTree.visitSum (Function.update b i β) i g fun _ => 1) *
        μ.average i g F := by
  obtain ⟨b', ν, hpos, hbayes, hb', hν⟩ := hμ
  have hlim (F : GameTree G.info → ℝ) := tendsto_average hν (i := i) (h := h)
    (F := fun n => GameTree.visitSum (Function.update (b' n) i β) i g F)
    (fun t => ((t.continuous_visitSum F).comp
      (continuous_id.update i continuous_const)).tendsto b |>.comp hb')
  refine tendsto_nhds_unique (hlim F) (((hlim _).mul (tendsto_average hν (i := i) (h := g)
    (F := fun _ => F) fun t => tendsto_const_nhds)).congr fun n => ?_)
  obtain ⟨c, hc⟩ := hi.exists_visitSum_visitSum_update (hpos n i) β h g
  have hh := GameTree.visitSum_one_pos (hpos n) hchance (G.occurs i h)
  refine mul_left_cancel₀ hh.ne' ?_
  rw [← mul_assoc, (hbayes n).mul_average, (hbayes n).mul_average, hc, hc, mul_assoc,
    (hbayes n).mul_average]

/-- With consistent beliefs and a new strategy of the player, the belief at an information set is
still right if play reaches it. -/
theorem IsConsistent.visitSum_update (hμ : IsConsistent b μ) (hi : G.PerfectRecall i)
    (β : G.BehavioralStrategy i) (g : G.info.label i) (F : GameTree G.info → ℝ) :
    G.tree.visitSum (Function.update b i β) i g F =
      (G.tree.visitSum (Function.update b i β) i g fun _ => 1) * μ.average i g F := by
  obtain ⟨b', ν, hpos, hbayes, hb', hν⟩ := hμ
  have hlim (F : GameTree G.info → ℝ) := ((G.tree.continuous_visitSum (h := g) F).comp
    (continuous_id.update i continuous_const (f := id) (g := fun _ => β))).tendsto b |>.comp hb'
  refine tendsto_nhds_unique (hlim F) (((hlim _).mul (tendsto_average hν (i := i) (h := g)
    (F := fun _ => F) fun t => tendsto_const_nhds)).congr fun n => ?_)
  obtain ⟨c, hc⟩ := hi.exists_visitSum_update (hpos n i) β g
  change G.tree.visitSum (Function.update (b' n) i β) i g (fun _ => 1) * _ =
    G.tree.visitSum (Function.update (b' n) i β) i g F
  rw [hc, hc, mul_assoc, (hbayes n).mul_average]

/-- **One-shot deviations are enough.** With perfect recall and consistent beliefs, a profile is
sequentially rational if and only if nobody can gain by changing one move at one information
set. -/
theorem IsConsistent.isSequentiallyRational_iff (hμ : IsConsistent b μ)
    (hrecall : ∀ i, G.PerfectRecall i) (hchance : G.tree.HasFullChance) :
    IsSequentiallyRational b μ ↔ IsOneShotRational b μ := by
  classical
  constructor
  · intro h i g β
    refine le_of_eq_of_le ?_ (h i g (Function.update (b i) g (β g)))
    refine congrArg (μ i g).iConvexComb (funext fun x => ?_)
    obtain ⟨next, hx, hocc⟩ := GameTree.exists_subtree_eq (hrecall i).noAbsentMindedness x
    rw [hx]
    simp only [GameTree.oneShotPayoff, GameTree.behavioralPayoff, Function.update_self]
    refine congrArg (β g).iConvexComb (funext fun a => GameTree.behavioralPayoff_congr ?_ i)
    intro j k hk
    by_cases hj : j = i
    · subst hj
      have hkg : k ≠ g := fun hkg => hocc a (hkg ▸ hk)
      rw [Function.update_self, Function.update_of_ne hkg]
    · rw [Function.update_of_ne hj]
  · intro h i g β
    let := Fintype.ofFinite (G.info.label i)
    rw [← sub_nonpos, BeliefSystem.average, BeliefSystem.average, ← iConvexComb_sub]
    simp only [GameTree.behavioralPayoff_update_sub, iConvexComb_finsetSum]
    refine Finset.sum_nonpos fun k _ => ?_
    refine (hμ.average_visitSum (hrecall i) hchance β g k _).trans_le ?_
    refine mul_nonpos_of_nonneg_of_nonpos ?_ ?_
    · exact (iConvexComb_const (μ i g) 0).symm.trans_le (iConvexComb_mono fun x _ =>
        GameTree.visitSum_nonneg (fun _ => zero_le_one) _)
    · rw [BeliefSystem.average, iConvexComb_sub]
      exact sub_nonpos.2 (h i k β)

/-- What a player gains by changing the mixed action at one information set. The gain is the
probability to reach it times the average gain for Bayesian beliefs. -/
theorem IsBayesian.behavioralPayoff_update [DecidableEq (G.info.label i)] (hμ : IsBayesian b μ)
    (hi : G.tree.NoAbsentMindedness i) (h : G.info.label i)
    (p : MixedStrategy (G.info.action i h)) :
    G.tree.behavioralPayoff (Function.update b i (Function.update (b i) h p)) i =
      G.tree.behavioralPayoff b i + (G.tree.visitSum b i h fun _ => 1) *
        (μ.average i h (fun t => t.oneShotPayoff
          (Function.update b i (Function.update (b i) h p)) b i) -
        μ.average i h fun t => t.behavioralPayoff b i) := by
  let := Fintype.ofFinite (G.info.label i)
  rw [← sub_eq_iff_eq_add', mul_sub, hμ.mul_average, hμ.mul_average, ← GameTree.visitSum_sub,
    ← GameTree.visitSum_update_self hi b p, GameTree.behavioralPayoff_update_sub]
  refine Finset.sum_eq_single h (fun g _ hg => ?_) fun h' => absurd (Finset.mem_univ h) h'
  rw [GameTree.visitSum_congr (F' := fun _ => 0 * 0) fun next => ?_, GameTree.visitSum_const_mul,
    zero_mul]
  simp only [GameTree.oneShotPayoff, GameTree.behavioralPayoff, Function.update_self,
    Function.update_of_ne hg, sub_self, zero_mul]

/-- With perfect recall, a consistent assessment in which nobody can gain with one move is a Nash
equilibrium. -/
theorem IsConsistent.isBehavioralNashEquilibrium (hμ : IsConsistent b μ)
    (hrecall : ∀ i, G.PerfectRecall i) (h : IsOneShotRational b μ) :
    IsBehavioralNashEquilibrium b := by
  intro i β
  let := Fintype.ofFinite (G.info.label i)
  rw [← sub_nonpos, GameTree.behavioralPayoff_update_sub]
  refine Finset.sum_nonpos fun k _ => ?_
  rw [hμ.visitSum_update (hrecall i)]
  refine mul_nonpos_of_nonneg_of_nonpos (GameTree.visitSum_nonneg (fun _ => zero_le_one) _) ?_
  rw [BeliefSystem.average, iConvexComb_sub]
  exact sub_nonpos.2 (h i k β)

/-- With perfect recall, a sequential equilibrium is a Nash equilibrium in behavioral strategies.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.54. -/
theorem IsSequentialEquilibrium.isBehavioralNashEquilibrium (h : IsSequentialEquilibrium b μ)
    (hrecall : ∀ i, G.PerfectRecall i) (hchance : G.tree.HasFullChance) :
    IsBehavioralNashEquilibrium b :=
  h.1.isBehavioralNashEquilibrium hrecall ((h.1.isSequentiallyRational_iff hrecall hchance).1 h.2)

/-- With perfect recall, a Nash equilibrium in behavioral strategies is a Nash equilibrium in mixed
strategies. -/
theorem IsBehavioralNashEquilibrium.isMixedNashEquilibrium [Fintype N]
    (h : IsBehavioralNashEquilibrium b) (hrecall : ∀ i, G.PerfectRecall i) :
    G.IsMixedNashEquilibrium fun i => G.info.mixedOfBehavioral (b i) := by
  intro i p
  have hb (j : N) := GameTree.realizationEquivalent_mixedOfBehavioral
    (hrecall j).noAbsentMindedness (b j)
  rw [← G.behavioralOutcome_eq_mixedOutcome hb,
    ← G.behavioralOutcome_eq_mixedOutcome
      (b := Function.update b i (G.tree.conditionalBehavioral p)),
    ← GameTree.behavioralPayoff_eq, ← GameTree.behavioralPayoff_eq]
  · exact h i _
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      exact (hrecall j).realizationEquivalent_conditionalBehavioral p
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact hb j

end ExtensiveGame

end

end GameTheoryLib
