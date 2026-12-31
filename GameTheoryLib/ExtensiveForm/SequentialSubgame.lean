module

public import GameTheoryLib.ExtensiveForm.AgentForm
public import GameTheoryLib.ExtensiveForm.BackwardInduction

import GameTheoryLib.MathlibExtras.Mixture
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Sequences

/-!
# Sequential equilibria, subgames and Nash equilibria

In two cases, a sequential equilibrium is nothing new.

* With perfect information, every information set has only one node. So there is only one belief,
  and it is always consistent. A profile is part of a sequential equilibrium if and only if it is
  subgame perfect. By backward induction, there is such an equilibrium in pure strategies.
* If play reaches every information set with a positive probability, then the beliefs are the
  conditional probabilities. With perfect recall, a Nash equilibrium with these beliefs is a
  sequential equilibrium.
-/

open Convexity Filter
open scoped Topology

namespace GameTheoryLib

@[expose] public section

open MathlibExtras

universe u v w

variable {N : Type u}

namespace GameTree

variable {I : InformationSets.{u, v, w} N} {t r : GameTree I} {i : N} {h : I.label i}

/-- Follow one path after another. -/
def Path.trans {q : GameTree I} : {t r : GameTree I} → Path t r → Path r q → Path t q
  | _, _, .root, p => p
  | _, _, .chance (finite := _) c p', p => .chance c (p'.trans p)
  | _, _, .decision a p', p => .decision a (p'.trans p)

/-- There is a path to every node of an information set. -/
theorem nonempty_path_subtree (t : GameTree I) (x : t.Node i h) :
    Nonempty (Path t (t.subtree x)) := by
  induction t with
  | terminal => exact x.elim
  | chance p next ih => exact ⟨.chance x.1 (ih _ x.2).some⟩
  | decision j k next ih =>
    rcases x with _ | x
    · exact ⟨.root⟩
    · exact ⟨.decision x.1 (ih _ x.2).some⟩

/-- An information set occurs in a tree if and only if it has a node there. -/
theorem nonempty_node_iff (t : GameTree I) : Nonempty (t.Node i h) ↔ t.Occurs ⟨i, h⟩ := by
  induction t with
  | terminal => exact ⟨fun ⟨x⟩ => x.elim, False.elim⟩
  | chance p next ih =>
    exact ⟨fun ⟨x⟩ => ⟨x.1, (ih _).1 ⟨x.2⟩⟩, fun ⟨c, hc⟩ => ((ih c).2 hc).map fun x => ⟨c, x⟩⟩
  | decision j k next ih =>
    constructor
    · rintro ⟨x | x⟩
      · exact Or.inl x.2.symm
      · exact Or.inr ⟨x.1, (ih _).1 ⟨x.2⟩⟩
    · rintro (hk | ⟨a, ha⟩)
      · exact ⟨Sum.inl ⟨PUnit.unit, hk.symm⟩⟩
      · exact ((ih a).2 ha).map fun x => Sum.inr ⟨a, x⟩

/-- A path to a decision leads to a node of its information set. -/
theorem Path.exists_subtree_eq (p : Path t r) {next : I.action i h → GameTree I}
    (hr : r = .decision i h next) : ∃ x : t.Node i h, t.subtree x = r := by
  induction p with
  | root =>
    subst hr
    exact ⟨Sum.inl ⟨PUnit.unit, rfl⟩, rfl⟩
  | chance b _ ih =>
    obtain ⟨x, hx⟩ := ih hr
    exact ⟨⟨b, x⟩, hx⟩
  | decision a _ ih =>
    obtain ⟨x, hx⟩ := ih hr
    exact ⟨Sum.inr ⟨a, x⟩, hx⟩

/-- With perfect information, every information set has at most one node. -/
theorem PerfectInformation.subsingleton_node (ht : t.PerfectInformation) :
    Subsingleton (t.Node i h) := by
  induction t with
  | terminal => exact inferInstanceAs (Subsingleton PEmpty)
  | chance p next ih =>
    refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ => ?_⟩
    obtain rfl : b = a :=
      ht.1 a ((next a).nonempty_node_iff.1 ⟨x⟩) ((next b).nonempty_node_iff.1 ⟨y⟩)
    have := ih b (ht.2 b)
    rw [Subsingleton.elim x y]
  | decision j k next ih =>
    refine ⟨?_⟩
    rintro (⟨x, hx⟩ | ⟨a, x⟩) (⟨y, hy⟩ | ⟨b, y⟩)
    · rfl
    · exact absurd (hx.symm ▸ (next b).nonempty_node_iff.1 ⟨y⟩) (ht.2 b).1
    · exact absurd (hy.symm ▸ (next a).nonempty_node_iff.1 ⟨x⟩) (ht.2 a).1
    · obtain rfl : b = a :=
        ht.1 a ((next a).nonempty_node_iff.1 ⟨x⟩) ((next b).nonempty_node_iff.1 ⟨y⟩)
      have := ih b (ht.2 b).2
      rw [Subsingleton.elim x y]

/-- For pure plans, the payoff in behavioral strategies is the usual one. -/
theorem behavioralPayoff_toBehavioral (s : I.Profile) (t : GameTree I) (i : N) :
    t.behavioralPayoff (fun i => I.toBehavioral (s i)) i = t.expectedPayoff s i := by
  rw [behavioralPayoff_eq, behavioralOutcome_toBehavioral, expectedPayoff_eq]

/-- The probability to reach a node depends continuously on the profile. -/
theorem continuous_reachProb (t : GameTree I) (x : t.Node i h) :
    Continuous fun b : I.BehavioralProfile => t.reachProb b x := by
  induction t with
  | terminal => exact x.elim
  | chance p next ih => exact continuous_const.mul (ih _ x.2)
  | decision j k next ih =>
    rcases x with x | x
    · exact continuous_const
    · refine Continuous.mul ?_ (ih _ x.2)
      exact (StdSimplex.continuous_weights_apply (R := ℝ) x.1).comp
        ((continuous_apply k).comp (continuous_apply j))

variable [DecidableEq N]

/-- In every subgame, no player can gain with another behavioral strategy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 7.2, for behavioral
strategies. -/
def IsBehavioralSubgamePerfect (t : GameTree I) (b : I.BehavioralProfile) : Prop :=
  ∀ ⦃r⦄ (p : Path t r), p.IsSubgame → ∀ i (β : I.BehavioralStrategy i),
    r.behavioralPayoff (Function.update b i β) i ≤ r.behavioralPayoff b i

private theorem toBehavioral_update (s : I.Profile) (i : N) (d : I.Strategy i) :
    (fun j => I.toBehavioral (Function.update s i d j)) =
      Function.update (fun j => I.toBehavioral (s j)) i (I.toBehavioral d) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

/-- With perfect information, it is enough to compare a pure profile with other pure plans. -/
theorem PerfectInformation.isBehavioralSubgamePerfect_iff (ht : t.PerfectInformation)
    {s : I.Profile} :
    t.IsBehavioralSubgamePerfect (fun i => I.toBehavioral (s i)) ↔ t.IsSubgamePerfect s := by
  classical
  constructor
  · intro h r p hp i d
    have := h p hp i (I.toBehavioral d)
    rwa [← toBehavioral_update, behavioralPayoff_toBehavioral, behavioralPayoff_toBehavioral]
      at this
  · intro h r p hp i β
    replace h : r.IsSubgamePerfect s := fun q p' _ => h (p.trans p') (ht.isSubgame _)
    replace ht := ht.subtree p
    rw [behavioralPayoff_toBehavioral]
    clear hp p
    induction r with
    | terminal => exact le_rfl
    | chance l next ih =>
      exact iConvexComb_mono fun c _ => ih c (fun _ p _ => h (.chance c p) (ht.isSubgame _))
        (ht.2 c)
    | decision j k next ih =>
      have ih' (a : I.action j k) := ih a
        (fun _ p _ => h (.decision a p) (ht.isSubgame _)) (ht.2 a).2
      by_cases hj : j = i
      · subst hj
        have hle (a : I.action j k) :
            (next a).expectedPayoff s j ≤ (decision j k next).expectedPayoff s j := by
          have := h .root trivial j (Function.update (s j) k a)
          refine le_of_eq_of_le ?_ this
          simp only [expectedPayoff, Function.update_self]
          refine (next a).expectedPayoff_congr (fun i' k' hk => ?_) j
          by_cases hi : i' = j
          · subst hi
            have hk' : k' ≠ k := fun h => (ht.2 a).1 (h ▸ hk)
            rw [Function.update_self, Function.update_of_ne hk']
          · rw [Function.update_of_ne hi]
        exact (iConvexComb_mono (g := fun _ => (decision j k next).expectedPayoff s j)
          fun a _ => (ih' a).trans (hle a)).trans_eq (iConvexComb_const _ _)
      · have h₁ : Function.update (fun i => I.toBehavioral (s i)) i β j k = .single (s j k) := by
          rw [Function.update_of_ne hj]
          rfl
        rw [behavioralPayoff, h₁, iConvexComb_single]
        exact ih' _

end GameTree

namespace ExtensiveGame

variable {G : ExtensiveGame N} {b : G.BehavioralProfile} {μ : G.BeliefSystem}

/-- Every behavioral profile is a limit of profiles that use all actions. -/
private theorem exists_tendsto_pos (b : G.BehavioralProfile) : ∃ β : ℕ → G.BehavioralProfile,
    (∀ n i h a, 0 < (β n i h).weights a) ∧ Tendsto β atTop (𝓝 b) := by
  have hpos (i : N) (h : G.info.label i) :
      ∃ p : StdSimplex ℝ (G.info.action i h), ∀ a, 0 < p.weights a := by
    let := Fintype.ofFinite (G.info.action i h)
    have hcard : (0 : ℝ) < Fintype.card (G.info.action i h) := Nat.cast_pos.2 Fintype.card_pos
    refine ⟨⟨Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card (G.info.action i h) : ℝ)⁻¹,
      fun _ => (inv_pos.2 hcard).le, ?_⟩, fun _ => inv_pos.2 hcard⟩
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [hcard.ne']
  choose p hp using hpos
  have hmem (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
  refine ⟨fun n i h => mix (b i h) (p i h) (1 / ((n : ℝ) + 1)), fun n i h a => ?_, ?_⟩
  · rw [weights_mix _ _ (hmem n)]
    have h₁ := mul_nonneg (sub_nonneg.2 (hmem n).2) ((b i h).weights_nonneg a)
    have h₂ : 0 < 1 / ((n : ℝ) + 1) * (p i h).weights a := mul_pos (by positivity) (hp i h a)
    linarith
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun h => ?_
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).tendsto_nhds_iff]
    refine tendsto_pi_nhds.2 fun a => ?_
    have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h₀).mul_const ((b i h).weights a) |>.add
      (h₀.mul_const ((p i h).weights a))
    rw [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this.congr fun n => (weights_mix _ _ (hmem n) a).symm

/-! ### Perfect information -/

/-- With perfect information, all beliefs are consistent. There is only one node to believe in. -/
theorem PerfectInformation.isConsistent (hG : G.PerfectInformation) (b : G.BehavioralProfile)
    (μ : G.BeliefSystem) : IsConsistent b μ := by
  obtain ⟨β, hβ, hlim⟩ := exists_tendsto_pos b
  refine ⟨β, fun _ => μ, hβ, fun n i h x => ?_, hlim, tendsto_const_nhds⟩
  have := hG.subsingleton_node (i := i) (h := h)
  let := Fintype.ofFinite (G.tree.Node i h)
  have hx : (Finset.univ : Finset (G.tree.Node i h)) = {x} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ x, fun y _ => Subsingleton.elim y x⟩
  have h₁ : (μ i h).weights x = 1 := by
    have := iConvexComb_const (μ i h) (1 : ℝ)
    rwa [iConvexComb_eq_univ_sum, hx, Finset.sum_singleton, mul_one] at this
  rw [G.tree.visitSum_eq_sum, hx, Finset.sum_singleton, h₁, mul_one, mul_one]

variable [DecidableEq N]

/-- **Subgame perfection is sequential rationality.** This holds for perfect information.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.46. -/
theorem PerfectInformation.isSequentiallyRational_iff (hG : G.PerfectInformation) :
    IsSequentiallyRational b μ ↔ G.tree.IsBehavioralSubgamePerfect b := by
  have hle {i : N} {h : G.info.label i} (x : G.tree.Node i h) (F : GameTree G.info → ℝ) :
      μ.average i h F = F (G.tree.subtree x) := by
    have := hG.subsingleton_node (i := i) (h := h)
    rw [BeliefSystem.average, show (fun y => F (G.tree.subtree y)) = fun _ => F (G.tree.subtree x)
      from funext fun y => by rw [Subsingleton.elim y x], iConvexComb_const]
  constructor
  · intro h r p hp i β
    induction r with
    | terminal => exact le_rfl
    | chance l next ih =>
      exact iConvexComb_mono fun c _ => ih c (p.trans (.chance c .root)) (hG.isSubgame _)
    | decision j k next ih =>
      by_cases hj : j = i
      · subst hj
        obtain ⟨x, hx⟩ := p.exists_subtree_eq rfl
        have := h j k β
        rwa [hle x, hle x, hx] at this
      · rw [GameTree.behavioralPayoff, GameTree.behavioralPayoff, Function.update_of_ne hj]
        exact iConvexComb_mono fun a _ => ih a (p.trans (.decision a .root)) (hG.isSubgame _)
  · intro h i k β
    obtain ⟨x⟩ := G.tree.nonempty_node_iff.2 (G.occurs i k)
    rw [hle x, hle x]
    obtain ⟨p⟩ := G.tree.nonempty_path_subtree x
    exact h p (hG.isSubgame p) i β

/-- **Sequential equilibria with perfect information.** They are the subgame-perfect equilibria,
with any beliefs. -/
theorem PerfectInformation.isSequentialEquilibrium_iff (hG : G.PerfectInformation) :
    IsSequentialEquilibrium b μ ↔ G.tree.IsBehavioralSubgamePerfect b :=
  (and_iff_right (hG.isConsistent b μ)).trans hG.isSequentiallyRational_iff

/-- With perfect information, a pure profile is part of a sequential equilibrium if and only if it
is subgame perfect. -/
theorem PerfectInformation.isSequentialEquilibrium_toBehavioral_iff (hG : G.PerfectInformation)
    {s : G.Profile} :
    IsSequentialEquilibrium (fun i => G.info.toBehavioral (s i)) μ ↔ G.IsSubgamePerfect s :=
  hG.isSequentialEquilibrium_iff.trans
    (GameTree.PerfectInformation.isBehavioralSubgamePerfect_iff hG)

/-! ### Nash equilibria that reach all information sets -/

omit [DecidableEq N] in
/-- If play reaches every information set, then the conditional probabilities are consistent
beliefs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Remark 7.50, for profiles that
use all actions. -/
theorem IsBayesian.isConsistent (hμ : IsBayesian b μ) (hchance : G.tree.HasFullChance) [Finite N]
    (hreach : ∀ i h, 0 < G.tree.visitSum b i h fun _ => 1) : IsConsistent b μ := by
  obtain ⟨β, hβ, hlim⟩ := exists_tendsto_pos b
  choose ν hν using fun n => exists_isBayesian (hβ n) hchance
  have (i : N) (h : G.info.label i) : FirstCountableTopology (StdSimplex ℝ (G.tree.Node i h)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).firstCountableTopology
  obtain ⟨μ', φ, hφ, hμ'⟩ := CompactSpace.tendsto_subseq ν
  have hlim' := hlim.comp hφ.tendsto_atTop
  suffices h : μ' = μ from ⟨_, _, fun n => hβ (φ n), fun n => hν (φ n), hlim', h ▸ hμ'⟩
  funext i h
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun x => mul_left_cancel₀ (hreach i h).ne' ?_)
  rw [hμ i h x]
  have h₁ := (((G.tree.continuous_visitSum (i := i) (h := h) fun _ => 1).tendsto b).comp hlim').mul
    (((StdSimplex.continuous_weights_apply (R := ℝ) x).tendsto (μ' i h)).comp
      (((continuous_apply h).comp (continuous_apply i)).tendsto μ' |>.comp hμ'))
  exact tendsto_nhds_unique (h₁.congr fun n => hν (φ n) i h x)
    (((G.tree.continuous_reachProb x).tendsto b).comp hlim')

/-- **Nash equilibria that reach all information sets are sequential.** This holds with perfect
recall and Bayesian beliefs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.55, for profiles that
use all actions. -/
theorem IsBehavioralNashEquilibrium.isSequentialEquilibrium [Finite N]
    (h : IsBehavioralNashEquilibrium b) (hμ : IsBayesian b μ) (hrecall : ∀ i, G.PerfectRecall i)
    (hchance : G.tree.HasFullChance) (hreach : ∀ i h, 0 < G.tree.visitSum b i h fun _ => 1) :
    IsSequentialEquilibrium b μ := by
  classical
  have hcons := hμ.isConsistent hchance hreach
  refine ⟨hcons, (hcons.isSequentiallyRational_iff hrecall hchance).2 fun i g β => ?_⟩
  have hi := (hrecall i).noAbsentMindedness
  have h₁ := h i (Function.update (b i) g (β g))
  rw [hμ.behavioralPayoff_update hi] at h₁
  have h₂ := nonpos_of_mul_nonpos_right (add_le_iff_nonpos_right _ |>.1 h₁) (hreach i g)
  refine le_of_eq_of_le (congrArg (μ i g).iConvexComb (funext fun x => ?_)) (sub_nonpos.1 h₂)
  obtain ⟨next, hx, -⟩ := GameTree.exists_subtree_eq hi x
  rw [hx]
  simp only [GameTree.oneShotPayoff, Function.update_self]

end ExtensiveGame

end

end GameTheoryLib
