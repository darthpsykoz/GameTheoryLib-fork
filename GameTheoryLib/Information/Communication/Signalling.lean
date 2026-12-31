module

public import GameTheoryLib.Information.Experiments.Posterior

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Signalling games

A sender knows the own type and sends a signal. A receiver sees the signal and answers with an
action. Different from cheap talk, the signal itself can have a cost, and this cost can depend on
the type. So a signal can show the type, because other types do not want to send it.

There are often many equilibria, because the answers to unused signals are free. In a sequential
equilibrium, each answer has to be a best reply for some belief about the type. The intuitive
criterion also restricts these beliefs: an unused signal cannot come from a type that would lose
with every reasonable answer to it.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Experiment

/-- A signalling game with the types `T`, the signals `S` and the answers `A`. -/
structure SignallingGame (T S A : Type*) where
  /-- The payoff of the sender for the type, the signal and the answer. -/
  senderPayoff : T → S → A → ℝ
  /-- The payoff of the receiver for the type, the signal and the answer. -/
  receiverPayoff : T → S → A → ℝ

namespace SignallingGame

variable {T S A : Type*} (G : SignallingGame T S A) (μ : StdSimplex ℝ T)

/-- The rules `σ` of the sender and `ρ` of the receiver are a Nash equilibrium for the prior `μ` if
no player can increase the own expected payoff with another rule. -/
@[expose]
def IsNashEquilibrium (σ : Experiment T S) (ρ : Experiment S A) : Prop :=
  (∀ σ' : Experiment T S,
    (μ.iConvexComb fun t => (σ' t).iConvexComb fun s => (ρ s).iConvexComb (G.senderPayoff t s)) ≤
      μ.iConvexComb fun t => (σ t).iConvexComb fun s => (ρ s).iConvexComb (G.senderPayoff t s)) ∧
  ∀ ρ' : Experiment S A,
    (μ.iConvexComb fun t => (σ t).iConvexComb fun s =>
      (ρ' s).iConvexComb (G.receiverPayoff t s)) ≤
        μ.iConvexComb fun t => (σ t).iConvexComb fun s =>
          (ρ s).iConvexComb (G.receiverPayoff t s)

/-- Each type only sends signals that are best for this type. -/
@[expose]
def IsSenderRational (σ : Experiment T S) (ρ : Experiment S A) : Prop :=
  ∀ t, ∀ s ∈ (σ t).weights.support, ∀ s',
    (ρ s').iConvexComb (G.senderPayoff t s') ≤ (ρ s).iConvexComb (G.senderPayoff t s)

/-- The answers `α` to the signal `s` are best replies for the belief `β` about the type. -/
@[expose]
def IsBestReply (s : S) (β : StdSimplex ℝ T) (α : StdSimplex ℝ A) : Prop :=
  ∀ a ∈ α.weights.support, ∀ b,
    (β.iConvexComb fun t => G.receiverPayoff t s b) ≤ β.iConvexComb fun t => G.receiverPayoff t s a

/-- The rules `σ` and `ρ` with the beliefs `β` after each signal. The beliefs follow from Bayes'
rule after each used signal, and the answers are best replies after all signals.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), Proposition 3. For
finite games, this is a sequential equilibrium. -/
@[expose]
def IsSequentialEquilibrium (σ : Experiment T S) (ρ : Experiment S A) (β : S → StdSimplex ℝ T) :
    Prop :=
  G.IsSenderRational σ ρ ∧ (∀ s, G.IsBestReply s (β s) (ρ s)) ∧ IsPosterior μ σ β

/-- The expected payoff of type `t`. -/
@[expose]
noncomputable def typePayoff (σ : Experiment T S) (ρ : Experiment S A) (t : T) : ℝ :=
  (σ t).iConvexComb fun s => (ρ s).iConvexComb (G.senderPayoff t s)

/-- The answers to `s` that are best replies for some belief with only the types in `B`. -/
@[expose]
def replies (s : S) (B : Set T) : Set (StdSimplex ℝ A) :=
  {α | ∃ β : StdSimplex ℝ T, (∀ t ∈ β.weights.support, t ∈ B) ∧ G.IsBestReply s β α}

/-- The types that lose with the signal `s` for each answer that is a best reply for some
belief. -/
@[expose]
def losers (σ : Experiment T S) (ρ : Experiment S A) (s : S) : Set T :=
  {t | ∀ α ∈ G.replies s Set.univ, α.iConvexComb (G.senderPayoff t s) < G.typePayoff σ ρ t}

/-- **The intuitive criterion** of Cho and Kreps. The rules fail it if there are a signal `s` and a
type that does not always lose with `s`, such that this type gains with `s` whenever the receiver
excludes all types that always lose.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), p. 857. -/
@[expose]
def FailsIntuitiveCriterion (σ : Experiment T S) (ρ : Experiment S A) : Prop :=
  ∃ s, ∃ t ∉ G.losers σ ρ s, ∀ α ∈ G.replies s (G.losers σ ρ s)ᶜ,
    G.typePayoff σ ρ t < α.iConvexComb (G.senderPayoff t s)

/-- Higher types suffer less from higher signals: if a type likes a higher signal at least as much
as a lower one, then each higher type likes it strictly more. The answers are best replies for some
beliefs.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), p. 854. -/
@[expose]
def HasSingleCrossing [Preorder T] [Preorder S] : Prop :=
  ∀ ⦃t t' s s'⦄, t < t' → s' < s → ∀ α ∈ G.replies s Set.univ, ∀ α' ∈ G.replies s' Set.univ,
    α'.iConvexComb (G.senderPayoff t s') ≤ α.iConvexComb (G.senderPayoff t s) →
      α'.iConvexComb (G.senderPayoff t' s') < α.iConvexComb (G.senderPayoff t' s)

variable {G μ} {σ : Experiment T S} {ρ : Experiment S A} {β : S → StdSimplex ℝ T}

/-- A random rule is optimal on average if and only if it is optimal in each case that can occur. -/
private theorem rule_optimal_iff {I X : Type*} (p : StdSimplex ℝ I) (K : Experiment I X)
    (f : I → X → ℝ) :
    (∀ K' : Experiment I X, (p.iConvexComb fun i => (K' i).iConvexComb (f i)) ≤
      p.iConvexComb fun i => (K i).iConvexComb (f i)) ↔
        ∀ i ∈ p.weights.support, ∀ x ∈ (K i).weights.support, ∀ y, f i y ≤ f i x := by
  classical
  constructor
  · intro h i hi
    refine (iConvexComb_max_iff (K i) (f i)).1 fun q => ?_
    have := h (Function.update K i q)
    rw [← sub_nonpos, ← iConvexComb_sub, show (fun j =>
        (Function.update K i q j).iConvexComb (f j) - (K j).iConvexComb (f j)) =
          fun j => if j = i then q.iConvexComb (f i) - (K i).iConvexComb (f i) else 0 by
      funext j
      split_ifs with hj
      · subst hj
        rw [Function.update_self]
      · rw [Function.update_of_ne hj, sub_self], iConvexComb_ite] at this
    have hpos := (p.weights_nonneg i).lt_of_ne' (Finsupp.mem_support_iff.1 hi)
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right this hpos)
  · intro h K'
    exact iConvexComb_mono fun i hi => (iConvexComb_max_iff (K i) (f i)).2 (h i hi) (K' i)

/-- **Nash equilibria.** Let each type have a positive probability, and let the beliefs `β` follow
from Bayes' rule. The rules are a Nash equilibrium if and only if each type only sends best signals,
and each answer to a used signal is a best reply for the belief.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), Proposition 1. -/
theorem isNashEquilibrium_iff (hμ : ∀ t, μ.weights t ≠ 0) (hβ : IsPosterior μ σ β) :
    G.IsNashEquilibrium μ σ ρ ↔ G.IsSenderRational σ ρ ∧
      ∀ s ∈ (μ.iConvexComb σ).weights.support, G.IsBestReply s (β s) (ρ s) := by
  have hsender := rule_optimal_iff μ σ fun t s => (ρ s).iConvexComb (G.senderPayoff t s)
  have hreceiver := rule_optimal_iff (μ.iConvexComb σ) ρ
    fun s a => (β s).iConvexComb fun t => G.receiverPayoff t s a
  have hswap (ρ' : Experiment S A) :
      (μ.iConvexComb fun t => (σ t).iConvexComb fun s =>
        (ρ' s).iConvexComb (G.receiverPayoff t s)) =
      (μ.iConvexComb σ).iConvexComb fun s => (ρ' s).iConvexComb fun a =>
        (β s).iConvexComb fun t => G.receiverPayoff t s a := by
    rw [← hβ.iConvexComb_iConvexComb fun t s => (ρ' s).iConvexComb (G.receiverPayoff t s)]
    exact iConvexComb_congr fun s _ => iConvexComb_comm _ _ _
  simp only [IsNashEquilibrium, hswap]
  rw [hreceiver, hsender]
  exact and_congr_left fun _ =>
    ⟨fun h t => h t (Finsupp.mem_support_iff.2 (hμ t)), fun h t _ => h t⟩

/-- A sequential equilibrium is a Nash equilibrium. -/
theorem IsSequentialEquilibrium.isNashEquilibrium (h : G.IsSequentialEquilibrium μ σ ρ β)
    (hμ : ∀ t, μ.weights t ≠ 0) : G.IsNashEquilibrium μ σ ρ :=
  (isNashEquilibrium_iff hμ h.2.2).2 ⟨h.1, fun s _ => h.2.1 s⟩

/-- All signals that a type uses give its expected payoff. -/
theorem IsSenderRational.typePayoff_eq (h : G.IsSenderRational σ ρ) {t : T} {s : S}
    (hs : s ∈ (σ t).weights.support) :
    G.typePayoff σ ρ t = (ρ s).iConvexComb (G.senderPayoff t s) := by
  refine le_antisymm ?_ ?_
  · rw [← iConvexComb_const (σ t) ((ρ s).iConvexComb _)]
    exact iConvexComb_mono fun s' _ => h t s hs s'
  · rw [← iConvexComb_const (σ t) ((ρ s).iConvexComb _)]
    exact iConvexComb_mono fun s' hs' => h t s' hs' s

/-- No signal gives a type more than its expected payoff. -/
theorem IsSenderRational.le_typePayoff (h : G.IsSenderRational σ ρ) (t : T) (s : S) :
    (ρ s).iConvexComb (G.senderPayoff t s) ≤ G.typePayoff σ ρ t := by
  obtain ⟨s', hs'⟩ := (σ t).support_weights_nonempty
  exact (h t s' hs' s).trans_eq (h.typePayoff_eq hs').symm

/-- A signal of some type is a used signal. -/
theorem mem_support_iConvexComb (hμ : ∀ t, μ.weights t ≠ 0) {t : T} {s : S}
    (hs : s ∈ (σ t).weights.support) : s ∈ (μ.iConvexComb σ).weights.support := by
  classical
  rw [Finsupp.mem_support_iff, weights_iConvexComb_apply]
  refine ne_of_gt (lt_of_lt_of_le (mul_pos ((μ.weights_nonneg t).lt_of_ne' (hμ t))
    (((σ t).weights_nonneg s).lt_of_ne' (Finsupp.mem_support_iff.1 hs))) ?_)
  rw [← iConvexComb_ite]
  refine iConvexComb_mono fun t' _ => ?_
  split_ifs with h
  · rw [h]
  · exact (σ t').weights_nonneg s

/-- **Higher types send higher signals.** In a Nash equilibrium of a game with single crossing, no
signal of a higher type is lower than a signal of a lower type. Each type has a positive
probability.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), Proposition 2. -/
theorem IsNashEquilibrium.le_of_lt [Preorder T] [LinearOrder S] (h : G.IsNashEquilibrium μ σ ρ)
    (hμ : ∀ t, μ.weights t ≠ 0) (hG : G.HasSingleCrossing) {t t' : T} (htt : t < t')
    {s s' : S} (hs : s ∈ (σ t).weights.support) (hs' : s' ∈ (σ t').weights.support) : s ≤ s' := by
  obtain ⟨β, hβ⟩ := exists_isPosterior μ σ
  obtain ⟨hsender, hreply⟩ := (isNashEquilibrium_iff hμ hβ).1 h
  by_contra! hlt
  exact (hG htt hlt _ ⟨β s, fun _ _ => Set.mem_univ _, hreply s (mem_support_iConvexComb hμ hs)⟩ _
    ⟨β s', fun _ _ => Set.mem_univ _, hreply s' (mem_support_iConvexComb hμ hs')⟩
    (hsender t s hs s')).not_ge (hsender t' s' hs' s)

end SignallingGame

end

end GameTheoryLib
