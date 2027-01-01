module

public import GameTheoryLib.MathlibExtras.RelativeEntropy
public import GameTheoryLib.Repeated.IncompleteInformation.Reputation

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reputation with noisy signals

As before, a patient player with a secret type meets a new opponent at each date. But now the
opponents only see random signals of the actions, and some type may always play the same *mixed*
action `α`. If the normal type does the same, then the opponents learn to predict the signals. They
do not always learn the type.

Information theory measures how fast they learn. Under `α`, the logarithm of the probability of the
type that always plays `α` grows at each date by the relative entropy between the true law of the
signal and its forecast. This logarithm starts at `log μ` and is never positive. So the sum of all
relative entropies is at most `log (1 / μ)`, in expectation. Hence a patient normal type gets almost
as much as from `α` against opponents who predict the signals correctly
(`NoisyReputationGame.exists_forall_le_longPayoff`).

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §15.4, after Fudenberg and
Levine (1992). The book uses a theorem on martingales. The idea to use relative entropies instead is
from Gossner (2011).
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras

/-- A game between a patient player with a secret type and a sequence of opponents who only see
signals in `Y`. If the opponents also see earlier actions of other opponents, then these actions are
a part of the signal.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §15.4, canonical public
monitoring. -/
structure NoisyReputationGame (Ω U W Y : Type*) extends ReputationGame Ω U W where
  /-- The law of the signal if the patient player chooses `u` and the opponent chooses `w`. -/
  signal : U → W → StdSimplex ℝ Y

namespace NoisyReputationGame

variable {Ω U W Y : Type*} (G : NoisyReputationGame Ω U W Y)

/-- A strategy with values in `A` gives a mixed action for each history of signals. -/
abbrev Strategy (Y A : Type*) := (t : ℕ) → (Fin t → Y) → StdSimplex ℝ A

/-- The expected value of `f` if both players choose mixed actions. -/
@[expose] noncomputable def mean (f : U → W → ℝ) (α : StdSimplex ℝ U) (β : StdSimplex ℝ W) : ℝ :=
  α.iConvexComb fun u => β.iConvexComb (f u)

/-- The law of the signal if both players choose mixed actions. -/
@[expose] noncomputable def signalLaw (α : StdSimplex ℝ U) (β : StdSimplex ℝ W) : StdSimplex ℝ Y :=
  α.iConvexComb fun u => β.iConvexComb (G.signal u)

/-- The mixed action `β` is a best reply to `α`. -/
@[expose] def IsReply (α : StdSimplex ℝ U) (β : StdSimplex ℝ W) : Prop :=
  ∀ w, α.iConvexComb (G.shortPayoff · w) ≤ mean G.shortPayoff α β

/-- The probability of a history of signals, for a strategy of the patient player. -/
@[expose] noncomputable def likelihood (τ : Strategy Y W) (ρ : Strategy Y U) :
    {t : ℕ} → (Fin t → Y) → ℝ
  | 0, _ => 1
  | t + 1, h => likelihood τ ρ (Fin.init h) *
      (G.signalLaw (ρ t (Fin.init h)) (τ t (Fin.init h))).weights (h (Fin.last t))

/-- The probability of a history of signals, before the type is known. -/
@[expose] noncomputable def weight (σ : Ω → Strategy Y U) (τ : Strategy Y W) {t : ℕ}
    (h : Fin t → Y) : ℝ :=
  G.prior.iConvexComb fun ω => G.likelihood τ (σ ω) h

/-- The expected value of `f` at the next action of the patient player, times the weight of the
history. All types count with their likelihoods, as in Bayes' rule. -/
@[expose] noncomputable def forecast (σ : Ω → Strategy Y U) (τ : Strategy Y W) {t : ℕ}
    (h : Fin t → Y) (f : U → ℝ) : ℝ :=
  G.prior.iConvexComb fun ω => G.likelihood τ (σ ω) h * (σ ω t h).iConvexComb f

/-- The opponents only choose actions that are optimal for their beliefs. After histories with
probability zero, both sides of the inequality are zero.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 15.4.1. -/
@[expose] def IsShortOptimal (σ : Ω → Strategy Y U) (τ : Strategy Y W) : Prop :=
  ∀ (t : ℕ) (h : Fin t → Y), ∀ w, (τ t h).weights w ≠ 0 → ∀ w',
    G.forecast σ τ h (G.shortPayoff · w') ≤ G.forecast σ τ h (G.shortPayoff · w)

/-- The normalized discounted payoff of the normal type. At each date, we take the expected payoff
given the earlier signals. -/
@[expose] noncomputable def longPayoff [Finite Y] (δ : ℝ) (ρ : Strategy Y U) (τ : Strategy Y W) :
    ℝ :=
  Trajectory.expectedSum δ (fun t h => G.signalLaw (ρ t h) (τ t h))
    fun t h _ => (1 - δ) * mean G.payoff (ρ t h) (τ t h)

/-- A Nash equilibrium in which `ω₀` is the normal type. The other types play their given
strategies. All strategies only depend on the signals.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 15.4.1. -/
@[expose] def IsNashEquilibrium [Finite Y] (δ : ℝ) (ω₀ : Ω) (σ : Ω → Strategy Y U)
    (τ : Strategy Y W) : Prop :=
  G.IsShortOptimal σ τ ∧ ∀ ρ, G.longPayoff δ ρ τ ≤ G.longPayoff δ (σ ω₀) τ

/-- Play the mixed action `α` at each date. -/
@[expose] def always (α : StdSimplex ℝ U) : Strategy Y U := fun _ _ => α

/-! ### Beliefs -/

variable {σ : Ω → Strategy Y U} {τ : Strategy Y W} {t : ℕ}

private theorem likelihood_snoc (ρ : Strategy Y U) (h : Fin t → Y) (y : Y) :
    G.likelihood τ ρ (Fin.snoc h y : Fin (t + 1) → Y) =
      G.likelihood τ ρ h * (G.signalLaw (ρ t h) (τ t h)).weights y := by
  simp [likelihood]

private theorem likelihood_nonneg (ρ : Strategy Y U) :
    ∀ {t : ℕ} (h : Fin t → Y), 0 ≤ G.likelihood τ ρ h
  | 0, _ => zero_le_one
  | _ + 1, _ => mul_nonneg (likelihood_nonneg ρ _) ((G.signalLaw _ _).weights_nonneg _)

/-- The weight of a signal is a mean. -/
private theorem weights_signalLaw (α : StdSimplex ℝ U) (β : StdSimplex ℝ W) (y : Y) :
    (G.signalLaw α β).weights y = mean (fun u w => (G.signal u w).weights y) α β := by
  simp only [signalLaw, mean, weights_iConvexComb_apply]

/-- A single type gives a lower bound for an average over all types. -/
private theorem single_le (p : StdSimplex ℝ Ω) (ω : Ω) {f : Ω → ℝ} (hf : ∀ i, 0 ≤ f i) :
    p.weights ω * f ω ≤ p.iConvexComb f := by
  classical
  rw [← iConvexComb_ite p ω (f ω)]
  refine iConvexComb_mono fun i _ => ?_
  split_ifs with hi
  · rw [hi]
  · exact hf i

/-- The opponents predict a mixed action, and the next signal follows its law. -/
private theorem exists_forecast {h : Fin t → Y} :
    ∃ α : StdSimplex ℝ U, (∀ f, G.forecast σ τ h f = G.weight σ τ h * α.iConvexComb f) ∧
      ∀ y, G.weight σ τ (Fin.snoc h y : Fin (t + 1) → Y) =
        G.weight σ τ h * (G.signalLaw α (τ t h)).weights y := by
  obtain ⟨q, hq⟩ := exists_mul_iConvexComb_eq G.prior (L := fun ω => G.likelihood τ (σ ω) h)
    fun _ => G.likelihood_nonneg _ h
  have hf (f : U → ℝ) : G.forecast σ τ h f =
      G.weight σ τ h * (q.iConvexComb fun ω => σ ω t h).iConvexComb f := by
    rw [← iConvexComb_assoc]
    exact (hq _).symm
  refine ⟨q.iConvexComb fun ω => σ ω t h, hf, fun y => ?_⟩
  rw [weights_signalLaw, mean, ← hf, forecast, weight]
  refine iConvexComb_congr fun ω _ => ?_
  rw [likelihood_snoc, weights_signalLaw, mean]

/-- Opponents who are rational choose a best reply to the action that they predict. -/
private theorem isReply_of_forecast (hS : G.IsShortOptimal σ τ) {h : Fin t → Y}
    (hw : 0 < G.weight σ τ h) {α : StdSimplex ℝ U}
    (hα : ∀ f, G.forecast σ τ h f = G.weight σ τ h * α.iConvexComb f) : G.IsReply α (τ t h) := by
  intro w'
  have h₁ : mean G.shortPayoff α (τ t h) =
      (τ t h).iConvexComb fun w => α.iConvexComb (G.shortPayoff · w) := iConvexComb_comm _ _ _
  rw [h₁]
  refine le_of_eq_of_le (iConvexComb_const (τ t h) _).symm (iConvexComb_mono fun w hw' => ?_)
  have h₂ := hS t h w (Finsupp.mem_support_iff.1 hw') w'
  rw [hα, hα] at h₂
  exact le_of_mul_le_mul_left h₂ hw

/-! ### The payoff of the patient player -/

variable [Fintype Y]

/-- **The payoff of a reputation with noisy signals.** Let some type always play `α`, with the
probability `μ > 0`. Assume that `α` gives at least `v - C * d` against each best reply to another
mixed action, where `d` is the relative entropy between the two laws of the signal. If the opponents
are rational, then the normal type gets at least `v - C * (1 - δ) * log (1 / μ)` from playing `α` at
each date.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §15.4.2, with relative
entropies. -/
theorem le_longPayoff_always [Finite U] [Finite W] {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {ω : Ω}
    {α : StdSimplex ℝ U} (hω : σ ω = always α) (hp : 0 < G.prior.weights ω)
    (hS : G.IsShortOptimal σ τ) {v C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ α' β, G.IsReply α' β →
      (∀ y, 0 < (G.signalLaw α β).weights y → 0 < (G.signalLaw α' β).weights y) →
        v - C * relEntropy (G.signalLaw α β) (G.signalLaw α' β) ≤ mean G.payoff α β) :
    v - C * (1 - δ) * Real.log (1 / G.prior.weights ω) ≤ G.longPayoff δ (always α) τ := by
  classical
  obtain ⟨M, hM⟩ := (Set.finite_range fun a : U × W => |G.payoff a.1 a.2|).bddAbove
  have hM' (β : StdSimplex ℝ W) : |mean G.payoff α β| ≤ M := by
    have h₁ (u : U) (w : W) := abs_le.1 (hM ⟨(u, w), rfl⟩ : |G.payoff u w| ≤ M)
    rw [abs_le]
    constructor
    · refine le_of_eq_of_le (iConvexComb_const α _).symm (iConvexComb_mono fun u _ => ?_)
      exact le_of_eq_of_le (iConvexComb_const β _).symm (iConvexComb_mono fun w _ => (h₁ u w).1)
    · refine le_of_le_of_eq (iConvexComb_mono fun u _ => ?_) (iConvexComb_const α _)
      exact le_of_le_of_eq (iConvexComb_mono fun w _ => (h₁ u w).2) (iConvexComb_const β _)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM' (τ 0 Fin.elim0))
  have hδ₁ : 0 < 1 - δ := sub_pos.2 hδ'
  -- The probability of the type `ω` after a history, and what the patient player can expect then.
  let post {t : ℕ} (h : Fin t → Y) : ℝ :=
    G.prior.weights ω * G.likelihood τ (always α) h / G.weight σ τ h
  let V (t : ℕ) (h : Fin t → Y) : ℝ :=
    if 0 < post h then max (v + C * (1 - δ) * Real.log (post h)) (-M) else -M
  have hVpos {t : ℕ} {h : Fin t → Y} (h₀ : 0 < post h) :
      V t h = max (v + C * (1 - δ) * Real.log (post h)) (-M) := ite_eq_left h₀
  have hle {t : ℕ} (h : Fin t → Y) :
      G.prior.weights ω * G.likelihood τ (always α) h ≤ G.weight σ τ h := by
    rw [← hω]
    exact single_le G.prior ω (f := fun ω => G.likelihood τ (σ ω) h)
      fun _ => G.likelihood_nonneg _ h
  have hpost {t : ℕ} (h : Fin t → Y) : post h ≤ 1 :=
    div_le_one_of_le₀ (hle h) ((mul_nonneg hp.le (G.likelihood_nonneg _ h)).trans (hle h))
  have hVm (t : ℕ) (h : Fin t → Y) : -M ≤ V t h ∧ V t h ≤ max v (-M) := by
    simp only [V]
    split_ifs with h₀
    · refine ⟨le_max_right _ _, max_le_max_right _ ?_⟩
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC hδ₁.le)
        (Real.log_nonpos h₀.le (hpost h))
      linarith
    · exact ⟨le_rfl, le_max_right _ _⟩
  have hV₀ : v - C * (1 - δ) * Real.log (1 / G.prior.weights ω) ≤ V 0 Fin.elim0 := by
    have h₁ : G.weight σ τ (Fin.elim0 : Fin 0 → Y) = 1 := iConvexComb_const _ _
    have h₂ : post (Fin.elim0 : Fin 0 → Y) = G.prior.weights ω := by
      simp only [post, h₁, likelihood, mul_one, div_one]
    simp only [V, h₂, hp, ite_true]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw [one_div, Real.log_inv]
    ring
  refine hV₀.trans (Trajectory.le_expectedSum _ (W := V) (R := (1 - δ) * M)
    (B := max |-M| |max v (-M)|) hδ hδ' (fun t h _ => ?_)
    (fun t h => abs_le_max_abs_abs (hVm t h).1 (hVm t h).2) fun t h => ?_)
  · rw [abs_mul, abs_of_pos hδ₁]
    exact mul_le_mul_of_nonneg_left (hM' _) hδ₁.le
  simp only [always]
  set β := τ t h
  set π := G.signalLaw α β
  rw [iConvexComb_add, iConvexComb_const, iConvexComb_const_mul]
  have hx := (abs_le.1 (hM' β)).1
  have hlow : -M ≤ (1 - δ) * mean G.payoff α β +
      δ * π.iConvexComb fun y => V (t + 1) (Fin.snoc h y) := by
    have h₁ : -M ≤ π.iConvexComb fun y => V (t + 1) (Fin.snoc h y) :=
      le_of_eq_of_le (iConvexComb_const π _).symm (iConvexComb_mono fun _ _ => (hVm _ _).1)
    have h₂ := mul_le_mul_of_nonneg_left hx hδ₁.le
    have h₃ := mul_le_mul_of_nonneg_left h₁ hδ
    linarith
  by_cases h₀ : 0 < post h
  swap
  · exact (ite_eq_right h₀ : V t h = -M).trans_le hlow
  rw [hVpos h₀]
  refine max_le ?_ hlow
  have hL : 0 < G.likelihood τ (always α) h := by
    refine (G.likelihood_nonneg _ h).lt_of_ne' fun h₁ => h₀.ne' ?_
    simp [post, h₁]
  have hw : 0 < G.weight σ τ h := (mul_pos hp hL).trans_le (hle h)
  obtain ⟨α', hα, hsnoc⟩ := G.exists_forecast (σ := σ) (τ := τ) (h := h)
  have hR := G.isReply_of_forecast hS hw hα
  set π' := G.signalLaw α' β
  have hπ (y : Y) : post h * π.weights y ≤ π'.weights y := by
    have h₁ := hle (Fin.snoc h y : Fin (t + 1) → Y)
    rw [hsnoc, likelihood_snoc] at h₁
    simp only [post]
    rw [div_mul_eq_mul_div, div_le_iff₀ hw]
    simp only [always] at h₁
    linarith
  have hac (y : Y) (hy : 0 < π.weights y) : 0 < π'.weights y := (mul_pos h₀ hy).trans_le (hπ y)
  have hnext (y : Y) (hy : 0 < π.weights y) :
      post (Fin.snoc h y : Fin (t + 1) → Y) = post h * (π.weights y / π'.weights y) := by
    have h₁ := (hac y hy).ne'
    have h₂ := hw.ne'
    simp only [post, hsnoc, likelihood_snoc, always]
    change _ * (_ * π.weights y) / (_ * π'.weights y) = _
    field_simp
  -- The logarithm grows by the relative entropy, and it is never positive.
  have hsum (f : Y → ℝ) : π.iConvexComb f = ∑ y, π.weights y * f y := iConvexComb_eq_univ_sum _ _
  have hent : relEntropy π π' ≤ -Real.log (post h) := by
    rw [relEntropy, ← hsum]
    refine le_of_le_of_eq (iConvexComb_mono fun y hy => ?_) (iConvexComb_const π _)
    have hy := (π.weights_nonneg y).lt_of_ne' (Finsupp.mem_support_iff.1 hy)
    rw [← Real.log_inv]
    refine Real.log_le_log (div_pos hy (hac y hy)) ?_
    rw [div_le_iff₀ (hac y hy), ← div_eq_inv_mul, le_div_iff₀ h₀, mul_comm]
    exact hπ y
  have hgrow : v + C * (1 - δ) * (Real.log (post h) + relEntropy π π') ≤
      π.iConvexComb fun y => V (t + 1) (Fin.snoc h y) := by
    have h₁ : v + C * (1 - δ) * (Real.log (post h) + relEntropy π π') = π.iConvexComb fun y =>
        C * (1 - δ) * Real.log (π.weights y / π'.weights y) +
          (v + C * (1 - δ) * Real.log (post h)) := by
      rw [iConvexComb_add_const, iConvexComb_const_mul, hsum, relEntropy]
      ring
    rw [h₁]
    refine iConvexComb_mono fun y hy => ?_
    have hy := (π.weights_nonneg y).lt_of_ne' (Finsupp.mem_support_iff.1 hy)
    have hr := div_pos hy (hac y hy)
    have h₂ : 0 < post (Fin.snoc h y : Fin (t + 1) → Y) := by
      rw [hnext y hy]
      exact mul_pos h₀ hr
    rw [hVpos h₂, hnext y hy,
      Real.log_mul h₀.ne' hr.ne']
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    ring
  have hnow := mul_le_mul_of_nonneg_left (hv α' β hR hac) hδ₁.le
  have h₁ := mul_le_mul_of_nonneg_left hgrow hδ
  have h₂ := mul_le_mul_of_nonneg_left hent (mul_nonneg hC (mul_nonneg hδ₁.le hδ₁.le))
  simp only [β, π, π'] at *
  nlinarith

/-! ### Patient players -/

section Compactness

variable [Finite U] [Finite W]

private theorem slope_nonneg {B γ n : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ) (hn : 0 ≤ n) :
    0 ≤ B * (n * 4) / γ := by positivity

private theorem le_slope_mul {B γ n d : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ) (h : γ ≤ n * (4 * d)) :
    B ≤ B * (n * 4) / γ * d := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  have := mul_le_mul_of_nonneg_left h hB
  linarith

omit [Fintype Y] in
private theorem continuous_mean (f : U → W → ℝ) :
    Continuous fun a : StdSimplex ℝ U × StdSimplex ℝ W => mean f a.1 a.2 := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  simp only [mean, iConvexComb_eq_univ_sum]
  refine continuous_finsetSum _ fun u _ => ?_
  refine ((StdSimplex.continuous_weights_apply ℝ u).comp continuous_fst).mul ?_
  exact continuous_finsetSum _ fun w _ =>
    ((StdSimplex.continuous_weights_apply ℝ w).comp continuous_snd).mul continuous_const

omit [Fintype Y] in
private theorem continuous_signalLaw (y : Y) : Continuous
    fun a : StdSimplex ℝ U × StdSimplex ℝ W => (G.signalLaw a.1 a.2).weights y := by
  have h : (fun a : StdSimplex ℝ U × StdSimplex ℝ W => (G.signalLaw a.1 a.2).weights y) =
      fun a => mean (fun u w => (G.signal u w).weights y) a.1 a.2 :=
    funext fun a => G.weights_signalLaw a.1 a.2 y
  rw [h]
  exact continuous_mean _

/-- If `α` gives at least `v` whenever the opponents predict the signals correctly, then a wrong
forecast with the relative entropy `d` costs at most `ε + C * d`, for some constant `C`. -/
theorem exists_forall_sub_le (α : StdSimplex ℝ U) {v ε : ℝ} (hε : 0 < ε)
    (hv : ∀ α' β, G.IsReply α' β → G.signalLaw α' β = G.signalLaw α β → v ≤ mean G.payoff α β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α' β, G.IsReply α' β →
      (∀ y, 0 < (G.signalLaw α β).weights y → 0 < (G.signalLaw α' β).weights y) →
        v - ε - C * relEntropy (G.signalLaw α β) (G.signalLaw α' β) ≤ mean G.payoff α β := by
  have := Fintype.ofFinite U
  let A := StdSimplex ℝ U × StdSimplex ℝ W
  have hpair : Continuous fun a : A => ((α, a.2) : A) := continuous_const.prodMk continuous_snd
  have hpay : Continuous fun a : A => mean G.payoff α a.2 :=
    Continuous.comp (f := fun a : A => ((α, a.2) : A)) (continuous_mean G.payoff) hpair
  have hlaw (y : Y) : Continuous fun a : A => (G.signalLaw a.1 a.2).weights y :=
    G.continuous_signalLaw y
  have hlaw' (y : Y) : Continuous fun a : A => (G.signalLaw α a.2).weights y :=
    Continuous.comp (f := fun a : A => ((α, a.2) : A)) (hlaw y) hpair
  -- The distance between the two laws.
  let g (a : A) : ℝ :=
    ∑ y, ((G.signalLaw α a.2).weights y - (G.signalLaw a.1 a.2).weights y) ^ 2
  have hg : Continuous g :=
    continuous_finsetSum _ fun y _ => ((hlaw' y).sub (hlaw y)).pow 2
  let K : Set A := {a | G.IsReply a.1 a.2 ∧ mean G.payoff α a.2 ≤ v - ε}
  have hK : IsCompact K := by
    have hcl : IsClosed {a : A | mean G.payoff α a.2 ≤ v - ε} := isClosed_le hpay continuous_const
    suffices h : IsClosed {a : A | G.IsReply a.1 a.2} from (h.inter hcl).isCompact
    simp only [IsReply, Set.ofPred_forall]
    refine isClosed_iInter fun w => isClosed_le ?_ (continuous_mean _)
    simp only [iConvexComb_eq_univ_sum]
    exact continuous_finsetSum _ fun u _ =>
      ((StdSimplex.continuous_weights_apply ℝ u).comp continuous_fst).mul continuous_const
  have hg₀ (a : A) (ha : a ∈ K) : 0 < g a := by
    refine (Finset.sum_nonneg fun _ _ => sq_nonneg _).lt_of_ne' fun h₀ => ?_
    have h₁ : G.signalLaw a.1 a.2 = G.signalLaw α a.2 := by
      refine StdSimplex.weights_inj.1 (Finsupp.ext fun y => ?_)
      have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h₀ y
        (Finset.mem_univ y)
      exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)).symm
    linarith [hv a.1 a.2 ha.1 h₁, ha.2]
  have hrel (α' : StdSimplex ℝ U) (β : StdSimplex ℝ W)
      (hac : ∀ y, 0 < (G.signalLaw α β).weights y → 0 < (G.signalLaw α' β).weights y) :
      g (α', β) ≤ Fintype.card Y * (4 * relEntropy (G.signalLaw α β) (G.signalLaw α' β)) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun y _ => sq_weights_sub_le_relEntropy hac y
  rcases K.eq_empty_or_nonempty with hE | hE
  · refine ⟨0, le_rfl, fun α' β hR _ => ?_⟩
    have h₁ : (α', β) ∉ K := by simp [hE]
    have h₂ : ¬ mean G.payoff α β ≤ v - ε := fun h => h₁ ⟨hR, h⟩
    linarith
  · obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hE hg.continuousOn
    obtain ⟨b, hb, hmin'⟩ := hK.exists_isMinOn hE hpay.continuousOn
    have hB : 0 ≤ v - ε - mean G.payoff α b.2 := sub_nonneg.2 hb.2
    have hn : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
    refine ⟨_, slope_nonneg hB (hg₀ a ha) hn, fun α' β hR hac => ?_⟩
    have hd := relEntropy_nonneg hac
    by_cases h₁ : (α', β) ∈ K
    · have h₂ : g a ≤ g (α', β) := isMinOn_iff.1 hmin _ h₁
      have h₃ : mean G.payoff α b.2 ≤ mean G.payoff α β :=
        isMinOn_iff.1 hmin' (α', β) h₁
      have h₄ := le_slope_mul hB (hg₀ a ha) (h₂.trans (hrel α' β hac))
      linarith
    · have h₂ : ¬ mean G.payoff α β ≤ v - ε := fun h => h₁ ⟨hR, h⟩
      have h₃ := mul_nonneg (slope_nonneg hB (hg₀ a ha) hn) hd
      linarith

end Compactness

omit [Fintype Y] in
/-- **Reputation with noisy signals.** Let some type `ω` always play the mixed action `α`, with a
positive probability that can be very small. Assume that `α` gives at least `v` against each `β`
that is a best reply to some `α'` with the same law of the signal. If the normal type is patient
enough, then it gets at least `v - ε` in each Nash equilibrium.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Corollary 15.4.1. -/
theorem exists_forall_le_longPayoff [Finite U] [Finite W] [Finite Y] {ω : Ω}
    (hp : 0 < G.prior.weights ω) (α : StdSimplex ℝ U) {v ε : ℝ} (hε : 0 < ε)
    (hv : ∀ α' β, G.IsReply α' β → G.signalLaw α' β = G.signalLaw α β → v ≤ mean G.payoff α β) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∀ (ω₀ : Ω) (σ : Ω → Strategy Y U)
      (τ : Strategy Y W), σ ω = always α → G.IsNashEquilibrium δ ω₀ σ τ →
        v - ε ≤ G.longPayoff δ (σ ω₀) τ := by
  have := Fintype.ofFinite Y
  obtain ⟨C, hC, h⟩ := G.exists_forall_sub_le α (half_pos hε) hv
  set L := C * |Real.log (1 / G.prior.weights ω)|
  have hL : 0 ≤ L := mul_nonneg hC (abs_nonneg _)
  have hq : 0 < ε / 2 / (L + ε) ∧ ε / 2 / (L + ε) < 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  refine ⟨1 - ε / 2 / (L + ε), by linarith, by linarith, fun δ hδ hδ' ω₀ σ τ hω hE => ?_⟩
  have h₁ := (G.le_longPayoff_always (by linarith) hδ' hω hp hE.1 hC h).trans (hE.2 _)
  have h₂ : (1 - δ) * (L + ε) ≤ ε / 2 := by
    rw [← le_div_iff₀ (by positivity)]
    linarith
  have h₃ : C * (1 - δ) * Real.log (1 / G.prior.weights ω) ≤ (1 - δ) * L := by
    have h₄ := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (1 / G.prior.weights ω)))
      (mul_nonneg hC (sub_nonneg.2 hδ'.le))
    refine h₄.trans_eq ?_
    simp only [L]
    ring
  nlinarith

end NoisyReputationGame

end

end GameTheoryLib
