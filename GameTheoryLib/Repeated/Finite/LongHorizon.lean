module

public import GameTheoryLib.Repeated.Finite.AlmostPerfect
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.Repeated.Discounted.OneShot
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An infinite game as a limit of long games

Payoffs are discounted. A subgame-perfect equilibrium of the infinite game is almost perfect if the
game stops after many rounds (`IsSubgamePerfect.isExAntePerfect`). Conversely, each limit of almost
perfect profiles for longer and longer games, with smaller and smaller errors, is subgame perfect in
the infinite game. Together this is a theorem of Fudenberg and Levine
(`isSubgamePerfect_iff_exists_tendsto`).

Profiles converge if, after each history, the prescribed action is eventually the right one. If all
players have finitely many actions, then this is the usual pointwise convergence.
-/

namespace GameTheoryLib.RepeatedGame

public section

open Filter Topology MathlibExtras

variable {N : Type*} {G : RepeatedGame N} {δ ε M : ℝ} {T : ℕ} {σ : G.Profile}

/-- The payoff of the first `n` rounds is almost the payoff of the infinite game. -/
theorem abs_horizonSum_sub_payoffAt_le (h₀ : 0 ≤ δ) (h₁ : δ < 1) {i : N}
    (hM : ∀ a, |G.stage.payoff a i| ≤ M) (n : ℕ) (σ : G.Profile) :
    |(1 - δ) * G.horizonSum δ n σ i - G.payoffAt δ σ i| ≤ δ ^ n * M := by
  induction n generalizing σ with
  | zero => simpa [horizonSum] using G.abs_payoffAt_le h₀ h₁ hM σ
  | succ n ih =>
    rw [horizonSum_succ, G.payoffAt_eq h₀ h₁ ⟨M, hM⟩]
    have := mul_le_mul_of_nonneg_left (ih (G.after σ (G.outcome σ 0))) h₀
    rw [← abs_of_nonneg h₀, ← abs_mul, abs_of_nonneg h₀] at this
    rw [pow_succ', mul_assoc]
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    ring

/-- The outcome in a round depends only on finitely many prescribed actions. -/
private theorem eventually_outcome_eq [Finite N] {ρ : ℕ → G.Profile}
    (hρ : ∀ i t h, ∀ᶠ n in atTop, ρ n i t h = σ i t h) (t : ℕ) :
    ∀ᶠ n in atTop, ∀ s < t, G.outcome (ρ n) s = G.outcome σ s := by
  have key (t : ℕ) : ∀ᶠ n in atTop, G.playHistory (ρ n) t = G.playHistory σ t := by
    induction t with
    | zero => exact .of_forall fun n => rfl
    | succ t ih =>
      filter_upwards [ih, eventually_all.2 fun i => hρ i t (G.playHistory σ t)] with n h₁ h₂
      rw [playHistory_succ, playHistory_succ, outcome, outcome, h₁]
      exact congrArg _ (funext h₂)
  filter_upwards [key t] with n hn s hs
  have h₁ := congrFun hn ⟨s, hs⟩
  have h₂ (τ : G.Profile) : G.playHistory τ t ⟨s, hs⟩ = G.outcome τ s := by
    clear h₁ hn key
    induction t with
    | zero => omega
    | succ t ih =>
      rw [playHistory_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
      · exact (Fin.snoc_castSucc (α := fun _ => G.stage.Profile) _ _ ⟨s, h⟩).trans (ih h)
      · exact Fin.snoc_last (α := fun _ => G.stage.Profile) _ _
  rwa [h₂, h₂] at h₁

/-- The payoff in the infinite game is continuous in the profile. -/
theorem tendsto_payoffAt [Finite N] (h₀ : 0 ≤ δ) (h₁ : δ < 1) {i : N} (hb : G.BoundedPayoff i)
    {ρ : ℕ → G.Profile} (hρ : ∀ i t h, ∀ᶠ n in atTop, ρ n i t h = σ i t h) :
    Tendsto (fun n => G.payoffAt δ (ρ n) i) atTop (𝓝 (G.payoffAt δ σ i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hT⟩ := G.continuousAtInfinity h₀ h₁ hb hε
  filter_upwards [eventually_outcome_eq hρ T] with n hn
  exact hT _ _ hn

variable [DecidableEq N]

/-- **A long game is almost an infinite game.** A subgame-perfect equilibrium of the infinite game
is almost perfect if the game stops after `T` rounds. The error tends to zero for large `T`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.5.1. -/
theorem IsSubgamePerfect.isExAntePerfect (hM : ∀ i a, |G.stage.payoff a i| ≤ M)
    (hσ : G.IsSubgamePerfect σ) (T : ℕ) :
    G.IsExAntePerfect G.discount T (G.discount ^ T * (2 * M) / (1 - G.discount)) σ := by
  intro t ht h i τ
  have h₀ := G.discount_nonneg
  have h₁ := sub_pos.2 G.discount_lt_one
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM i (G.action σ h))
  have hw : (1 : ℝ) ≤ ∑ s ∈ Finset.range T, G.discount ^ s := by
    have := Finset.single_le_sum (f := fun s => G.discount ^ s) (fun s _ => pow_nonneg h₀ s)
      (Finset.mem_range.2 (by omega : 0 < T))
    simpa using this
  have hd := abs_le.1 (abs_horizonSum_sub_payoffAt_le h₀ G.discount_lt_one (hM i) (T - t)
    (Function.update (G.continuation σ h) i τ))
  have hp := abs_le.1 (abs_horizonSum_sub_payoffAt_le h₀ G.discount_lt_one (hM i) (T - t)
    (G.continuation σ h))
  have hn : G.payoffAt G.discount (Function.update (G.continuation σ h) i τ) i ≤
    G.payoffAt G.discount (G.continuation σ h) i := hσ t h i τ
  have hpow : G.discount ^ t * G.discount ^ (T - t) = G.discount ^ T := by
    rw [← pow_add, Nat.add_sub_cancel' ht.le]
  have key : (1 - G.discount) * (G.discount ^ t *
      G.horizonSum G.discount (T - t) (Function.update (G.continuation σ h) i τ) i) ≤
      (1 - G.discount) * (G.discount ^ t *
        G.horizonSum G.discount (T - t) (G.continuation σ h) i) + G.discount ^ T * (2 * M) := by
    have := mul_le_mul_of_nonneg_left (show (1 - G.discount) *
      G.horizonSum G.discount (T - t) (Function.update (G.continuation σ h) i τ) i ≤
      (1 - G.discount) * G.horizonSum G.discount (T - t) (G.continuation σ h) i +
        G.discount ^ (T - t) * (2 * M) by linarith [hd.2, hp.1]) (pow_nonneg h₀ t)
    rw [← hpow]
    linarith
  have h₂ : G.discount ^ T * (2 * M) / (1 - G.discount) ≤
      G.discount ^ T * (2 * M) / (1 - G.discount) * ∑ s ∈ Finset.range T, G.discount ^ s :=
    le_mul_of_one_le_right (by positivity) hw
  refine le_trans ?_ (add_le_add_right h₂ _)
  rw [← sub_le_iff_le_add', le_div_iff₀ h₁]
  linarith

/-- **The theorem of Fudenberg and Levine for repeated games.** Payoffs are discounted with a
positive discount factor and bounded. A profile is a subgame-perfect equilibrium of the infinite
game if and only if it is a limit of profiles that are almost perfect from the start in games with
more and more rounds, where the errors tend to zero.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.5.1. The book
refers to Fudenberg and Levine (1983) for the proof. -/
theorem isSubgamePerfect_iff_exists_tendsto [Finite N] (hM : ∀ i a, |G.stage.payoff a i| ≤ M)
    (hδ : 0 < G.discount) :
    G.IsSubgamePerfect σ ↔ ∃ (ε : ℕ → ℝ) (T : ℕ → ℕ) (ρ : ℕ → G.Profile),
      (∀ n, G.IsExAntePerfect G.discount (T n) (ε n) (ρ n)) ∧ Tendsto ε atTop (𝓝 0) ∧
        Tendsto T atTop atTop ∧ ∀ i t h, ∀ᶠ n in atTop, ρ n i t h = σ i t h := by
  have h₀ := G.discount_nonneg
  have h₁ := sub_pos.2 G.discount_lt_one
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h₀ G.discount_lt_one
  constructor
  · intro hσ
    refine ⟨_, id, fun _ => σ, hσ.isExAntePerfect hM, ?_, tendsto_id, fun i t h => .of_forall
      fun n => rfl⟩
    simpa using (hpow.mul_const (2 * M)).div_const (1 - G.discount)
  · rintro ⟨ε, T, ρ, hρ, hε, hT, hlim⟩ t h i τ
    change G.Strategy i at τ
    have hc : ∀ j s k, ∀ᶠ n in atTop, G.continuation (ρ n) h j s k = G.continuation σ h j s k :=
      fun j s k => hlim j (t + s) _
    have hu : ∀ j s k, ∀ᶠ n in atTop, Function.update (G.continuation (ρ n) h) i τ j s k =
        Function.update (G.continuation σ h) i τ j s k := by
      intro j s k
      by_cases hj : j = i
      · subst hj
        simp
      · simpa [hj] using hc j s k
    have hl := (tendsto_payoffAt h₀ G.discount_lt_one (i := i) ⟨M, hM i⟩ hu).sub
      (tendsto_payoffAt h₀ G.discount_lt_one (i := i) ⟨M, hM i⟩ hc)
    -- The possible gain in the infinite game is small for each profile of the sequence.
    have hr : Tendsto (fun n => |ε n| / G.discount ^ t + G.discount ^ (T n - t) * (2 * M)) atTop
        (𝓝 0) := by
      have h₂ := hpow.comp ((tendsto_sub_atTop_nat t).comp hT)
      simpa using (hε.abs.div_const (G.discount ^ t)).add (h₂.mul_const (2 * M))
    refine sub_nonpos.1 (le_of_tendsto_of_tendsto hl hr ?_)
    filter_upwards [hT.eventually_gt_atTop t] with n hn
    have hd := abs_le.1 (abs_horizonSum_sub_payoffAt_le h₀ G.discount_lt_one (hM i) (T n - t)
      (Function.update (G.continuation (ρ n) h) i τ))
    have hp := abs_le.1 (abs_horizonSum_sub_payoffAt_le h₀ G.discount_lt_one (hM i) (T n - t)
      (G.continuation (ρ n) h))
    have hg := hρ n t hn h i τ
    have hw : (1 - G.discount) * ∑ s ∈ Finset.range (T n), G.discount ^ s ≤ 1 := by
      rw [mul_neg_geom_sum]
      exact sub_le_self _ (pow_nonneg h₀ _)
    have hw₀ : 0 ≤ (1 - G.discount) * ∑ s ∈ Finset.range (T n), G.discount ^ s :=
      mul_nonneg h₁.le (Finset.sum_nonneg fun s _ => pow_nonneg h₀ s)
    have h₃ : ε n * ((1 - G.discount) * ∑ s ∈ Finset.range (T n), G.discount ^ s) ≤ |ε n| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hw₀).trans
        (mul_le_of_le_one_right (abs_nonneg _) hw)
    have h₄ := mul_le_mul_of_nonneg_left hg h₁.le
    have h₅ : (1 - G.discount) * G.horizonSum G.discount (T n - t)
        (Function.update (G.continuation (ρ n) h) i τ) i - (1 - G.discount) *
          G.horizonSum G.discount (T n - t) (G.continuation (ρ n) h) i ≤
        |ε n| / G.discount ^ t := by
      rw [le_div_iff₀ (pow_pos hδ t)]
      linarith
    linarith [hd.1, hp.2]

end

end GameTheoryLib.RepeatedGame
