module

public import GameTheoryLib.Repeated.Discounted.Automaton

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Repeated games with changing stakes

The same game is played in each round, but the stakes change. In round `t`, the payoff of player `i`
is multiplied by the number `w t i`. For example, a transmitter with a good channel wins more in
this round.

We look at a grim plan. All players play the profile `a` until one player deviates. Then they play a
Nash equilibrium `e` of one round for all time. The temptation is largest if the stakes are high
now and low later. If the stakes of player `i` stay between `m i` and `M i`, then this worst case
gives the exact condition: the plan is a subgame-perfect equilibrium for all such stakes if and only
if `(1 - δ) * M i` times the gain of each deviation is at most `δ * m i` times the loss of a round
with punishment (`forall_isSubgamePerfectWith_iff`).
-/

namespace GameTheoryLib.RepeatedGame

public section

open Function MathlibExtras

variable {N : Type*} {G : RepeatedGame N} {w : ℕ → N → ℝ} {m M : N → ℝ}

/-- The payoff if the stage payoff of player `i` in round `t` is multiplied by `w t i`. -/
@[expose]
noncomputable def stakesPayoff (G : RepeatedGame N) (w : ℕ → N → ℝ) (x : ℕ → G.stage.Profile)
    (i : N) : ℝ :=
  discountedAverage G.discount fun t => w t i * G.stage.payoff (x t) i

/-- With the stakes `w`, no player can gain by another plan after any history. All players know the
stakes of all rounds. -/
@[expose]
def IsSubgamePerfectWith [DecidableEq N] (G : RepeatedGame N) (w : ℕ → N → ℝ) (σ : G.Profile) :
    Prop :=
  ∀ (t : ℕ) (h : G.History t) (i : N) (τ : G.Strategy i),
    G.stakesPayoff (fun n => w (t + n)) (G.outcome (update (G.continuation σ h) i τ)) i ≤
      G.stakesPayoff (fun n => w (t + n)) (G.outcome (G.continuation σ h)) i

/-- With constant stakes `1`, this is subgame perfection. -/
theorem isSubgamePerfectWith_one [DecidableEq N] {σ : G.Profile} :
    G.IsSubgamePerfectWith (fun _ _ => 1) σ ↔ G.IsSubgamePerfect σ := by
  simp only [IsSubgamePerfectWith, stakesPayoff, one_mul]
  rfl

/-- The automaton `A` is a grim plan. In the state `true`, all players play `a`. If exactly one
player deviates, then the state becomes `false`. There, all players play `e` for all time. -/
structure Automaton.IsGrim [DecidableEq N] (A : G.Automaton Bool) (a e : G.stage.Profile) :
    Prop where
  /-- The profile of the agreement. -/
  output_true : A.output true = a
  /-- The profile of the punishment. -/
  output_false : A.output false = e
  /-- Without a deviation, the agreement goes on. -/
  step_self : A.step true a = true
  /-- Each deviation of one player ends the agreement. -/
  step_update : ∀ i x, x ≠ a i → A.step true (update a i x) = false
  /-- The punishment never ends. -/
  step_false : ∀ b, A.step false b = false

variable [DecidableEq N] {A : G.Automaton Bool} {a e : G.stage.Profile}

/-- In each round, only player `i` can leave the automaton. -/
private theorem outcome_update (A : G.Automaton Bool) (z : Bool) (i : N) (τ : G.Strategy i) :
    ∃ s : ℕ → Bool, s 0 = z ∧ ∀ t,
      G.outcome (update (A.profile z) i τ) t =
          update (A.output (s t)) i (G.outcome (update (A.profile z) i τ) t i) ∧
        s (t + 1) = A.step (s t) (G.outcome (update (A.profile z) i τ) t) := by
  let σ := update (A.profile z) i τ
  refine ⟨fun t => A.state z (G.playHistory σ t), rfl, fun t => ⟨?_, ?_⟩⟩
  · funext j
    by_cases hj : j = i
    · subst hj
      rw [update_self]
    · rw [update_of_ne hj]
      change update (A.profile z) i τ j t _ = _
      rw [update_of_ne hj]
      rfl
  · change A.state z (Fin.snoc _ _) = _
    rw [Automaton.state_snoc]
    rfl

private theorem run_eq (h : A.IsGrim a e) (z : Bool) (t : ℕ) : A.run z t = z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Automaton.run, ih]
    cases z
    · exact h.step_false _
    · rw [h.output_true, h.step_self]

omit [DecidableEq N] in
/-- If the stakes are bounded, then the difference of two payoffs is one sum. -/
private theorem hasSum_sub {i : N} {W : ℝ} (hb : G.BoundedPayoff i) (hW : ∀ t, |w t i| ≤ W)
    (x y : ℕ → G.stage.Profile) :
    HasSum (fun t => G.discount ^ t *
        ((1 - G.discount) * (w t i * (G.stage.payoff (x t) i - G.stage.payoff (y t) i))))
      (G.stakesPayoff w x i - G.stakesPayoff w y i) := by
  obtain ⟨B, hB⟩ := hb
  have hs (x : ℕ → G.stage.Profile) (t : ℕ) : |w t i * G.stage.payoff (x t) i| ≤ W * B := by
    rw [abs_mul]
    exact mul_le_mul (hW t) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hW t))
  have h := (hasSum_discountedAverage G.discount_nonneg G.discount_lt_one (hs x)).sub
    (hasSum_discountedAverage G.discount_nonneg G.discount_lt_one (hs y))
  refine h.congr_fun ?_
  intro t
  ring

/-- **The worst case is enough.** Let the stakes stay between `m` and `M`. For each player, let a
deviation at the highest stakes be worse than a punishment at the lowest stakes. Then the grim plan
is a subgame-perfect equilibrium. -/
theorem isSubgamePerfectWith_of_isGrim (hA : A.IsGrim a e) (hb : ∀ i, G.BoundedPayoff i)
    (he : G.stage.IsNashEquilibrium e) (hea : ∀ i, G.stage.payoff e i ≤ G.stage.payoff a i)
    (hm : ∀ i, 0 ≤ m i) (hw : ∀ t i, m i ≤ w t i ∧ w t i ≤ M i)
    (h : ∀ i x, (1 - G.discount) * (M i * (G.stage.payoff (update a i x) i - G.stage.payoff a i)) ≤
      G.discount * (m i * (G.stage.payoff a i - G.stage.payoff e i))) :
    G.IsSubgamePerfectWith w (A.profile true) := by
  intro n k i τ
  rw [Automaton.continuation_profile]
  generalize A.state true k = z
  have hδ := G.discount_nonneg
  have hδ' : 0 ≤ 1 - G.discount := sub_nonneg.2 G.discount_lt_one.le
  have hw₀ (t : ℕ) : 0 ≤ w (n + t) i := (hm i).trans (hw _ i).1
  let D := G.stage.payoff a i - G.stage.payoff e i
  have hD : 0 ≤ D := sub_nonneg.2 (hea i)
  obtain ⟨s, hs₀, hs⟩ := outcome_update A z i τ
  generalize G.outcome (update (A.profile z) i τ) = x at hs ⊢
  have hc (t : ℕ) : G.outcome (A.profile z) t = A.output z := by
    rw [Automaton.outcome_profile, run_eq hA]
  have hsum := hasSum_sub (w := fun t => w (n + t)) (hb i)
    (fun t => (abs_of_nonneg (hw₀ t)).trans_le (hw _ i).2) x (G.outcome (A.profile z))
  simp only [hc] at hsum
  -- During the punishment, a deviation does not help.
  have hpunish {t : ℕ} (ht : s t = false) : G.stage.payoff (x t) i ≤ G.stage.payoff e i := by
    rw [(hs t).1, ht, hA.output_false]
    exact he i _
  rw [← sub_nonpos]
  cases z with
  | false =>
    have hf (t : ℕ) : s t = false := by
      induction t with
      | zero => exact hs₀
      | succ t ih => rw [(hs t).2, ih, hA.step_false]
    refine discounted_tsum_le (w := fun _ => 0) (M := 0) hδ G.discount_lt_one hsum (by simp)
      fun t => ?_
    rw [hA.output_false, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hδ' (mul_nonpos_of_nonneg_of_nonpos (hw₀ t)
      (sub_nonpos.2 (hpunish (hf t))))
  | true =>
    have h₀ := discounted_tsum_le (w := fun t => if s t then 0 else -(m i * D)) (M := m i * D) hδ
      G.discount_lt_one hsum (fun t => ?_) fun t => ?_
    · simpa [hs₀] using h₀
    · have := mul_nonneg (hm i) hD
      split_ifs <;> simp [abs_of_nonneg this, this]
    · rw [hA.output_true]
      rcases hst : s t with _ | _
      · -- The punishment goes on.
        have h₁ : s (t + 1) = false := by rw [(hs t).2, hst, hA.step_false]
        simp only [h₁, Bool.false_eq_true, ite_false]
        have h₂ : w (n + t) i * (G.stage.payoff (x t) i - G.stage.payoff a i) ≤ -(m i * D) := by
          have h₃ : G.stage.payoff (x t) i - G.stage.payoff a i ≤ -D := by
            simp only [D]
            linarith [hpunish hst]
          have h₄ := mul_le_mul_of_nonneg_left h₃ (hw₀ t)
          have h₅ := mul_le_mul_of_nonneg_right (hw (n + t) i).1 hD
          linarith
        have := mul_le_mul_of_nonneg_left h₂ hδ'
        linarith
      · have hx := (hs t).1
        rw [hst, hA.output_true] at hx
        by_cases hai : x t i = a i
        · -- Nobody deviates.
          have h₁ : x t = a := by rw [hx, hai, update_eq_self]
          have h₂ : s (t + 1) = true := by rw [(hs t).2, hst, h₁, hA.step_self]
          simp [h₁, h₂]
        · -- The first deviation.
          have h₁ : s (t + 1) = false := by rw [(hs t).2, hst, hx, hA.step_update i _ hai]
          have h₂ := h i (x t i)
          rw [← hx] at h₂
          simp only [h₁, Bool.false_eq_true, ite_false, ite_true]
          change _ ≤ G.discount * (m i * D) at h₂
          have h₃ : (1 - G.discount) *
              (w (n + t) i * (G.stage.payoff (x t) i - G.stage.payoff a i)) ≤
                G.discount * (m i * D) := by
            rcases le_total 0 (G.stage.payoff (x t) i - G.stage.payoff a i) with h₄ | h₄
            · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw _ i).2 h₄)
                hδ').trans h₂
            · exact (mul_nonpos_of_nonneg_of_nonpos hδ'
                (mul_nonpos_of_nonneg_of_nonpos (hw₀ t) h₄)).trans
                  (mul_nonneg hδ (mul_nonneg (hm i) hD))
          linarith

/-- **The exact condition for all stakes.** Let the punishment be a Nash equilibrium of one round
that is not better for anybody. The grim plan is a subgame-perfect equilibrium for all stakes
between `m` and `M` if and only if, for each player, a deviation at the highest stakes is not worth
a punishment at the lowest stakes. -/
theorem forall_isSubgamePerfectWith_iff (hA : A.IsGrim a e) (hb : ∀ i, G.BoundedPayoff i)
    (he : G.stage.IsNashEquilibrium e) (hea : ∀ i, G.stage.payoff e i ≤ G.stage.payoff a i)
    (hm : ∀ i, 0 ≤ m i) (hmM : ∀ i, m i ≤ M i) :
    (∀ w : ℕ → N → ℝ, (∀ t i, m i ≤ w t i ∧ w t i ≤ M i) →
        G.IsSubgamePerfectWith w (A.profile true)) ↔
      ∀ i x, (1 - G.discount) * (M i * (G.stage.payoff (update a i x) i - G.stage.payoff a i)) ≤
        G.discount * (m i * (G.stage.payoff a i - G.stage.payoff e i)) := by
  refine ⟨fun hall i x => ?_, fun h w hw => isSubgamePerfectWith_of_isGrim hA hb he hea hm hw h⟩
  have hδ := G.discount_nonneg
  by_cases hx : x = a i
  · rw [hx, update_eq_self, sub_self, mul_zero, mul_zero]
    exact mul_nonneg hδ (mul_nonneg (hm i) (sub_nonneg.2 (hea i)))
  -- High stakes now, and low stakes later.
  let w (t : ℕ) (j : N) : ℝ := if t = 0 then M j else m j
  have hw (t : ℕ) (j : N) : m j ≤ w t j ∧ w t j ≤ M j := by
    simp only [w]
    split_ifs
    · exact ⟨hmM j, le_rfl⟩
    · exact ⟨le_rfl, hmM j⟩
  let τ : G.Strategy i := fun t _ => if t = 0 then x else e i
  have h₀ := hall w hw 0 Fin.elim0 i τ
  rw [Automaton.continuation_profile] at h₀
  change G.stakesPayoff (fun n => w (0 + n)) (G.outcome (update (A.profile true) i τ)) i ≤
    G.stakesPayoff (fun n => w (0 + n)) (G.outcome (A.profile true)) i at h₀
  simp only [Nat.zero_add] at h₀
  obtain ⟨s, hs₀, hs⟩ := outcome_update A true i τ
  have hτ (t : ℕ) : G.outcome (update (A.profile true) i τ) t i = if t = 0 then x else e i := by
    change update (A.profile true) i τ i t _ = _
    rw [update_self]
  have hy₀ : G.outcome (update (A.profile true) i τ) 0 = update a i x := by
    rw [(hs 0).1, hs₀, hA.output_true, hτ]
    rfl
  have hsf (t : ℕ) : s (t + 1) = false := by
    induction t with
    | zero => rw [(hs 0).2, hs₀, hy₀, hA.step_update i x hx]
    | succ t ih => rw [(hs (t + 1)).2, ih, hA.step_false]
  have hy (t : ℕ) : G.outcome (update (A.profile true) i τ) (t + 1) = e := by
    rw [(hs _).1, hsf, hA.output_false, hτ]
    exact update_eq_self _ _
  have hc (t : ℕ) : G.outcome (A.profile true) t = a := by
    rw [Automaton.outcome_profile, run_eq hA, hA.output_true]
  obtain ⟨B, hB⟩ := hb i
  have hbound (y : ℕ → G.stage.Profile) (t : ℕ) :
      |w t i * G.stage.payoff (y t) i| ≤ M i * B := by
    rw [abs_mul, abs_of_nonneg ((hm i).trans (hw t i).1)]
    exact mul_le_mul (hw t i).2 (hB _) (abs_nonneg _) ((hm i).trans (hmM i))
  rw [stakesPayoff, stakesPayoff,
    discountedAverage_eq hδ G.discount_lt_one (hbound _),
    discountedAverage_eq hδ G.discount_lt_one (hbound _)] at h₀
  simp only [hy₀, hy, hc, w, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    discountedAverage_const hδ G.discount_lt_one] at h₀
  linarith

end

end GameTheoryLib.RepeatedGame
