module

public import GameTheoryLib.Repeated.Finite.SubgamePerfect

import GameTheoryLib.Repeated.Discounted.OneShot
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Almost equilibria for a fixed number of rounds

The same game is played `T` times. The payoff is the weighted average over the rounds, where round
`t` has the weight `δ ^ t`. For `δ = 1` this is the usual average. Nobody cares about a gain of at
most `ε`. There are two ways to say this after a history.

* **From the start:** the gain is measured in the payoff of the whole game
  (`RepeatedGame.IsExAntePerfect`).
* **From now on:** the gain is measured in the payoff of the remaining rounds
  (`RepeatedGame.IsContemporaneousPerfect`). This is a stronger condition.

For `δ = 1`, cooperation is possible in both senses, in all rounds or in all but a few last rounds,
if the players can go back to a worse equilibrium of the stage game (`exists_isExAntePerfect`,
`exists_isContemporaneousPerfect`). For `δ < 1` and a small `ε`, the second condition excludes
cooperation in the prisoners' dilemma, for each number of rounds
(`IsContemporaneousPerfect.action_eq`).
-/

namespace GameTheoryLib.RepeatedGame

public section

variable {N : Type*} (G : RepeatedGame N) {δ ε ε' : ℝ} {T : ℕ} {σ : G.Profile}

/-- The sum of the payoffs of player `i` in the first `n` rounds, where round `t` has the weight
`δ ^ t`. -/
@[expose]
noncomputable def horizonSum (δ : ℝ) (n : ℕ) (σ : G.Profile) (i : N) : ℝ :=
  ∑ t ∈ Finset.range n, δ ^ t * G.stage.payoff (G.outcome σ t) i

/-- Start with the first round. -/
theorem horizonSum_succ (δ : ℝ) (n : ℕ) (σ : G.Profile) (i : N) :
    G.horizonSum δ (n + 1) σ i = G.stage.payoff (G.outcome σ 0) i +
      δ * G.horizonSum δ n (G.after σ (G.outcome σ 0)) i := by
  rw [horizonSum, Finset.sum_range_succ', horizonSum, Finset.mul_sum, add_comm, pow_zero, one_mul]
  refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
  rw [outcome_succ, pow_succ']
  ring

/-- The sum of the weights, starting with the first round. -/
private theorem weights_succ (δ : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), δ ^ s = 1 + δ * ∑ s ∈ Finset.range n, δ ^ s := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm, pow_zero]
  exact congrArg _ (Finset.sum_congr rfl fun t _ => pow_succ' _ _)

private theorem weights_nonneg (h₀ : 0 ≤ δ) (n : ℕ) : 0 ≤ ∑ s ∈ Finset.range n, δ ^ s :=
  Finset.sum_nonneg fun s _ => pow_nonneg h₀ s

variable [DecidableEq N]

/-- **Almost perfect from the start.** After each history of less than `T` rounds, no player can
raise the payoff of the whole game by more than `ε`. The earlier rounds do not change, so only the
remaining rounds are compared. Both sides are multiplied by the sum of all weights.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 4.5.1. -/
@[expose]
def IsExAntePerfect (δ : ℝ) (T : ℕ) (ε : ℝ) (σ : G.Profile) : Prop :=
  ∀ t < T, ∀ (h : G.History t) (i : N) (τ : G.Strategy i),
    δ ^ t * G.horizonSum δ (T - t) (Function.update (G.continuation σ h) i τ) i ≤
      δ ^ t * G.horizonSum δ (T - t) (G.continuation σ h) i + ε * ∑ s ∈ Finset.range T, δ ^ s

/-- **Almost perfect from now on.** After each history of less than `T` rounds, no player can raise
the payoff of the remaining rounds by more than `ε`. Both sides are multiplied by the sum of the
weights of these rounds.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 4.5.1. -/
@[expose]
def IsContemporaneousPerfect (δ : ℝ) (T : ℕ) (ε : ℝ) (σ : G.Profile) : Prop :=
  ∀ t < T, ∀ (h : G.History t) (i : N) (τ : G.Strategy i),
    G.horizonSum δ (T - t) (Function.update (G.continuation σ h) i τ) i ≤
      G.horizonSum δ (T - t) (G.continuation σ h) i + ε * ∑ s ∈ Finset.range (T - t), δ ^ s

variable {G}

/-- A larger error is allowed. -/
theorem IsExAntePerfect.mono (h₀ : 0 ≤ δ) (hε : ε ≤ ε') (hσ : G.IsExAntePerfect δ T ε σ) :
    G.IsExAntePerfect δ T ε' σ := fun t ht h i τ =>
  (hσ t ht h i τ).trans (by gcongr; exact weights_nonneg h₀ T)

/-- The second condition is stronger: a gain is smaller if it is measured from the start. -/
theorem IsContemporaneousPerfect.isExAntePerfect (h₀ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hσ : G.IsContemporaneousPerfect δ T ε σ) : G.IsExAntePerfect δ T ε σ := by
  intro t ht h i τ
  have h₁ := mul_le_mul_of_nonneg_left (hσ t ht h i τ) (pow_nonneg h₀ t)
  have h₂ : δ ^ t * ∑ s ∈ Finset.range (T - t), δ ^ s ≤ ∑ s ∈ Finset.range T, δ ^ s := by
    rw [← Finset.sum_range_add_sum_Ico _ ht.le, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    simp only [pow_add]
    exact le_add_of_nonneg_left (weights_nonneg h₀ t)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hε
  linarith

/-- At the start, no player can gain more than `ε`: the profile is an `ε`-equilibrium of the
whole game. -/
theorem IsExAntePerfect.horizonSum_update_le (hσ : G.IsExAntePerfect δ T ε σ) (hT : 0 < T) (i : N)
    (τ : G.Strategy i) : G.horizonSum δ T (Function.update σ i τ) i ≤
      G.horizonSum δ T σ i + ε * ∑ s ∈ Finset.range T, δ ^ s := by
  simpa [continuation_empty] using hσ 0 hT Fin.elim0 i τ

/-- Without an error and with equal weights, both conditions say that the plan is subgame
perfect. -/
theorem isExAntePerfect_zero_iff {S : StrategicGame N ℝ} {σ : (S.finitelyRepeated T).Profile} :
    (S.repeated 0 le_rfl zero_lt_one).IsExAntePerfect 1 T 0 σ ↔ S.IsSubgamePerfectFor T σ := by
  refine forall₂_congr fun t ht => forall_congr' fun h => forall₂_congr fun i τ => ?_
  have hT : (0 : ℝ) < (T - t : ℕ) := Nat.cast_pos.2 (by omega)
  rw [FinitelyRepeated.payoff_eq, FinitelyRepeated.payoff_eq, div_le_div_iff_of_pos_right hT]
  simp only [horizonSum, one_pow, one_mul, zero_mul, add_zero]
  rfl

/-! ### How to bound the gains -/

private theorem after_update (ρ : G.Profile) (i : N) (τ : G.Strategy i) (a : G.stage.Profile) :
    G.after (Function.update ρ i τ) a =
      Function.update (G.after ρ a) i fun n k => τ (n + 1) (Fin.cons a k) := by
  funext j
  by_cases hj : j = i
  · subst hj
    funext n k
    simp [after]
  · funext n k
    simp [after, hj]

omit [DecidableEq N] in
/-- Let `W t h` be the payoff of the next round plus the number after this round if all follow `σ`.
Then `W t h` is the payoff of the remaining rounds. -/
private theorem horizonSum_eq_of_value {i : N} (W : ∀ t : ℕ, G.History t → ℝ)
    (hend : ∀ h, W T h = 0)
    (hplay : ∀ t < T, ∀ h : G.History t, W t h =
      G.stage.payoff (G.action σ h) i + δ * W (t + 1) (Fin.snoc h (G.action σ h)))
    (n t : ℕ) (hn : t + n = T) (h : G.History t) :
    G.horizonSum δ n (G.continuation σ h) i = W t h := by
  induction n generalizing t with
  | zero =>
    obtain rfl : t = T := hn
    simp [horizonSum, hend]
  | succ n ih =>
    have h₀ : G.outcome (G.continuation σ h) 0 = G.action σ h := by simp
    rw [horizonSum_succ, h₀, ← continuation_snoc, ih (t + 1) (by omega), hplay t (by omega)]

/-- Let `W t h` be at least the payoff of the next round plus the number after this round if only
player `i` deviates from `σ`. Then no strategy of this player gives more than `W t h` in the
remaining rounds. -/
private theorem horizonSum_le_of_value (hδ : 0 ≤ δ) {i : N} (W : ∀ t : ℕ, G.History t → ℝ)
    (hend : ∀ h, 0 ≤ W T h)
    (hdev : ∀ t < T, ∀ (h : G.History t) (b : G.stage.strategy i),
      G.stage.payoff (StrategicGame.deviate (G.action σ h) i b) i +
        δ * W (t + 1) (Fin.snoc h (StrategicGame.deviate (G.action σ h) i b)) ≤ W t h)
    (n t : ℕ) (hn : t + n = T) (h : G.History t) (τ : G.Strategy i) :
    G.horizonSum δ n (Function.update (G.continuation σ h) i τ) i ≤ W t h := by
  induction n generalizing t τ with
  | zero =>
    obtain rfl : t = T := hn
    simp [horizonSum, hend]
  | succ n ih =>
    obtain ⟨b, hb⟩ : ∃ b, G.outcome (Function.update (G.continuation σ h) i τ) 0 =
        StrategicGame.deviate (G.action σ h) i b :=
      ⟨_, by rw [outcome_zero, action_update, action_continuation, Fin.append_elim0]; rfl⟩
    rw [horizonSum_succ, hb, after_update, ← continuation_snoc]
    refine le_trans ?_ (hdev t (by omega) h b)
    gcongr
    exact ih (t + 1) (by omega) _ _

/-! ### Cooperation until the last rounds -/

section Cooperation

variable {a e : G.stage.Profile} {g : ℝ} {K : ℕ}

open Classical in
/-- Play `a` as long as more than `K` rounds are left and everybody has always played `a`.
Otherwise play `e`. -/
private noncomputable def grim (a e : G.stage.Profile) (K T : ℕ) : G.Profile := fun i t h =>
  if t + K < T ∧ ∀ k, h k = a then a i else e i

omit [DecidableEq N] in
private theorem action_grim_of_pos {t : ℕ} {h : G.History t} (H : t + K < T ∧ ∀ k, h k = a) :
    G.action (grim a e K T) h = a := funext fun _ => ite_eq_left H

omit [DecidableEq N] in
private theorem action_grim_of_neg {t : ℕ} {h : G.History t} (H : ¬(t + K < T ∧ ∀ k, h k = a)) :
    G.action (grim a e K T) h = e := funext fun _ => ite_eq_right H

omit [DecidableEq N] in
private theorem snoc_clean {t : ℕ} {h : G.History t} (hh : ∀ k, h k = a) :
    ∀ k, (Fin.snoc h a : G.History (t + 1)) k = a := by
  intro k
  cases k using Fin.lastCases with
  | last => exact Fin.snoc_last (α := fun _ => G.stage.Profile) a h
  | cast k => exact (Fin.snoc_castSucc (α := fun _ => G.stage.Profile) a h k).trans (hh k)

omit [DecidableEq N] in
private theorem outcome_grim {t : ℕ} (ht : t + K < T) :
    G.outcome (grim a e K T) t = a := by
  have hh (n : ℕ) (hn : n + K ≤ T) : ∀ k, G.playHistory (grim a e K T) n k = a := by
    induction n with
    | zero => exact fun k => k.elim0
    | succ n ih =>
      have h₁ := ih (by omega)
      rw [playHistory_succ, show G.outcome (grim a e K T) n = a from
        action_grim_of_pos ⟨by omega, h₁⟩]
      exact snoc_clean h₁
  exact action_grim_of_pos ⟨ht, hh t ht.le⟩

open Classical in
/-- With equal weights, nobody can gain more than `g`, and nothing at all in the last `K` rounds. -/
private theorem grim_gain (he : G.stage.IsNashEquilibrium e)
    (hea : ∀ i, G.stage.payoff e i ≤ G.stage.payoff a i) (hg₀ : 0 ≤ g)
    (hg : ∀ i b, G.stage.payoff (StrategicGame.deviate a i b) i ≤ G.stage.payoff a i + g)
    {t : ℕ} (ht : t < T) (h : G.History t) (i : N) (τ : G.Strategy i) :
    G.horizonSum 1 (T - t) (Function.update (G.continuation (grim a e K T) h) i τ) i ≤
      G.horizonSum 1 (T - t) (G.continuation (grim a e K T) h) i + if t + K < T then g else 0 := by
  set u := G.stage.payoff a i
  set w := G.stage.payoff e i
  have hwu : w ≤ u := hea i
  -- The payoff of the remaining rounds.
  let V : ∀ t : ℕ, G.History t → ℝ := fun t h =>
    if t + K < T ∧ ∀ k, h k = a then ((T : ℝ) - t - K) * u + K * w else ((T : ℝ) - t) * w
  -- The most that one player can get.
  let W : ∀ t : ℕ, G.History t → ℝ := fun t h =>
    V t h + if t + K < T ∧ ∀ k, h k = a then g else 0
  have hVpos {t : ℕ} {h : G.History t} (H : t + K < T ∧ ∀ k, h k = a) :
      V t h = ((T : ℝ) - t - K) * u + K * w := ite_eq_left H
  have hVneg {t : ℕ} {h : G.History t} (H : ¬(t + K < T ∧ ∀ k, h k = a)) :
      V t h = ((T : ℝ) - t) * w := ite_eq_right H
  have hWpos {t : ℕ} {h : G.History t} (H : t + K < T ∧ ∀ k, h k = a) :
      W t h = V t h + g := congrArg _ (ite_eq_left H)
  have hWneg {t : ℕ} {h : G.History t} (H : ¬(t + K < T ∧ ∀ k, h k = a)) :
      W t h = V t h := (congrArg _ (ite_eq_right H)).trans (add_zero _)
  have hT (h : G.History T) : ¬(T + K < T ∧ ∀ k, h k = a) := by omega
  -- One more round of `a` keeps the history clean.
  have hVsnoc {t : ℕ} {h : G.History t} (H : t + K < T ∧ ∀ k, h k = a) :
      V (t + 1) (Fin.snoc h a) = ((T : ℝ) - t - K) * u - u + K * w := by
    by_cases h₁ : t + 1 + K < T
    · rw [hVpos ⟨h₁, snoc_clean H.2⟩]
      push_cast
      ring
    · rw [hVneg fun H' => h₁ H'.1, show (T : ℝ) = t + 1 + K by exact_mod_cast (by omega)]
      push_cast
      ring
  have hdirty {t : ℕ} {h : G.History t} (x : G.stage.Profile)
      (H : ¬(t + K < T ∧ ∀ k, h k = a)) :
      ¬(t + 1 + K < T ∧ ∀ k, (Fin.snoc h x : G.History (t + 1)) k = a) := by
    rintro ⟨h₁, h₂⟩
    refine H ⟨by omega, fun k => ?_⟩
    have := h₂ k.castSucc
    rwa [Fin.snoc_castSucc (α := fun _ => G.stage.Profile)] at this
  have h₁ : G.horizonSum 1 (T - t) (G.continuation (grim a e K T) h) i = V t h := by
    refine horizonSum_eq_of_value V (fun h => by rw [hVneg (hT h)]; simp) (fun t ht h => ?_)
      _ _ (by omega) h
    by_cases H : t + K < T ∧ ∀ k, h k = a
    · rw [action_grim_of_pos H, hVpos H, hVsnoc H]
      ring
    · rw [action_grim_of_neg H, hVneg H, hVneg (hdirty e H)]
      push_cast
      ring
  have h₂ : G.horizonSum 1 (T - t) (Function.update (G.continuation (grim a e K T) h) i τ) i ≤
      W t h := by
    refine horizonSum_le_of_value zero_le_one W (fun h => by rw [hWneg (hT h), hVneg (hT h)]; simp)
      (fun t ht h b => ?_) _ _ (by omega) h τ
    by_cases H : t + K < T ∧ ∀ k, h k = a
    · rw [action_grim_of_pos H, hWpos H, hVpos H]
      by_cases hb : StrategicGame.deviate a i b = a
      · rw [hb]
        have : W (t + 1) (Fin.snoc h a) ≤ V (t + 1) (Fin.snoc h a) + g := by
          refine add_le_add_right ?_ _
          split_ifs
          exacts [le_rfl, hg₀]
        rw [hVsnoc H] at this
        linarith
      · have H' : ¬(t + 1 + K < T ∧
            ∀ k, (Fin.snoc h (StrategicGame.deviate a i b) : G.History (t + 1)) k = a) := by
          rintro ⟨-, h₂⟩
          have := h₂ (Fin.last t)
          rw [Fin.snoc_last (α := fun _ => G.stage.Profile)] at this
          exact hb this
        rw [hWneg H', hVneg H']
        have h₃ := hg i b
        have h₄ : (0 : ℝ) ≤ T - t - K - 1 := by
          have : ((t + K + 1 : ℕ) : ℝ) ≤ T := Nat.cast_le.2 H.1
          push_cast at this
          linarith
        have h₅ := mul_le_mul_of_nonneg_left hwu h₄
        push_cast
        linarith
    · rw [action_grim_of_neg H, hWneg H, hVneg H, hWneg (hdirty _ H), hVneg (hdirty _ H)]
      have := he i b
      push_cast
      linarith
  rw [h₁]
  refine h₂.trans (add_le_add_right ?_ _)
  by_cases H : t + K < T ∧ ∀ k, h k = a
  · rw [ite_eq_left H, ite_eq_left H.1]
  · rw [ite_eq_right H]
    split_ifs
    exacts [hg₀, le_rfl]

/-- **Radner's cooperation in all rounds.** Let `e` be an equilibrium of the stage game that is not
better for anybody than `a`. Let `g` be a bound for what one player can gain by leaving `a` once. If
`g ≤ ε * T`, then some profile plays `a` in all `T` rounds and is almost perfect from the start.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.5.1, for the
prisoners' dilemma. -/
theorem exists_isExAntePerfect (he : G.stage.IsNashEquilibrium e)
    (hea : ∀ i, G.stage.payoff e i ≤ G.stage.payoff a i) (hg₀ : 0 ≤ g)
    (hg : ∀ i b, G.stage.payoff (StrategicGame.deviate a i b) i ≤ G.stage.payoff a i + g)
    (hT : g ≤ ε * T) :
    ∃ σ, G.IsExAntePerfect 1 T ε σ ∧ ∀ t < T, G.outcome σ t = a := by
  refine ⟨grim a e 0 T, fun t ht h i τ => ?_, fun t ht => outcome_grim (by omega)⟩
  have := grim_gain (K := 0) he hea hg₀ hg ht h i τ
  rw [ite_eq_left (by omega)] at this
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  linarith

/-- **Radner's cooperation until the last rounds.** Let `e` be an equilibrium of the stage game that
is not better for anybody than `a`. Let `g` be a bound for what one player can gain by leaving `a`
once. If `g ≤ ε * (K + 1)`, then for each `T` some profile plays `a` in all rounds except the last
`K`, and it is almost perfect from now on after each history.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 4.5.1, for the
prisoners' dilemma. -/
theorem exists_isContemporaneousPerfect (he : G.stage.IsNashEquilibrium e)
    (hea : ∀ i, G.stage.payoff e i ≤ G.stage.payoff a i) (hg₀ : 0 ≤ g)
    (hg : ∀ i b, G.stage.payoff (StrategicGame.deviate a i b) i ≤ G.stage.payoff a i + g)
    (hK : g ≤ ε * (K + 1)) (T : ℕ) :
    ∃ σ, G.IsContemporaneousPerfect 1 T ε σ ∧ ∀ t, t + K < T → G.outcome σ t = a := by
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (hg₀.trans hK) (by positivity)
  refine ⟨grim a e K T, fun t ht h i τ => ?_, fun t ht => outcome_grim ht⟩
  refine (grim_gain (K := K) he hea hg₀ hg ht h i τ).trans (add_le_add_right ?_ _)
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  split_ifs with h₁
  · refine hK.trans (mul_le_mul_of_nonneg_left ?_ hε)
    exact_mod_cast (by omega : K + 1 ≤ T - t)
  · positivity

end Cooperation

/-! ### No cooperation for a small error -/

section Dominant

variable {d : G.stage.Profile} {g : ℝ}

/-- Let `d i` be better for player `i` than each other action by at least `g`, whatever the others
do. If no deviation gains `g` or more in the remaining rounds, then `d` is played after each
history. -/
private theorem action_eq_of_gain_lt
    (hd : ∀ x i, x i ≠ d i → G.stage.payoff x i + g ≤
      G.stage.payoff (StrategicGame.deviate x i (d i)) i)
    (hσ : ∀ t < T, ∀ (h : G.History t) (i : N) (τ : G.Strategy i),
      G.horizonSum δ (T - t) (Function.update (G.continuation σ h) i τ) i <
        G.horizonSum δ (T - t) (G.continuation σ h) i + g)
    {t : ℕ} (ht : t < T) (h : G.History t) : G.action σ h = d := by
  obtain ⟨n, hn⟩ : ∃ n, t + n + 1 = T := ⟨T - t - 1, by omega⟩
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  have hlater (x : G.stage.Profile) {s : ℕ} (hs : s < n) :
      G.outcome (G.continuation σ (Fin.snoc h x)) s = d :=
    ih (n - s - 1) (by omega) (t := t + 1 + s) (by omega) _ (by omega)
  have hsum (x y : G.stage.Profile) (i : N) :
      G.horizonSum δ n (G.continuation σ (Fin.snoc h x)) i =
        G.horizonSum δ n (G.continuation σ (Fin.snoc h y)) i := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hlater x (Finset.mem_range.1 hs), hlater y (Finset.mem_range.1 hs)]
  funext i
  by_contra hne
  -- Player `i` takes the better action now and follows the plan later.
  let τ : G.Strategy i := fun r k => if r = 0 then d i else G.continuation σ h i r k
  have key := hσ t ht h i τ
  have h₀ : G.outcome (G.continuation σ h) 0 = G.action σ h := by simp
  have h₁ : G.outcome (Function.update (G.continuation σ h) i τ) 0 =
      StrategicGame.deviate (G.action σ h) i (d i) := by
    rw [outcome_zero, action_update, action_continuation, Fin.append_elim0]
    rfl
  have h₂ (x : G.stage.Profile) : (Function.update (G.after (G.continuation σ h) x) i
      fun n k => τ (n + 1) (Fin.cons x k)) = G.after (G.continuation σ h) x :=
    Function.update_eq_self_iff.2 rfl
  rw [show T - t = n + 1 by omega, horizonSum_succ, horizonSum_succ, h₀, h₁, after_update, h₂,
    ← continuation_snoc, ← continuation_snoc, hsum _ (G.action σ h)] at key
  linarith [hd _ i hne]

/-- **No cooperation with discounting.** Let `d i` be better for player `i` than each other action
by at least `g`, whatever the others do. If `ε < (1 - δ) * g`, then a profile that is almost perfect
from now on plays `d` after each history, for each number of rounds.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 4.5.1, for the
prisoners' dilemma. -/
theorem IsContemporaneousPerfect.action_eq (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (hε : 0 ≤ ε)
    (hσ : G.IsContemporaneousPerfect δ T ε σ)
    (hd : ∀ x i, x i ≠ d i → G.stage.payoff x i + g ≤
      G.stage.payoff (StrategicGame.deviate x i (d i)) i)
    (hg : ε < (1 - δ) * g) {t : ℕ} (ht : t < T) (h : G.History t) : G.action σ h = d := by
  refine action_eq_of_gain_lt (δ := δ) hd (fun t ht h i τ => ?_) ht h
  refine (hσ t ht h i τ).trans_lt (add_lt_add_right ?_ _)
  set w := ∑ s ∈ Finset.range (T - t), δ ^ s
  have hw : (1 - δ) * w ≤ 1 := by
    rw [mul_neg_geom_sum]
    exact sub_le_self _ (pow_nonneg h₀ _)
  have hδ : 0 < 1 - δ := by
    refine lt_of_le_of_ne (sub_nonneg.2 h₁) fun h => ?_
    rw [← h, zero_mul] at hg
    exact hε.not_gt hg
  refine lt_of_mul_lt_mul_left ?_ hδ.le
  calc (1 - δ) * (ε * w) = ε * ((1 - δ) * w) := by ring
    _ ≤ ε * 1 := by gcongr
    _ < (1 - δ) * g := by rwa [mul_one]

/-- **The order of the quantifiers.** Let `d i` be better for player `i` than each other action by
at least `g`, whatever the others do. With equal weights and a fixed number of rounds `T`, let
`ε * T < g`. Then a profile that is almost perfect from the start plays `d` after each history.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 119. -/
theorem IsExAntePerfect.action_eq (hσ : G.IsExAntePerfect 1 T ε σ)
    (hd : ∀ x i, x i ≠ d i → G.stage.payoff x i + g ≤
      G.stage.payoff (StrategicGame.deviate x i (d i)) i)
    (hg : ε * T < g) {t : ℕ} (ht : t < T) (h : G.History t) : G.action σ h = d := by
  refine action_eq_of_gain_lt (δ := 1) hd (fun t ht h i τ => ?_) ht h
  have := hσ t ht h i τ
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  linarith

end Dominant

end

end GameTheoryLib.RepeatedGame
