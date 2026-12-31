module

public import GameTheoryLib.MathlibExtras.Mixture
public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Order.Filter.AtTopBot.Basic

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reinforcement learning

In each round, the players draw their actions from their mixed strategies. Then each player moves
the own strategy a bit towards one of the own actions. A player only has to know the own action and
the own payoff. We study two rules.

* In *cross learning*, the strategy moves towards the last action, and the payoff says how far.
* In the *rule of Bush and Mosteller*, each player has an aspiration level and two actions. If the
  payoff reaches this level, then the strategy moves towards the last action. If not, then it moves
  towards the other action.

A profile reinforces itself if all players move towards their actions from this profile. If the
players come close to it, then they can stay there forever. We show: if each profile has a path to
such a profile, then the strategies come close to one of them, and the probability of the opposite
goes to zero exponentially with the time (`exists_far_le`). For the rule of Bush and Mosteller,
there is a path if all aspiration levels are low (`canSettle_of_low`), and also for two players with
high aspiration levels, if both can be satisfied at the same time (`canSettle_of_high`).

The proof uses the sum of the square roots of the probabilities of the other actions. Close to a
profile that reinforces itself, this sum shrinks on average by a fixed factor. From all other
states, the players come close to such a profile with a positive probability in a fixed time.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§6.4.1 and
6.4.2.
-/

namespace GameTheoryLib.Reinforcement

public section

open Convexity Filter MathlibExtras

variable {N : Type*} {A : N → Type*}

/-- After the profile `a`, the mixed strategy of the player `i` moves towards the action `τ a i`.
The number `ρ a i` says how far. -/
@[expose] noncomputable def revise (τ : (∀ i, A i) → ∀ i, A i) (ρ : (∀ i, A i) → N → ℝ)
    (x : ∀ i, MixedStrategy (A i)) (a : ∀ i, A i) : ∀ i, MixedStrategy (A i) :=
  fun i => mix (x i) (.single (τ a i)) (ρ a i)

/-- The law of the mixed strategies after `t` rounds. In each round, the players draw their actions
independently and then revise their strategies. -/
@[expose] noncomputable def law [Fintype N] [DecidableEq N] (τ : (∀ i, A i) → ∀ i, A i)
    (ρ : (∀ i, A i) → N → ℝ) (x : ∀ i, MixedStrategy (A i)) (t : ℕ) :
    StdSimplex ℝ (∀ i, MixedStrategy (A i)) :=
  (fun p : StdSimplex ℝ (∀ i, MixedStrategy (A i)) =>
    p.iConvexComb fun y => (independentProduct y).map (revise τ ρ y))^[t] (.single x)

/-- One step of the search for a profile that does not change: each player keeps the action or takes
the action that the rule reinforces. -/
@[expose] def Moves (τ : (∀ i, A i) → ∀ i, A i) (a b : ∀ i, A i) : Prop :=
  ∀ i, b i = a i ∨ b i = τ a i

/-- From each profile, some steps lead to a profile that reinforces itself. -/
@[expose] def CanSettle (τ : (∀ i, A i) → ∀ i, A i) : Prop :=
  ∀ a, ∃ b, τ b = b ∧ Relation.ReflTransGen (Moves τ) a b

/-- Each player uses the action from `a` with a probability of at least `1 - δ`. -/
@[expose] def Close (δ : ℝ) (a : ∀ i, A i) (x : ∀ i, MixedStrategy (A i)) : Prop :=
  ∀ i, 1 - δ ≤ (x i).weights (a i)

variable [Fintype N] [DecidableEq N] {τ : (∀ i, A i) → ∀ i, A i} {ρ : (∀ i, A i) → N → ℝ}
  {x : ∀ i, MixedStrategy (A i)} {a b : ∀ i, A i}

/-! ### Averages after some rounds -/

/-- The average of `f` after one round. -/
private noncomputable def next (τ : (∀ i, A i) → ∀ i, A i) (ρ : (∀ i, A i) → N → ℝ)
    (f : (∀ i, MixedStrategy (A i)) → ℝ) (x : ∀ i, MixedStrategy (A i)) : ℝ :=
  (independentProduct x).iConvexComb fun a => f (revise τ ρ x a)

private theorem iConvexComb_law (f : (∀ i, MixedStrategy (A i)) → ℝ) (t : ℕ) :
    (law τ ρ x t).iConvexComb f = (next τ ρ)^[t] f x := by
  suffices h : ∀ p : StdSimplex ℝ (∀ i, MixedStrategy (A i)),
      ((fun p : StdSimplex ℝ (∀ i, MixedStrategy (A i)) =>
        p.iConvexComb fun y => (independentProduct y).map (revise τ ρ y))^[t] p).iConvexComb f =
      p.iConvexComb ((next τ ρ)^[t] f) from (h _).trans (iConvexComb_single x _)
  induction t with
  | zero => exact fun p => rfl
  | succ t ih =>
    intro p
    rw [Function.iterate_succ_apply, ih, ← iConvexComb_assoc, Function.iterate_succ_apply']
    refine iConvexComb_congr fun y _ => ?_
    rw [iConvexComb_map]
    rfl

private theorem next_mono {f g : (∀ i, MixedStrategy (A i)) → ℝ} (h : ∀ x, f x ≤ g x) (x) :
    next τ ρ f x ≤ next τ ρ g x :=
  iConvexComb_mono fun _ _ => h _

private theorem next_const (c : ℝ) : next τ ρ (fun _ => c) = fun _ => c :=
  funext fun _ => iConvexComb_const _ _

private theorem iterate_next_mono {f g : (∀ i, MixedStrategy (A i)) → ℝ} (h : ∀ x, f x ≤ g x)
    (t : ℕ) (x) : (next τ ρ)^[t] f x ≤ (next τ ρ)^[t] g x := by
  induction t generalizing x with
  | zero => exact h x
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact next_mono ih x

private theorem iterate_next_const (c : ℝ) (t : ℕ) (x) :
    (next τ ρ)^[t] (fun _ => c) x = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, next_const, ih]

private theorem iterate_next_mul (c : ℝ) (f : (∀ i, MixedStrategy (A i)) → ℝ) (t : ℕ) (x) :
    (next τ ρ)^[t] (fun y => c * f y) x = c * (next τ ρ)^[t] f x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', next, next,
      ← iConvexComb_const_mul]
    exact iConvexComb_congr fun a _ => ih _

/-- If a function does not grow on average, then its averages do not grow with the time. -/
private theorem iterate_next_antitone {f : (∀ i, MixedStrategy (A i)) → ℝ}
    (h : ∀ x, next τ ρ f x ≤ f x) (x) : Antitone fun t => (next τ ρ)^[t] f x :=
  antitone_nat_of_succ_le fun t => by
    rw [Function.iterate_succ_apply]
    exact iterate_next_mono h t x

/-- If one profile leads to a smaller value, then the average is smaller. -/
private theorem next_le_of_profile {f : (∀ i, MixedStrategy (A i)) → ℝ} (hf : ∀ x, f x ≤ 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hx : ∀ i, δ ≤ (x i).weights (b i))
    (h : f (revise τ ρ x b) ≤ 1 - ε) :
    next τ ρ f x ≤ 1 - δ ^ Fintype.card N * ε := by
  classical
  have hw : δ ^ Fintype.card N ≤ (independentProduct x).weights b := by
    rw [independentProduct_weights, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hδ) fun i _ => hx i
  have h₁ : next τ ρ f x ≤ (independentProduct x).iConvexComb
      fun a => -ε * (StdSimplex.single (R := ℝ) a).weights b + 1 := by
    refine iConvexComb_mono fun a _ => ?_
    by_cases hab : a = b
    · subst hab
      simp only [StdSimplex.weights_single, Finsupp.single_eq_same]
      linarith
    · have : (StdSimplex.single (R := ℝ) a).weights b = 0 := by
        rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (Ne.symm hab)]
      rw [this]
      linarith [hf (revise τ ρ x a)]
  rw [iConvexComb_add_const, iConvexComb_const_mul, iConvexComb_weights_single] at h₁
  nlinarith [mul_le_mul_of_nonneg_right hw hε]

/-! ### The distance to a profile -/

/-- The sum of the square roots of the probabilities of other actions. -/
private noncomputable def gap (a : ∀ i, A i) (x : ∀ i, MixedStrategy (A i)) : ℝ :=
  ∑ i, √(1 - (x i).weights (a i))

omit [Fintype N] [DecidableEq N] in
private theorem weights_revise {i : N} (h : ρ a i ∈ Set.Icc (0 : ℝ) 1) (c : A i) :
    (revise τ ρ x a i).weights c =
      (1 - ρ a i) * (x i).weights c + ρ a i * (StdSimplex.single (R := ℝ) (τ a i)).weights c :=
  weights_mix _ _ h c

omit [DecidableEq N] in
private theorem gap_nonneg : 0 ≤ gap a x := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

omit [DecidableEq N] in
private theorem gap_le_card : gap a x ≤ Fintype.card N := by
  rw [← Finset.card_univ, ← nsmul_one, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => Real.sqrt_le_one.2 (by linarith [(x i).weights_nonneg (a i)])

omit [DecidableEq N] in
private theorem sqrt_le_gap (i : N) : √(1 - (x i).weights (a i)) ≤ gap a x :=
  Finset.single_le_sum (f := fun i => √(1 - (x i).weights (a i)))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i)

/-- The profile `a` has a high probability close to `a`. -/
private theorem one_sub_sq_le : 1 - gap a x ^ 2 ≤ (independentProduct x).weights a := by
  have h₁ (s : Finset N) :
      1 - ∑ i ∈ s, (1 - (x i).weights (a i)) ≤ ∏ i ∈ s, (x i).weights (a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have h₂ := (x i).weights_nonneg (a i)
      have h₃ := (x i).weights_apply_le_one (a i)
      have h₄ : 0 ≤ ∑ i ∈ s, (1 - (x i).weights (a i)) :=
        Finset.sum_nonneg fun i _ => sub_nonneg.2 ((x i).weights_apply_le_one _)
      nlinarith [mul_le_mul_of_nonneg_left ih h₂, mul_nonneg (sub_nonneg.2 h₃) h₄]
  have h₂ : ∑ i, (1 - (x i).weights (a i)) ≤ gap a x ^ 2 := by
    rw [sq]
    nth_rw 1 [gap]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₃ := sub_nonneg.2 ((x i).weights_apply_le_one (a i))
    calc 1 - (x i).weights (a i) = √(1 - (x i).weights (a i)) * √(1 - (x i).weights (a i)) :=
          (Real.mul_self_sqrt h₃).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_gap i) (Real.sqrt_nonneg _)
  rw [independentProduct_weights]
  linarith [h₁ Finset.univ]

omit [DecidableEq N] in
/-- If `a` reinforces itself and is played, then the gap shrinks. -/
private theorem gap_revise_le (ha : τ a = a) {κ : ℝ} (hρ : ∀ i, ρ a i ∈ Set.Icc (0 : ℝ) 1)
    (hκ : ∀ i, √(1 - ρ a i) ≤ κ) : gap a (revise τ ρ x a) ≤ κ * gap a x := by
  rw [gap, gap, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : 1 - (revise τ ρ x a i).weights (a i) = (1 - ρ a i) * (1 - (x i).weights (a i)) := by
    rw [weights_revise (hρ i), ha, StdSimplex.weights_single, Finsupp.single_eq_same]
    ring
  rw [h, Real.sqrt_mul (sub_nonneg.2 (hρ i).2)]
  exact mul_le_mul_of_nonneg_right (hκ i) (Real.sqrt_nonneg _)

/-- The gap on the scale `η`, at most one. -/
private noncomputable def level (η : ℝ) (a : ∀ i, A i) (x : ∀ i, MixedStrategy (A i)) : ℝ :=
  min (gap a x / η) 1

omit [DecidableEq N] in
private theorem level_le_one {η : ℝ} : level η a x ≤ 1 := min_le_right _ _

omit [DecidableEq N] in
private theorem level_nonneg {η : ℝ} (hη : 0 < η) : 0 ≤ level η a x :=
  le_min (div_nonneg gap_nonneg hη.le) zero_le_one

/-- Close to `a`, the level shrinks on average. -/
private theorem next_level_le (ha : τ a = a) {κ η : ℝ} (hρ : ∀ i, ρ a i ∈ Set.Icc (0 : ℝ) 1)
    (hκ : ∀ i, √(1 - ρ a i) ≤ κ) (hη : 0 < η) (hη' : η ^ 2 ≤ (1 - κ) / 2) (hx : gap a x < η) :
    next τ ρ (level η a) x ≤ (1 + κ) / 2 * level η a x := by
  have hg := gap_nonneg (a := a) (x := x)
  have hl : level η a x = gap a x / η := min_eq_left ((div_le_one hη).2 hx.le)
  have hw := (independentProduct x).weights_apply_le_one a
  have hw' := one_sub_sq_le (a := a) (x := x)
  have h₁ : next τ ρ (level η a) x ≤ (independentProduct x).iConvexComb
      fun b => (κ * (gap a x / η) - 1) * (StdSimplex.single (R := ℝ) b).weights a + 1 := by
    refine iConvexComb_mono fun b _ => ?_
    by_cases hab : b = a
    · subst hab
      simp only [StdSimplex.weights_single, Finsupp.single_eq_same]
      refine (min_le_left _ _).trans ?_
      rw [mul_one, sub_add_cancel, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (gap_revise_le ha hρ hκ) hη.le
    · have : (StdSimplex.single (R := ℝ) b).weights a = 0 := by
        rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (Ne.symm hab)]
      rw [this, mul_zero, zero_add]
      exact level_le_one
  rw [iConvexComb_add_const, iConvexComb_const_mul, iConvexComb_weights_single] at h₁
  rw [hl]
  have hd : 0 ≤ gap a x / η := div_nonneg hg hη.le
  have hd' : gap a x / η ≤ 1 := (div_le_one hη).2 hx.le
  have h₂ : gap a x ^ 2 = η ^ 2 * (gap a x / η) ^ 2 := by
    rw [div_pow]
    field_simp
  have h₃ : gap a x ^ 2 ≤ (1 - κ) / 2 * (gap a x / η) := by
    rw [h₂]
    have h₄ : (gap a x / η) ^ 2 ≤ gap a x / η := by nlinarith
    calc η ^ 2 * (gap a x / η) ^ 2 ≤ η ^ 2 * (gap a x / η) :=
          mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hη' hd
  have hκ₀ : κ * (gap a x / η) ≥ 0 ∨ IsEmpty N := by
    rcases isEmpty_or_nonempty N with h | ⟨⟨i⟩⟩
    · exact .inr h
    · exact .inl (mul_nonneg ((Real.sqrt_nonneg _).trans (hκ i)) hd)
  rcases hκ₀ with hκ₀ | hN
  · nlinarith [mul_nonneg hκ₀ (sub_nonneg.2 hw)]
  · have hg₀ : gap a x = 0 := by simp [gap]
    rw [hg₀] at h₁ ⊢
    simp only [zero_div, mul_zero, zero_sub] at h₁ ⊢
    rw [hg₀] at hw'
    linarith

private theorem next_level_le_self (ha : τ a = a) {κ η : ℝ}
    (hρ : ∀ i, ρ a i ∈ Set.Icc (0 : ℝ) 1) (hκ : ∀ i, √(1 - ρ a i) ≤ κ) (hη : 0 < η)
    (hη' : η ^ 2 ≤ (1 - κ) / 2) (hκ₁ : κ ≤ 1) (x) : next τ ρ (level η a) x ≤ level η a x := by
  rcases lt_or_ge (gap a x) η with h | h
  · refine (next_level_le ha hρ hκ hη hη' h).trans ?_
    exact mul_le_of_le_one_left (level_nonneg hη) (by linarith)
  · rw [level, min_eq_right ((one_le_div hη).2 h)]
    exact (next_mono (fun _ => level_le_one) x).trans_eq (congrFun (next_const 1) x)

/-! ### Reaching a profile that reinforces itself -/

/-- If `a` is played often enough, then the level is at most one half. -/
private theorem iterate_level_le (ha : τ a = a) {κ η δ : ℝ} (hρ : ∀ i, ρ a i ∈ Set.Icc (0 : ℝ) 1)
    (hκ : ∀ i, √(1 - ρ a i) ≤ κ) (hκ₀ : 0 ≤ κ) (hη : 0 < η) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (k : ℕ)
    (hx : ∀ i, δ ≤ (x i).weights (a i)) (hk : κ ^ k * gap a x ≤ η / 2) :
    (next τ ρ)^[k] (level η a) x ≤ 1 - (δ ^ Fintype.card N) ^ k * (1 / 2) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at hk
    rw [pow_zero, one_mul, Function.iterate_zero, id]
    refine (min_le_left _ _).trans ((div_le_iff₀ hη).2 ?_)
    linarith
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine next_le_of_profile (b := a) (fun y => ?_) hδ (by positivity) hx (ih (fun i => ?_) ?_)
    · exact (iterate_next_mono (fun _ => level_le_one) k y).trans_eq (iterate_next_const 1 k y)
    · rw [weights_revise (hρ i), ha, StdSimplex.weights_single, Finsupp.single_eq_same]
      nlinarith [hx i, (hρ i).1, (hρ i).2]
    · rw [pow_succ] at hk
      exact (mul_le_mul_of_nonneg_left (gap_revise_le ha hρ hκ) (by positivity)).trans
        (by rwa [← mul_assoc])

/-- From each profile with a path to `b`, the level of `b` goes down with a positive
probability. -/
private theorem exists_iterate_le (hb : τ b = b) {κ η r : ℝ} (hr : 0 < r)
    (hρ : ∀ a i, r ≤ ρ a i ∧ ρ a i ≤ 1 - r) (hκ : ∀ a i, √(1 - ρ a i) ≤ κ) (hκ₀ : 0 ≤ κ)
    (hκ₁ : κ < 1) (hη : 0 < η) (hab : Relation.ReflTransGen (Moves τ) a b) :
    ∀ δ > 0, δ ≤ 1 → ∃ k, ∃ ε > 0, ∀ x : ∀ i, MixedStrategy (A i),
      (∀ i, δ ≤ (x i).weights (a i)) → (next τ ρ)^[k] (level η b) x ≤ 1 - ε := by
  have hρ' (a i) : ρ a i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hr.le.trans (hρ a i).1, (hρ a i).2.trans (by linarith)⟩
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro δ hδ hδ₁
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (show 0 < η / 2 / (Fintype.card N + 1) by positivity) hκ₁
    refine ⟨k, _, by positivity, fun x hx =>
      iterate_level_le hb (hρ' b) (hκ b) hκ₀ hη hδ.le hδ₁ k hx ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hk
    refine le_trans ?_ hk.le
    exact mul_le_mul_of_nonneg_left (gap_le_card.trans (by linarith)) (by positivity)
  | @head a c hac _ ih =>
    intro δ hδ hδ₁
    obtain ⟨k, ε, hε, h⟩ := ih (δ * min r 1) (by positivity)
      ((mul_le_of_le_one_left (by positivity) hδ₁).trans (min_le_right _ _))
    refine ⟨k + 1, δ ^ Fintype.card N * ε, by positivity, fun x hx => ?_⟩
    rw [Function.iterate_succ_apply']
    refine next_le_of_profile (b := a) (fun y => ?_) hδ.le hε.le hx (h _ fun i => ?_)
    · exact (iterate_next_mono (fun _ => level_le_one) k y).trans_eq (iterate_next_const 1 k y)
    · have hm := min_le_left r 1
      have h₁ := (x i).weights_nonneg (c i)
      have h₂ := (StdSimplex.single (R := ℝ) (τ a i)).weights_nonneg (c i)
      rw [weights_revise (hρ' a i)]
      have h₀ := (hρ' a i).1
      rcases hac i with h₃ | h₃
      · have h₄ := hx i
        rw [← h₃] at h₄
        have h₅ : δ * min r 1 ≤ (1 - ρ a i) * (x i).weights (c i) := by
          rw [mul_comm]
          exact mul_le_mul (hm.trans (by linarith [(hρ a i).2])) h₄ hδ.le
            (by linarith [(hρ' a i).2])
        nlinarith [mul_nonneg h₀ h₂]
      · have h₅ : (StdSimplex.single (R := ℝ) (τ a i)).weights (c i) = 1 := by
          rw [h₃, StdSimplex.weights_single, Finsupp.single_eq_same]
        rw [h₅, mul_one]
        have h₆ : δ * min r 1 ≤ r := (mul_le_of_le_one_left (by positivity) hδ₁).trans hm
        nlinarith [mul_nonneg (sub_nonneg.2 (hρ' a i).2) h₁, (hρ a i).1]

/-! ### Convergence -/

/-- The smallest level of a profile that reinforces itself. -/
private noncomputable def low (τ : (∀ i, A i) → ∀ i, A i) (η : ℝ)
    (x : ∀ i, MixedStrategy (A i)) : ℝ :=
  open Classical in ⨅ a, if τ a = a then level η a x else 1

section Low

variable {η : ℝ} [∀ i, Finite (A i)]

omit [DecidableEq N] in
private theorem low_le (ha : τ a = a) : low τ η x ≤ level η a x := by
  classical
  refine (ciInf_le (Set.finite_range _).bddBelow a).trans_eq (ite_eq_left ha)

omit [DecidableEq N] in
private theorem low_eq [∀ i, Nonempty (A i)] :
    low τ η x = 1 ∨ ∃ a, τ a = a ∧ low τ η x = level η a x := by
  classical
  obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := fun a => if τ a = a then level η a x else 1)
  by_cases h : τ a = a
  · exact .inr ⟨a, h, by rw [low, ← ha, ite_eq_left h]⟩
  · exact .inl (by rw [low, ← ha, ite_eq_right h])

omit [DecidableEq N] in
private theorem low_le_one [∀ i, Nonempty (A i)] : low τ η x ≤ 1 := by
  rcases low_eq (τ := τ) (η := η) (x := x) with h | ⟨a, -, h⟩
  · exact h.le
  · exact h.trans_le level_le_one

omit [DecidableEq N] in
private theorem low_nonneg [∀ i, Nonempty (A i)] (hη : 0 < η) : 0 ≤ low τ η x := by
  rcases low_eq (τ := τ) (η := η) (x := x) with h | ⟨a, -, h⟩
  · exact zero_le_one.trans_eq h.symm
  · exact (level_nonneg hη).trans_eq h.symm

omit [DecidableEq N] [∀ i, Finite (A i)] in
private theorem sqrt_le_level {δ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hδ₁ : δ ≤ 1)
    (h : ¬Close δ a x) : √δ ≤ level η a x := by
  simp only [Close, not_forall, not_le] at h
  obtain ⟨i, hi⟩ := h
  have h₁ : √δ ≤ gap a x := (Real.sqrt_le_sqrt (by linarith)).trans (sqrt_le_gap i)
  exact le_min (h₁.trans (le_div_self gap_nonneg hη hη₁)) (Real.sqrt_le_one.2 hδ₁)

omit [DecidableEq N] in
private theorem sqrt_le_low [∀ i, Nonempty (A i)] {δ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hδ₁ : δ ≤ 1) (h : ∀ a, τ a = a → ¬Close δ a x) : √δ ≤ low τ η x := by
  rcases low_eq (τ := τ) (η := η) (x := x) with h' | ⟨a, ha, h'⟩
  · exact (Real.sqrt_le_one.2 hδ₁).trans_eq h'.symm
  · exact (sqrt_le_level hη hη₁ hδ₁ (h a ha)).trans_eq h'.symm

end Low

omit [Fintype N] [DecidableEq N] in
/-- The constants of the proof. -/
private theorem exists_constants [Finite N] [∀ i, Finite (A i)]
    (hρ : ∀ a i, ρ a i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r κ η : ℝ, 0 < r ∧ (∀ a i, r ≤ ρ a i ∧ ρ a i ≤ 1 - r) ∧ (∀ a i, √(1 - ρ a i) ≤ κ) ∧
      0 ≤ κ ∧ κ < 1 ∧ 0 < η ∧ η ≤ 1 / 2 ∧ η ^ 2 ≤ (1 - κ) / 2 := by
  obtain ⟨r, hr, hr₁, h⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ a i, r ≤ ρ a i ∧ ρ a i ≤ 1 - r := by
    rcases isEmpty_or_nonempty ((∀ i, A i) × N) with he | he
    · exact ⟨1, one_pos, le_rfl, fun a i => (he.false (a, i)).elim⟩
    · obtain ⟨z, hz⟩ := Finite.exists_min fun z : (∀ i, A i) × N => min (ρ z.1 z.2) (1 - ρ z.1 z.2)
      refine ⟨min (ρ z.1 z.2) (1 - ρ z.1 z.2),
        lt_min (hρ _ _).1 (sub_pos.2 (hρ _ _).2), (min_le_left _ _).trans (hρ _ _).2.le,
        fun a i => ⟨(hz (a, i)).trans (min_le_left _ _), ?_⟩⟩
      linarith [(hz (a, i)).trans (min_le_right _ _)]
  have hκ : √(1 - r) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hκ₀ := Real.sqrt_nonneg (1 - r)
  refine ⟨r, √(1 - r), (1 - √(1 - r)) / 2, hr, h,
    fun a i => Real.sqrt_le_sqrt (by linarith [(h a i).1]), hκ₀, hκ, by linarith, by linarith, ?_⟩
  nlinarith

section Main

variable [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]

/-- The levels of all profiles go to zero with a geometric rate. -/
private theorem exists_low_le (hτ : CanSettle τ) {r κ η : ℝ} (hr : 0 < r)
    (hρ : ∀ a i, r ≤ ρ a i ∧ ρ a i ≤ 1 - r) (hκ : ∀ a i, √(1 - ρ a i) ≤ κ) (hκ₀ : 0 ≤ κ)
    (hκ₁ : κ < 1) (hη : 0 < η) (hη' : η ^ 2 ≤ (1 - κ) / 2) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x t, (next τ ρ)^[t] (low τ η) x ≤ C * q ^ t := by
  classical
  let (i : N) := Fintype.ofFinite (A i)
  have hρ' (a i) : ρ a i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hr.le.trans (hρ a i).1, (hρ a i).2.trans (by linarith)⟩
  have hstep (x) (h : low τ η x < 1) : next τ ρ (low τ η) x ≤ (1 + κ) / 2 * low τ η x := by
    obtain ⟨a, ha, h'⟩ := (low_eq (τ := τ) (η := η) (x := x)).resolve_left h.ne
    rw [h'] at h ⊢
    refine (next_mono (fun y => low_le ha) x).trans
      (next_level_le ha (hρ' a) (hκ a) hη hη' ?_)
    by_contra! hge
    rw [level, min_eq_right ((one_le_div hη).2 hge)] at h
    exact lt_irrefl _ h
  have hanti (x) : next τ ρ (low τ η) x ≤ low τ η x := by
    rcases (low_le_one (τ := τ) (η := η) (x := x)).lt_or_eq with h | h
    · exact (hstep x h).trans (mul_le_of_le_one_left (low_nonneg hη) (by linarith))
    · rw [h]
      exact (next_mono (fun _ => low_le_one) x).trans_eq (congrFun (next_const 1) x)
  -- From each state, the levels go down after a fixed time.
  obtain ⟨K, ε, hε, hK⟩ : ∃ K, ∃ ε > 0, ∀ x, (next τ ρ)^[K] (low τ η) x ≤ 1 - ε := by
    let δ : ℝ := (1 + ∑ i, (Fintype.card (A i) : ℝ))⁻¹
    have hs : 0 ≤ ∑ i, (Fintype.card (A i) : ℝ) := by positivity
    have hδ : 0 < δ := by positivity
    have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hmax (x : ∀ i, MixedStrategy (A i)) (i : N) : ∃ c, δ ≤ (x i).weights c := by
      by_contra! h
      have h₁ : ∑ c, (x i).weights c < ∑ _c : A i, δ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => h c
      rw [(x i).total_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at h₁
      have h₂ := Finset.single_le_sum (f := fun i => (Fintype.card (A i) : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ i)
      linarith
    have key (a : ∀ i, A i) : ∃ k, ∃ ε > 0, ∀ x : ∀ i, MixedStrategy (A i),
        (∀ i, δ ≤ (x i).weights (a i)) → (next τ ρ)^[k] (low τ η) x ≤ 1 - ε := by
      obtain ⟨b, hb, hab⟩ := hτ a
      obtain ⟨k, ε, hε, h⟩ := exists_iterate_le hb hr hρ hκ hκ₀ hκ₁ hη hab δ hδ hδ₁
      exact ⟨k, ε, hε, fun x hx => (iterate_next_mono (fun y => low_le hb) k x).trans (h x hx)⟩
    choose k ε hε h using key
    obtain ⟨a₁, h₁⟩ := Finite.exists_max k
    obtain ⟨a₂, h₂⟩ := Finite.exists_min ε
    refine ⟨k a₁, ε a₂, hε a₂, fun x => ?_⟩
    choose a ha using hmax x
    exact ((iterate_next_antitone hanti x (h₁ a)).trans (h a x ha)).trans (by linarith [h₂ a])
  let q := max ((1 + κ) / 2) (1 - ε)
  have hq₀ : 0 < q := lt_max_of_lt_left (by linarith)
  have hq₁ : q < 1 := max_lt (by linarith) (by linarith)
  have hround (x) : (next τ ρ)^[K + 1] (low τ η) x ≤ q * low τ η x := by
    rcases (low_le_one (τ := τ) (η := η) (x := x)).lt_or_eq with h | h
    · refine (iterate_next_antitone hanti x (Nat.le_add_left 1 K)).trans ((hstep x h).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (low_nonneg hη)
    · rw [h, mul_one]
      exact (iterate_next_antitone hanti x K.le_succ).trans ((hK x).trans (le_max_right _ _))
  have hpow (m : ℕ) (x) : (next τ ρ)^[(K + 1) * m] (low τ η) x ≤ q ^ m := by
    induction m generalizing x with
    | zero => simpa using low_le_one
    | succ m ih =>
      rw [mul_add, mul_one, Function.iterate_add_apply, pow_succ']
      refine (iterate_next_mono hround _ x).trans ?_
      rw [iterate_next_mul]
      exact mul_le_mul_of_nonneg_left (ih x) hq₀.le
  -- Write the rate for single rounds.
  let s : ℝ := q ^ ((K + 1 : ℕ) : ℝ)⁻¹
  have hs : s ^ (K + 1) = q := Real.rpow_inv_natCast_pow hq₀.le K.succ_ne_zero
  have hs₀ : 0 < s := Real.rpow_pos_of_pos hq₀ _
  have hs₁ : s < 1 := Real.rpow_lt_one hq₀.le hq₁ (by positivity)
  refine ⟨q⁻¹, s, hs₀, hs₁, fun x t => ?_⟩
  have h₁ := iterate_next_antitone hanti x (Nat.mul_div_le t (K + 1))
  refine h₁.trans ((hpow _ x).trans ?_)
  rw [← div_eq_inv_mul, le_div_iff₀ hq₀, ← pow_succ, ← hs, ← pow_mul]
  exact pow_le_pow_of_le_one hs₀.le hs₁.le (Nat.lt_mul_div_succ t K.succ_pos).le

/-- **The players settle.** Suppose that each profile has a path to a profile that reinforces
itself. Then after `t` rounds, the strategies are close to such a profile. The probability of the
opposite goes to zero exponentially. The bound holds for all distances `δ` and for all first
strategies. -/
theorem exists_far_le (hτ : CanSettle τ) (hρ : ∀ a i, ρ a i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x t, ∀ δ > 0, δ ≤ 1 →
      eventWeight (law τ ρ x t) {y | ∀ a, τ a = a → ¬Close δ a y} ≤ C * q ^ t / √δ := by
  obtain ⟨r, κ, η, hr, hr', hκ, hκ₀, hκ₁, hη, hη₁, hη'⟩ := exists_constants hρ
  obtain ⟨C, q, hq₀, hq₁, h⟩ := exists_low_le hτ hr hr' hκ hκ₀ hκ₁ hη hη'
  refine ⟨C, q, hq₀, hq₁, fun x t δ hδ hδ₁ => ?_⟩
  have hs := Real.sqrt_pos.2 hδ
  rw [le_div_iff₀ hs]
  refine le_trans ?_ (h x t)
  rw [← iConvexComb_law, eventWeight, mul_comm, ← iConvexComb_const_mul]
  refine iConvexComb_mono fun y _ => ?_
  by_cases hy : y ∈ {y | ∀ a, τ a = a → ¬Close δ a y}
  · rw [Set.indicator_of_mem hy, mul_one]
    exact sqrt_le_low hη (by linarith) hδ₁ hy
  · rw [Set.indicator_of_notMem hy, mul_zero]
    exact low_nonneg hη

/-- **Each such profile is possible.** Let `a` be a profile that reinforces itself. If the first
strategies use all actions of `a`, then there is a positive probability that the players settle
there. -/
theorem exists_forall_le_close (hτ : CanSettle τ) (hρ : ∀ a i, ρ a i ∈ Set.Ioo (0 : ℝ) 1)
    (ha : τ a = a) (hx : ∀ i, 0 < (x i).weights (a i)) :
    ∃ ε > 0, ∀ δ > 0, ∀ᶠ t in atTop, ε ≤ eventWeight (law τ ρ x t) {y | Close δ a y} := by
  obtain ⟨r, κ, η, hr, hr', hκ, hκ₀, hκ₁, hη, hη₁, hη'⟩ := exists_constants hρ
  obtain ⟨C, q, hq₀, hq₁, h⟩ := exists_low_le hτ hr hr' hκ hκ₀ hκ₁ hη hη'
  obtain ⟨δ₀, hδ₀, hδ₀₁, hxδ⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ i, δ ≤ (x i).weights (a i) := by
    rcases isEmpty_or_nonempty N with he | he
    · exact ⟨1, one_pos, le_rfl, fun i => (he.false i).elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => (x i).weights (a i)
      exact ⟨_, hx i, (x i).weights_apply_le_one _, hi⟩
  obtain ⟨k, ε, hε, hk⟩ := exists_iterate_le ha hr hr' hκ hκ₀ hκ₁ hη .refl δ₀ hδ₀ hδ₀₁
  have hρ' (i) : ρ a i ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hρ a i)
  refine ⟨ε / 2, half_pos hε, fun δ hδ => ?_⟩
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ₁ : δ' ≤ 1 := min_le_right _ _
  have hs := Real.sqrt_pos.2 hδ'
  have hlim : Tendsto (fun t : ℕ => (√δ')⁻¹ * (C * q ^ t)) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).const_mul C).const_mul (√δ')⁻¹
  filter_upwards [hlim.eventually_lt_const (half_pos hε), eventually_ge_atTop k] with t h₁ h₂
  have h₃ : (law τ ρ x t).iConvexComb (level η a) ≤ 1 - ε := by
    rw [iConvexComb_law]
    exact (iterate_next_antitone (next_level_le_self ha hρ' (hκ a) hη hη' hκ₁.le) x h₂).trans
      (hk x hxδ)
  have h₄ := h x t
  rw [← iConvexComb_law] at h₄
  have h₅ : (law τ ρ x t).iConvexComb (fun _ => (1 : ℝ)) ≤ (law τ ρ x t).iConvexComb fun y =>
      (level η a y + {y | Close δ a y}.indicator (fun _ => 1) y) + (√δ')⁻¹ * low τ η y := by
    refine iConvexComb_mono fun y _ => ?_
    have h₀ := level_nonneg (a := a) (x := y) hη
    have h₀' : 0 ≤ (√δ')⁻¹ * low τ η y := mul_nonneg (by positivity) (low_nonneg hη)
    by_cases hy : y ∈ {y | Close δ a y}
    · rw [Set.indicator_of_mem hy]
      linarith
    rw [Set.indicator_of_notMem hy, add_zero]
    have hy' : ¬Close δ' a y := fun hc => hy fun i => by
      linarith [hc i, min_le_left δ 1]
    have hone (h : √δ' ≤ low τ η y) : 1 ≤ (√δ')⁻¹ * low τ η y := by
      rwa [← div_eq_inv_mul, one_le_div hs]
    rcases low_eq (τ := τ) (η := η) (x := y) with h' | ⟨b, hb, h'⟩
    · linarith [hone ((Real.sqrt_le_one.2 hδ₁).trans_eq h'.symm)]
    by_cases hba : b = a
    · subst hba
      linarith [hone ((sqrt_le_level hη (by linarith) hδ₁ hy').trans_eq h'.symm)]
    · rcases lt_or_ge (gap b y) η with hg | hg
      · -- The strategies are close to another profile.
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hba
        have h₆ : (y i).weights (b i) + (y i).weights (a i) ≤ 1 := by
          classical
          let := Fintype.ofFinite (A i)
          rw [← (y i).total_of_fintype, ← Finset.sum_pair hi]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun c _ _ => (y i).weights_nonneg c
        have hle {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) : z ≤ √z :=
          Real.le_sqrt_of_sq_le (by nlinarith)
        have h₇ := (hle (sub_nonneg.2 ((y i).weights_apply_le_one (b i)))
          (by linarith [(y i).weights_nonneg (b i)])).trans (sqrt_le_gap (a := b) (x := y) i)
        have h₈ := (hle (sub_nonneg.2 ((y i).weights_apply_le_one (a i)))
          (by linarith [(y i).weights_nonneg (a i)])).trans (sqrt_le_gap (a := a) (x := y) i)
        have h₉ : level η a y = 1 := min_eq_right ((one_le_div hη).2 (by linarith))
        linarith
      · rw [level, min_eq_right ((one_le_div hη).2 hg)] at h'
        linarith [hone ((Real.sqrt_le_one.2 hδ₁).trans_eq h'.symm)]
  rw [iConvexComb_const, iConvexComb_add, iConvexComb_add, iConvexComb_const_mul] at h₅
  have h₆ := mul_le_mul_of_nonneg_left h₄ (inv_nonneg.2 hs.le)
  rw [eventWeight]
  linarith

end Main

/-! ### Cross learning -/

/-- **Cross learning always settles.** In each round, the strategy of each player moves towards the
own last action, and the payoff says how far. If all payoffs are between zero and one, then the
strategies come close to a pure profile. The probability of the opposite goes to zero
exponentially.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.10). There, the text says that this rule does not converge in general. -/
theorem exists_far_le_cross {G : StrategicGame N ℝ} [∀ i, Finite (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (hG : ∀ a i, G.payoff a i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : ∀ i, MixedStrategy (G.strategy i)) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (law id G.payoff x t) {y | ∀ a, ¬Close δ a y} ≤ C * q ^ t / √δ := by
  obtain ⟨C, q, hq₀, hq₁, h⟩ := exists_far_le (τ := id) (fun a => ⟨a, rfl, .refl⟩) hG
  refine ⟨C, q, hq₀, hq₁, fun x t δ hδ hδ₁ => ?_⟩
  simpa using h x t δ hδ hδ₁

/-- With cross learning, the players can settle at each profile that has a positive probability at
the start. -/
theorem exists_forall_le_close_cross {G : StrategicGame N ℝ} [∀ i, Finite (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (hG : ∀ a i, G.payoff a i ∈ Set.Ioo (0 : ℝ) 1)
    {x : ∀ i, MixedStrategy (G.strategy i)} {a : G.Profile} (hx : ∀ i, 0 < (x i).weights (a i)) :
    ∃ ε > 0, ∀ δ > 0, ∀ᶠ t in atTop,
      ε ≤ eventWeight (law id G.payoff x t) {y | Close δ a y} :=
  exists_forall_le_close (τ := id) (fun a => ⟨a, rfl, .refl⟩) hG rfl hx

/-! ### The rule of Bush and Mosteller -/

section BushMosteller

variable {u : (N → Bool) → N → ℝ} {M l : N → ℝ} {a : N → Bool}

/-- The stimulus of a player with the aspiration level `M i` after the profile `a`: the difference
between the payoff and this level, divided by the largest possible distance.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.8). -/
@[expose] noncomputable def stimulus (u : (N → Bool) → N → ℝ) (M : N → ℝ) (a : N → Bool) (i : N) :
    ℝ :=
  (u a i - M i) / ⨆ b, |u b i - M i|

/-- A player whose payoff reaches the aspiration level moves towards the own last action. A
disappointed player moves towards the other action. -/
@[expose] noncomputable def goal (u : (N → Bool) → N → ℝ) (M : N → ℝ) (a : N → Bool) (i : N) :
    Bool :=
  if M i ≤ u a i then a i else !a i

/-- The size of the change is the learning rate `l i` times the absolute value of the stimulus. -/
@[expose] noncomputable def speed (u : (N → Bool) → N → ℝ) (M l : N → ℝ) (a : N → Bool) (i : N) :
    ℝ :=
  l i * |stimulus u M a i|

omit [Fintype N] [DecidableEq N] in
private theorem abs_sub_le_iSup [Finite N] (a : N → Bool) (i : N) :
    |u a i - M i| ≤ ⨆ b, |u b i - M i| :=
  le_ciSup (f := fun b => |u b i - M i|) (Set.finite_range _).bddAbove a

omit [Fintype N] [DecidableEq N] in
/-- The stimulus is between `-1` and `1`. -/
theorem abs_stimulus_le_one [Finite N] (a : N → Bool) (i : N) : |stimulus u M a i| ≤ 1 := by
  rw [stimulus, abs_div, abs_of_nonneg ((abs_nonneg _).trans (abs_sub_le_iSup a i))]
  exact div_le_one_of_le₀ (abs_sub_le_iSup a i) ((abs_nonneg _).trans (abs_sub_le_iSup a i))

omit [Fintype N] [DecidableEq N] in
private theorem speed_mem_Ioo [Finite N] (hM : ∀ a i, u a i ≠ M i)
    (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1) (a : N → Bool) (i : N) :
    speed u M l a i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h₁ : 0 < |u a i - M i| := abs_pos.2 (sub_ne_zero.2 (hM a i))
  have h₂ : 0 < |stimulus u M a i| :=
    abs_pos.2 (div_ne_zero (sub_ne_zero.2 (hM a i)) (h₁.trans_le (abs_sub_le_iSup a i)).ne')
  exact ⟨mul_pos (hl i).1 h₂, (mul_le_of_le_one_right (hl i).1.le
    (abs_stimulus_le_one a i)).trans_lt (hl i).2⟩

omit [Fintype N] [DecidableEq N] in
/-- The rule in the form of the book: the new probability of the last action.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.9). -/
theorem weights_revise_goal [Finite N] (hl : ∀ i, l i ∈ Set.Icc (0 : ℝ) 1)
    (x : N → MixedStrategy Bool) (a : N → Bool) (i : N) :
    (revise (A := fun _ => Bool) (goal u M) (speed u M l) x a i).weights (a i) =
      if 0 ≤ stimulus u M a i
        then (x i).weights (a i) + l i * stimulus u M a i * (1 - (x i).weights (a i))
        else (x i).weights (a i) + l i * stimulus u M a i * (x i).weights (a i) := by
  have hs := abs_stimulus_le_one (u := u) (M := M) a i
  have hD : 0 ≤ ⨆ b, |u b i - M i| := (abs_nonneg _).trans (abs_sub_le_iSup a i)
  rw [weights_revise (A := fun _ => Bool)
    ⟨mul_nonneg (hl i).1 (abs_nonneg _), (mul_le_of_le_one_right (hl i).1 hs).trans (hl i).2⟩]
  rcases le_or_gt (M i) (u a i) with h | h
  · have h₁ : 0 ≤ stimulus u M a i := div_nonneg (sub_nonneg.2 h) hD
    rw [ite_eq_left h₁, goal, ite_eq_left h, StdSimplex.weights_single, Finsupp.single_eq_same,
      speed, abs_of_nonneg h₁]
    ring
  · have h₀ : 0 < ⨆ b, |u b i - M i| :=
      (abs_pos.2 (sub_neg.2 h).ne).trans_le (abs_sub_le_iSup a i)
    have h₁ : stimulus u M a i < 0 := div_neg_of_neg_of_pos (sub_neg.2 h) h₀
    rw [ite_eq_right h₁.not_ge, goal, ite_eq_right h.not_ge, StdSimplex.weights_single,
      Finsupp.single_eq_of_ne (by simp), speed, abs_of_neg h₁]
    ring

omit [Fintype N] [DecidableEq N] in
/-- A profile reinforces itself if and only if nobody is disappointed. -/
theorem goal_eq_self_iff : goal u M a = a ↔ ∀ i, M i ≤ u a i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  by_cases h : M i ≤ u a i <;> simp [goal, h]

omit [Fintype N] [DecidableEq N] in
/-- **Low aspirations.** If each player has an action that always gives more than the aspiration
level, then the players can always settle. -/
theorem canSettle_of_low [Finite N] (h : ∀ i, ∃ c, ∀ a, a i = c → M i < u a i) :
    CanSettle (A := fun _ => Bool) (goal u M) := by
  classical
  let := Fintype.ofFinite N
  choose c hc using h
  intro a
  induction hn : (Finset.univ.filter fun i => a i ≠ c i).card using Nat.strong_induction_on
    generalizing a with
  | _ n ih =>
    by_cases ha : goal u M a = a
    · exact ⟨a, ha, .refl⟩
    · have hgoal (i : N) (hi : goal u M a i ≠ a i) : a i ≠ c i ∧ goal u M a i = c i := by
        have h₁ : ¬M i ≤ u a i := fun h => hi (by rw [goal, ite_eq_left h])
        have h₂ : a i ≠ c i := fun h => h₁ (hc i a h).le
        refine ⟨h₂, ?_⟩
        rw [goal, ite_eq_right h₁]
        exact Bool.not_eq.2 h₂
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      have hlt : (Finset.univ.filter fun i => goal u M a i ≠ c i).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun he => ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_cases hj' : goal u M a j = a j
          · rwa [hj'] at hj
          · exact (hgoal j hj').1
        · have h₁ : i ∈ Finset.univ.filter fun i => a i ≠ c i := by simp [(hgoal i hi).1]
          rw [← he] at h₁
          simp [(hgoal i hi).2] at h₁
      obtain ⟨b, hb, hab⟩ := ih _ hlt (goal u M a) rfl
      exact ⟨b, hb, .head (fun _ => .inr rfl) hab⟩

/-- **High aspirations.** Let two players have aspiration levels such that each action can
disappoint its player. If some profile satisfies both players, then they can always settle. -/
theorem canSettle_of_high {u : (Fin 2 → Bool) → Fin 2 → ℝ} {M : Fin 2 → ℝ}
    (h : ∀ i c, ∃ a : Fin 2 → Bool, a i = c ∧ u a i < M i) {s : Fin 2 → Bool}
    (hs : ∀ i, M i ≤ u s i) : CanSettle (A := fun _ => Bool) (goal u M) := by
  have heq (a b : Fin 2 → Bool) (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) : a = b := by
    funext i
    fin_cases i <;> assumption
  -- A step in which only disappointed players change.
  have hmove (a b : Fin 2 → Bool) (h₀ : b 0 = a 0 ∨ u a 0 < M 0) (h₁ : b 1 = a 1 ∨ u a 1 < M 1) :
      Moves (A := fun _ => Bool) (goal u M) a b := by
    have key (i : Fin 2) (h : b i = a i ∨ u a i < M i) : b i = a i ∨ b i = goal u M a i := by
      rcases h with h | h
      · exact .inl h
      · rw [goal, ite_eq_right h.not_ge]
        cases b i <;> cases a i <;> simp
    intro i
    fin_cases i
    · exact key 0 h₀
    · exact key 1 h₁
  let a₁ : Fin 2 → Bool := ![!s 0, s 1]
  let a₂ : Fin 2 → Bool := ![s 0, !s 1]
  let a₃ : Fin 2 → Bool := ![!s 0, !s 1]
  -- If one player leaves `s`, then the other one is disappointed.
  have h₂ : u a₂ 0 < M 0 := by
    obtain ⟨a, ha, h'⟩ := h 0 (s 0)
    have : a = a₂ := heq _ _ ha (Bool.eq_not.2 fun h₁ => (heq a s ha h₁ ▸ h').not_ge (hs 0))
    rwa [← this]
  have h₁ : u a₁ 1 < M 1 := by
    obtain ⟨a, ha, h'⟩ := h 1 (s 1)
    have : a = a₁ := heq _ _ (Bool.eq_not.2 fun h₀ => (heq a s h₀ ha ▸ h').not_ge (hs 1)) ha
    rwa [← this]
  have h₃ : u a₁ 0 < M 0 ∨ u a₃ 0 < M 0 := by
    obtain ⟨a, ha, h'⟩ := h 0 (!s 0)
    by_cases hc : a 1 = s 1
    · exact .inl ((heq a a₁ ha hc) ▸ h')
    · exact .inr ((heq a a₃ ha (Bool.eq_not.2 hc)) ▸ h')
  have h₄ : u a₂ 1 < M 1 ∨ u a₃ 1 < M 1 := by
    obtain ⟨a, ha, h'⟩ := h 1 (!s 1)
    by_cases hc : a 0 = s 0
    · exact .inl ((heq a a₂ hc ha) ▸ h')
    · exact .inr ((heq a a₃ (Bool.eq_not.2 hc) ha) ▸ h')
  have hs' : goal u M s = s := goal_eq_self_iff.2 hs
  have settle₃ : ∃ b, goal u M b = b ∧
      Relation.ReflTransGen (Moves (A := fun _ => Bool) (goal u M)) a₃ b := by
    by_cases h₅ : u a₃ 0 < M 0
    · rcases h₄ with h₆ | h₆
      · exact ⟨s, hs', .head (hmove a₃ a₂ (.inr h₅) (.inl rfl))
          (.single (hmove a₂ s (.inl rfl) (.inr h₆)))⟩
      · exact ⟨s, hs', .single (hmove a₃ s (.inr h₅) (.inr h₆))⟩
    · by_cases h₆ : u a₃ 1 < M 1
      · exact ⟨s, hs', .head (hmove a₃ a₁ (.inl rfl) (.inr h₆))
          (.single (hmove a₁ s (.inr (h₃.resolve_right h₅)) (.inl rfl)))⟩
      · refine ⟨a₃, goal_eq_self_iff.2 fun i => ?_, .refl⟩
        fin_cases i
        · exact not_lt.1 h₅
        · exact not_lt.1 h₆
  intro a
  by_cases h₅ : a 0 = s 0 <;> by_cases h₆ : a 1 = s 1
  · exact ⟨s, hs', heq a s h₅ h₆ ▸ .refl⟩
  · obtain rfl : a = a₂ := heq _ _ h₅ (Bool.eq_not.2 h₆)
    rcases h₄ with h₇ | h₇
    · exact ⟨s, hs', .single (hmove a₂ s (.inl rfl) (.inr h₇))⟩
    · obtain ⟨b, hb, h₈⟩ := settle₃
      exact ⟨b, hb, .head (hmove a₂ a₃ (.inr h₂) (.inl rfl)) h₈⟩
  · obtain rfl : a = a₁ := heq _ _ (Bool.eq_not.2 h₅) h₆
    rcases h₃ with h₇ | h₇
    · exact ⟨s, hs', .single (hmove a₁ s (.inr h₇) (.inl rfl))⟩
    · obtain ⟨b, hb, h₈⟩ := settle₃
      exact ⟨b, hb, .head (hmove a₁ a₃ (.inl rfl) (.inr h₁)) h₈⟩
  · obtain rfl : a = a₃ := heq _ _ (Bool.eq_not.2 h₅) (Bool.eq_not.2 h₆)
    exact settle₃

/-- **The rule of Bush and Mosteller settles.** Suppose that no payoff is equal to the aspiration
level. If the players can settle, then after `t` rounds, the strategies are close to a profile in
which everybody gets more than the aspiration level. The probability of the opposite goes to zero
exponentially. By `canSettle_of_low` and `canSettle_of_high`, this contains the cases of the
reference.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Propositions
165 and 166(a), which are due to Izquierdo, Izquierdo, Gotts & Polhill (2007). -/
theorem exists_far_le_goal (hM : ∀ a i, u a i ≠ M i) (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1)
    (h : CanSettle (A := fun _ => Bool) (goal u M)) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : N → MixedStrategy Bool) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (law (A := fun _ => Bool) (goal u M) (speed u M l) x t)
        {y | ∀ a, (∀ i, M i < u a i) → ¬Close δ a y} ≤ C * q ^ t / √δ := by
  have := exists_far_le (A := fun _ => Bool) h (speed_mem_Ioo hM hl)
  simpa only [goal_eq_self_iff, fun (a : N → Bool) i => (hM a i).symm.le_iff_lt] using this

/-- If the first strategies use all actions of a profile in which everybody gets more than the
aspiration level, then the players settle there with a positive probability.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Propositions
165 and 166(a). -/
theorem exists_forall_le_close_goal (hM : ∀ a i, u a i ≠ M i)
    (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1) (h : CanSettle (A := fun _ => Bool) (goal u M))
    (ha : ∀ i, M i < u a i) {x : N → MixedStrategy Bool} (hx : ∀ i, 0 < (x i).weights (a i)) :
    ∃ ε > 0, ∀ δ > 0, ∀ᶠ t in atTop, ε ≤
      eventWeight (law (A := fun _ => Bool) (goal u M) (speed u M l) x t) {y | Close δ a y} :=
  exists_forall_le_close (A := fun _ => Bool) h (speed_mem_Ioo hM hl)
    (goal_eq_self_iff.2 fun i => (ha i).le) hx

end BushMosteller

end

end GameTheoryLib.Reinforcement
