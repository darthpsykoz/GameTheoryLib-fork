module

public import GameTheoryLib.Information.Bayesian.Subjective
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The electronic mail game

Two players want to choose the same action, but the right action depends on the state of nature. In
the normal state, they should both choose `A`. In the unusual state, they should both choose `B`.
It is bad to choose `B` if the other player chooses `A`. Only the first player knows the state. If
it is unusual, then a computer sends a message to the other player. Each message that arrives is
confirmed by a new message, and so on, until some message is lost.

After many messages, both players know that the state is unusual, both know that both know it, and
so on, for many steps (`iterate_believes`). But it is never a common belief
(`not_isCommonBelief`). This changes the result completely: if the first player chooses `A` in the
normal state, then both players always choose `A` in equilibrium, for any number of messages
(`isBayesianEquilibrium_iff`, `isBayesianEquilibrium_mail_iff`).

The reason is a chain. Suppose that the last message from a player has not been confirmed. Then it
is more likely that this message was lost than that the answer was lost. So the player thinks that
the other one has probably seen one message less. If the other player chooses `A` in this case,
then `B` is too risky.

The proof only uses that a larger number of messages is less likely. So we first take any law of
the number of messages with this property, and then the law from the story (`mail`).

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 9.46, after Rubinstein
(1989).
-/

namespace GameTheoryLib.Examples.ElectronicMail

public section

open Convexity MathlibExtras SubjectiveGame Finset

/-! ### The game -/

/-- What a player with the action `a` gets, if the other player chooses `b` and `n` messages are
sent. The action `A` is `true`, and `B` is `false`. The state is normal if `n = 0`. The number
`r i u` is the payoff of player `i` for choosing `A` alone, where `u` says if the state is unusual.
-/
@[expose] def pay (L M : ℝ) (r : Bool → Bool → ℝ) (n : ℕ) (i a b : Bool) : ℝ :=
  if a then if b then if n = 0 then M else 0 else r i (n ≠ 0)
  else if b then -L else if n = 0 then 0 else M

/-- The player `true` is the first player, who sends the messages with the numbers `1, 3, 5, …`. The
type is the number of messages that the player has sent, or has received in the case of the second
player. -/
@[expose] def type (i : Bool) (n : ℕ) : ℕ := (n + if i then 1 else 0) / 2

/-- The smaller one of the two numbers of messages that a type considers possible. -/
@[expose] def low (i : Bool) (τ : ℕ) : ℕ := 2 * τ - if i then 1 else 0

/-- The beliefs of a type add up to one. -/
theorem weight_add {P : ℕ → ℝ} (hP : ∀ n, 0 < P n) (n : ℕ) :
    P n / (P n + P (n + 1)) + P (n + 1) / (P n + P (n + 1)) = 1 := by
  rw [← add_div, div_self (add_pos (hP n) (hP (n + 1))).ne']

/-- The game in which `P n` is the probability that `n` messages are sent. The type `0` of the first
player knows that the state is normal. Each other type does not know if the last message from this
player was lost or the answer. -/
@[expose] noncomputable def game (P : ℕ → ℝ) (hP : ∀ n, 0 < P n) (L M : ℝ)
    (r : Bool → Bool → ℝ) : SubjectiveGame Bool ℕ fun _ => ℕ where
  type := type
  belief i τ := if i ∧ τ = 0 then .single 0 else
    .duple (low i τ) (low i τ + 1)
      (div_nonneg (hP _).le (add_pos (hP _) (hP _)).le)
      (div_nonneg (hP _).le (add_pos (hP _) (hP _)).le)
      (weight_add hP (low i τ))
  type_eq i τ n h := by
    split_ifs at h with h₀
    · obtain ⟨rfl, rfl⟩ := h₀
      have : 0 = n := by simpa [Finsupp.single_apply] using h
      subst this
      rfl
    · have : n = low i τ ∨ n = low i τ + 1 := by
        by_contra hn
        rw [not_or] at hn
        simp [Ne.symm hn.1, Ne.symm hn.2] at h
      cases i <;> simp only [low, type] at * <;> simp at * <;> lia
  action _ _ := Bool
  payoff n a i := pay L M r n i (a i) (a !i)

variable {P : ℕ → ℝ} {hP : ∀ n, 0 < P n} {L M : ℝ} {r : Bool → Bool → ℝ}

/-- The player who cannot distinguish `n` and `n + 1` messages. -/
@[expose] def unsure (n : ℕ) : Bool := n % 2 = 1

private theorem type_unsure (n : ℕ) : type (unsure n) (n + 1) = type (unsure n) n := by
  unfold type unsure
  split_ifs with h <;> simp at h <;> lia

private theorem low_type_unsure (n : ℕ) : low (unsure n) (type (unsure n) n) = n := by
  unfold low type unsure
  split_ifs with h <;> simp at h <;> lia

private theorem type_not_unsure (n : ℕ) : type (!unsure (n + 1)) (n + 1) =
    type (!unsure (n + 1)) n ∧ (!unsure (n + 1)) = unsure n := by
  have h : (!unsure (n + 1)) = unsure n := by
    unfold unsure
    by_cases h : n % 2 = 1
    · simp [h, show (n + 1) % 2 = 0 by lia]
    · simp [h, show (n + 1) % 2 = 1 by lia]
  exact ⟨h ▸ type_unsure n, h⟩

/-- All types are of this form, except the type `0` of the first player. -/
private theorem exists_unsure (i : Bool) (τ : ℕ) :
    (i = true ∧ τ = 0) ∨ ∃ n, i = unsure n ∧ τ = type i n := by
  cases i
  · exact Or.inr ⟨2 * τ, by simp [unsure], by simp [type]⟩
  · rcases τ.eq_zero_or_pos with h | h
    · exact Or.inl ⟨rfl, h⟩
    · refine Or.inr ⟨2 * τ - 1, ?_, ?_⟩
      · simp only [unsure, eq_comm]
        lia
      · simp only [type, ite_true]
        lia

private theorem belief_zero : (game P hP L M r).belief true 0 = .single 0 := by
  simp [game]

private theorem iConvexComb_belief (n : ℕ) (f : ℕ → ℝ) :
    ((game P hP L M r).belief (unsure n) (type (unsure n) n)).iConvexComb f =
      (P n * f n + P (n + 1) * f (n + 1)) / (P n + P (n + 1)) := by
  have h : ¬ (unsure n = true ∧ type (unsure n) n = 0) := by
    rintro ⟨h₁, h₂⟩
    have h₃ : n % 2 = 1 := by simpa [unsure] using h₁
    rw [h₁] at h₂
    simp only [type, ite_true] at h₂
    lia
  classical
  simp only [game, ite_eq_right h]
  rw [iConvexComb_eq_sum, StdSimplex.weights_duple,
    Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), low_type_unsure]
  simp only [smul_eq_mul]
  ring

/-- **The law `P` explains the beliefs.** If a type considers two numbers of messages possible, then
the ratio of the beliefs is the ratio of the probabilities. -/
theorem weights_belief (i : Bool) {n m : ℕ} (h : type i n = type i m) :
    P m * ((game P hP L M r).belief i (type i n)).weights n =
      P n * ((game P hP L M r).belief i (type i n)).weights m := by
  rcases exists_unsure i (type i n) with ⟨rfl, h₀⟩ | ⟨k, rfl, hk⟩
  · have h₁ : n = 0 := by
      simp only [type, ite_true] at h₀
      lia
    have h₂ : m = 0 := by
      rw [h₀] at h
      simp only [type, ite_true] at h
      lia
    rw [h₁, h₂]
  · have h₀ : type (unsure k) k = type (unsure k) m := hk.symm.trans h
    have hmem (j : ℕ) (hj : type (unsure k) k = type (unsure k) j) : j = k ∨ j = k + 1 := by
      unfold type unsure at hj
      split_ifs at hj with h₁ <;> simp at h₁ <;> lia
    have hne : ¬ (unsure k = true ∧ type (unsure k) k = 0) := by
      rintro ⟨h₁, h₂⟩
      have h₃ : k % 2 = 1 := by simpa [unsure] using h₁
      rw [h₁] at h₂
      simp only [type, ite_true] at h₂
      lia
    rw [hk]
    simp only [game, ite_eq_right hne, StdSimplex.weights_duple, low_type_unsure]
    rcases hmem n hk.symm with rfl | rfl <;> rcases hmem m h₀ with rfl | rfl <;>
      simp <;> ring

/-! ### Equilibria -/

/-- The expected payoff of the action `a`. -/
private noncomputable def value (P : ℕ → ℝ) (hP : ∀ n, 0 < P n) (L M : ℝ) (r : Bool → Bool → ℝ)
    (σ : Bool → ℕ → StdSimplex ℝ Bool) (i : Bool) (τ : ℕ) (a : Bool) : ℝ :=
  ((game P hP L M r).belief i τ).iConvexComb fun n =>
    (σ (!i) (type (!i) n)).iConvexComb (pay L M r n i a)

private theorem statePayoff_eq (σ : Bool → ℕ → StdSimplex ℝ Bool) (i : Bool) (n : ℕ) :
    (game P hP L M r).statePayoff σ i n = (σ i (type i n)).iConvexComb fun a =>
      (σ (!i) (type (!i) n)).iConvexComb (pay L M r n i a) := by
  let (j : Bool) : Fintype (((game P hP L M r).stateGame n).strategy j) :=
    inferInstanceAs (Fintype Bool)
  refine (((game P hP L M r).stateGame n).expectedPayoff_eq_sum _ i).trans ?_
  refine (Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _ (fun a : Bool × Bool =>
    (σ true (type true n)).weights a.2 * (σ false (type false n)).weights a.1 *
      pay L M r n i (if i then a.2 else a.1) (if i then a.1 else a.2)) fun a => ?_).trans ?_
  · rw [Fintype.prod_bool]
    cases i <;> rfl
  · simp only [iConvexComb_eq_univ_sum, Fintype.sum_prod_type, Fintype.sum_bool]
    cases i <;> simp <;> ring

private theorem interimPayoff_eq (σ : Bool → ℕ → StdSimplex ℝ Bool) (i : Bool) (τ : ℕ) :
    (game P hP L M r).interimPayoff σ i τ = (σ i τ).iConvexComb (value P hP L M r σ i τ) := by
  refine (iConvexComb_congr fun n hn => ?_).trans (iConvexComb_comm _ _ _)
  rw [statePayoff_eq]
  rw [show type i n = τ from (game P hP L M r).type_eq i τ n hn]

private theorem isBayesianEquilibrium_iff_value (σ : Bool → ℕ → StdSimplex ℝ Bool) :
    (game P hP L M r).IsBayesianEquilibrium σ ↔
      ∀ i τ, ∀ a ∈ (σ i τ).weights.support, ∀ b,
        value P hP L M r σ i τ b ≤ value P hP L M r σ i τ a := by
  have h (i : Bool) (τ : ℕ) (a : Bool) : (game P hP L M r).interimPayoff
      ((game P hP L M r).deviateAt σ i τ (.single a)) i τ = value P hP L M r σ i τ a := by
    refine (interimPayoff_eq (Function.update σ i (Function.update (σ i) τ (.single a))) i τ).trans
      ?_
    rw [Function.update_self, Function.update_self, iConvexComb_single]
    unfold value
    rw [Function.update_of_ne (by simp)]
  refine ⟨fun hσ i τ => (iConvexComb_max_iff _ _).1 fun q => ?_, fun hσ i τ (a : Bool) => ?_⟩
  · rw [← interimPayoff_eq]
    exact (iConvexComb_mono fun a _ => (h i τ a).symm.trans_le (hσ i τ a)).trans_eq
      (iConvexComb_const q _)
  · refine (h i τ a).trans_le ?_
    rw [interimPayoff_eq]
    have := (iConvexComb_max_iff (σ i τ) _).2 (hσ i τ) (.single a)
    rwa [iConvexComb_single] at this

private theorem eq_single {p : StdSimplex ℝ Bool} (h : false ∉ p.weights.support) :
    p = .single true := by
  have h₀ : p.weights false = 0 := Finsupp.notMem_support_iff.1 h
  have h₁ : p.weights true + p.weights false = 1 := by
    have := p.total
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool] at this
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
  cases a
  · simp [h₀]
  · simp only [StdSimplex.weights_single, Finsupp.single_eq_same]
    linarith

/-- **The chain.** If the other player chooses `A` after `n` messages, then a player who considers
`n` and `n + 1` messages possible chooses `A`. -/
private theorem eq_single_of_unsure (hL : 0 ≤ L) (hM : 0 < M) (hr : ∀ i u, 0 ≤ r i u)
    (hLM : ∀ n, M * P (n + 1) < L * P n) {σ : Bool → ℕ → StdSimplex ℝ Bool}
    (hσ : (game P hP L M r).IsBayesianEquilibrium σ) (n : ℕ)
    (h : σ (!unsure n) (type (!unsure n) n) = .single true) :
    σ (unsure n) (type (unsure n) n) = .single true := by
  refine eq_single fun hf => ?_
  have h₁ := (isBayesianEquilibrium_iff_value σ).1 hσ _ _ _ hf true
  have hpos := add_pos (hP n) (hP (n + 1))
  rw [value, value, iConvexComb_belief, iConvexComb_belief, div_le_div_iff_of_pos_right hpos, h,
    iConvexComb_single, iConvexComb_single] at h₁
  have h₂ : 0 ≤ (σ (!unsure n) (type (!unsure n) (n + 1))).iConvexComb
      (pay L M r (n + 1) (unsure n) true) := by
    refine (iConvexComb_const _ (0 : ℝ)).symm.trans_le (iConvexComb_mono fun b _ => ?_)
    cases b <;> simp [pay, hr]
  have h₃ : (σ (!unsure n) (type (!unsure n) (n + 1))).iConvexComb
      (pay L M r (n + 1) (unsure n) false) ≤ M := by
    refine (iConvexComb_mono fun b _ => ?_).trans_eq (iConvexComb_const _ M)
    cases b <;> simp [pay]
    linarith
  have h₄ : 0 ≤ pay L M r n (unsure n) true true := by
    unfold pay
    split_ifs <;> simp_all [hM.le]
  have h₅ : pay L M r n (unsure n) false true = -L := by simp [pay]
  rw [h₅] at h₁
  have := hLM n
  nlinarith [mul_nonneg (hP n).le h₄, mul_nonneg (hP (n + 1)).le h₂,
    mul_le_mul_of_nonneg_left h₃ (hP (n + 1)).le]

/-- **Almost common knowledge is not enough.** Let `M P (n + 1) < L P n` for all `n`. Then there is
exactly one equilibrium in which the first player chooses `A` if there is no message: both players
always choose `A`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 9.46(b). -/
theorem isBayesianEquilibrium_iff (hL : 0 ≤ L) (hM : 0 < M) (hr : ∀ i u, 0 ≤ r i u)
    (hLM : ∀ n, M * P (n + 1) < L * P n) (σ : Bool → ℕ → StdSimplex ℝ Bool) :
    ((game P hP L M r).IsBayesianEquilibrium σ ∧ σ true 0 = .single true) ↔
      ∀ i τ, σ i τ = .single true := by
  constructor
  · rintro ⟨hσ, h₀⟩
    have key (n : ℕ) : ∀ i, σ i (type i n) = .single true := by
      induction n with
      | zero =>
        intro i
        cases i
        · exact eq_single_of_unsure hL hM hr hLM hσ 0 h₀
        · exact h₀
      | succ n ih =>
        have h₁ : σ (!unsure (n + 1)) (type (!unsure (n + 1)) (n + 1)) = .single true := by
          rw [(type_not_unsure n).1]
          exact ih _
        intro i
        by_cases hi : i = unsure (n + 1)
        · subst hi
          exact eq_single_of_unsure hL hM hr hLM hσ _ h₁
        · rwa [Bool.eq_not_of_ne hi]
    intro i τ
    rcases exists_unsure i τ with ⟨rfl, rfl⟩ | ⟨n, -, rfl⟩
    · exact h₀
    · exact key n i
  · intro h
    refine ⟨(isBayesianEquilibrium_iff_value σ).2 fun i τ a ha b => ?_, h _ _⟩
    have ha : a = true := by
      rw [h] at ha
      simpa [Finsupp.single_apply, eq_comm] using ha
    subst ha
    refine iConvexComb_mono fun n _ => ?_
    rw [h, iConvexComb_single, iConvexComb_single]
    cases b
    · have h₁ : pay L M r n i false true = -L := by simp [pay]
      have h₂ : 0 ≤ pay L M r n i true true := by
        by_cases hn : n = 0 <;> simp [pay, hn, hM.le]
      linarith
    · exact le_rfl

/-- If `A` is good for the first player in the normal state even without the other player, then the
first player chooses `A` there. So there is exactly one equilibrium. -/
theorem isBayesianEquilibrium_iff_of_pos (hL : 0 ≤ L) (hM : 0 < M) (hr : ∀ i u, 0 ≤ r i u)
    (hr' : 0 < r true false) (hLM : ∀ n, M * P (n + 1) < L * P n)
    (σ : Bool → ℕ → StdSimplex ℝ Bool) :
    (game P hP L M r).IsBayesianEquilibrium σ ↔ ∀ i τ, σ i τ = .single true := by
  rw [← isBayesianEquilibrium_iff (hP := hP) hL hM hr hLM σ, iff_self_and]
  intro hσ
  refine eq_single fun hf => ?_
  have h₁ := (isBayesianEquilibrium_iff_value σ).1 hσ _ _ _ hf true
  rw [value, value, belief_zero, iConvexComb_single, iConvexComb_single] at h₁
  have h₂ : min M (r true false) ≤ (σ (!true) (type (!true) 0)).iConvexComb
      (pay L M r 0 true true) := by
    refine (iConvexComb_const _ _).symm.trans_le (iConvexComb_mono fun b _ => ?_)
    cases b <;> simp [pay]
  have h₃ : (σ (!true) (type (!true) 0)).iConvexComb (pay L M r 0 true false) ≤ 0 := by
    refine (iConvexComb_mono fun b _ => ?_).trans_eq (iConvexComb_const _ (0 : ℝ))
    cases b <;> simp [pay, hL]
  linarith [lt_min hM hr']

/-- If both players know that the state is unusual, then it is an equilibrium that both choose `B`.
-/
theorem isNashEquilibrium_stateGame (hrM : ∀ i, r i true ≤ M) {n : ℕ} (hn : n ≠ 0) :
    ((game P hP L M r).stateGame n).IsNashEquilibrium fun _ => false := by
  intro i (a : Bool)
  change pay L M r n i (Function.update (fun _ => false) i a i)
    (Function.update (fun _ => false) i a !i) ≤ pay L M r n i false false
  rw [Function.update_self, Function.update_of_ne (by simp)]
  cases a
  · exact le_rfl
  · simpa [pay, hn] using hrM i

/-! ### What the players know -/

/-- The players do not know if the last message from `unsure n` or the answer was lost. -/
private theorem possible_unsure (n : ℕ) :
    (game P hP L M r).beliefSpace.possible (unsure n) n = {n, n + 1} := by
  have hne : ¬ (unsure n = true ∧ type (unsure n) n = 0) := by
    rintro ⟨h₁, h₂⟩
    have h₃ : n % 2 = 1 := by simpa [unsure] using h₁
    rw [h₁] at h₂
    simp only [type, ite_true] at h₂
    lia
  have h₁ := (div_pos (hP n) (add_pos (hP n) (hP (n + 1)))).ne'
  have h₂ := (div_pos (hP (n + 1)) (add_pos (hP n) (hP (n + 1)))).ne'
  ext m
  change ((game P hP L M r).belief (unsure n) (type (unsure n) n)).weights m ≠ 0 ↔ _
  simp only [game, ite_eq_right hne, StdSimplex.weights_duple, low_type_unsure, Finsupp.add_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h₃ : m = n
  · subst h₃
    simpa using h₁
  · by_cases h₄ : m = n + 1
    · subst h₄
      simpa using h₂
    · simp [h₃, h₄]

private theorem possible_not_unsure (n : ℕ) :
    (game P hP L M r).beliefSpace.possible (!unsure (n + 1)) (n + 1) = {n, n + 1} := by
  rw [← possible_unsure (P := P) (hP := hP) (L := L) (M := M) (r := r) n, (type_not_unsure n).2]
  change {m | ((game P hP L M r).belief _ (type (unsure n) (n + 1))).weights m ≠ 0} = _
  rw [type_unsure]
  rfl

private theorem possible_zero :
    (game P hP L M r).beliefSpace.possible true 0 = {0} := by
  ext m
  change ((game P hP L M r).belief true 0).weights m ≠ 0 ↔ m = 0
  rw [belief_zero, StdSimplex.weights_single, Finsupp.single_apply_ne_zero]
  simp

/-- **Almost common knowledge.** Both believe that both believe … that the state is unusual, in `k`
steps, if and only if more than `k` messages are sent. -/
theorem iterate_believes (k : ℕ) :
    (fun A => ⋂ i, (game P hP L M r).beliefSpace.believes i A)^[k] {n | 0 < n} = {n | k < n} := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext n
    rw [Set.mem_iInter]
    change (∀ i, (game P hP L M r).beliefSpace.possible i n ⊆ {n | k < n}) ↔ k + 1 < n
    cases n with
    | zero =>
      refine ⟨fun h => ?_, fun h => absurd h (by lia)⟩
      have h₀ := h true
      rw [possible_zero] at h₀
      exact absurd (h₀ rfl) (Nat.not_lt_zero k)
    | succ n =>
      constructor
      · intro h
        have h₀ := h !unsure (n + 1)
        rw [possible_not_unsure] at h₀
        exact Nat.succ_lt_succ (h₀ (Set.mem_insert n _))
      · intro h i m hm
        have hm : m = n ∨ m = n + 1 ∨ m = n + 2 := by
          by_cases hi : i = unsure (n + 1)
          · rw [hi, possible_unsure] at hm
            exact Or.inr hm
          · rw [Bool.eq_not_of_ne hi, possible_not_unsure] at hm
            exact hm.imp_right Or.inl
        change k < m
        lia

/-- It is never a common belief that the state is unusual. -/
theorem not_isCommonBelief (n : ℕ) :
    ¬ (game P hP L M r).beliefSpace.IsCommonBelief {n | 0 < n} n := by
  rw [BeliefSpace.isCommonBelief_iff]
  intro h
  refine lt_irrefl 0 (h 0 ?_)
  have h₀ : (game P hP L M r).beliefSpace.Links 0 0 := ⟨true, by rw [possible_zero]; rfl⟩
  clear h
  induction n with
  | zero => exact .single h₀
  | succ n ih =>
    refine .head ⟨!unsure (n + 1), ?_⟩ ih
    rw [possible_not_unsure]
    exact Set.mem_insert n _

/-! ### The story -/

/-- The law of the number of messages. The state is unusual with probability `p`, and each message
is lost with probability `ε`. -/
@[expose] def mail (p ε : ℝ) : ℕ → ℝ
  | 0 => 1 - p
  | n + 1 => p * (1 - ε) ^ n * ε

variable {p ε : ℝ}

/-- All numbers of messages are possible. -/
theorem mail_pos (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) (hε' : ε < 1) (n : ℕ) :
    0 < mail p ε n := by
  cases n
  · exact sub_pos.2 hp'
  · exact mul_pos (mul_pos hp (pow_pos (sub_pos.2 hε') _)) hε

/-- The probabilities add up to one. -/
theorem hasSum_mail (hε : 0 < ε) (hε' : ε < 1) : HasSum (mail p ε) 1 := by
  have h := ((hasSum_geometric_of_lt_one (sub_pos.2 hε').le (by linarith)).mul_left
    p).mul_right ε
  rw [sub_sub_cancel, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at h
  simpa [mail] using (hasSum_nat_add_iff' (f := mail p ε) (g := 1) 1).1 (by simpa [mail] using h)

/-- A larger number of messages is less likely. -/
theorem mail_succ_lt (hp : 0 < p) (hp' : p ≤ 1 / 2) (hε : 0 < ε) (hε' : ε < 1) (n : ℕ) :
    mail p ε (n + 1) < mail p ε n := by
  cases n with
  | zero =>
    simp only [mail, pow_zero, mul_one]
    nlinarith
  | succ n =>
    have h := mail_pos hp (by linarith) hε hε' (n + 1)
    simp only [mail, pow_succ] at h ⊢
    nlinarith

/-- **The electronic mail game.** The state is unusual with probability `p ≤ 1 / 2`, and each
message is lost with probability `ε > 0`, which may be very small. If the first player chooses
`A` in the normal state, then there is only one equilibrium: both players always choose `A`. So
messages do not help at all.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 9.46(b). -/
theorem isBayesianEquilibrium_mail_iff (hp : 0 < p) (hp' : p ≤ 1 / 2) (hε : 0 < ε) (hε' : ε < 1)
    (hM : 0 < M) (hLM : M ≤ L) (hr : ∀ i u, 0 ≤ r i u) (σ : Bool → ℕ → StdSimplex ℝ Bool) :
    ((game (mail p ε) (mail_pos hp (by linarith) hε hε') L M r).IsBayesianEquilibrium σ ∧
      σ true 0 = .single true) ↔ ∀ i τ, σ i τ = .single true :=
  isBayesianEquilibrium_iff (hM.le.trans hLM) hM hr (fun n =>
    (mul_lt_mul_of_pos_left (mail_succ_lt hp hp' hε hε' n) hM).trans_le
      (mul_le_mul_of_nonneg_right hLM (mail_pos hp (by linarith) hε hε' n).le)) σ

end

end GameTheoryLib.Examples.ElectronicMail
