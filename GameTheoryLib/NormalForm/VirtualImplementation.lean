module

public import GameTheoryLib.NormalForm.CorrelatedRationalizable
public import GameTheoryLib.NormalForm.FavoriteLottery
public import GameTheoryLib.NormalForm.Implementation

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.EliminationOrder
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rules that lead almost always to a goal

A planner wants an outcome that depends on the preferences of the players. By Maskin's theorem, many
goals cannot be reached exactly. But the planner can use lotteries. Suppose that it is enough to
reach the goal with a probability of at least `1 - ε`. Then **every goal can be reached**,
and the players only need to remove strictly dominated strategies again and again. This is the
theorem of Abreu and Matsushima (`exists_mechanism_isDominanceSolvable`).

We need three or more players, no player is indifferent between all outcomes, and no two players
have the same preferences. The planner knows only which preferences each player may have.

**The rules.** Each player first reports the own preferences, and then reports the preferences of
all players `K` times. With a small probability, the outcome is the favorite lottery for the first
report of some player. So the first report is honest. The other reports are compared with the first
reports of all players. With an even smaller probability, a player `j` is compared with another
player `l`: if `l` did not lie before the first lie of `j`, then the outcome is the favorite lottery
of `l`, and not the one of `j`. So nobody wants to be the first liar. And there is a tiny fine for
each lie. In all other cases, one of the `K` rounds is chosen, and the goal is carried out for the
report that all players but at most one gave in this round. For large `K`, one round does not matter
much. So a player does not lie in the first round, then not in the second round, and so on.

References: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.3.2 (Abreu
and Matsushima). The source describes the rules in words. The comparison of pairs of players is our
own version of the fine for the first liar.
-/

namespace GameTheoryLib

public section

open Convexity Finset MathlibExtras StrategicGame

variable {N A : Type*} {T : N → Type*} {K : ℕ}

/-- The planner chooses one of these cases at random: the first report of a player, a report of a
player in one round, a pair of players, or a round. -/
abbrev VirtualCase (N : Type*) (K : ℕ) := N ⊕ (N × Fin K) ⊕ (N × N) ⊕ Fin K

/-- A message: the own preferences, and `K` reports about the preferences of all players. -/
abbrev VirtualMessage (T : N → Type*) (K : ℕ) (i : N) := T i × (Fin K → ∀ j, T j)

namespace VirtualMessage

/-- The first reports of all players about their own preferences. -/
@[expose] def first (m : ∀ i, VirtualMessage T K i) : ∀ i, T i := fun i => (m i).1

/-- Player `j` lies in some round, and player `l` did not lie before. A lie is a report that is
different from the first reports. -/
@[expose] def LiesFirst (m : ∀ i, VirtualMessage T K i) (j l : N) : Prop :=
  ∃ k, (m j).2 k ≠ first m ∧ ∀ h < k, (m l).2 h = first m

/-- In round `k`, all players but at most one report `ψ`. -/
@[expose] def NearlyAgree (m : ∀ i, VirtualMessage T K i) (k : Fin K) (ψ : ∀ i, T i) : Prop :=
  ∃ j, ∀ l ≠ j, (m l).2 k = ψ

variable [Fintype A] [Nonempty A] (u : ∀ i, T i → A → ℝ) (f : (∀ i, T i) → StdSimplex ℝ A)

open Classical in
/-- The lottery over outcomes in each case. -/
@[expose] noncomputable def lottery (m : ∀ i, VirtualMessage T K i) :
    VirtualCase N K → StdSimplex ℝ A
  | .inl i => favoriteLottery (u i (m i).1)
  | .inr (.inl (i, k)) =>
    if (m i).2 k = first m then favoriteLottery (u i (m i).1) else favoriteLottery 0
  | .inr (.inr (.inl (j, l))) =>
    if LiesFirst m j l then favoriteLottery (u l (m l).1) else favoriteLottery (u j (m j).1)
  | .inr (.inr (.inr k)) =>
    if h : ∃ ψ, NearlyAgree m k ψ then f h.choose else favoriteLottery 0

end VirtualMessage

open VirtualMessage

/-- The rules of Abreu and Matsushima. The numbers `p` are the probabilities of the cases. -/
@[expose] noncomputable def virtualMechanism [Fintype A] [Nonempty A] (u : ∀ i, T i → A → ℝ)
    (f : (∀ i, T i) → StdSimplex ℝ A) (p : StdSimplex ℝ (VirtualCase N K)) :
    Mechanism N (StdSimplex ℝ A) where
  message := VirtualMessage T K
  outcome m := p.iConvexComb (lottery u f m)

/-- The expected utility of a mixture of lotteries is the mean of the expected utilities. -/
private theorem expectedUtility_iConvexComb [Finite A] {J : Type*} [Fintype J] (v : A → ℝ)
    (p : StdSimplex ℝ J) (q : J → StdSimplex ℝ A) :
    expectedUtility v (p.iConvexComb q) = ∑ b, p.weights b * expectedUtility v (q b) := by
  cases nonempty_fintype A
  simp only [expectedUtility, iConvexComb_eq_univ_sum, weights_iConvexComb_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_assoc _ _ _

/-- The outcome of round `k` depends only on the reports in this round. -/
private theorem lottery_round_congr [Fintype A] [Nonempty A] {u : ∀ i, T i → A → ℝ}
    {f : (∀ i, T i) → StdSimplex ℝ A} {m m' : ∀ i, VirtualMessage T K i} {k : Fin K}
    (h : ∀ l, (m l).2 k = (m' l).2 k) :
    lottery u f m (.inr (.inr (.inr k))) = lottery u f m' (.inr (.inr (.inr k))) := by
  classical
  have h₁ (P Q : (∀ i, T i) → Prop) (hPQ : P = Q) :
      (if h : ∃ ψ, P ψ then f h.choose else favoriteLottery 0) =
        if h : ∃ ψ, Q ψ then f h.choose else favoriteLottery 0 := by
    subst hPQ
    rfl
  exact h₁ _ _ (funext fun ψ => by simp only [NearlyAgree, h])

/-- With three or more players, there is at most one report on which all but one agree. -/
private theorem NearlyAgree.eq [Fintype N] (h3 : 3 ≤ Fintype.card N)
    {m : ∀ i, VirtualMessage T K i} {k : Fin K} {ψ χ : ∀ i, T i} (h : NearlyAgree m k ψ)
    (h' : NearlyAgree m k χ) : ψ = χ := by
  classical
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, j} : Finset N) := by
    by_contra! hall
    have h₁ := card_le_card (fun l _ => hall l : (univ : Finset N) ⊆ {i, j})
    have h₂ := card_le_two (a := i) (b := j)
    rw [card_univ] at h₁
    lia
  simp only [mem_insert, mem_singleton, not_or] at hl
  rw [← hi l hl.1, ← hj l hl.2]

section Dominance

variable [Fintype N] [DecidableEq N] [Fintype A] [Nonempty A] {u : ∀ i, T i → A → ℝ}
  {f : (∀ i, T i) → StdSimplex ℝ A} {p : StdSimplex ℝ (VirtualCase N K)} {θ : ∀ i, T i} {B c : ℝ}

/-- The payoffs of the players in the state `θ`. -/
@[expose] noncomputable def lotteryValue (u : ∀ i, T i → A → ℝ) (θ : ∀ i, T i) (i : N)
    (x : StdSimplex ℝ A) : ℝ :=
  expectedUtility (u i (θ i)) x

/-- The conditions on the numbers in the proof. No lottery is better than another one by more than
`B`, and the favorite lottery is better than the lotteries for other reports by at least `c`. -/
private structure Suitable (u : ∀ i, T i → A → ℝ) (p : StdSimplex ℝ (VirtualCase N K))
    (θ : ∀ i, T i) (B c : ℝ) : Prop where
  le_add : ∀ i x y, lotteryValue u θ i x ≤ lotteryValue u θ i y + B
  own : ∀ i t, t ≠ θ i → lotteryValue u θ i (favoriteLottery (u i t)) + c ≤
    lotteryValue u θ i (favoriteLottery (u i (θ i)))
  other : ∀ i j, j ≠ i → lotteryValue u θ i (favoriteLottery (u j (θ j))) + c ≤
    lotteryValue u θ i (favoriteLottery (u i (θ i)))
  zero : ∀ i, lotteryValue u θ i (favoriteLottery 0) + c ≤
    lotteryValue u θ i (favoriteLottery (u i (θ i)))
  pos : 0 < c
  first_round : ∀ i, (∑ b, p.weights (.inr (.inl b)) + ∑ b, p.weights (.inr (.inr (.inl b)))) * B <
    p.weights (.inl i) * c
  later_round : ∀ b k, p.weights (.inr (.inr (.inr k))) * B <
    p.weights (.inr (.inr (.inl b))) * c
  fine_pos : ∀ b, 0 < p.weights (.inr (.inl b))

/-- The payoff of player `i` for all messages. -/
private noncomputable def total (u : ∀ i, T i → A → ℝ) (f : (∀ i, T i) → StdSimplex ℝ A)
    (p : StdSimplex ℝ (VirtualCase N K)) (θ : ∀ i, T i) (i : N) (m : ∀ i, VirtualMessage T K i) :
    ℝ :=
  lotteryValue u θ i (p.iConvexComb (lottery u f m))

omit [DecidableEq N] in
/-- To compare two messages, it is enough to have a lower bound for the gain in each case. -/
private theorem payoff_lt {m m' : ∀ i, VirtualMessage T K i} {i : N} (r : VirtualCase N K → ℝ)
    (hr : ∀ b, lotteryValue u θ i (lottery u f m b) + r b ≤ lotteryValue u θ i (lottery u f m' b))
    (hpos : 0 < ∑ b, p.weights b * r b) :
    total u f p θ i m < total u f p θ i m' := by
  change expectedUtility _ (p.iConvexComb _) < expectedUtility _ (p.iConvexComb _)
  rw [expectedUtility_iConvexComb, expectedUtility_iConvexComb]
  have h₁ := sum_le_sum fun b (_ : b ∈ univ) =>
    mul_le_mul_of_nonneg_left (hr b) (p.weights_nonneg b)
  simp only [mul_add, sum_add_distrib] at h₁
  exact (lt_add_of_pos_right _ hpos).trans_le h₁

/-- An honest first report is better than any other one. -/
private theorem Suitable.first_dominates (h : Suitable u p θ B c) (i : N)
    {a : VirtualMessage T K i} (ha : a.1 ≠ θ i) (σ : ∀ i, VirtualMessage T K i) :
    total u f p θ i (Function.update σ i a) <
      total u f p θ i (Function.update σ i (θ i, a.2)) := by
  refine payoff_lt (Sum.elim (fun j => if j = i then c else 0) (Sum.elim (fun _ => -B)
    (Sum.elim (fun _ => -B) fun _ => 0))) ?_ ?_
  · rintro (j | b | b | k)
    · simp only [lottery, Sum.elim_inl]
      split_ifs with hj
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact h.own j _ ha
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, add_zero]
    · simp only [Sum.elim_inr, Sum.elim_inl]
      linarith [h.le_add i (lottery u f (Function.update σ i a) (.inr (.inl b)))
        (lottery u f (Function.update σ i (θ i, a.2)) (.inr (.inl b)))]
    · simp only [Sum.elim_inr, Sum.elim_inl]
      linarith [h.le_add i (lottery u f (Function.update σ i a) (.inr (.inr (.inl b))))
        (lottery u f (Function.update σ i (θ i, a.2)) (.inr (.inr (.inl b))))]
    · have h₁ (l : N) : (Function.update σ i (θ i, a.2) l).2 = (Function.update σ i a l).2 := by
        rcases eq_or_ne l i with rfl | hl
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      simp only [Sum.elim_inr, add_zero, lottery_round_congr fun l => congrFun (h₁ l) k, le_refl]
  · have h₁ := h.first_round i
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ite_true, sum_const_zero, add_zero, ← sum_mul]
    linarith

/-- If all first reports are honest and nobody lies before round `k`, then a lie in round `k` is
worse than the truth. -/
private theorem Suitable.round_dominates (h : Suitable u p θ B c) (h3 : 3 ≤ Fintype.card N) (i : N)
    {k : Fin K} {a : VirtualMessage T K i} (ha : a.1 = θ i) (ha' : ∀ h < k, a.2 h = θ)
    (hk : a.2 k ≠ θ) {σ : ∀ i, VirtualMessage T K i} (hσ : ∀ j, (σ j).1 = θ j)
    (hσ' : ∀ j, ∀ h < k, (σ j).2 h = θ) :
    total u f p θ i (Function.update σ i a) <
      total u f p θ i (Function.update σ i (θ i, Function.update a.2 k θ)) := by
  classical
  set m := Function.update σ i a with hm
  set m' := Function.update σ i (θ i, Function.update a.2 k θ) with hm'
  have hmi : m i = a := Function.update_self ..
  have hmi' : m' i = (θ i, Function.update a.2 k θ) := Function.update_self ..
  have hmj {j : N} (hj : j ≠ i) : m j = σ j := Function.update_of_ne hj ..
  have hmj' {j : N} (hj : j ≠ i) : m' j = σ j := Function.update_of_ne hj ..
  have hone (j : N) : (m j).1 = θ j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [hmi, ha]
    · rw [hmj hj, hσ]
  have hone' (j : N) : (m' j).1 = θ j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [hmi']
    · rw [hmj' hj, hσ]
  have hfirst : first m = θ := funext hone
  have hfirst' : first m' = θ := funext hone'
  -- In the other rounds, nothing changes. In round `k`, only player `i` changes the report.
  have hround {k' : Fin K} (hk' : k' ≠ k) (j : N) : (m' j).2 k' = (m j).2 k' := by
    rcases eq_or_ne j i with rfl | hj
    · rw [hmi, hmi']
      exact Function.update_of_ne hk' _ _
    · rw [hmj hj, hmj' hj]
  have hhonest {j : N} {k' : Fin K} (h' : (m j).2 k' = θ) : (m' j).2 k' = θ := by
    rcases eq_or_ne k' k with rfl | hk'
    · rcases eq_or_ne j i with rfl | hj
      · rw [hmi']
        exact Function.update_self ..
      · rw [hmj' hj, ← hmj hj, h']
    · rw [hround hk', h']
  -- Player `i` is the first liar less often, and the others are more often.
  have hlies {l : N} (hl : LiesFirst m' i l) (hli : l ≠ i) : LiesFirst m i l := by
    obtain ⟨k', h₁, h₂⟩ := hl
    rw [hfirst'] at h₁
    refine ⟨k', fun h' => h₁ (hhonest (h'.trans hfirst)), fun h hh => ?_⟩
    rw [hmj hli, ← hmj' hli, h₂ h hh, hfirst, hfirst']
  have hlies' {j : N} (hj : LiesFirst m j i) (hji : j ≠ i) : LiesFirst m' j i := by
    obtain ⟨k', h₁, h₂⟩ := hj
    refine ⟨k', ?_, fun h hh => ?_⟩
    · rwa [hmj' hji, ← hmj hji, hfirst', ← hfirst]
    · rw [hfirst']
      exact hhonest ((h₂ h hh).trans hfirst)
  have hlies'' {j l : N} (hj : j ≠ i) (hl : l ≠ i) : LiesFirst m' j l ↔ LiesFirst m j l := by
    simp only [LiesFirst, hfirst, hfirst', hmj hj, hmj hl, hmj' hj, hmj' hl]
  have hc := h.pos
  have hbest (j : N) : lotteryValue u θ i (favoriteLottery (u j (θ j))) ≤
      lotteryValue u θ i (favoriteLottery (u i (θ i))) := by
    rcases eq_or_ne j i with rfl | hj
    · exact le_rfl
    · linarith [h.other i j hj]
  -- The gain is not negative, except for the outcome of round `k`.
  have hfine (b : N × Fin K) : lotteryValue u θ i (lottery u f m (.inr (.inl b))) ≤
      lotteryValue u θ i (lottery u f m' (.inr (.inl b))) := by
    obtain ⟨j, k'⟩ := b
    simp only [lottery, hfirst, hfirst', hone, hone']
    rcases eq_or_ne j i with rfl | hj
    · by_cases h₁ : (m j).2 k' = θ
      · rw [ite_eq_left h₁, ite_eq_left (hhonest h₁)]
      · rw [ite_eq_right h₁]
        split_ifs
        · linarith [h.zero j]
        · exact le_rfl
    · rw [hmj hj, hmj' hj]
  have hpair (b : N × N) : lotteryValue u θ i (lottery u f m (.inr (.inr (.inl b)))) ≤
      lotteryValue u θ i (lottery u f m' (.inr (.inr (.inl b)))) := by
    obtain ⟨j, l⟩ := b
    simp only [lottery, hone, hone']
    rcases eq_or_ne j i with rfl | hj
    · rcases eq_or_ne l j with rfl | hl
      · simp only [ite_self, le_refl]
      · by_cases h₁ : LiesFirst m' j l
        · rw [ite_eq_left h₁, ite_eq_left (hlies h₁ hl)]
        · rw [ite_eq_right h₁]
          split_ifs
          · exact hbest l
          · exact le_rfl
    · rcases eq_or_ne l i with rfl | hl
      · by_cases h₁ : LiesFirst m j l
        · rw [ite_eq_left h₁, ite_eq_left (hlies' h₁ hj)]
        · rw [ite_eq_right h₁]
          split_ifs
          · exact hbest j
          · exact le_rfl
      · simp only [hlies'' hj hl, le_refl]
  have hgoal {k' : Fin K} (hk' : k' ≠ k) : lottery u f m' (.inr (.inr (.inr k'))) =
      lottery u f m (.inr (.inr (.inr k'))) :=
    lottery_round_congr (hround hk')
  by_cases hall : ∀ j, j ≠ i → (σ j).2 k = θ
  · -- Nobody else lies in round `k`. Then the goal does not change, and there is one fine less.
    have hagree : NearlyAgree m k θ := ⟨i, fun l hl => by rw [hmj hl, hall l hl]⟩
    have hagree' : NearlyAgree m' k θ := ⟨i, fun l hl => by rw [hmj' hl, hall l hl]⟩
    refine payoff_lt (fun b => if b = .inr (.inl (i, k)) then c else 0) ?_ ?_
    · rintro (j | b | b | k')
      · simp only [lottery, hone, hone', reduceCtorEq, ite_false, add_zero, le_refl]
      · by_cases hb : b = (i, k)
        · subst hb
          have h₁ : (m i).2 k ≠ θ := by rwa [hmi]
          have h₂ : (m' i).2 k = θ := by
            rw [hmi']
            exact Function.update_self ..
          simp only [lottery, hfirst, hfirst', hone', h₁, h₂, ite_true, ite_false]
          exact h.zero i
        · simpa [hb] using hfine b
      · simpa using hpair b
      · simp only [Sum.inr.injEq, reduceCtorEq, ite_false, add_zero]
        rcases eq_or_ne k' k with rfl | hk'
        · have h₁ : ∃ ψ, NearlyAgree m k' ψ := ⟨θ, hagree⟩
          have h₂ : ∃ ψ, NearlyAgree m' k' ψ := ⟨θ, hagree'⟩
          simp only [lottery, dite_eq_left h₁, dite_eq_left h₂]
          rw [NearlyAgree.eq h3 h₁.choose_spec hagree, NearlyAgree.eq h3 h₂.choose_spec hagree']
        · rw [hgoal hk']
    · simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      exact mul_pos (h.fine_pos _) hc
  · -- Another player `l` lies in round `k`. Then `i` is not a first liar any more.
    push Not at hall
    obtain ⟨l, hl, hlk⟩ := hall
    have h₁ : LiesFirst m i l := ⟨k, by rwa [hfirst, hmi], fun h hh => by
      rw [hfirst, hmj hl, hσ' l h hh]⟩
    have h₂ : ¬LiesFirst m' i l := by
      rintro ⟨k', h₂, h₃⟩
      rw [hfirst'] at h₂
      rcases lt_trichotomy k' k with hk' | rfl | hk'
      · exact h₂ (hhonest (by rw [hmi, ha' k' hk']))
      · refine h₂ ?_
        rw [hmi']
        exact Function.update_self ..
      · have := h₃ k hk'
        rw [hfirst', hmj' hl] at this
        exact hlk this
    refine payoff_lt (fun b => (if b = .inr (.inr (.inl (i, l))) then c else 0) -
      if b = .inr (.inr (.inr k)) then B else 0) ?_ ?_
    · rintro (j | b | b | k')
      · simp only [lottery, hone, hone', reduceCtorEq, ite_false, sub_zero, add_zero, le_refl]
      · simpa using hfine b
      · by_cases hb : b = (i, l)
        · subst hb
          simp only [lottery, hone, hone', h₁, h₂, ite_true, ite_false, Sum.inr.injEq, reduceCtorEq,
            sub_zero]
          exact h.other i l hl
        · simpa [hb] using hpair b
      · rcases eq_or_ne k' k with rfl | hk'
        · simp only [Sum.inr.injEq, reduceCtorEq, ite_false, ite_true, zero_sub]
          linarith [h.le_add i (lottery u f m (.inr (.inr (.inr k'))))
            (lottery u f m' (.inr (.inr (.inr k'))))]
        · simp only [Sum.inr.injEq, reduceCtorEq, ite_false, hk', sub_zero, add_zero]
          rw [hgoal hk']
    · simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      linarith [h.later_round (i, l) k]

/-- After the elimination, only honest messages are left. -/
private theorem Suitable.survives_iff [∀ i, Finite (T i)] (h : Suitable u p θ B c)
    (h3 : 3 ≤ Fintype.card N) :
    ∀ m, (∀ i n, ((virtualMechanism u f p).game (lotteryValue u θ)).Survives n i (m i)) ↔
      m = fun i => (θ i, fun _ => θ) := by
  let G := (virtualMechanism u f p).game (lotteryValue u θ)
  let D (n : ℕ) (i : N) : Set (VirtualMessage T K i) :=
    {a | a.1 = θ i ∧ ∀ k : Fin K, k.1 < n → a.2 k = θ}
  have hD₀ : G.EliminatesStrictly (fun _ => Set.univ) (D 0) := by
    refine ⟨fun i => Set.subset_univ _, fun i a _ ha => ⟨(θ i, a.2), Set.mem_univ _, fun σ _ =>
      h.first_dominates i (fun h' => ha ⟨h', by simp⟩) σ⟩⟩
  have hD (n : ℕ) : Relation.ReflTransGen G.EliminatesStrictly (fun _ => Set.univ) (D n) := by
    induction n with
    | zero => exact .single hD₀
    | succ n ih =>
      refine ih.tail ⟨fun i a ha => ⟨ha.1, fun k hk => ha.2 k (by lia)⟩, fun i a ha ha' => ?_⟩
      have h₁ : ∃ k : Fin K, k.1 = n ∧ a.2 k ≠ θ := by
        by_contra! hall
        refine ha' ⟨ha.1, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact ha.2 k hk
        · exact hall k hk
      obtain ⟨k, rfl, hk⟩ := h₁
      refine ⟨(θ i, Function.update a.2 k θ), ⟨rfl, fun k' hk' => ?_⟩, fun σ hσ =>
        h.round_dominates h3 i ha.1 (fun k' hk' => ha.2 k' hk') hk (fun j => (hσ j).1)
          fun j k' hk' => (hσ j).2 k' hk'⟩
      exact (Function.update_of_ne (Fin.ne_of_lt hk') _ _).trans (ha.2 k' hk')
  have hDK (i : N) (a : VirtualMessage T K i) : a ∈ D K i ↔ a = (θ i, fun _ => θ) :=
    ⟨fun ha => Prod.ext ha.1 (funext fun k => ha.2 k k.2), by
      rintro rfl
      exact ⟨rfl, fun _ _ => rfl⟩⟩
  have hres : G.IsStrictEliminationResult (D K) := by
    refine ⟨hD K, fun i a ha ⟨b, hb, hlt⟩ => ?_⟩
    obtain rfl := (hDK i a).1 ha
    obtain rfl := (hDK i b).1 hb
    exact lt_irrefl _ (hlt (fun j => (θ j, fun _ => θ)) fun j => (hDK j _).2 rfl)
  have : ∀ i, Finite (G.strategy i) := fun i => inferInstanceAs (Finite (VirtualMessage T K i))
  have : ∀ i, Nonempty (G.strategy i) := fun i => ⟨(θ i, fun _ => θ)⟩
  intro m
  have h₁ (i : N) : (∀ n, G.Survives n i (m i)) ↔ m i ∈ D K i := by
    rw [hres.eq_survives i]
    rfl
  rw [funext_iff]
  exact forall_congr' fun i => (h₁ i).trans (hDK i _)

end Dominance

/-! ### Good probabilities for the cases -/

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem exists_pos_forall_le {X : Type*} [Finite X] (φ : X → ℝ) (h : ∀ x, 0 < φ x) :
    ∃ c > 0, ∀ x, c ≤ φ x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_pos, fun x => hX.elim x⟩
  · obtain ⟨x, hx⟩ := Finite.exists_min φ
    exact ⟨φ x, h x, hx⟩

/-- The probabilities of the cases: `α` for the first reports, `β` for the fines, `β` for the
comparison of pairs, and the rest for the goal. -/
private noncomputable def caseProbabilities [Fintype N] [Nonempty N] (hK : 0 < K) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + 2 * β ≤ 1) : StdSimplex ℝ (VirtualCase N K) where
  weights := Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => α / Fintype.card N)
    (Sum.elim (fun _ => β / (Fintype.card N * K))
      (Sum.elim (fun _ => β / Fintype.card N ^ 2) fun _ => (1 - α - 2 * β) / K)))
  nonneg b := by
    have h₁ : 0 ≤ 1 - α - 2 * β := by linarith
    rcases b with b | b | b | b <;>
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        Sum.elim_inl, Sum.elim_inr] <;> positivity
  total := by
    have h₁ : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h₂ : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    field_simp
    ring

universe uN uA uT in
/-- **The theorem of Abreu and Matsushima.** Let there be three or more players. No player is
indifferent between all outcomes, and different types of a player have different preferences. Let
`D` be the states that are possible, and let no two players have the same preferences in such a
state. Then for each goal `f` and each `ε > 0`, there are rules with finitely many messages such
that the following is true in each possible state. Exactly one profile of messages survives the
repeated elimination of strictly dominated messages. It is a Nash equilibrium and the only
correlated equilibrium. The probability of each outcome differs by at most `ε` from the goal.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.3.2 (Abreu
and Matsushima). -/
theorem exists_mechanism_isDominanceSolvable {N : Type uN} {A : Type uA} {T : N → Type uT}
    [Fintype N] [DecidableEq N] [Finite A] [Nonempty A] [∀ i, Finite (T i)]
    (h3 : 3 ≤ Fintype.card N) (u : ∀ i, T i → A → ℝ)
    (hu : ∀ i t, ∃ a b, u i t a ≠ u i t b)
    (hT : ∀ i t t', t ≠ t' → ¬SamePreferences (u i t) (u i t')) (D : Set (∀ i, T i))
    (hD : ∀ θ ∈ D, ∀ i j, i ≠ j → ¬SamePreferences (u i (θ i)) (u j (θ j)))
    (f : (∀ i, T i) → StdSimplex ℝ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Mechanism.{uN, uA, max uN uT} N (StdSimplex ℝ A), (∀ i, Finite (M.message i)) ∧
      ∀ θ ∈ D, ∃ m, (∀ m', (∀ i n, (M.game (lotteryValue u θ)).Survives n i (m' i)) ↔ m' = m) ∧
        (M.game (lotteryValue u θ)).IsNashEquilibrium m ∧
        (∀ μ, (M.game (lotteryValue u θ)).IsCorrelatedEquilibrium μ ↔ μ = .single m) ∧
        ∀ a, |(M.outcome m).weights a - (f θ).weights a| ≤ ε := by
  classical
  cases nonempty_fintype A
  have hN : Nonempty N := Fintype.card_pos_iff.1 (by lia)
  have hn : (1 : ℝ) ≤ Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
  -- A bound for the differences between lotteries.
  obtain ⟨C, hC⟩ := (Set.finite_range fun x : (Σ i, T i) × A => |u x.1.1 x.1.2 x.2|).bddAbove
  have hC' (i : N) (t : T i) (a : A) : |u i t a| ≤ C := hC ⟨(⟨i, t⟩, a), rfl⟩
  let B : ℝ := 2 * |C| + 1
  have hB : 0 < B := by positivity
  have hle (i : N) (t : T i) (x y : StdSimplex ℝ A) :
      expectedUtility (u i t) x ≤ expectedUtility (u i t) y + B := by
    have h₁ : expectedUtility (u i t) x ≤ C := by
      rw [← iConvexComb_const x C]
      exact iConvexComb_mono fun a _ => (abs_le.1 (hC' i t a)).2
    have h₂ : -C ≤ expectedUtility (u i t) y := by
      rw [← iConvexComb_const y (-C)]
      exact iConvexComb_mono fun a _ => (abs_le.1 (hC' i t a)).1
    simp only [B]
    linarith [le_abs_self C]
  -- A lower bound for the gains from the favorite lottery.
  obtain ⟨c₁, hc₁, h₁⟩ := exists_pos_forall_le
    (fun x : Σ i, {t : T i × T i // t.1 ≠ t.2} =>
      expectedUtility (u x.1 x.2.1.1) (favoriteLottery (u x.1 x.2.1.1)) -
        expectedUtility (u x.1 x.2.1.1) (favoriteLottery (u x.1 x.2.1.2)))
    fun x => sub_pos.2 (expectedUtility_favoriteLottery_lt (hu _ _) (hT _ _ _ x.2.2))
  obtain ⟨c₂, hc₂, h₂⟩ := exists_pos_forall_le
    (fun x : {x : (∀ i, T i) × N × N // x.1 ∈ D ∧ x.2.1 ≠ x.2.2} =>
      lotteryValue u x.1.1 x.1.2.1 (favoriteLottery (u x.1.2.1 (x.1.1 x.1.2.1))) -
        lotteryValue u x.1.1 x.1.2.1 (favoriteLottery (u x.1.2.2 (x.1.1 x.1.2.2))))
    fun x => sub_pos.2 (expectedUtility_favoriteLottery_lt (hu _ _) (hD _ x.2.1 _ _ x.2.2))
  obtain ⟨c₃, hc₃, h₃⟩ := exists_pos_forall_le
    (fun x : Σ i, T i => expectedUtility (u x.1 x.2) (favoriteLottery (u x.1 x.2)) -
        expectedUtility (u x.1 x.2) (favoriteLottery 0))
    fun x => sub_pos.2 (expectedUtility_favoriteLottery_zero_lt (hu _ _))
  let c : ℝ := min c₁ (min c₂ c₃)
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
  have hcc₁ : c ≤ c₁ := min_le_left _ _
  have hcc₂ : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc₃ : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  -- The probabilities.
  let α : ℝ := min ε 1 / 2
  have hα : 0 < α := half_pos (lt_min hε one_pos)
  let β : ℝ := min (α / 2) (α * c / (4 * Fintype.card N * B))
  have hβ : 0 < β := lt_min (half_pos hα) (by positivity)
  have hβα : 2 * β ≤ α := by linarith [min_le_left (α / 2) (α * c / (4 * Fintype.card N * B))]
  have hαε : 2 * α ≤ min ε 1 := by simp only [α]; linarith
  have hαβ : α + 2 * β ≤ 1 := by linarith [min_le_right ε 1]
  have hαβ' : α + 2 * β ≤ ε := by linarith [min_le_left ε 1]
  have hfirst : 2 * β * B < α / Fintype.card N * c := by
    have h₄ : β * (4 * Fintype.card N * B) ≤ α * c :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have : 0 < β * Fintype.card N * B := by positivity
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (B * Fintype.card N ^ 2 / (β * c))
  have hK₀ : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have hK₁ : 0 < K := by exact_mod_cast hK₀
  let p := caseProbabilities (N := N) hK₁ α β hα.le hβ.le hαβ
  have hsuit (θ : ∀ i, T i) (hθ : θ ∈ D) : Suitable u p θ B c := by
    refine ⟨fun i => hle i _, fun i t ht => ?_, fun i j hij => ?_, fun i => ?_, hc, fun i => ?_,
      fun b k => ?_, fun b => ?_⟩
    · have := h₁ ⟨i, (θ i, t), ht.symm⟩
      simp only [lotteryValue]
      linarith
    · have := h₂ ⟨(θ, i, j), hθ, hij.symm⟩
      dsimp only at this
      linarith
    · have := h₃ ⟨i, θ i⟩
      simp only [lotteryValue]
      linarith
    · have h₄ : ∑ b : N × Fin K, p.weights (.inr (.inl b)) = β := by
        simp only [p, caseProbabilities, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr,
          Sum.elim_inl, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul]
        field_simp
      have h₅ : ∑ b : N × N, p.weights (.inr (.inr (.inl b))) = β := by
        simp only [p, caseProbabilities, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr,
          Sum.elim_inl, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
        field_simp
      rw [h₄, h₅, ← two_mul]
      exact hfirst
    · change (1 - α - 2 * β) / K * B < β / Fintype.card N ^ 2 * c
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hK₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hK
      have h₄ : (1 - α - 2 * β) * (B * Fintype.card N ^ 2) ≤ 1 * (B * Fintype.card N ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    · change 0 < β / (Fintype.card N * K)
      positivity
  refine ⟨virtualMechanism u f p, fun i => inferInstanceAs (Finite (VirtualMessage T K i)),
    fun θ hθ => ?_⟩
  let G := (virtualMechanism u f p).game (lotteryValue u θ)
  have hfin : ∀ i, Finite (G.strategy i) := fun i =>
    inferInstanceAs (Finite (VirtualMessage T K i))
  let m : ∀ i, VirtualMessage T K i := fun i => (θ i, fun _ => θ)
  have hm := (hsuit θ hθ).survives_iff (f := f) h3
  have hG : G.IsDominanceSolvable := ⟨m, (hm m).2 rfl, fun m' hm' => (hm m').1 hm'⟩
  obtain ⟨z, hz, hμ⟩ := hG.exists_forall_isCorrelatedEquilibrium_iff
  obtain rfl : z = m := (hm z).1 fun i n => hz.survives n i
  refine ⟨m, hm, hz, hμ, fun a => ?_⟩
  -- With probability at least `1 - ε`, the goal is carried out.
  have hgoal (k : Fin K) : lottery u f m (.inr (.inr (.inr k))) = f θ := by
    obtain ⟨i⟩ := hN
    have h₄ : ∃ ψ, NearlyAgree m k ψ := ⟨θ, i, fun _ _ => rfl⟩
    simp only [lottery, dite_eq_left h₄]
    rw [NearlyAgree.eq h3 h₄.choose_spec ⟨i, fun _ _ => rfl⟩]
  have hdiff (x y : StdSimplex ℝ A) : |x.weights a - y.weights a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [x.weights_nonneg a, y.weights_nonneg a, x.weights_apply_le_one a,
      y.weights_apply_le_one a]
  have hout : ((virtualMechanism u f p).outcome m).weights a - (f θ).weights a =
      ∑ b, p.weights b * ((lottery u f m b).weights a - (f θ).weights a) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.total_of_fintype, one_mul]
    congr 1
    change (p.iConvexComb (lottery u f m)).weights a = _
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  change |((virtualMechanism u f p).outcome m).weights a - (f θ).weights a| ≤ ε
  rw [hout]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hαβ')
  have h₄ : ∑ b, |p.weights b * ((lottery u f m b).weights a - (f θ).weights a)| ≤
      ∑ b, p.weights b * Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1)
        (Sum.elim (fun _ => 1) fun _ => (0 : ℝ))) b := by
    refine sum_le_sum fun b _ => ?_
    rw [abs_mul, abs_of_nonneg (p.weights_nonneg b)]
    refine mul_le_mul_of_nonneg_left ?_ (p.weights_nonneg b)
    rcases b with b | b | b | k
    · exact hdiff _ _
    · exact hdiff _ _
    · exact hdiff _ _
    · simp [hgoal]
  refine h₄.trans (le_of_eq ?_)
  simp only [p, caseProbabilities, Finsupp.equivFunOnFinite_symm_apply_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one, mul_zero, add_zero]
  field_simp
  ring

end

end GameTheoryLib
