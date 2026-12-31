module

public import GameTheoryLib.NormalForm.MixedStrategy

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Random access to one channel

Several transmitters share one channel. In each time slot, each of them transmits or waits. If
exactly one user transmits, then this user is successful and gains `a i`. If more users transmit,
then all packets are lost, and each of these users pays `b i`. Users who wait get zero.

This covers three games of the book. For a price `c` for each transmission, let `a = 1 - c` and
`b = c`. If the prices are different, then this is the same with one price for each user. If only
collisions have a cost `γ`, then let `a = 1` and `b = γ`.

The users can decide by chance. Then the *threshold* `b i / (a i + b i)` says how probable the
silence of all others must be for a transmission to be good.

- `isNashEquilibrium_iff_threshold`: the equilibria in terms of the thresholds.
- `isAccessEquilibrium_iff`: a full list. Either one user always transmits and all others wait, or
  a group of at least two users transmits by chance, with an explicit formula.

The file `RandomAccessCount` counts the equilibria for equal thresholds, and compares them.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.
-/

namespace GameTheoryLib.Examples.RandomAccess

open Finset Function StrategicGame Convexity

public section

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The game of one time slot. The action `true` is to transmit, and `false` is to wait.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(9.18), (9.26) and (9.33). -/
@[expose]
def accessGame (a b : N → ℝ) : StrategicGame N ℝ where
  strategy _ := Bool
  payoff p i := if p i then if ∀ j, j ≠ i → p j = false then a i else -b i else 0

/-- The probability that all users except `i` wait. User `j` transmits with the probability
`x j`. -/
@[expose]
def silence (x : N → ℝ) (i : N) : ℝ := ∏ j ∈ univ.erase i, (1 - x j)

/-- The expected payoff if the users transmit with the probabilities `x`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.28). -/
@[expose]
def accessPayoff (a b x : N → ℝ) (i : N) : ℝ := x i * ((a i + b i) * silence x i - b i)

/-- The probabilities `x` are an equilibrium for the thresholds `t`: a user who transmits sometimes
has a silence of at least `t i`, and a user who waits sometimes has a silence of at most `t i`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.29). -/
@[expose]
def IsAccessEquilibrium (t x : N → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i, (0 < x i → t i ≤ silence x i) ∧ (x i < 1 → silence x i ≤ t i)

variable {a b t x : N → ℝ}

/-! ### From the game to the probabilities -/

private theorem weights_false (p : MixedStrategy Bool) : p.weights false = 1 - p.weights true := by
  have := p.total
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at this
  linarith

/-- The expected payoffs of the game are the ones of `accessPayoff`. -/
theorem expectedPayoff_accessGame (a b : N → ℝ) (μ : N → MixedStrategy Bool) (i : N) :
    (accessGame a b).expectedPayoff μ i = accessPayoff a b (fun j => (μ j).weights true) i := by
  -- Both parts of the payoff are products over the users.
  let g (j : N) (c : Bool) : ℝ := if j = i then if c then 1 else 0 else if c then 0 else 1
  let g' (j : N) (c : Bool) : ℝ := if j = i then if c then 1 else 0 else 1
  have hpay (p : N → Bool) : (accessGame a b).payoff p i =
      (a i + b i) * ∏ j, g j (p j) - b i * ∏ j, g' j (p j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => g' j (p j)) (mem_univ i)]
    have h1 : ∏ j ∈ univ.erase i, g' j (p j) = 1 :=
      prod_eq_one fun j hj => ite_eq_right (ne_of_mem_erase hj)
    rw [h1]
    by_cases hall : ∀ j, j ≠ i → p j = false
    · have h2 : ∏ j ∈ univ.erase i, g j (p j) = 1 := prod_eq_one fun j hj => by
        simp [g, ne_of_mem_erase hj, hall j (ne_of_mem_erase hj)]
      rw [h2]
      change (if p i then if ∀ j, j ≠ i → p j = false then a i else -b i else 0) = _
      rw [ite_eq_left hall]
      cases p i <;> simp [g, g']
    · push Not at hall
      obtain ⟨j, hj, hpj⟩ := hall
      have h2 : ∏ j ∈ univ.erase i, g j (p j) = 0 :=
        prod_eq_zero (mem_erase.2 ⟨hj, mem_univ j⟩) (by simp [g, hj, hpj])
      have h3 : ¬ ∀ j, j ≠ i → p j = false := fun h => hpj (h j hj)
      rw [h2]
      cases hi : p i <;> simp [accessGame, g', hi, h3]
  have hsum (g : N → Bool → ℝ) : ∑ p : N → Bool, (∏ j, (μ j).weights (p j)) * ∏ j, g j (p j) =
      ∏ j, ((μ j).weights true * g j true + (μ j).weights false * g j false) := by
    have h1 (j : N) : (μ j).weights true * g j true + (μ j).weights false * g j false =
        ∑ c, (μ j).weights c * g j c := by rw [Fintype.sum_bool]
    simp_rw [h1, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
  let _ : ∀ j, Fintype ((accessGame a b).strategy j) := fun _ => inferInstanceAs (Fintype Bool)
  refine ((accessGame a b).expectedPayoff_eq_sum μ i).trans ?_
  change ∑ p : N → Bool, (∏ j, (μ j).weights (p j)) * (accessGame a b).payoff p i = _
  refine (Fintype.sum_congr _ _ fun p => congrArg (_ * ·) (hpay p)).trans ?_
  simp_rw [mul_sub, mul_left_comm _ (a i + b i), mul_left_comm _ (b i), sum_sub_distrib,
    ← mul_sum, hsum]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j =>
    (μ j).weights true * g' j true + (μ j).weights false * g' j false) (mem_univ i)]
  have h1 : ∏ j ∈ univ.erase i,
      ((μ j).weights true * g' j true + (μ j).weights false * g' j false) = 1 :=
    prod_eq_one fun j hj => by simp [g', ne_of_mem_erase hj, weights_false]
  have h2 : ∏ j ∈ univ.erase i,
      ((μ j).weights true * g j true + (μ j).weights false * g j false) =
        silence (fun j => (μ j).weights true) i :=
    prod_congr rfl fun j hj => by simp [g, ne_of_mem_erase hj, weights_false]
  rw [h1, h2, accessPayoff]
  simp [g, g']
  ring

private theorem silence_congr {x y : N → ℝ} {i : N} (h : ∀ j, j ≠ i → x j = y j) :
    silence x i = silence y i :=
  prod_congr rfl fun j hj => by rw [h j (ne_of_mem_erase hj)]

/-- The probability to transmit is between zero and one. -/
theorem weights_mem (p : MixedStrategy Bool) : p.weights true ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := p.nonneg true
  have h2 := p.nonneg false
  rw [weights_false] at h2
  exact ⟨h1, sub_nonneg.1 h2⟩

/-- The mixed equilibria of the game are the equilibria for the thresholds `b i / (a i + b i)`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.29). -/
theorem isNashEquilibrium_iff_threshold (hab : ∀ i, 0 < a i + b i) (μ : N → MixedStrategy Bool) :
    (accessGame a b).mixedExtension.IsNashEquilibrium μ ↔
      IsAccessEquilibrium (fun i => b i / (a i + b i)) fun i => (μ i).weights true := by
  have hdev (i : N) (p : MixedStrategy Bool) :
      (accessGame a b).mixedExtension.payoff (deviate μ i p) i =
        p.weights true * ((a i + b i) * silence (fun j => (μ j).weights true) i - b i) := by
    refine (expectedPayoff_accessGame a b (update μ i p) i).trans ?_
    rw [accessPayoff, update_self,
      silence_congr (y := fun j => (μ j).weights true) fun j hj => by rw [update_of_ne hj]]
  have hμ (i : N) : (accessGame a b).mixedExtension.payoff μ i =
      (μ i).weights true * ((a i + b i) * silence (fun j => (μ j).weights true) i - b i) :=
    expectedPayoff_accessGame a b μ i
  refine Iff.trans ?_ (and_iff_right fun i => weights_mem (μ i)).symm
  refine forall_congr' fun i => ?_
  have hx := weights_mem (μ i)
  have h1 : b i / (a i + b i) ≤ silence (fun j => (μ j).weights true) i ↔
      0 ≤ (a i + b i) * silence (fun j => (μ j).weights true) i - b i := by
    rw [div_le_iff₀ (hab i), mul_comm, sub_nonneg]
  have h2 : silence (fun j => (μ j).weights true) i ≤ b i / (a i + b i) ↔
      (a i + b i) * silence (fun j => (μ j).weights true) i - b i ≤ 0 := by
    rw [le_div_iff₀ (hab i), mul_comm, sub_nonpos]
  rw [h1, h2]
  constructor
  · intro h
    have hT := (hdev i (.single true)).symm.trans_le ((h (.single true)).trans_eq (hμ i))
    have hF := (hdev i (.single false)).symm.trans_le ((h (.single false)).trans_eq (hμ i))
    rw [StdSimplex.weights_single, Finsupp.single_eq_same, one_mul] at hT
    rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (by decide), zero_mul] at hF
    exact ⟨fun h0 => nonneg_of_mul_nonneg_right hF h0, fun h0 => by
      by_contra! hlt
      nlinarith [mul_pos (sub_pos.2 h0) hlt]⟩
  · rintro ⟨hl, hr⟩ p
    have hp := weights_mem p
    refine (hdev i p).trans_le (le_of_le_of_eq ?_ (hμ i).symm)
    rcases hx.1.eq_or_lt with h0 | h0
    · have := hr (by linarith)
      nlinarith [hp.1]
    · have h3 := hl h0
      rcases hx.2.eq_or_lt with h4 | h4
      · rw [h4]
        nlinarith [hp.2]
      · rw [le_antisymm (hr h4) h3]
        simp

/-! ### All equilibria -/

/-- If nobody transmits always, then each silence is the total silence divided by the part of the
user. -/
theorem silence_mul (x : N → ℝ) (i : N) : silence x i * (1 - x i) = ∏ j, (1 - x j) :=
  prod_erase_mul _ _ (mem_univ i)

private theorem silence_eq_zero {i j : N} (hj : x j = 1) (hji : j ≠ i) : silence x i = 0 :=
  prod_eq_zero (mem_erase.2 ⟨hji, mem_univ j⟩) (by rw [hj, sub_self])

/-- One user always transmits, and all others wait. This is an equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.2.1. -/
theorem isAccessEquilibrium_single (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (i : N) :
    IsAccessEquilibrium t (Pi.single i 1) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  · rcases eq_or_ne j i with rfl | hj
    · have : silence (Pi.single j (1 : ℝ)) j = 1 :=
        prod_eq_one fun k hk => by simp [ne_of_mem_erase hk]
      simp [this, (ht j).2]
    · rw [silence_eq_zero (x := Pi.single i 1) (by simp) hj.symm]
      simp [hj, (ht j).1]

/-- **All equilibria.** Let all thresholds be between zero and one. There are two kinds of
equilibria.

- One user always transmits, and all others wait.
- A group `S` of at least two users transmits by chance, and the others wait. Then the probability
  `ω` that nobody transmits is given by `ω ^ (#S - 1) = ∏ i ∈ S, t i`, and user `i` in the group
  transmits with the probability `1 - ω / t i`. This needs `ω < t i` for all users in the group, and
  `ω ≤ t i` for all others.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.2.1
and equation (9.32). -/
theorem isAccessEquilibrium_iff [Nonempty N] (ht : ∀ i, t i ∈ Set.Ioo (0 : ℝ) 1) :
    IsAccessEquilibrium t x ↔ (∃ i, x = Pi.single i 1) ∨
      ∃ S : Finset N, 2 ≤ #S ∧ ∃ ω : ℝ, 0 < ω ∧ ω ^ (#S - 1) = ∏ i ∈ S, t i ∧
        (∀ i ∈ S, ω < t i ∧ x i = 1 - ω / t i) ∧ ∀ i ∉ S, ω ≤ t i ∧ x i = 0 := by
  constructor
  · rintro ⟨hx, h⟩
    by_cases hone : ∃ i, x i = 1
    · obtain ⟨i, hi⟩ := hone
      refine Or.inl ⟨i, funext fun j => ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · simp [hi]
      · rw [Pi.single_eq_of_ne hj]
        by_contra hne
        have := (h j).1 ((hx j).1.lt_of_ne (Ne.symm hne))
        rw [silence_eq_zero hi hj.symm] at this
        exact absurd (ht j).1 (not_lt.2 this)
    · push Not at hone
      have hlt (i : N) : 0 < 1 - x i := sub_pos.2 ((hx i).2.lt_of_ne (hone i))
      set ω := ∏ j, (1 - x j) with hω
      have hω0 : 0 < ω := prod_pos fun i _ => hlt i
      have hts (i : N) (hi : 0 < x i) : t i * (1 - x i) = ω := by
        rw [le_antisymm ((h i).1 hi) ((h i).2 (sub_pos.1 (hlt i))), silence_mul]
      refine Or.inr ⟨univ.filter fun i => 0 < x i, ?_, ω, hω0, ?_, fun i hi => ?_, fun i hi => ?_⟩
      · by_contra! hcard
        obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → x j = 0 := by
          have h1 := card_le_one.1 (Nat.lt_succ_iff.1 hcard)
          have hzero (j : N) (hj : ¬ 0 < x j) : x j = 0 := le_antisymm (not_lt.1 hj) (hx j).1
          by_cases hex : ∃ i, 0 < x i
          · obtain ⟨i, hi⟩ := hex
            exact ⟨i, fun j hj => hzero j fun h0 => hj (h1 j (by simpa) i (by simpa))⟩
          · exact ⟨Classical.arbitrary N, fun j _ => hzero j fun h0 => hex ⟨j, h0⟩⟩
        have h1 : silence x i = 1 := prod_eq_one fun j hj => by simp [hi j (ne_of_mem_erase hj)]
        have h2 := (h i).2 (sub_pos.1 (hlt i))
        linarith [(ht i).2]
      · have hS : ∏ i with 0 < x i, (1 - x i) = ω := by
          rw [prod_filter]
          refine prod_congr rfl fun i _ => ?_
          split_ifs with h0
          · rfl
          · rw [le_antisymm (not_lt.1 h0) (hx i).1, sub_zero]
        have hpow : (∏ i with 0 < x i, t i) * ω = ω ^ #{i | 0 < x i} := by
          nth_rw 1 [← hS]
          rw [← prod_mul_distrib]
          exact prod_eq_pow_card fun i hi => hts i (mem_filter.1 hi).2
        have hc : 0 < #{i | 0 < x i} := by
          refine card_pos.2 (nonempty_iff_ne_empty.2 fun h0 => ?_)
          rw [h0, prod_empty] at hS
          obtain ⟨i⟩ := ‹Nonempty N›
          have h1 := silence_mul x i
          have h2 : x i = 0 :=
            le_antisymm (not_lt.1 (filter_eq_empty_iff.1 h0 (mem_univ i))) (hx i).1
          rw [← hω, ← hS, h2, sub_zero, mul_one] at h1
          linarith [(h i).2 (by linarith), (ht i).2]
        refine mul_right_cancel₀ hω0.ne' ?_
        rw [hpow, ← pow_succ, Nat.sub_add_cancel hc]
      · have h0 := (mem_filter.1 hi).2
        have h1 := hts i h0
        have h2 := (ht i).1
        refine ⟨by nlinarith, ?_⟩
        rw [← h1]
        field_simp
        ring
      · have h0 : x i = 0 := le_antisymm (not_lt.1 fun h0 => hi (by simpa)) (hx i).1
        have h1 := silence_mul x i
        rw [h0, sub_zero, mul_one] at h1
        exact ⟨h1.symm.trans_le ((h i).2 (by linarith)), h0⟩
  · rintro (⟨i, rfl⟩ | ⟨S, hS, ω, hω, hprod, hin, hout⟩)
    · exact isAccessEquilibrium_single (fun i => Set.Ioo_subset_Icc_self (ht i)) i
    · have hall : ∏ j, (1 - x j) = ω := by
        have h1 : ∏ j, (1 - x j) = ∏ j ∈ S, ω / t j := by
          rw [← prod_subset (subset_univ S) fun j _ hj => by rw [(hout j hj).2, sub_zero]]
          exact prod_congr rfl fun j hj => by rw [(hin j hj).2, sub_sub_cancel]
        rw [h1, prod_div_distrib, prod_const, ← hprod,
          div_eq_iff (by positivity), ← pow_succ', Nat.sub_add_cancel (by omega)]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hi : i ∈ S
        · have h1 := (hin i hi).1
          have h2 := (ht i).1
          rw [(hin i hi).2]
          exact ⟨sub_nonneg.2 ((div_le_one h2).2 h1.le), sub_le_self _ (by positivity)⟩
        · rw [(hout i hi).2]
          exact ⟨le_rfl, zero_le_one⟩
      · have h1 := silence_mul x i
        rw [hall] at h1
        by_cases hi : i ∈ S
        · have h2 := (ht i).1
          rw [(hin i hi).2, sub_sub_cancel, mul_div_assoc', div_eq_iff h2.ne', mul_comm] at h1
          have h3 := mul_left_cancel₀ hω.ne' h1
          exact ⟨fun _ => h3.ge, fun _ => h3.le⟩
        · rw [(hout i hi).2, sub_zero, mul_one] at h1
          rw [(hout i hi).2, h1]
          exact ⟨fun h => absurd h (lt_irrefl _), fun _ => (hout i hi).1⟩

end

end GameTheoryLib.Examples.RandomAccess
