module

public import GameTheoryLib.Examples.NormalForm.RandomAccess
public import GameTheoryLib.NormalForm.Pareto
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# How many equilibria does random access have?

This continues `RandomAccess`. Let all `K` users have the same threshold `c`.

- `isAccessEquilibrium_equal_iff`: each nonempty group of users gives one equilibrium. The other
  users wait. In a group of `k ≥ 2` users, everybody transmits with the probability
  `1 - c ^ (1 / (k - 1))`.
- `ncard_isNashEquilibrium`: so there are exactly `2 ^ K - 1` equilibria.
- `payoff_eq_zero`: a user who does not transmit always gets zero. So all users get zero if the
  group has at least two users. Random access wastes everything here.
- `isParetoOptimal_iff`: an equilibrium is Pareto optimal only if one user has the channel alone.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§9.2.2
and 9.2.4.
-/

namespace GameTheoryLib.Examples.RandomAccess

open Finset Function StrategicGame Convexity

public section

variable {N : Type*} [Fintype N] [DecidableEq N] {a b x : N → ℝ} {c : ℝ}

/-! ### Equal thresholds -/

/-- The probability to transmit in a group of `k` users with the threshold `c`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.22). -/
@[expose]
noncomputable def groupRate (c : ℝ) (k : ℕ) : ℝ := if k = 1 then 1 else 1 - c ^ (1 / ((k : ℝ) - 1))

/-- The users in the group `S` transmit with the same probability, and the others wait. -/
@[expose]
noncomputable def groupProfile (c : ℝ) (S : Finset N) (i : N) : ℝ :=
  if i ∈ S then groupRate c #S else 0

private theorem root_pow (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    (c ^ (1 / ((k : ℝ) - 1))) ^ (k - 1) = c := by
  have h1 : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [← h1, one_div, Real.rpow_inv_natCast_pow hc.le (by omega)]

private theorem root_lt_one (hc : c ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    c ^ (1 / ((k : ℝ) - 1)) < 1 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.rpow_lt_one hc.1.le hc.2 (by apply div_pos <;> linarith)

private theorem groupRate_pos (hc : c ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < groupRate c k := by
  rw [groupRate]
  split_ifs with h
  · exact one_pos
  · exact sub_pos.2 (root_lt_one hc (by omega))

/-- **All equilibria for equal thresholds.** Each nonempty group of users gives one equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.2.1. -/
theorem isAccessEquilibrium_equal_iff [Nonempty N] (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    IsAccessEquilibrium (fun _ => c) x ↔ ∃ S : Finset N, S.Nonempty ∧ x = groupProfile c S := by
  rw [isAccessEquilibrium_iff fun _ => hc]
  have hsingle (i : N) : groupProfile c {i} = Pi.single i 1 := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [groupProfile, groupRate]
    · simp [groupProfile, hj]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨S, hS, ω, hω, hprod, hin, hout⟩)
    · exact ⟨{i}, singleton_nonempty i, (hsingle i).symm⟩
    · refine ⟨S, card_pos.1 (by omega), funext fun i => ?_⟩
      rw [groupProfile]
      split_ifs with hi
      · rw [(hin i hi).2, groupRate, ite_eq_right (by omega)]
        congr 1
        rw [prod_const] at hprod
        have hr := Real.rpow_nonneg hc.1.le (1 / ((#S : ℝ) - 1))
        refine (pow_left_inj₀ (div_pos hω hc.1).le hr (by omega : #S - 1 ≠ 0)).1 ?_
        rw [root_pow hc.1 hS, div_pow, hprod, div_eq_iff (pow_pos hc.1 _).ne', ← pow_succ',
          Nat.sub_add_cancel (by omega)]
      · exact (hout i hi).2
  · rintro ⟨S, hS, rfl⟩
    rcases (Nat.succ_le_of_lt hS.card_pos).eq_or_lt with h1 | h1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1.symm
      exact Or.inl ⟨i, hsingle i⟩
    · have hr := root_lt_one hc h1
      have hr0 : 0 < c ^ (1 / ((#S : ℝ) - 1)) := Real.rpow_pos_of_pos hc.1 _
      have hω : c * c ^ (1 / ((#S : ℝ) - 1)) < c := mul_lt_of_lt_one_right hc.1 hr
      refine Or.inr ⟨S, h1, c * c ^ (1 / ((#S : ℝ) - 1)), mul_pos hc.1 hr0, ?_, fun i hi => ?_,
        fun i hi => ⟨hω.le, ite_eq_right hi⟩⟩
      · rw [mul_pow, root_pow hc.1 h1, prod_const, ← pow_succ, Nat.sub_add_cancel (by omega)]
      · refine ⟨hω, ?_⟩
        rw [groupProfile, ite_eq_left hi, groupRate, ite_eq_right (by omega),
          mul_div_cancel_left₀ _ hc.1.ne']

omit [Fintype N] in
/-- Different groups give different equilibria. -/
theorem groupProfile_injOn (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    Set.InjOn (groupProfile c) {S : Finset N | S.Nonempty} := by
  have hmem {S : Finset N} (hS : S.Nonempty) (i : N) : i ∈ S ↔ 0 < groupProfile c S i := by
    rw [groupProfile]
    split_ifs with hi
    · exact ⟨fun _ => groupRate_pos hc hS.card_pos, fun _ => hi⟩
    · exact ⟨fun h => absurd h hi, fun h => absurd h (lt_irrefl _)⟩
  intro S hS T hT h
  ext i
  rw [hmem hS, hmem hT, h]

/-- Let `K` users have equal thresholds. Then there are exactly `2 ^ K - 1` equilibria. -/
theorem ncard_isAccessEquilibrium [Nonempty N] (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    {x : N → ℝ | IsAccessEquilibrium (fun _ => c) x}.ncard = 2 ^ Fintype.card N - 1 := by
  have h1 : {x : N → ℝ | IsAccessEquilibrium (fun _ => c) x} =
      groupProfile c '' {S : Finset N | S.Nonempty} := by
    ext x
    rw [Set.mem_ofPred_eq, isAccessEquilibrium_equal_iff hc]
    exact exists_congr fun S => and_congr_right fun _ => eq_comm
  have h2 : {S : Finset N | S.Nonempty} = ((univ.erase ∅ : Finset (Finset N)) : Set _) := by
    ext S
    simp [nonempty_iff_ne_empty]
  rw [h1, (groupProfile_injOn hc).ncard_image, h2, Set.ncard_coe_finset,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset]

/-- The mixed strategy that transmits with the probability `p`. -/
@[expose]
noncomputable def coin (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : MixedStrategy Bool where
  weights := Finsupp.equivFunOnFinite.symm fun c => if c then p else 1 - p
  nonneg c := by cases c <;> simp [hp.1, hp.2]
  total := by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; simp

private theorem eq_of_weights_true {p q : MixedStrategy Bool}
    (h : p.weights true = q.weights true) : p = q := by
  have hp := p.total
  have hq := q.total
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at hp hq
  refine StdSimplex.ext (Finsupp.ext fun c => ?_)
  cases c
  · linarith
  · exact h

/-- **The number of equilibria.** Let `K` users have equal rewards and costs. Then the game of one
time slot has exactly `2 ^ K - 1` mixed equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§9.2.2.1
and 9.2.4.1. -/
theorem ncard_isNashEquilibrium [Nonempty N] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    {μ : N → MixedStrategy Bool |
      (accessGame (fun _ => a) fun _ => b).mixedExtension.IsNashEquilibrium μ}.ncard =
        2 ^ Fintype.card N - 1 := by
  have hc : b / (a + b) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  rw [← ncard_isAccessEquilibrium (N := N) hc]
  refine Set.ncard_congr (fun μ _ i => (μ i).weights true) (fun μ hμ => ?_) (fun μ ν _ _ h => ?_)
    fun x hx => ?_
  · exact (isNashEquilibrium_iff_threshold (fun _ => by positivity) μ).1 hμ
  · exact funext fun i => eq_of_weights_true (congrFun h i)
  · have h1 : (fun i => (coin (x i) (hx.1 i)).weights true) = x := by
      ext i
      simp [coin]
    refine ⟨fun i => coin (x i) (hx.1 i),
      (isNashEquilibrium_iff_threshold (fun _ => by positivity) _).2 ?_, h1⟩
    rw [h1]
    exact hx

/-! ### Payoffs -/

/-- Only a user who always transmits can gain something in an equilibrium. -/
theorem payoff_eq_zero (hab : ∀ i, 0 < a i + b i)
    (hx : IsAccessEquilibrium (fun i => b i / (a i + b i)) x) {i : N} (hi : x i < 1) :
    accessPayoff a b x i = 0 := by
  rw [accessPayoff]
  rcases (hx.1 i).1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · rw [le_antisymm ((hx.2 i).2 hi) ((hx.2 i).1 h0), mul_div_cancel₀ _ (hab i).ne', sub_self,
      mul_zero]

private theorem silence_mem (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : N) :
    silence x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun j _ => sub_nonneg.2 (hx j).2,
    prod_le_one₀ (fun j _ => sub_nonneg.2 (hx j).2) fun j _ => by linarith [(hx j).1]⟩

/-- No user gets more than the reward for a successful transmission. -/
theorem accessPayoff_le (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : N) : accessPayoff a b x i ≤ a i := by
  have h1 := silence_mem hx i
  have h2 : (a i + b i) * silence x i - b i ≤ a i := by
    nlinarith [ha i, hb i, h1.2]
  calc accessPayoff a b x i ≤ x i * a i := mul_le_mul_of_nonneg_left h2 (hx i).1
    _ ≤ a i := mul_le_of_le_one_left (ha i) (hx i).2

/-- The payoffs if user `i` has the channel alone. -/
theorem accessPayoff_single (a b : N → ℝ) (i : N) :
    accessPayoff a b (Pi.single i 1) = Pi.single i (a i) := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · have : silence (Pi.single j (1 : ℝ)) j = 1 :=
      prod_eq_one fun k hk => by simp [ne_of_mem_erase hk]
    simp [accessPayoff, this]
  · simp [accessPayoff, hj]

/-- No group of users gains together if one user has the channel alone. In each group, there is a
user who does not get more after a joint change of the group. So this is a strong equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.2.1. -/
theorem single_is_strong (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i : N) {C : Finset N}
    (hC : C.Nonempty) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ j ∉ C, x j = (Pi.single i 1 : N → ℝ) j) :
    ∃ j ∈ C, accessPayoff a b x j ≤ accessPayoff a b (Pi.single i 1) j := by
  rw [accessPayoff_single]
  by_cases hi : i ∈ C
  · exact ⟨i, hi, (accessPayoff_le ha hb hx i).trans_eq (by simp)⟩
  · obtain ⟨j, hj⟩ := hC
    have hji : j ≠ i := by
      rintro rfl
      exact hi hj
    refine ⟨j, hj, ?_⟩
    have h1 : silence x j = 0 :=
      prod_eq_zero (mem_erase.2 ⟨hji.symm, mem_univ i⟩) (by rw [h i hi]; simp)
    rw [accessPayoff, h1, Pi.single_eq_of_ne hji]
    nlinarith [(hx j).1, hb j]

private theorem sum_alone_le (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, x i * silence x i ≤ 1 := by
  have key (s : Finset N) :
      ∑ i ∈ s, x i * ∏ j ∈ s.erase i, (1 - x j) + ∏ j ∈ s, (1 - x j) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have hP0 : 0 ≤ ∏ j ∈ s, (1 - x j) := prod_nonneg fun j _ => sub_nonneg.2 (hx j).2
      have hP1 : ∏ j ∈ s, (1 - x j) ≤ 1 :=
        prod_le_one₀ (fun j _ => sub_nonneg.2 (hx j).2) fun j _ => by linarith [(hx j).1]
      have h1 : ∑ i ∈ s, x i * ∏ j ∈ (insert k s).erase i, (1 - x j) =
          (1 - x k) * ∑ i ∈ s, x i * ∏ j ∈ s.erase i, (1 - x j) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hki : k ≠ i := by
          rintro rfl
          exact hk hi
        rw [erase_insert_of_ne hki, prod_insert fun h => hk (mem_of_mem_erase h)]
        ring
      rw [sum_insert hk, erase_insert hk, h1, prod_insert hk]
      nlinarith [(hx k).1, (hx k).2]
  have h := key univ
  have h0 : 0 ≤ ∏ j, (1 - x j) := prod_nonneg fun j _ => sub_nonneg.2 (hx j).2
  exact (le_add_of_nonneg_right h0).trans h

/-- The sum of all payoffs is at most the largest reward. This is the payoff if the user with this
reward has the channel alone. -/
theorem sum_accessPayoff_le {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, a i ≤ A) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : ∑ i, accessPayoff a b x i ≤ A := by
  calc ∑ i, accessPayoff a b x i ≤ ∑ i, A * (x i * silence x i) := by
        refine sum_le_sum fun i _ => ?_
        have h1 := silence_mem hx i
        have h2 : 0 ≤ x i * silence x i := mul_nonneg (hx i).1 h1.1
        have h3 : 0 ≤ x i * b i * (1 - silence x i) :=
          mul_nonneg (mul_nonneg (hx i).1 (hb i)) (sub_nonneg.2 h1.2)
        rw [accessPayoff]
        nlinarith [mul_le_mul_of_nonneg_right (ha i) h2]
    _ = A * ∑ i, x i * silence x i := (mul_sum _ _ _).symm
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left (sum_alone_le hx) hA
    _ = A := mul_one A

/-- If user `i` gets the full reward, then nobody else transmits. -/
private theorem payoff_eq_zero_of_le {i j : N} (ha : 0 < a i) (hab : 0 < a i + b i)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hji : j ≠ i) (h : a i ≤ accessPayoff a b x i) :
    accessPayoff a b x j = 0 := by
  have h3 : 1 ≤ silence x i := by
    rw [accessPayoff] at h
    by_contra! hlt
    have h4 : (a i + b i) * silence x i - b i < a i := by nlinarith
    rcases le_or_gt ((a i + b i) * silence x i - b i) 0 with h5 | h5
    · linarith [mul_nonpos_of_nonneg_of_nonpos (hx i).1 h5]
    · linarith [mul_le_of_le_one_left h5.le (hx i).2]
  have h4 : silence x i ≤ 1 - x j := by
    rw [silence, ← mul_prod_erase _ _ (mem_erase.2 ⟨hji, mem_univ j⟩)]
    exact mul_le_of_le_one_right (sub_nonneg.2 (hx j).2)
      (prod_le_one₀ (fun k _ => sub_nonneg.2 (hx k).2) fun k _ => by linarith [(hx k).1])
  have h5 : x j = 0 := le_antisymm (by linarith) (hx j).1
  rw [accessPayoff, h5, zero_mul]

/-- An equilibrium is Pareto optimal if and only if one user has the channel alone.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§9.2.2.1
and 9.2.4.1. -/
theorem isParetoOptimal_iff [Nonempty N] (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {μ : N → MixedStrategy Bool} (hμ : (accessGame a b).mixedExtension.IsNashEquilibrium μ) :
    (accessGame a b).mixedExtension.IsParetoOptimal μ ↔
      ∃ i, (fun j => (μ j).weights true) = Pi.single i 1 := by
  have hab (i : N) : 0 < a i + b i := add_pos (ha i) (hb i)
  have hx := (isNashEquilibrium_iff_threshold hab μ).1 hμ
  have hpay (ν : N → MixedStrategy Bool) (i : N) :
      (accessGame a b).mixedExtension.payoff ν i =
        accessPayoff a b (fun j => (ν j).weights true) i := expectedPayoff_accessGame a b ν i
  constructor
  · intro hopt
    by_contra! hne
    have hlt (i : N) : (μ i).weights true < 1 := by
      refine (hx.1 i).2.lt_of_ne fun h1 => hne i (funext fun j => ?_)
      rcases eq_or_ne j i with rfl | hj
      · simp [h1]
      · rw [Pi.single_eq_of_ne hj]
        by_contra h0
        have h2 := (hx.2 j).1 ((hx.1 j).1.lt_of_ne (Ne.symm h0))
        have h3 : silence (fun j => (μ j).weights true) j = 0 :=
          prod_eq_zero (mem_erase.2 ⟨hj.symm, mem_univ i⟩) (by rw [h1, sub_self])
        rw [h3] at h2
        exact absurd (div_pos (hb j) (hab j)) (not_lt.2 h2)
    obtain ⟨i⟩ := ‹Nonempty N›
    let ν (j : N) : MixedStrategy Bool := .single (decide (j = i))
    have hν : (fun j => (ν j).weights true) = Pi.single i 1 := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [ν, *]
    have h1 (j : N) : (accessGame a b).mixedExtension.payoff μ j = 0 :=
      (hpay μ j).trans (payoff_eq_zero hab hx (hlt j))
    have h2 (j : N) : (accessGame a b).mixedExtension.payoff ν j = (Pi.single i (a i) : N → ℝ) j :=
      (hpay ν j).trans (by rw [hν, accessPayoff_single])
    refine hopt ν ⟨fun j => ?_, i, ?_⟩
    · rw [h1, h2]
      rcases eq_or_ne j i with rfl | hj
      · simpa using (ha j).le
      · simp [hj]
    · rw [h1, h2]
      simpa using ha i
  · rintro ⟨i, hi⟩ ν ⟨hall, j, hj⟩
    have h1 (j : N) : (accessGame a b).mixedExtension.payoff μ j = (Pi.single i (a i) : N → ℝ) j :=
      (hpay μ j).trans (by rw [hi, accessPayoff_single])
    have hν (j : N) := weights_mem (ν j)
    have h2 := (h1 i).symm.trans_le ((hall i).trans_eq (hpay ν i))
    have h3 := (h1 j).symm.trans_lt (hj.trans_eq (hpay ν j))
    rw [Pi.single_eq_same] at h2
    rcases eq_or_ne j i with rfl | hji
    · rw [Pi.single_eq_same] at h3
      exact absurd (accessPayoff_le (fun i => (ha i).le) (fun i => (hb i).le) hν j) (not_le.2 h3)
    · rw [Pi.single_eq_of_ne hji, payoff_eq_zero_of_le (ha i) (hab i) hν hji h2] at h3
      exact lt_irrefl _ h3

end

end GameTheoryLib.Examples.RandomAccess
