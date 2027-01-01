module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voting in a jury

A defendant is guilty or innocent, with equal probabilities. Each juror gets a private signal, which
is right with the probability `q > 1 / 2`. Then all jurors vote at the same time. The defendant is
convicted if at least `k` jurors vote for it. All jurors want the right verdict.

The signals are independent, given the truth. A juror chooses for each signal the probability of a
vote for conviction. We look at the game before the signals arrive. This is enough, because each
signal has positive probability.

With the majority rule, it is an equilibrium that all jurors vote as their signals say. In a large
jury, the verdict is then almost always right. This is Condorcet's jury theorem.
-/

open Finset Function Filter Topology

namespace GameTheoryLib

namespace Jury

public section

variable {N : Type*} [Fintype N] [DecidableEq N] {q : ℝ} {k : ℕ}

/-- The probability of the signal `t` if the truth is `s`. Here `true` stands for guilty. -/
@[expose] def signalProb (q : ℝ) (s t : Bool) : ℝ := if t = s then q else 1 - q

/-- The probability that a juror votes for conviction if the truth is `s`. The juror does this with
the probability `x t` after the signal `t`. -/
@[expose] noncomputable def voteProb (q : ℝ) (x : Bool → unitInterval) (s : Bool) : ℝ :=
  ∑ t, signalProb q s t * x t

/-- The probability of a conviction if the truth is `s`. First the signals `t` are drawn. Then `D`
is the set of the jurors who vote for conviction, and `k` votes are needed.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
@[expose] noncomputable def convictionProb (q : ℝ) (k : ℕ) (σ : N → Bool → unitInterval)
    (s : Bool) : ℝ :=
  ∑ t : N → Bool, (∏ i, signalProb q s (t i)) *
    ∑ D : Finset N, (∏ i, if i ∈ D then (σ i (t i) : ℝ) else 1 - σ i (t i)) *
      if k ≤ D.card then 1 else 0

/-- The **voting game of the jury**. All jurors have the same payoff. This is the probability of the
right verdict. Guilty and innocent defendants are equally likely.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
@[expose] noncomputable def game (N : Type*) [Fintype N] [DecidableEq N] (q : ℝ) (k : ℕ) :
    StrategicGame N ℝ where
  strategy _ := Bool → unitInterval
  payoff σ _ := (convictionProb q k σ true + (1 - convictionProb q k σ false)) / 2

/-- A **sincere** juror votes as the signal says. -/
@[expose] def sincere (t : Bool) : unitInterval := if t then 1 else 0

theorem voteProb_eq (q : ℝ) (x : Bool → unitInterval) (s : Bool) :
    voteProb q x s = q * x s + (1 - q) * x (!s) := by
  cases s <;> simp [voteProb, signalProb, add_comm]

@[simp] theorem voteProb_sincere (q : ℝ) (s : Bool) :
    voteProb q sincere s = if s then q else 1 - q := by
  cases s <;> simp [voteProb_eq, sincere]

/-- The votes of the jurors are independent, given the truth. -/
theorem convictionProb_eq (q : ℝ) (k : ℕ) (σ : N → Bool → unitInterval) (s : Bool) :
    convictionProb q k σ s = ∑ D : Finset N,
      (∏ i, if i ∈ D then voteProb q (σ i) s else 1 - voteProb q (σ i) s) *
        if k ≤ D.card then 1 else 0 := by
  simp only [convictionProb, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i t => signalProb q s t *
    if i ∈ D then (σ i t : ℝ) else 1 - σ i t]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ D
  · simp [h, voteProb]
  · simp only [h, ite_false, voteProb_eq]
    cases s <;> simp [signalProb] <;> ring

omit [Fintype N] [DecidableEq N] in
theorem voteProb_mem (hq : 0 ≤ q) (hq₁ : q ≤ 1) (x : Bool → unitInterval) (s : Bool) :
    0 ≤ voteProb q x s ∧ voteProb q x s ≤ 1 := by
  rw [voteProb_eq]
  have h₁ := (x s).2
  have h₂ := (x !s).2
  constructor
  · exact add_nonneg (mul_nonneg hq h₁.1) (mul_nonneg (sub_nonneg.2 hq₁) h₂.1)
  · nlinarith [mul_le_mul_of_nonneg_left h₁.2 hq,
      mul_le_mul_of_nonneg_left h₂.2 (sub_nonneg.2 hq₁)]

private theorem sum_prod_eq_one (r : N → ℝ) :
    ∑ D : Finset N, ∏ i, (if i ∈ D then r i else 1 - r i) = 1 := by
  have h := Finset.prod_add r (fun i => 1 - r i) univ
  rw [Finset.prod_eq_one fun _ _ => by ring, Finset.powerset_univ] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]

theorem convictionProb_mem (hq : 0 ≤ q) (hq₁ : q ≤ 1) (k : ℕ) (σ : N → Bool → unitInterval)
    (s : Bool) : 0 ≤ convictionProb q k σ s ∧ convictionProb q k σ s ≤ 1 := by
  have hprod (D : Finset N) :
      0 ≤ ∏ i, (if i ∈ D then voteProb q (σ i) s else 1 - voteProb q (σ i) s) :=
    Finset.prod_nonneg fun i _ => by
      have := voteProb_mem hq hq₁ (σ i) s
      split
      · exact this.1
      · exact sub_nonneg.2 this.2
  rw [convictionProb_eq]
  refine ⟨Finset.sum_nonneg fun D _ => mul_nonneg (hprod D) (by split <;> norm_num), ?_⟩
  refine (Finset.sum_le_sum fun D _ => ?_).trans_eq
    (sum_prod_eq_one fun i => voteProb q (σ i) s)
  by_cases h : k ≤ D.card
  · simp [h]
  · simpa [h] using hprod D

/-- If all jurors must agree, then the probabilities of their votes are multiplied. -/
theorem convictionProb_card (q : ℝ) (σ : N → Bool → unitInterval) (s : Bool) :
    convictionProb q (Fintype.card N) σ s = ∏ i, voteProb q (σ i) s := by
  rw [convictionProb_eq, Finset.sum_eq_single univ]
  · simp
  · intro D _ hD
    rw [ite_eq_right, mul_zero]
    exact not_le.2 ((Finset.card_lt_iff_ne_univ D).2 hD)
  · simp

/-- All jurors except `i` have the strategy `x`. Then the probability of a conviction is linear in
the vote of juror `i`. The slope is the probability that this vote decides. -/
theorem convictionProb_update (q : ℝ) (k : ℕ) (x : Bool → unitInterval) (i : N) (s : Bool) :
    ∃ b, ∀ z : Bool → unitInterval, convictionProb q (k + 1) (update (fun _ : N => x) i z) s =
      voteProb q z s * ((Fintype.card N - 1).choose k * voteProb q x s ^ k *
        (1 - voteProb q x s) ^ (Fintype.card N - 1 - k)) + b := by
  set r := voteProb q x s
  let R (D : Finset N) : ℝ := r ^ D.card * (1 - r) ^ (Fintype.card N - 1 - D.card)
  refine ⟨∑ D ∈ (univ.erase i).powerset, R D * if k + 1 ≤ D.card then 1 else 0, fun z => ?_⟩
  have hsum : ∑ D ∈ (univ.erase i).powerset, R D * (if D.card = k then 1 else 0) =
      (Fintype.card N - 1).choose k * r ^ k * (1 - r) ^ (Fintype.card N - 1 - k) := by
    have h := Finset.sum_powerset_apply_card (fun j => r ^ j *
      (1 - r) ^ (Fintype.card N - 1 - j) * (if j = k then (1 : ℝ) else 0)) (x := univ.erase i)
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ] at h
    refine h.trans ?_
    by_cases hk : k ∈ range (Fintype.card N - 1 + 1)
    · rw [Finset.sum_eq_single_of_mem k hk fun j _ hj => by simp [hj]]
      simp [mul_assoc]
    · rw [Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right (fun h : j = k => hk (h ▸ hj))]; simp,
        Nat.choose_eq_zero_of_lt (by simpa using hk)]
      simp
  have hsplit (F : Finset N → ℝ) : ∑ D, F D = ∑ D ∈ (univ.erase i).powerset, F D +
      ∑ D ∈ (univ.erase i).powerset, F (insert i D) := by
    rw [← Finset.sum_powerset_insert (notMem_erase i univ), Finset.insert_erase (mem_univ i),
      Finset.powerset_univ]
  rw [← hsum, convictionProb_eq, hsplit, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hi : i ∉ D := fun h => notMem_erase i univ (mem_powerset.1 hD h)
  have hR : ∏ j ∈ univ.erase i, (if j ∈ D then r else 1 - r) = R D := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (mem_powerset.1 hD),
      ← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (mem_powerset.1 hD),
      Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]
  have h₁ : ∏ j, (if j ∈ D then voteProb q (update (fun _ : N => x) i z j) s
      else 1 - voteProb q (update (fun _ : N => x) i z j) s) = (1 - voteProb q z s) * R D := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← hR]
    congr 1
    · simp [hi]
    · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj, r]
  have h₂ : ∏ j, (if j ∈ insert i D then voteProb q (update (fun _ : N => x) i z j) s
      else 1 - voteProb q (update (fun _ : N => x) i z j) s) = voteProb q z s * R D := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← hR]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj, r]
  rw [h₁, h₂, Finset.card_insert_of_notMem hi]
  rcases lt_trichotomy D.card k with h | h | h
  · simp [h.ne, h.not_ge, h.le.not_gt]
  · simp [h]
  · simp [h.ne', h.le, h]
    ring

/-- **Sincere votes.** If there are `2 m + 1` jurors and the majority decides, then it is an
equilibrium that all jurors vote as their signals say.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
theorem isNashEquilibrium_sincere (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) {m : ℕ}
    (hN : Fintype.card N = 2 * m + 1) :
    (game N q (m + 1)).IsNashEquilibrium fun _ => sincere := by
  intro i (z : Bool → unitInterval)
  change (convictionProb q (m + 1) (update (fun _ : N => sincere) i z) true + (1 -
    convictionProb q (m + 1) (update (fun _ : N => sincere) i z) false)) / 2 ≤
      (convictionProb q (m + 1) (fun _ : N => sincere) true + (1 -
        convictionProb q (m + 1) (fun _ : N => sincere) false)) / 2
  obtain ⟨b, hb⟩ := convictionProb_update (N := N) q m sincere i true
  obtain ⟨c, hc⟩ := convictionProb_update (N := N) q m sincere i false
  have hb' := hb sincere
  have hc' := hc sincere
  rw [update_eq_self_iff.2 rfl] at hb' hc'
  rw [hb, hc, hb', hc']
  simp only [voteProb_sincere, hN, ite_true, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
  rw [voteProb_eq, voteProb_eq, Bool.not_true, Bool.not_false]
  rw [show 2 * m - m = m by omega, sub_sub_cancel]
  have hP : 0 ≤ ((2 * m).choose m : ℝ) * q ^ m * (1 - q) ^ m := by
    have := sub_nonneg.2 hq₁
    positivity
  rw [show ((2 * m).choose m : ℝ) * (1 - q) ^ m * q ^ m =
    (2 * m).choose m * q ^ m * (1 - q) ^ m by ring]
  have h₁ : 0 ≤ (2 * q - 1) * (1 - (z true : ℝ) + z false) :=
    mul_nonneg (by linarith) (by linarith [(z true).2.2, (z false).2.1])
  nlinarith [mul_nonneg hP h₁]

/-- The inequality of Chebyshev for the number of votes. -/
private theorem sum_le_variance {n : ℕ} (hN : Fintype.card N = n) (hn : 0 < n) {r e : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (he : 0 < e) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ j, p j → (n * e) ^ 2 ≤ (n * r - j) ^ 2) :
    ∑ D : Finset N, (∏ i, if i ∈ D then r else 1 - r) * (if p D.card then 1 else 0) ≤
      r * (1 - r) / (n * e ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hvar : ∑ j ∈ range (n + 1), (n * r - j) ^ 2 * (n.choose j * r ^ j * (1 - r) ^ (n - j)) =
      n * r * (1 - r) := by
    have h := congrArg (Polynomial.eval r) (bernsteinPolynomial.variance ℝ n)
    simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using h
  have hprod (D : Finset N) : ∏ i, (if i ∈ D then r else 1 - r) =
      r ^ D.card * (1 - r) ^ (n - D.card) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sdiff_eq_filter, Finset.card_univ_sdiff, hN]
  have h := Finset.sum_powerset_apply_card (fun j => r ^ j * (1 - r) ^ (n - j) *
    (if p j then (1 : ℝ) else 0)) (x := (univ : Finset N))
  rw [Finset.powerset_univ, Finset.card_univ, hN] at h
  simp only [hprod]
  rw [h, le_div_iff₀ (by positivity)]
  have hle : (∑ j ∈ range (n + 1), n.choose j • (r ^ j * (1 - r) ^ (n - j) *
      (if p j then (1 : ℝ) else 0))) * (n * e) ^ 2 ≤ n * r * (1 - r) := by
    rw [← hvar, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hw : 0 ≤ (n.choose j : ℝ) * r ^ j * (1 - r) ^ (n - j) := by
      have := sub_nonneg.2 hr₁
      positivity
    rw [nsmul_eq_mul]
    by_cases hj : p j
    · simp only [hj, ite_true, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left (hp j hj) hw]
    · simp only [hj, ite_false, mul_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _) hw
  refine le_of_mul_le_mul_left ?_ hn'
  linarith

/-- All jurors have the same strategy. If the expected share of the votes for conviction is smaller
than the share `k / n` that is needed, then a conviction is not likely. -/
theorem convictionProb_le (hq : 0 ≤ q) (hq₁ : q ≤ 1) {n : ℕ} (hN : Fintype.card N = n)
    (hn : 0 < n) {e : ℝ} (he : 0 < e) (x : Bool → unitInterval) (s : Bool)
    (hk : n * (voteProb q x s + e) ≤ k) :
    convictionProb q k (fun _ : N => x) s ≤ 1 / (n * e ^ 2) := by
  obtain ⟨h₀, h₁⟩ := voteProb_mem hq hq₁ x s
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [convictionProb_eq]
  refine (sum_le_variance hN hn h₀ h₁ he (fun j => k ≤ j) fun j hj => ?_).trans
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
  have hj : (k : ℝ) ≤ j := Nat.cast_le.2 hj
  have h : n * e ≤ j - n * voteProb q x s := by linarith
  calc (n * e) ^ 2 ≤ (j - n * voteProb q x s) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by ring

/-- All jurors have the same strategy. If the expected share of the votes for conviction is larger
than the share `k / n` that is needed, then an acquittal is not likely. -/
theorem one_sub_convictionProb_le (hq : 0 ≤ q) (hq₁ : q ≤ 1) {n : ℕ} (hN : Fintype.card N = n)
    (hn : 0 < n) {e : ℝ} (he : 0 < e) (x : Bool → unitInterval) (s : Bool)
    (hk : k ≤ n * (voteProb q x s - e)) :
    1 - convictionProb q k (fun _ : N => x) s ≤ 1 / (n * e ^ 2) := by
  obtain ⟨h₀, h₁⟩ := voteProb_mem hq hq₁ x s
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := sum_le_variance hN hn h₀ h₁ he (fun j => ¬ k ≤ j) fun j hj => by
    have hj : (j : ℝ) ≤ k := Nat.cast_le.2 (not_le.1 hj).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine (le_of_eq ?_).trans (h.trans
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity)))
  rw [convictionProb_eq]
  refine (congrArg (· - _) (sum_prod_eq_one fun _ : N => voteProb q x s).symm).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hD : k ≤ D.card <;> simp [hD]

/-- **Condorcet's jury theorem** with a bound. There are `2 m + 1` sincere jurors, and the majority
decides. Then an innocent defendant is rarely convicted, and a guilty one is rarely acquitted.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
theorem errors_sincere_le (hq : 1 / 2 < q) (hq₁ : q ≤ 1) {m : ℕ}
    (hN : Fintype.card N = 2 * m + 1) :
    convictionProb q (m + 1) (fun _ : N => sincere) false ≤
        q * (1 - q) / ((2 * m + 1) * (q - 1 / 2) ^ 2) ∧
      1 - convictionProb q (m + 1) (fun _ : N => sincere) true ≤
        q * (1 - q) / ((2 * m + 1) * (q - 1 / 2) ^ 2) := by
  have he : 0 < q - 1 / 2 := sub_pos.2 hq
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · rw [convictionProb_eq]
    simp only [voteProb_sincere, Bool.false_eq_true, ite_false]
    have h := sum_le_variance hN (Nat.succ_pos _) (sub_nonneg.2 hq₁) (by linarith) he
      (fun j => m + 1 ≤ j) fun j hj => by
        have hj : (m : ℝ) + 1 ≤ j := by exact_mod_cast hj
        push_cast
        refine sq_le_sq' ?_ ?_ |>.trans_eq (neg_sq _) <;> nlinarith
    push_cast at h
    rw [mul_comm (1 - q) (1 - (1 - q))] at h
    simpa only [sub_sub_cancel] using h
  · have hone := sum_prod_eq_one fun _ : N => q
    have h := sum_le_variance hN (Nat.succ_pos _) (by linarith : 0 ≤ q) hq₁ he
      (fun j => ¬ m + 1 ≤ j) fun j hj => by
        have hj : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 hj)
        push_cast
        refine sq_le_sq' ?_ ?_ <;> nlinarith
    push_cast at h
    refine (le_of_eq ?_).trans h
    rw [convictionProb_eq]
    refine (congrArg (· - _) hone.symm).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [voteProb_sincere, ite_true]
    by_cases hD : m + 1 ≤ D.card <;> simp [hD]

/-- **Condorcet's jury theorem.** With the majority rule and sincere jurors, both errors vanish in a
large jury. -/
theorem tendsto_errors_sincere (hq : 1 / 2 < q) (hq₁ : q ≤ 1) :
    Tendsto (fun m : ℕ => convictionProb q (m + 1) (fun _ : Fin (2 * m + 1) => sincere) false)
        atTop (𝓝 0) ∧
      Tendsto
        (fun m : ℕ => 1 - convictionProb q (m + 1) (fun _ : Fin (2 * m + 1) => sincere) true)
        atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ => q * (1 - q) / ((2 * (m : ℝ) + 1) * (q - 1 / 2) ^ 2))
      atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop (Tendsto.atTop_mul_const (pow_pos (sub_pos.2 hq) 2) ?_) _
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hq₀ : 0 ≤ q := by linarith
  constructor
  · exact squeeze_zero (fun m => (convictionProb_mem hq₀ hq₁ _ _ _).1)
      (fun m => (errors_sincere_le hq hq₁ (Fintype.card_fin _)).1) hlim
  · exact squeeze_zero (fun m => sub_nonneg.2 (convictionProb_mem hq₀ hq₁ _ _ _).2)
      (fun m => (errors_sincere_le hq hq₁ (Fintype.card_fin _)).2) hlim

end

end Jury

end GameTheoryLib
