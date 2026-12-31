module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flipping a coin together

Some players want to find a random answer, yes or no. They flip coins one after the other, and each
coin is visible to all. The game is a binary tree (`CoinGame`). At each node, one player flips a
coin, and the coin selects the next node. A leaf gives the answer.

The members of a group can work together and choose their coins. How much does this change the
probability of an answer? `CoinGame.best S y G` is the largest probability of the answer `y` that
the group `S` can reach if all others flip fair coins.

- `CoinGame.isGreatest_best`: this number is a maximum over all plans of the group.
- `CoinGame.best_eq_one_or`: for each group, either the group can force yes, or the players outside
  can force no.
- `CoinGame.pow_le_prod_best`: take groups such that each player is outside of exactly `e` of them.
  Then the product of the best probabilities of these groups is at least `p ^ e`, where `p` is the
  probability in the fair game.
- `CoinGame.mul_log_le_sum_best`: so the groups cannot all have a small influence.
- `CoinGame.mul_log_le_average`: on average, a group of `k` of the `n` players adds at least
  `k / n * (p * log (1 / p))` to the probability of an answer.

Votes at the same time are in `GameTheoryLib.Coalitional.Influence`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, §4.3, Theorem 4.6, pages 1381 and 1382 (Ben-Or and Linial 1989). The source sketches the
case of single players without the induction. The general version for families of groups, the
constant and the proofs are our own.
-/

namespace GameTheoryLib.Coalitional

public section

open Finset

/-- **A coin-flipping game** in standard form. At `node i a b`, the player `i` flips a coin. The
game goes on with `a` for heads and with `b` for tails. A leaf gives the answer, where `true` is
yes.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.3, page 1381. -/
inductive CoinGame (N : Type*) where
  /-- The end of the game with an answer. -/
  | leaf (answer : Bool) : CoinGame N
  /-- A player flips a coin. -/
  | node (player : N) (heads tails : CoinGame N) : CoinGame N

namespace CoinGame

variable {N : Type*} [DecidableEq N]

/-- The largest probability of the answer `y` that the group `S` can reach. The members of `S`
choose the side of their coins, and all others flip fair coins. For the empty group, this is the
probability of `y` in the fair game.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.3, page 1381. -/
@[expose] noncomputable def best (S : Finset N) (y : Bool) : CoinGame N → ℝ
  | leaf z => if z = y then 1 else 0
  | node i a b => if i ∈ S then max (best S y a) (best S y b) else (best S y a + best S y b) / 2

/-- The probability of the answer `y` if the group `S` uses the plan `σ`. The plan gives a side of
the coin for each list of earlier coins. -/
@[expose] noncomputable def play (S : Finset N) (y : Bool) : (List Bool → Bool) → CoinGame N → ℝ
  | _, leaf z => if z = y then 1 else 0
  | σ, node i a b =>
    if i ∈ S then
      if σ [] then play S y (fun l => σ (true :: l)) a else play S y (fun l => σ (false :: l)) b
    else (play S y (fun l => σ (true :: l)) a + play S y (fun l => σ (false :: l)) b) / 2

variable {S T : Finset N} {y : Bool}

/-- **The best plan.** The number `best S y G` is the maximum over all plans of the group. -/
theorem isGreatest_best (S : Finset N) (y : Bool) (G : CoinGame N) :
    IsGreatest (Set.range fun σ => play S y σ G) (best S y G) := by
  induction G with
  | leaf z => exact ⟨⟨fun _ => true, rfl⟩, by rintro _ ⟨σ, rfl⟩; exact le_rfl⟩
  | node i a b iha ihb =>
    obtain ⟨⟨σa, ha⟩, ha'⟩ := iha
    obtain ⟨⟨σb, hb⟩, hb'⟩ := ihb
    have hle (σ : List Bool → Bool) : play S y σ a ≤ best S y a ∧ play S y σ b ≤ best S y b :=
      ⟨ha' ⟨σ, rfl⟩, hb' ⟨σ, rfl⟩⟩
    refine ⟨⟨fun l => match l with
      | [] => decide (best S y b ≤ best S y a)
      | true :: l => σa l
      | false :: l => σb l, ?_⟩, ?_⟩
    · simp only at ha hb
      simp only [play, best, ha, hb, decide_eq_true_eq]
      split_ifs with h₁ h₂
      · exact (max_eq_left h₂).symm
      · exact (max_eq_right (not_le.1 h₂).le).symm
      · rfl
    · rintro _ ⟨σ, rfl⟩
      simp only [play, best]
      split_ifs
      · exact (hle _).1.trans (le_max_left _ _)
      · exact (hle _).2.trans (le_max_right _ _)
      · linarith [(hle fun l => σ (true :: l)).1, (hle fun l => σ (false :: l)).2]

/-- The best probability is a probability. -/
theorem best_mem_Icc (S : Finset N) (y : Bool) (G : CoinGame N) : best S y G ∈ Set.Icc 0 1 := by
  induction G with
  | leaf z => by_cases h : z = y <;> simp [best, h]
  | node i a b iha ihb =>
    simp only [best]
    split_ifs
    · exact ⟨iha.1.trans (le_max_left _ _), max_le iha.2 ihb.2⟩
    · exact ⟨by linarith [iha.1, ihb.1], by linarith [iha.2, ihb.2]⟩

/-- A larger group can reach at least the same probability. -/
theorem best_mono (h : S ⊆ T) (y : Bool) (G : CoinGame N) : best S y G ≤ best T y G := by
  induction G with
  | leaf z => exact le_rfl
  | node i a b iha ihb =>
    simp only [best]
    split_ifs with h₁ h₂ h₂
    · exact max_le_max iha ihb
    · exact absurd (h h₁) h₂
    · linarith [le_max_left (best T y a) (best T y b), le_max_right (best T y a) (best T y b)]
    · linarith

/-- In the fair game, the probabilities of the two answers have the sum one. -/
theorem best_empty_add (y : Bool) (G : CoinGame N) : best ∅ y G + best ∅ (!y) G = 1 := by
  induction G with
  | leaf z => cases z <;> cases y <;> simp [best]
  | node i a b iha ihb =>
    simp only [best, notMem_empty, ite_false]
    linarith

/-- **Somebody can force an answer.** For each group, either the group can force the answer `y`, or
the players outside can force the other answer. -/
theorem best_eq_one_or [Fintype N] (S : Finset N) (y : Bool) (G : CoinGame N) :
    best S y G = 1 ∨ best Sᶜ (!y) G = 1 := by
  induction G with
  | leaf z => cases z <;> cases y <;> simp [best]
  | node i a b iha ihb =>
    have ha := (best_mem_Icc S y a).2
    have hb := (best_mem_Icc S y b).2
    have ha' := (best_mem_Icc Sᶜ (!y) a).2
    have hb' := (best_mem_Icc Sᶜ (!y) b).2
    by_cases hi : i ∈ S
    · simp only [best, hi, mem_compl, not_true_eq_false, ite_true, ite_false]
      rcases iha with h₁ | h₁
      · exact Or.inl (by rw [h₁, max_eq_left hb])
      · rcases ihb with h₂ | h₂
        · exact Or.inl (by rw [h₂, max_eq_right ha])
        · exact Or.inr (by rw [h₁, h₂]; norm_num)
    · simp only [best, hi, mem_compl, not_false_eq_true, ite_true, ite_false]
      rcases iha with h₁ | h₁
      · rcases ihb with h₂ | h₂
        · exact Or.inl (by rw [h₁, h₂]; norm_num)
        · exact Or.inr (by rw [h₂, max_eq_right ha'])
      · exact Or.inr (by rw [h₁, max_eq_left hb'])

/-! ### The product of the best probabilities -/

/-- The inequality between the geometric and the arithmetic mean, without roots. -/
private theorem prod_le_mean_pow {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {z : ι → ℝ}
    (hz : ∀ j ∈ J, 0 ≤ z j) : ∏ j ∈ J, z j ≤ ((∑ j ∈ J, z j) / #J) ^ #J := by
  have hpos : (0 : ℝ) < #J := by exact_mod_cast hJ.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted J (fun _ => 1 / (#J : ℝ)) z
    (fun _ _ => by positivity) (by simp [hpos.ne']) hz
  rw [Real.finsetProd_rpow _ _ hz, ← mul_sum, one_div_mul_eq_div] at h
  have h₁ := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg hz) _) h #J
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (prod_nonneg hz), one_div_mul_cancel hpos.ne',
    Real.rpow_one] at h₁

/-- The step of the induction. It says that the geometric mean of sums is at least the sum of the
geometric means. -/
private theorem mean_pow_le {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {a b : ι → ℝ}
    (ha : ∀ j ∈ J, 0 ≤ a j) (hb : ∀ j ∈ J, 0 ≤ b j) {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hM : 0 ≤ M) (h₁ : p ^ #J ≤ M * ∏ j ∈ J, a j) (h₂ : q ^ #J ≤ M * ∏ j ∈ J, b j) :
    ((p + q) / 2) ^ #J ≤ M * ∏ j ∈ J, (a j + b j) / 2 := by
  have hc₀ : ∀ j ∈ J, 0 ≤ (a j + b j) / 2 := fun j hj => by linarith [ha j hj, hb j hj]
  have hR : 0 ≤ M * ∏ j ∈ J, (a j + b j) / 2 := mul_nonneg hM (prod_nonneg hc₀)
  have hJ₀ : #J ≠ 0 := hJ.card_ne_zero
  rcases (show 0 ≤ (p + q) / 2 by linarith).eq_or_lt with h₀ | hm
  · rwa [← h₀, zero_pow hJ₀]
  -- No sum is zero.
  have hc : ∀ j ∈ J, 0 < (a j + b j) / 2 := fun j hj => by
    refine (hc₀ j hj).lt_of_ne fun h => ?_
    have haj : a j = 0 := by linarith [ha j hj, hb j hj]
    have hbj : b j = 0 := by linarith [ha j hj, hb j hj]
    rw [prod_eq_zero hj haj, mul_zero] at h₁
    rw [prod_eq_zero hj hbj, mul_zero] at h₂
    have hp₀ := pow_eq_zero_iff hJ₀ |>.1 (h₁.antisymm (pow_nonneg hp _))
    have hq₀ := pow_eq_zero_iff hJ₀ |>.1 (h₂.antisymm (pow_nonneg hq _))
    rw [hp₀, hq₀] at hm
    norm_num at hm
  have hC : 0 < ∏ j ∈ J, (a j + b j) / 2 := prod_pos hc
  have key {x : ι → ℝ} (hx : ∀ j ∈ J, 0 ≤ x j) {r : ℝ} (h : r ^ #J ≤ M * ∏ j ∈ J, x j) :
      r ^ #J ≤ M * (∏ j ∈ J, (a j + b j) / 2) *
        ((∑ j ∈ J, x j / ((a j + b j) / 2)) / #J) ^ #J := by
    have h₃ := prod_le_mean_pow hJ fun j hj => div_nonneg (hx j hj) (hc j hj).le
    rw [prod_div_distrib, div_le_iff₀ hC] at h₃
    calc r ^ #J ≤ M * ∏ j ∈ J, x j := h
      _ ≤ M * (((∑ j ∈ J, x j / ((a j + b j) / 2)) / #J) ^ #J * ∏ j ∈ J, (a j + b j) / 2) := by
        gcongr
      _ = _ := by ring
  have hα := key ha h₁
  have hβ := key hb h₂
  set α := (∑ j ∈ J, a j / ((a j + b j) / 2)) / #J with hαdef
  set β := (∑ j ∈ J, b j / ((a j + b j) / 2)) / #J with hβdef
  have hα₀ : 0 ≤ α := div_nonneg (sum_nonneg fun j hj => div_nonneg (ha j hj) (hc j hj).le)
    (Nat.cast_nonneg _)
  have hβ₀ : 0 ≤ β := div_nonneg (sum_nonneg fun j hj => div_nonneg (hb j hj) (hc j hj).le)
    (Nat.cast_nonneg _)
  have hsum : α + β = 2 := by
    rw [hαdef, hβdef, ← add_div, ← sum_add_distrib, sum_congr rfl fun j hj => show
      a j / ((a j + b j) / 2) + b j / ((a j + b j) / 2) = 2 by
        have := (hc j hj).ne'
        rw [← add_div, div_eq_iff this]
        ring, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hJ₀)]
  by_contra! hlt
  have step {r γ : ℝ} (hγ : 0 ≤ γ)
      (h : r ^ #J ≤ M * (∏ j ∈ J, (a j + b j) / 2) * γ ^ #J) : r ≤ (p + q) / 2 * γ := by
    refine le_of_pow_le_pow_left₀ hJ₀ (by positivity) (h.trans ?_)
    rw [mul_pow]
    gcongr
  have step' {r γ : ℝ} (hγ : 0 < γ)
      (h : r ^ #J ≤ M * (∏ j ∈ J, (a j + b j) / 2) * γ ^ #J) : r < (p + q) / 2 * γ := by
    refine lt_of_pow_lt_pow_left₀ #J (by positivity) (h.trans_lt ?_)
    rw [mul_pow]
    gcongr
  have hfin : (p + q) / 2 * α + (p + q) / 2 * β = p + q := by
    rw [← mul_add, hsum]
    ring
  rcases hα₀.eq_or_lt with h | h
  · linarith [step hα₀ hα, step' (show 0 < β by linarith) hβ]
  · linarith [step' h hα, step hβ₀ hβ]

/-- **The product inequality.** Take a family of groups such that each player is outside of exactly
`e` groups, with `e ≠ 0`. Let `p` be the probability of an answer in the fair game. Then the product
of the best probabilities of all groups for this answer is at least `p ^ e`.

If the groups are the single players of a set with `n` players, then `e = n - 1`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.3, page 1382. -/
theorem pow_le_prod_best {ι : Type*} [Fintype ι] (C : ι → Finset N) {e : ℕ} (he : e ≠ 0)
    (hC : ∀ i, #{j | i ∉ C j} = e) (y : Bool) (G : CoinGame N) :
    best ∅ y G ^ e ≤ ∏ j, best (C j) y G := by
  have h₀ (S : Finset N) (G : CoinGame N) : 0 ≤ best S y G := (best_mem_Icc S y G).1
  induction G with
  | leaf z => by_cases h : z = y <;> simp [best, h, he]
  | node i a b iha ihb =>
    have hJ : ({j | i ∉ C j} : Finset ι).Nonempty := card_ne_zero.1 (hC i ▸ he)
    rw [← prod_filter_mul_prod_filter_not univ (fun j => i ∈ C j)] at iha ihb ⊢
    set M := ∏ j with i ∈ C j, best (C j) y (node i a b) with hM
    have hMa : ∏ j with i ∈ C j, best (C j) y a ≤ M := prod_le_prod₀ (fun j _ => h₀ _ _)
      fun j hj => by simp [best, (mem_filter.1 hj).2]
    have hMb : ∏ j with i ∈ C j, best (C j) y b ≤ M := prod_le_prod₀ (fun j _ => h₀ _ _)
      fun j hj => by simp [best, (mem_filter.1 hj).2]
    have h := mean_pow_le (M := M) hJ (fun j _ => h₀ (C j) a) (fun j _ => h₀ (C j) b) (h₀ ∅ a)
      (h₀ ∅ b) (prod_nonneg fun j _ => h₀ _ _)
      (hC i ▸ iha.trans (mul_le_mul_of_nonneg_right hMa (prod_nonneg fun j _ => h₀ _ _)))
      (hC i ▸ ihb.trans (mul_le_mul_of_nonneg_right hMb (prod_nonneg fun j _ => h₀ _ _)))
    rw [hC i] at h
    refine le_trans (le_of_eq (by simp [best])) (h.trans (le_of_eq ?_))
    congr 1
    exact prod_congr rfl fun j hj => by simp [best, (mem_filter.1 hj).2]

/-- **Not all groups have a small influence.** Take a family of `m` groups such that each player is
outside of exactly `e` groups, with `e ≠ 0`. Together, the groups add at least
`(m - e) * (p * log (1 / p))` to the probability `p` of an answer. -/
theorem mul_log_le_sum_best {ι : Type*} [Fintype ι] (C : ι → Finset N) {e : ℕ} (he : e ≠ 0)
    (hC : ∀ i, #{j | i ∉ C j} = e) (y : Bool) (G : CoinGame N) :
    (Fintype.card ι - e) * (best ∅ y G * Real.log (1 / best ∅ y G)) ≤
      ∑ j, (best (C j) y G - best ∅ y G) := by
  have hmono (j : ι) : best ∅ y G ≤ best (C j) y G := best_mono (empty_subset _) y G
  have hprod := pow_le_prod_best C he hC y G
  set p := best ∅ y G
  rcases (best_mem_Icc ∅ y G).1.eq_or_lt with h | hp
  · rw [show p = 0 from h.symm, zero_mul, mul_zero]
    exact sum_nonneg fun j _ => by
      rw [sub_zero]
      exact (best_mem_Icc _ y G).1
  have hpos (j : ι) : 0 < best (C j) y G := hp.trans_le (hmono j)
  have h₁ := Real.log_le_log (by positivity) hprod
  rw [Real.log_pow, Real.log_prod fun j _ => (hpos j).ne'] at h₁
  have h₂ (j : ι) : p * (Real.log (best (C j) y G) - Real.log p) ≤ best (C j) y G - p := by
    have h₃ := Real.log_le_sub_one_of_pos (div_pos (hpos j) hp)
    rw [Real.log_div (hpos j).ne' hp.ne'] at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₃ hp.le
    rwa [mul_sub p (_ / p), mul_div_cancel₀ _ hp.ne', mul_one] at h₄
  refine le_trans ?_ (sum_le_sum fun j _ => h₂ j)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, one_div, Real.log_inv]
  nlinarith

/-- **The average influence of groups with `k` players.** Let `p` be the probability of an answer in
the fair game with `n` players, and let `k < n`. On average, a group of `k` players can add at
least `k / n * (p * log (1 / p))` to this probability. For a fixed `p`, this is of the order
`k / n`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Theorem 4.6. -/
theorem mul_log_le_average [Fintype N] {k : ℕ} (hk : k < Fintype.card N) (y : Bool)
    (G : CoinGame N) :
    k / Fintype.card N * (best ∅ y G * Real.log (1 / best ∅ y G)) ≤
      (∑ S ∈ powersetCard k univ, (best S y G - best ∅ y G)) / (Fintype.card N).choose k := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card N = n + 1 := ⟨Fintype.card N - 1, by omega⟩
  have hC (i : N) : #{S : powersetCard k (univ : Finset N) | i ∉ (S : Finset N)} = n.choose k := by
    have h₁ : #{S : powersetCard k (univ : Finset N) | i ∉ (S : Finset N)} =
        #(powersetCard k (univ.erase i)) := by
      refine card_nbij (fun S => (S : Finset N)) (fun S hS => ?_)
        (fun S _ T _ h => Subtype.ext h) fun S hS => ?_
      · refine mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ _, ?_⟩, (mem_powersetCard.1 S.2).2⟩
        simpa using hS
      · obtain ⟨h₁, h₂⟩ := mem_powersetCard.1 hS
        exact ⟨⟨S, mem_powersetCard.2 ⟨subset_univ _, h₂⟩⟩, by simpa using (subset_erase.1 h₁).2,
          rfl⟩
    rw [h₁, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, hn, Nat.add_sub_cancel]
  have hne : n.choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h := mul_log_le_sum_best (fun S : powersetCard k (univ : Finset N) => (S : Finset N)) hne hC
    y G
  rw [Fintype.card_coe, card_powersetCard, card_univ, hn,
    sum_coe_sort (powersetCard k univ) fun S => best S y G - best ∅ y G] at h
  have hpos : (0 : ℝ) < (n + 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [hn, le_div_iff₀ hpos]
  refine le_trans (le_of_eq ?_) h
  have h₁ : ((n + 1).choose k : ℝ) * (n + 1 - k) = n.choose k * (n + 1) := by
    have h₃ := Nat.choose_mul_succ_eq n k
    have h₄ : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← h₄]
    exact_mod_cast h₃.symm
  have h₂ : (k : ℝ) / (n + 1 : ℕ) * (n + 1).choose k = (n + 1).choose k - n.choose k := by
    push_cast
    field_simp
    linarith
  rw [mul_right_comm, h₂]

end CoinGame

end

end GameTheoryLib.Coalitional
