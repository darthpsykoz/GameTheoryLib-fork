module

public import GameTheoryLib.Coalitional.CoinFlipping

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elections that no small group can rig

Some players want to elect one of them. They use a binary tree (`ElectionTree`). At each node, one
player flips a coin, which selects the next node. A leaf has the name of the winner. A group can
choose the coins of its members and wants that one of its members wins. The best probability is
`ElectionTree.win`.

In some elections, one player can decide everything. But there are good trees:

- `ElectionTree.exists_win_le`: if `δ < 1 / 3`, then for each number `n` of players there is a tree
  such that each group of `k ≤ δ * n` players wins with a probability of at most `C * k / n`. Here
  `C` only depends on `δ`.
- `CoinGame.exists_best_le`: so there is a coin-flipping game with a fair result, in which each such
  group has an influence of at most `C * k / n`. By `CoinGame.mul_log_le_average`, this order cannot
  be better.
- `CoinGame.exists_best_le_two`: for groups with at most a tenth of the players, `C = 2` is enough.

The proof chooses a tree of depth `d` at random and does not give an explicit tree. For one group,
the probability of a victory is a random number. Its variance goes to zero exponentially in `d`. So
for a large `d`, a random tree is good for all groups at the same time, with a positive
probability.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, §4.3, Theorem 4.6 and Proposition 4.2, pages 1381–1384 (Alon and Naor 1990). The source
allows groups up to each share below one half.
-/

namespace GameTheoryLib.Coalitional

open Finset
open scoped BigOperators

public section

/-- **An election.** At a node, a player flips a coin, and the election goes on with one of two
trees. A leaf has the winner.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), page 1383. -/
inductive ElectionTree (N : Type*) where
  /-- The end of the election with a winner. -/
  | leaf (winner : N) : ElectionTree N
  /-- A player flips a coin. -/
  | node (player : N) (heads tails : ElectionTree N) : ElectionTree N

namespace ElectionTree

variable {N : Type*} [DecidableEq N]

/-- The largest probability that a member of the group `S` wins, if the members choose their coins
and all others flip fair coins. -/
@[expose] noncomputable def win (S : Finset N) : ElectionTree N → ℝ
  | leaf i => if i ∈ S then 1 else 0
  | node i a b => if i ∈ S then max (win S a) (win S b) else (win S a + win S b) / 2

/-- After the election, the winner flips a coin. -/
@[expose] def coin : ElectionTree N → CoinGame N
  | leaf i => .node i (.leaf true) (.leaf false)
  | node i a b => .node i (coin a) (coin b)

/-- A group can only change the coin by winning the election: the best probability of each answer is
`(1 + p) / 2`, where `p` is the best probability of a victory. -/
theorem best_coin (S : Finset N) (y : Bool) (T : ElectionTree N) :
    CoinGame.best S y T.coin = (1 + win S T) / 2 := by
  induction T with
  | leaf i => by_cases h : i ∈ S <;> cases y <;> simp [coin, win, CoinGame.best, h]
  | node i a b iha ihb =>
    simp only [coin, win, CoinGame.best, iha, ihb]
    split_ifs
    · rcases le_total (win S a) (win S b) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]
      · rw [max_eq_left h, max_eq_left (by linarith)]
    · ring

/-- The empty group never wins. -/
@[simp] theorem win_empty (T : ElectionTree N) : win ∅ T = 0 := by
  induction T with
  | leaf i => simp [win]
  | node i a b iha ihb => simp [win, iha, ihb]

end ElectionTree

end

/-! ### Averages over pairs -/

section Averages

variable {T : Type*} [Fintype T] [Nonempty T] {f : T → ℝ}

omit [Nonempty T] in
private theorem expect_pair (g : T → T → ℝ) : 𝔼 p : T × T, g p.1 p.2 = 𝔼 a, 𝔼 b, g a b := by
  rw [← univ_product_univ, expect_product]

private theorem expect_fst (g : T → ℝ) : 𝔼 p : T × T, g p.1 = 𝔼 a, g a := by
  simp [expect_pair fun a _ => g a]

private theorem expect_snd (g : T → ℝ) : 𝔼 p : T × T, g p.2 = 𝔼 a, g a := by
  simp [expect_pair fun _ b => g b]

private theorem expect_centered : 𝔼 a, (f a - 𝔼 b, f b) = 0 := by
  rw [expect_sub_distrib]
  simp

private theorem expect_mul_pair :
    𝔼 p : T × T, (f p.1 - 𝔼 b, f b) * (f p.2 - 𝔼 b, f b) = 0 := by
  rw [expect_pair fun a b => (f a - 𝔼 b, f b) * (f b - 𝔼 b, f b)]
  simp only [← mul_expect, expect_centered, mul_zero, expect_const_zero]

private theorem expect_half_pair : 𝔼 p : T × T, (f p.1 + f p.2) / 2 = 𝔼 a, f a := by
  rw [← expect_div, expect_add_distrib, expect_fst, expect_snd]
  ring

/-- The larger one of two independent numbers is on average only a little larger than one of
them. -/
private theorem expect_max_le {v : ℝ} (hv : 0 < v) (h : 𝔼 a, (f a - 𝔼 b, f b) ^ 2 ≤ v ^ 2) :
    𝔼 p : T × T, max (f p.1) (f p.2) ≤ 𝔼 a, f a + 3 / 4 * v := by
  set m := 𝔼 b, f b with hm
  have h₁ (p : T × T) : max (f p.1) (f p.2) ≤ (f p.1 + f p.2) / 2 + ((f p.1 - m) ^ 2 +
      (f p.2 - m) ^ 2 - 2 * ((f p.1 - m) * (f p.2 - m))) / (6 * v) + 3 / 8 * v := by
    have h₂ : |f p.1 - f p.2| ≤ (f p.1 - f p.2) ^ 2 / (3 * v) + 3 / 4 * v := by
      rw [← sub_nonneg]
      have : (f p.1 - f p.2) ^ 2 / (3 * v) + 3 / 4 * v - |f p.1 - f p.2| =
          (|f p.1 - f p.2| - 3 / 2 * v) ^ 2 / (3 * v) := by
        rw [← sq_abs (f p.1 - f p.2)]
        field_simp
        ring
      rw [this]
      positivity
    rw [max_def]
    have h₃ : (f p.1 - m) ^ 2 + (f p.2 - m) ^ 2 - 2 * ((f p.1 - m) * (f p.2 - m)) =
      (f p.1 - f p.2) ^ 2 := by ring
    have h₄ : (f p.1 - f p.2) ^ 2 / (6 * v) = (f p.1 - f p.2) ^ 2 / (3 * v) / 2 := by
      field_simp
      ring
    rw [h₃, h₄]
    split_ifs
    · linarith [neg_abs_le (f p.1 - f p.2)]
    · linarith [le_abs_self (f p.1 - f p.2)]
  refine (expect_le_expect fun p _ => h₁ p).trans ?_
  rw [expect_add_distrib, expect_add_distrib, expect_half_pair, ← expect_div, expect_sub_distrib,
    expect_add_distrib, ← mul_expect, expect_mul_pair, expect_fst fun a => (f a - m) ^ 2,
    expect_snd fun a => (f a - m) ^ 2, Fintype.expect_const]
  have h₂ : (𝔼 a, (f a - m) ^ 2 + 𝔼 a, (f a - m) ^ 2 - 2 * 0) / (6 * v) ≤ v / 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem expect_max_sq_le :
    𝔼 p : T × T, (max (f p.1) (f p.2) - 𝔼 b, f b) ^ 2 ≤ 2 * 𝔼 a, (f a - 𝔼 b, f b) ^ 2 := by
  set m := 𝔼 b, f b
  have h₁ (p : T × T) : (max (f p.1) (f p.2) - m) ^ 2 ≤ (f p.1 - m) ^ 2 + (f p.2 - m) ^ 2 := by
    rw [max_def]
    split_ifs
    · linarith [sq_nonneg (f p.1 - m)]
    · linarith [sq_nonneg (f p.2 - m)]
  refine (expect_le_expect fun p _ => h₁ p).trans_eq ?_
  rw [expect_add_distrib, expect_fst fun a => (f a - m) ^ 2, expect_snd fun a => (f a - m) ^ 2]
  ring

private theorem expect_half_sq :
    𝔼 p : T × T, ((f p.1 + f p.2) / 2 - 𝔼 b, f b) ^ 2 = (𝔼 a, (f a - 𝔼 b, f b) ^ 2) / 2 := by
  set m := 𝔼 b, f b with hm
  have h₁ (p : T × T) : ((f p.1 + f p.2) / 2 - m) ^ 2 = 1 / 4 * (f p.1 - m) ^ 2 +
      1 / 4 * (f p.2 - m) ^ 2 + 1 / 2 * ((f p.1 - m) * (f p.2 - m)) := by ring
  simp only [h₁]
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, ← mul_expect,
    expect_mul_pair, expect_fst fun a => (f a - m) ^ 2, expect_snd fun a => (f a - m) ^ 2]
  ring

/-- The mean has the smallest expected square of the distance. -/
private theorem expect_sq_le (c : ℝ) : 𝔼 a, (f a - 𝔼 b, f b) ^ 2 ≤ 𝔼 a, (f a - c) ^ 2 := by
  set m := 𝔼 b, f b with hm
  have h₁ (a : T) : (f a - c) ^ 2 = (f a - m) ^ 2 + 2 * (m - c) * (f a - m) + (m - c) ^ 2 := by
    ring
  simp only [h₁]
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, expect_centered, Fintype.expect_const]
  linarith [sq_nonneg (m - c)]

end Averages

/-! ### Random trees -/

variable {N : Type*} [DecidableEq N]

/-- The complete trees of depth `d`. -/
private def Trees (N : Type*) : ℕ → Type _
  | 0 => N
  | d + 1 => N × Trees N d × Trees N d

private def toTree : (d : ℕ) → Trees N d → ElectionTree N
  | 0, i => .leaf i
  | d + 1, (i, a, b) => .node i (toTree d a) (toTree d b)

variable [Fintype N]

private instance instFintypeTrees : (d : ℕ) → Fintype (Trees N d)
  | 0 => inferInstanceAs (Fintype N)
  | d + 1 => letI := instFintypeTrees d; inferInstanceAs (Fintype (N × Trees N d × Trees N d))

variable [Nonempty N]

omit [DecidableEq N] [Fintype N] in
private theorem nonempty_trees : (d : ℕ) → Nonempty (Trees N d)
  | 0 => inferInstanceAs (Nonempty N)
  | d + 1 => have := nonempty_trees d; inferInstanceAs (Nonempty (N × Trees N d × Trees N d))

private instance (d : ℕ) : Nonempty (Trees N d) := nonempty_trees d

/-- The share of the group. -/
private noncomputable def share (S : Finset N) : ℝ := #S / Fintype.card N

omit [DecidableEq N] in
private theorem share_mem_Icc (S : Finset N) : share S ∈ Set.Icc 0 1 := by
  have h : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  refine ⟨by unfold share; positivity, ?_⟩
  rw [share, div_le_one h]
  exact_mod_cast card_le_univ S

private theorem expect_ite (S : Finset N) (p q : ℝ) :
    𝔼 i, (if i ∈ S then p else q) = share S * p + (1 - share S) * q := by
  have h : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h₁ (i : N) : (if i ∈ S then p else q) = q + if i ∈ S then p - q else 0 := by
    split_ifs <;> ring
  simp only [h₁]
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card, sum_ite_mem,
    univ_inter, sum_const, nsmul_eq_mul, share]
  ring

/-- The average probability of a victory in a random tree. -/
private noncomputable def mean (S : Finset N) (d : ℕ) : ℝ := 𝔼 t : Trees N d, (toTree d t).win S

private theorem expect_succ (S : Finset N) (d : ℕ) (g : ℝ → ℝ) :
    𝔼 t : Trees N (d + 1), g ((toTree (d + 1) t).win S) =
      share S * (𝔼 p : Trees N d × Trees N d,
        g (max ((toTree d p.1).win S) ((toTree d p.2).win S))) +
      (1 - share S) * (𝔼 p : Trees N d × Trees N d,
        g (((toTree d p.1).win S + (toTree d p.2).win S) / 2)) := by
  rw [← expect_ite]
  change 𝔼 t : N × (Trees N d × Trees N d), g (if t.1 ∈ S then
      max ((toTree d t.2.1).win S) ((toTree d t.2.2).win S)
    else ((toTree d t.2.1).win S + (toTree d t.2.2).win S) / 2) = _
  rw [← univ_product_univ, expect_product]
  refine expect_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h]

/-- The mean stays close to the share of the group, and the variance goes to zero. -/
private theorem mean_and_variance (S : Finset N) {r : ℝ} (hr : 0 < r)
    (hS : (1 + 3 * share S) / 2 ≤ r ^ 2) (d : ℕ) :
    mean S d ≤ share S + 3 / 8 * share S * ∑ k ∈ range d, r ^ k ∧
      𝔼 t : Trees N d, ((toTree d t).win S - mean S d) ^ 2 ≤ (r ^ d / 2) ^ 2 := by
  have hs := share_mem_Icc S
  induction d with
  | zero =>
    have h (g : ℝ → ℝ) : 𝔼 t : Trees N 0, g ((toTree 0 t).win S) =
        share S * g 1 + (1 - share S) * g 0 := by
      rw [← expect_ite]
      change 𝔼 i : N, g (if i ∈ S then 1 else 0) = _
      exact expect_congr rfl fun i _ => by split_ifs <;> rfl
    have hm : mean S 0 = share S := by
      rw [mean, h fun x => x]
      ring
    refine ⟨by simp [hm], ?_⟩
    rw [h fun x => (x - mean S 0) ^ 2, hm]
    nlinarith [sq_nonneg (share S - 1 / 2)]
  | succ d ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have hv : 0 < r ^ d / 2 := by positivity
    constructor
    · have h₁ := expect_max_le hv ih₂
      rw [mean, expect_succ S d fun x => x,
        expect_half_pair (f := fun t : Trees N d => (toTree d t).win S), sum_range_succ]
      change _ ≤ mean S d + _ at h₁
      change _ + (1 - share S) * mean S d ≤ _
      nlinarith [mul_le_mul_of_nonneg_left h₁ hs.1]
    · refine (expect_sq_le (mean S d)).trans ?_
      rw [expect_succ S d fun x => (x - mean S d) ^ 2]
      have h₁ := expect_max_sq_le (f := fun t : Trees N d => (toTree d t).win S)
      have h₂ := expect_half_sq (f := fun t : Trees N d => (toTree d t).win S)
      change 𝔼 p : Trees N d × Trees N d,
        (((toTree d p.1).win S + (toTree d p.2).win S) / 2 - mean S d) ^ 2 = _ at h₂
      rw [h₂]
      change _ ≤ 2 * 𝔼 t : Trees N d, ((toTree d t).win S - mean S d) ^ 2 at h₁
      change _ + (1 - share S) * ((𝔼 t : Trees N d, ((toTree d t).win S - mean S d) ^ 2) / 2) ≤ _
      set V := 𝔼 t : Trees N d, ((toTree d t).win S - mean S d) ^ 2 with hV
      have hV₀ : 0 ≤ V := expect_nonneg fun _ _ => sq_nonneg _
      calc _ ≤ share S * (2 * V) + (1 - share S) * (V / 2) := by
              gcongr
              · exact hs.1
              · exact h₁
        _ = (1 + 3 * share S) / 2 * V := by ring
        _ ≤ r ^ 2 * (r ^ d / 2) ^ 2 := by gcongr
        _ = _ := by ring

public section

namespace ElectionTree

omit [Nonempty N] in
/-- **Good elections, with a constant.** Let `0 < r < 1` and `(1 + 3 * δ) / 2 ≤ r ^ 2`. Then there
is an election in which each group with at most the share `δ` of the players wins with a probability
of at most `2 + 3 / (8 * (1 - r))` times its share. -/
theorem exists_win_le_mul [Nonempty N] {δ r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hδ : (1 + 3 * δ) / 2 ≤ r ^ 2) : ∃ T : ElectionTree N, ∀ S : Finset N,
      #S ≤ δ * Fintype.card N →
        T.win S ≤ (2 + 3 / (8 * (1 - r))) * (#S / Fintype.card N) := by
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  let F : Finset (Finset N) := {S | (#S : ℝ) ≤ δ * Fintype.card N}
  have hshare {S : Finset N} (hS : (#S : ℝ) ≤ δ * Fintype.card N) :
      (1 + 3 * share S) / 2 ≤ r ^ 2 := by
    have : share S ≤ δ := by rwa [share, div_le_iff₀ hn]
    linarith
  -- For a large depth, the sum of all variances is small.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, #F * (Fintype.card N : ℝ) ^ 2 * (r ^ 2) ^ d < 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := r ^ 2) (by positivity)
      (by nlinarith)).const_mul (#F * (Fintype.card N : ℝ) ^ 2)
    rw [mul_zero] at h
    exact (h.eventually (eventually_lt_nhds one_pos)).exists
  have hlt : 𝔼 t : Trees N d, ∑ S ∈ F,
      (Fintype.card N : ℝ) ^ 2 * ((toTree d t).win S - mean S d) ^ 2 < 1 := by
    rw [expect_sum_comm]
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ ((Fintype.card N : ℝ) ^ 2 * (r ^ 2) ^ d)
      fun S hS => ?_) (by rw [nsmul_eq_mul, ← mul_assoc]; exact hd)
    rw [← mul_expect]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mean_and_variance S hr (hshare (mem_filter.1 hS).2) d).2.trans ?_
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm d 2]
    exact div_le_self (by positivity) (by norm_num)
  obtain ⟨t, -, ht⟩ := exists_lt_of_expect_lt univ_nonempty hlt
  refine ⟨toTree d t, fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hs := share_mem_Icc S
  have h₁ := (mean_and_variance S hr (hshare hS) d).1
  -- The tree is close to the mean for this group.
  have h₂ : (toTree d t).win S - mean S d ≤ share S := by
    have h₃ := (single_le_sum (f := fun S =>
      (Fintype.card N : ℝ) ^ 2 * ((toTree d t).win S - mean S d) ^ 2)
      (fun _ _ => by positivity) (mem_filter.2 ⟨mem_univ S, hS⟩)).trans_lt ht
    have h₄ : Fintype.card N * ((toTree d t).win S - mean S d) < 1 := by
      by_contra! h
      nlinarith
    have h₅ : (1 : ℝ) ≤ #S := by exact_mod_cast hne.card_pos
    rw [share, le_div_iff₀ hn]
    linarith
  have h₃ : ∑ k ∈ range d, r ^ k ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos hr d]) (by linarith)
  calc (toTree d t).win S ≤ share S + 3 / 8 * share S * (1 / (1 - r)) + share S := by
        have := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3 / 8 * share S by linarith [hs.1])
        linarith
    _ = _ := by
      have : 1 - r ≠ 0 := by linarith
      rw [share]
      field_simp
      ring

/-- **Elections that no small group can rig.** Let `δ < 1 / 3`. There is a number `C` such that for
each finite set of players, there is an election with the following property: each group with at
most the share `δ` of the players wins with a probability of at most `C` times its share.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), page 1383 (Alon and Naor 1990). -/
theorem exists_win_le {δ : ℝ} (hδ : δ < 1 / 3) : ∃ C : ℝ, ∀ (N : Type*) [Fintype N]
    [DecidableEq N] [Nonempty N], ∃ T : ElectionTree N, ∀ S : Finset N,
      #S ≤ δ * Fintype.card N → T.win S ≤ C * (#S / Fintype.card N) := by
  -- Any number between the square root and one is good.
  obtain ⟨q, hq, hq₁⟩ := exists_between (show max ((1 + 3 * δ) / 2) 0 < 1 from
    max_lt (by linarith) one_pos)
  have hq₀ : 0 < q := (le_max_right _ _).trans_lt hq
  refine ⟨2 + 3 / (8 * (1 - √q)), fun N _ _ _ => exists_win_le_mul (Real.sqrt_pos.2 hq₀)
    ((Real.sqrt_lt' one_pos).2 (by simpa using hq₁)) ?_⟩
  rw [Real.sq_sqrt hq₀.le]
  exact ((le_max_left _ _).trans_lt hq).le

end ElectionTree

namespace CoinGame

/-- **A fair coin that no small group can change much.** Let `δ < 1 / 3`. There is a number `C` such
that for each finite set of players, there is a coin-flipping game in which both answers have the
probability `1 / 2`, and each group with at most the share `δ` of the players can add at most `C`
times its share to the probability of an answer.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Theorem 4.6, for `δ < 1 / 2`. -/
theorem exists_best_le {δ : ℝ} (hδ : δ < 1 / 3) : ∃ C : ℝ, ∀ (N : Type*) [Fintype N]
    [DecidableEq N] [Nonempty N], ∃ G : CoinGame N, ∀ y, best ∅ y G = 1 / 2 ∧
      ∀ S : Finset N, #S ≤ δ * Fintype.card N →
        best S y G ≤ 1 / 2 + C * (#S / Fintype.card N) := by
  obtain ⟨C, hC⟩ := ElectionTree.exists_win_le hδ
  refine ⟨C / 2, fun N _ _ _ => ?_⟩
  obtain ⟨T, hT⟩ := hC N
  refine ⟨T.coin, fun y => ⟨by simp [ElectionTree.best_coin], fun S hS => ?_⟩⟩
  rw [ElectionTree.best_coin]
  linarith [hT S hS]

/-- **At most a tenth of the players.** There is a coin-flipping game in which both answers have the
probability `1 / 2`, and each group of `k ≤ n / 10` of the `n` players can add at most `2 * k / n`
to the probability of an answer. -/
theorem exists_best_le_two (N : Type*) [Fintype N] [DecidableEq N] [Nonempty N] :
    ∃ G : CoinGame N, ∀ y, best ∅ y G = 1 / 2 ∧ ∀ S : Finset N, 10 * #S ≤ Fintype.card N →
      best S y G ≤ 1 / 2 + 2 * #S / Fintype.card N := by
  obtain ⟨T, hT⟩ := ElectionTree.exists_win_le_mul (N := N) (δ := 1 / 10) (r := 81 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨T.coin, fun y => ⟨by simp [ElectionTree.best_coin], fun S hS => ?_⟩⟩
  have hS' : (10 : ℝ) * #S ≤ Fintype.card N := by exact_mod_cast hS
  have h := hT S (by linarith)
  have h₀ : (0 : ℝ) ≤ #S / Fintype.card N := by positivity
  rw [ElectionTree.best_coin, mul_div_assoc]
  norm_num at h
  linarith

end CoinGame

end

end GameTheoryLib.Coalitional
