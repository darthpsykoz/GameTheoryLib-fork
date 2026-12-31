module

public import GameTheoryLib.Examples.NormalForm.Cournot

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Licenses for a patent

An inventor has a patent that lowers the cost of a product from `c` to `c - e` per unit. The
inventor does not produce, but sells licenses to `n` equal firms. Then the firms choose their
quantities as in the example `Cournot`. The price is `c + K * e` minus the total quantity. So `K` is
the number of licensed firms for which the price falls to the old cost `c`.

- `isNashEquilibrium_iff`: the quantities for each set of licensed firms. If there are at least `K`
  licenses, then the other firms stop.
- `auctionRevenue_le`, `auctionRevenue_eq_iff` and similar theorems: the best number of licenses in
  an auction. This number is never larger than `K`.
- `isNashEquilibrium_feeGame_iff`: who buys a license for a fixed fee. An auction is at least as
  good for the inventor (`feeValue_le_licenseValue`).
- `royaltyRevenue_lt_auctionRevenue`: an auction is better than a payment for each unit, if `K` is
  an integer or `K` is large enough.
- `auctionRevenue_lt_royaltyRevenue`: in general, this is false. The source treats the number of
  licenses as a real number.
- `industryProfit_le`: if `K` is an integer and `2 * K ≤ n + 1`, then the inventor gets the largest
  possible profit of all firms.

Reference: Morton I. Kamien, *Patent Licensing*, Handbook of Game Theory 1 (1992), ch. 11, §§2, 3, 5
and 7.
-/

namespace GameTheoryLib.Examples.Licensing

@[expose] public section

open Function

/-! ### The quantities -/

/-- The quantity of a licensed firm, if `k` of `n` firms have a license.

Reference: Kamien, *Patent Licensing* (1992), equations (3a) and (3b). -/
noncomputable def licensed (e K n k : ℝ) : ℝ :=
  if k ≤ K then e * ((K - k) / (n + 1) + 1) else e * ((K + 1) / (k + 1))

/-- The quantity of a firm without a license, if `k` of `n` firms have a license.

Reference: Kamien, *Patent Licensing* (1992), equations (3a) and (3b). -/
noncomputable def unlicensed (e K n k : ℝ) : ℝ :=
  if k ≤ K then e * ((K - k) / (n + 1)) else 0

variable {N : Type*} [Fintype N] [DecidableEq N] {c e K : ℝ}

/-- The firms in `S` have a license. -/
noncomputable def market (c e K : ℝ) (S : Finset N) : ConstrainedGame N (fun _ => ℝ) ℝ :=
  Cournot.game (c + K * e) 1 (fun i t => (if i ∈ S then c - e else c) * t) fun _ => (K + 1) * e

private theorem licensed_nonneg (he : 0 ≤ e) (hK : 0 ≤ K) {n k : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    0 ≤ licensed e K n k := by
  unfold licensed
  split_ifs with h
  · have := sub_nonneg.2 h
    positivity
  · positivity

private theorem unlicensed_nonneg (he : 0 ≤ e) {n k : ℝ} (hn : 0 ≤ n) :
    0 ≤ unlicensed e K n k := by
  unfold unlicensed
  split_ifs with h
  · have := sub_nonneg.2 h
    positivity
  · exact le_rfl

/-- The total quantity, and the gap between the price and the costs. -/
private theorem margin_eq (e K : ℝ) {n k : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    (K + 1) * e - (k * licensed e K n k + (n - k) * unlicensed e K n k) = licensed e K n k ∧
      (k ≤ K → K * e - (k * licensed e K n k + (n - k) * unlicensed e K n k) =
        unlicensed e K n k) ∧
      (K < k → K * e - (k * licensed e K n k + (n - k) * unlicensed e K n k) =
        e * ((K - k) / (k + 1))) := by
  have hn' : n + 1 ≠ 0 := by positivity
  have hk' : k + 1 ≠ 0 := by positivity
  unfold licensed unlicensed
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · split_ifs <;> field_simp <;> ring
  · rw [ite_eq_left h, ite_eq_left h]
    field_simp
    ring
  · rw [ite_eq_right h.not_ge, ite_eq_right h.not_ge]
    field_simp
    ring

/-- **The quantities in equilibrium.** They only depend on the number of licenses.

Reference: Kamien, *Patent Licensing* (1992), equations (3a) and (3b), without a proof. -/
theorem isNashEquilibrium_iff (he : 0 < e) (hK : 0 ≤ K) (S : Finset N)
    (σ : (market c e K S).toStrategicGame.Profile) :
    (market c e K S).toStrategicGame.IsNashEquilibrium σ ↔ ∀ i, (σ i).val =
      if i ∈ S then licensed e K (Fintype.card N) S.card
        else unlicensed e K (Fintype.card N) S.card := by
  have hn : (0 : ℝ) ≤ Fintype.card N := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hkn : (S.card : ℝ) ≤ Fintype.card N := by exact_mod_cast S.card_le_univ
  have hsum : ∑ j, (if j ∈ S then licensed e K (Fintype.card N) S.card
      else unlicensed e K (Fintype.card N) S.card) =
        S.card * licensed e K (Fintype.card N) S.card +
          (Fintype.card N - S.card) * unlicensed e K (Fintype.card N) S.card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, nsmul_eq_mul, nsmul_eq_mul, ← Finset.compl_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_compl,
      Nat.cast_sub S.card_le_univ]
  obtain ⟨h₁, h₂, h₃⟩ := margin_eq e K hn hk
  have hL := licensed_nonneg he.le hK hn hk
  have hU := unlicensed_nonneg (K := K) (k := S.card) he.le hn
  have hrest : 0 ≤ S.card * licensed e K (Fintype.card N) S.card +
      (Fintype.card N - S.card) * unlicensed e K (Fintype.card N) S.card :=
    add_nonneg (mul_nonneg hk hL) (mul_nonneg (sub_nonneg.2 hkn) hU)
  refine Cournot.isNashEquilibrium_linear_iff one_pos (fun i => ?_) (fun i y hy => ?_) σ
  · split_ifs
    · exact ⟨hL, by linarith⟩
    · refine ⟨hU, ?_⟩
      rcases le_or_gt (S.card : ℝ) K with h | h
      · linarith [h₂ h]
      · rw [unlicensed, ite_eq_right h.not_ge]
        positivity
  · rw [hsum]
    split_ifs with hi
    · refine le_of_eq ?_
      linear_combination (y - licensed e K (Fintype.card N) S.card) * h₁
    · rcases le_or_gt (S.card : ℝ) K with h | h
      · refine le_of_eq ?_
        linear_combination (y - unlicensed e K (Fintype.card N) S.card) * h₂ h
      · have h₄ : e * ((K - S.card) / (S.card + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos he.le
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        have h₅ : unlicensed e K (Fintype.card N) S.card = 0 := ite_eq_right h.not_ge
        have h₆ := h₃ h
        rw [h₅] at h₆ ⊢
        refine mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1]) ?_
        linarith

/-- In equilibrium, the profit of each firm is the square of its quantity. The payment for the
license is not included.

Reference: Kamien, *Patent Licensing* (1992), equations (4a) and (4b). -/
theorem payoff_eq_sq (he : 0 < e) (hK : 0 ≤ K) {S : Finset N}
    {σ : (market c e K S).toStrategicGame.Profile}
    (hσ : (market c e K S).toStrategicGame.IsNashEquilibrium σ) (i : N) :
    (market c e K S).toStrategicGame.payoff σ i =
      if i ∈ S then licensed e K (Fintype.card N) S.card ^ 2
        else unlicensed e K (Fintype.card N) S.card ^ 2 := by
  have hn : (0 : ℝ) ≤ Fintype.card N := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hσ' := (isNashEquilibrium_iff he hK S σ).1 hσ
  have hsum : ∑ j, (σ j).val =
        S.card * licensed e K (Fintype.card N) S.card +
          (Fintype.card N - S.card) * unlicensed e K (Fintype.card N) S.card := by
    rw [Finset.sum_congr rfl fun j _ => hσ' j,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, nsmul_eq_mul, nsmul_eq_mul, ← Finset.compl_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_compl,
      Nat.cast_sub S.card_le_univ]
  obtain ⟨h₁, h₂, -⟩ := margin_eq e K hn hk
  change (c + K * e - 1 * ∑ j, (σ j).val) * (σ i).val -
    (if i ∈ S then c - e else c) * (σ i).val = _
  rw [hsum, hσ' i]
  split_ifs with hi
  · linear_combination licensed e K (Fintype.card N) S.card * h₁
  · rcases le_or_gt (S.card : ℝ) K with h | h
    · linear_combination unlicensed e K (Fintype.card N) S.card * h₂ h
    · rw [show unlicensed e K (Fintype.card N) S.card = 0 from ite_eq_right h.not_ge]
      ring

/-! ### An auction of licenses -/

/-- What a license is worth in an auction of `k` licenses. A firm that does not buy knows that
somebody else has the license.

Reference: Kamien, *Patent Licensing* (1992), equations (10) and (11). -/
noncomputable def licenseValue (e K n k : ℝ) : ℝ :=
  licensed e K n k ^ 2 - unlicensed e K n k ^ 2

/-- What the inventor gets for `k` licenses, if each firm pays what the license is worth. If all
firms can have a license, then the inventor also needs a lowest price in the auction. -/
noncomputable def auctionRevenue (e K n k : ℝ) : ℝ :=
  k * licenseValue e K n k

variable {n k : ℝ}

theorem auctionRevenue_of_le (hn : 0 ≤ n) (hk : k ≤ K) :
    auctionRevenue e K n k = e ^ 2 * (k * (n + 1 + 2 * (K - k)) / (n + 1)) := by
  have hn' : n + 1 ≠ 0 := by positivity
  rw [auctionRevenue, licenseValue, licensed, unlicensed, ite_eq_left hk, ite_eq_left hk]
  field_simp
  ring

theorem auctionRevenue_of_ge (hk₀ : 0 ≤ k) (hk : K ≤ k) :
    auctionRevenue e K n k = e ^ 2 * (k * (K + 1) ^ 2 / (k + 1) ^ 2) := by
  have hk' : k + 1 ≠ 0 := by positivity
  rcases hk.eq_or_lt with rfl | hlt
  · rw [auctionRevenue, licenseValue, licensed, unlicensed, ite_eq_left le_rfl,
      ite_eq_left le_rfl, sub_self]
    field_simp
    ring
  · rw [auctionRevenue, licenseValue, licensed, unlicensed, ite_eq_right hlt.not_ge,
      ite_eq_right hlt.not_ge]
    field_simp
    ring

/-- With more than `K` licenses, the inventor gets less than `K * e ^ 2`. -/
private theorem auctionRevenue_lt_of_gt (he : 0 < e) (hK : 1 ≤ K) (hk : K < k) :
    auctionRevenue e K n k < e ^ 2 * K := by
  have hk₀ : 0 < k := by linarith
  rw [auctionRevenue_of_ge hk₀.le hk.le]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  -- The difference is `(k - K) * (K * k - 1)`.
  have h₁ : 0 < K * k - 1 := by nlinarith
  linear_combination mul_pos (sub_pos.2 hk) h₁

/-- Let the patent lower the cost by a lot, `2 * K ≤ n + 1`, but let `1 ≤ K`. Then the inventor
gets at most `K * e ^ 2`.

Reference: Kamien, *Patent Licensing* (1992), Proposition 1. -/
theorem auctionRevenue_le (he : 0 < e) (hK : 1 ≤ K) (hn : 2 * K ≤ n + 1) :
    auctionRevenue e K n k ≤ e ^ 2 * K := by
  rcases le_or_gt k K with hk | hk
  · have hn' : 0 < n + 1 := by linarith
    rw [auctionRevenue_of_le (by linarith) hk]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hn']
    have h₁ : 0 ≤ (K - k) * (n + 1 - 2 * k) := mul_nonneg (by linarith) (by linarith)
    linear_combination h₁
  · exact (auctionRevenue_lt_of_gt he hK hk).le

/-- In this case, the only best number of licenses is `K`. The firms without a license stop.

Reference: Kamien, *Patent Licensing* (1992), Proposition 1. -/
theorem auctionRevenue_eq_iff (he : 0 < e) (hK : 1 ≤ K) (hn : 2 * K ≤ n + 1) :
    auctionRevenue e K n k = e ^ 2 * K ↔ k = K := by
  constructor
  · intro h
    rcases lt_trichotomy k K with hk | hk | hk
    · have hn' : 0 < n + 1 := by linarith
      rw [auctionRevenue_of_le (by linarith) hk.le] at h
      have h₁ := mul_left_cancel₀ (by positivity) h
      rw [div_eq_iff hn'.ne'] at h₁
      have h₂ : 0 < (K - k) * (n + 1 - 2 * k) := mul_pos (by linarith) (by linarith)
      linarith
    · exact hk
    · exact absurd h (auctionRevenue_lt_of_gt he hK hk).ne
  · rintro rfl
    rw [auctionRevenue_of_le (by linarith) le_rfl]
    have hn' : n + 1 ≠ 0 := by linarith
    field_simp
    ring

/-- In general, the inventor gets at most `(n + 1 + 2 * K) ^ 2 * e ^ 2 / (8 * (n + 1))`.

Reference: Kamien, *Patent Licensing* (1992), Proposition 1 and equation (18). -/
theorem auctionRevenue_le_sq (he : 0 < e) (hK : 1 ≤ K) (hn : 0 ≤ n) :
    auctionRevenue e K n k ≤ e ^ 2 * ((n + 1 + 2 * K) ^ 2 / (8 * (n + 1))) := by
  have hn' : 0 < n + 1 := by linarith
  rcases le_or_gt k K with hk | hk
  · rw [auctionRevenue_of_le hn hk]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ hn' (by positivity)]
    have h₁ : 0 ≤ (n + 1) * (n + 1 + 2 * K - 4 * k) ^ 2 := by positivity
    linear_combination h₁
  · refine (auctionRevenue_lt_of_gt he hK hk).le.trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [le_div_iff₀ (by positivity)]
    linear_combination sq_nonneg (n + 1 - 2 * K)

/-- Let `n + 1 ≤ 2 * K`. Then the bound is reached exactly for `(n + 1 + 2 * K) / 4` licenses. Such
a number of licenses is possible only if it is an integer and at most `n`.

Reference: Kamien, *Patent Licensing* (1992), Proposition 1. -/
theorem auctionRevenue_eq_sq_iff (he : 0 < e) (hK : 1 ≤ K) (hn : 0 ≤ n) (hnK : n + 1 ≤ 2 * K) :
    auctionRevenue e K n k = e ^ 2 * ((n + 1 + 2 * K) ^ 2 / (8 * (n + 1))) ↔
      k = (n + 1 + 2 * K) / 4 := by
  have hn' : 0 < n + 1 := by linarith
  constructor
  · intro h
    rcases le_or_gt k K with hk | hk
    · rw [auctionRevenue_of_le hn hk] at h
      have h₁ := mul_left_cancel₀ (by positivity) h
      rw [div_eq_div_iff hn'.ne' (by positivity)] at h₁
      have h₂ : (n + 1) * (n + 1 + 2 * K - 4 * k) ^ 2 = 0 := by linear_combination -h₁
      have h₃ := (mul_eq_zero.1 h₂).resolve_left hn'.ne'
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h₃]
    · have h₁ := auctionRevenue_lt_of_gt (n := n) he hK hk
      rw [h] at h₁
      have h₂ := lt_of_mul_lt_mul_left h₁ (by positivity)
      rw [div_lt_iff₀ (by positivity)] at h₂
      linarith [sq_nonneg (n + 1 - 2 * K)]
  · rintro rfl
    rw [auctionRevenue_of_le hn (by linarith)]
    field_simp
    ring

/-- Let the patent lower the cost only a little, `3 * n - 1 ≤ 2 * K`. Then the inventor sells a
license to all firms.

Reference: Kamien, *Patent Licensing* (1992), Proposition 1. -/
theorem auctionRevenue_lt_all (he : 0 < e) (hn : 1 ≤ n) (hnK : 3 * n - 1 ≤ 2 * K) (hk : k < n) :
    auctionRevenue e K n k < auctionRevenue e K n n := by
  have hn' : 0 < n + 1 := by linarith
  have hnK' : n ≤ K := by linarith
  rw [auctionRevenue_of_le (by linarith) (by linarith), auctionRevenue_of_le (by linarith) hnK']
  refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ?_ hn') (by positivity)
  -- The difference is `(n - k) * (2 * K + 1 - n - 2 * k)`.
  have h₁ : 0 < (n - k) * (2 * K + 1 - n - 2 * k) := mul_pos (by linarith) (by linarith)
  linear_combination h₁

/-- Let the patent be drastic, `K ≤ 1`. Then one license is best. The price of a monopoly with the
new cost is not above the old cost.

Reference: Kamien, *Patent Licensing* (1992), Proposition 1. -/
theorem auctionRevenue_lt_one (he : 0 < e) (hK₀ : 0 ≤ K) (hK : K ≤ 1) (hk : 1 < k) :
    auctionRevenue e K n k < auctionRevenue e K n 1 := by
  rw [auctionRevenue_of_ge (by linarith) (by linarith), auctionRevenue_of_ge zero_le_one hK]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h₁ : 0 < (K + 1) ^ 2 * (k - 1) ^ 2 := by
    have := sub_pos.2 hk
    positivity
  linear_combination h₁

/-- The patent hurts all firms that do not have a license. In an auction, a firm with a license has
the same profit after the payment.

Reference: Kamien, *Patent Licensing* (1992), after equation (19). -/
theorem unlicensed_lt (he : 0 < e) (hK : 0 < K) (hn : 0 ≤ n) (hk : 0 < k) :
    unlicensed e K n k < unlicensed e K n 0 := by
  unfold unlicensed
  rw [ite_eq_left hK.le]
  split_ifs
  · gcongr
  · have : 0 < K - 0 := by linarith
    positivity

/-! ### A fixed fee -/

/-- Each firm decides to buy a license for the fee `β` or not. Then the firms choose their
quantities. -/
noncomputable def feeGame (N : Type*) [Fintype N] (e K β : ℝ) : StrategicGame N ℝ where
  strategy _ := Bool
  payoff b i := if b i then
    licensed e K (Fintype.card N) (Finset.univ.filter fun j => b j = true).card ^ 2 - β
      else unlicensed e K (Fintype.card N) (Finset.univ.filter fun j => b j = true).card ^ 2

/-- What a license is worth for the `k`-th firm that buys one. Without this firm, there are only
`k - 1` licenses.

Reference: Kamien, *Patent Licensing* (1992), §3. -/
noncomputable def feeValue (e K n k : ℝ) : ℝ :=
  licensed e K n k ^ 2 - unlicensed e K n (k - 1) ^ 2

/-- The value of a license, if there are at most `K` licenses.

Reference: Kamien, *Patent Licensing* (1992), equation (22), which lacks the factor `n`. -/
theorem feeValue_of_le (hn : 0 ≤ n) (hk : k ≤ K) :
    feeValue e K n k = e ^ 2 * (n * (n + 2 + 2 * (K - k)) / (n + 1) ^ 2) := by
  have hn' : n + 1 ≠ 0 := by positivity
  rw [feeValue, licensed, unlicensed, ite_eq_left hk, ite_eq_left (by linarith)]
  field_simp
  ring

/-- **Who buys a license.** The firms in `S` buy and the others do not. This is an equilibrium if
and only if the fee is not above the value for the firms in `S`, and not below the value for one
more firm. -/
theorem isNashEquilibrium_feeGame_iff {β : ℝ} (S : Finset N) :
    (feeGame N e K β).IsNashEquilibrium (fun i => decide (i ∈ S)) ↔
      (S.Nonempty → β ≤ feeValue e K (Fintype.card N) S.card) ∧
        (S ≠ Finset.univ → feeValue e K (Fintype.card N) (S.card + 1) ≤ β) := by
  let F (T : Finset N) (i : N) : ℝ :=
    if i ∈ T then licensed e K (Fintype.card N) T.card ^ 2 - β
      else unlicensed e K (Fintype.card N) T.card ^ 2
  have hF {b : N → Bool} {T : Finset N} (hb : b = fun j => decide (j ∈ T)) (i : N) :
      (feeGame N e K β).payoff b i = F T i := by
    subst hb
    simp only [feeGame, decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter, F]
  have hins (i : N) : (update (fun j => decide (j ∈ S)) i true) =
      fun j => decide (j ∈ insert i S) := by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hera (i : N) : (update (fun j => decide (j ∈ S)) i false) =
      fun j => decide (j ∈ S.erase i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hstay (i : N) (hi : i ∈ S) :
      F (S.erase i) i ≤ F S i ↔ β ≤ feeValue e K (Fintype.card N) S.card := by
    simp only [F]
    rw [ite_eq_left hi, ite_eq_right (Finset.notMem_erase i S), Finset.card_erase_of_mem hi,
      Nat.cast_pred (Finset.card_pos.2 ⟨i, hi⟩), feeValue]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hbuy (i : N) (hi : i ∉ S) :
      F (insert i S) i ≤ F S i ↔ feeValue e K (Fintype.card N) (S.card + 1) ≤ β := by
    simp only [F]
    rw [ite_eq_right hi, ite_eq_left (Finset.mem_insert_self i S),
      Finset.card_insert_of_notMem hi, Nat.cast_add_one, feeValue, add_sub_cancel_right]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  constructor
  · intro h
    refine ⟨fun ⟨i, hi⟩ => (hstay i hi).1 ?_, fun hS => ?_⟩
    · exact (hF (hera i) i).symm.trans_le ((h i false).trans_eq (hF rfl i))
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
        by_contra! hall
        exact hS (Finset.eq_univ_iff_forall.2 hall)
      exact (hbuy i hi).1 ((hF (hins i) i).symm.trans_le ((h i true).trans_eq (hF rfl i)))
  · rintro ⟨h₁, h₂⟩ i (_ | _)
    · refine (hF (hera i) i).trans_le (le_of_le_of_eq ?_ (hF rfl i).symm)
      by_cases hi : i ∈ S
      · exact (hstay i hi).2 (h₁ ⟨i, hi⟩)
      · rw [Finset.erase_eq_of_notMem hi]
    · refine (hF (hins i) i).trans_le (le_of_le_of_eq ?_ (hF rfl i).symm)
      by_cases hi : i ∈ S
      · rw [Finset.insert_eq_of_mem hi]
      · exact (hbuy i hi).2 (h₂ fun h => hi (h ▸ Finset.mem_univ i))

/-- For the same number of licenses, firms pay at most as much for a fixed fee as in an auction.

Reference: Kamien, *Patent Licensing* (1992), §3. -/
theorem feeValue_le_licenseValue (he : 0 ≤ e) (hn : 0 ≤ n) :
    feeValue e K n k ≤ licenseValue e K n k := by
  have h₁ : unlicensed e K n k ≤ unlicensed e K n (k - 1) := by
    rcases le_or_gt k K with hk | hk
    · rw [unlicensed, unlicensed, ite_eq_left hk, ite_eq_left (by linarith)]
      gcongr
      linarith
    · rw [unlicensed, ite_eq_right hk.not_ge]
      exact unlicensed_nonneg he hn
  exact sub_le_sub_left (pow_le_pow_left₀ (unlicensed_nonneg he hn) h₁ 2) _

/-! ### A payment for each unit -/

/-- All `n` firms use the patent and pay `r` for each unit.

Reference: Kamien, *Patent Licensing* (1992), equation (27). -/
noncomputable def royaltyRevenue (e K n r : ℝ) : ℝ :=
  n * r * ((K + 1) * e - r) / (n + 1)

/-- No firm pays more than `e` for each unit. If `1 ≤ K`, then `e` is the best payment for the
inventor. The price of the product does not change.

Reference: Kamien, *Patent Licensing* (1992), Proposition 3. -/
theorem royaltyRevenue_le (he : 0 ≤ e) (hK : 1 ≤ K) (hn : 0 ≤ n) {r : ℝ} (hr : r ≤ e) :
    royaltyRevenue e K n r ≤ royaltyRevenue e K n e := by
  have hn' : 0 < n + 1 := by linarith
  have h₁ : e ≤ K * e := le_mul_of_one_le_left he hK
  refine div_le_div_of_nonneg_right ?_ hn'.le
  -- The difference is `n * ((e - r) * (K * e - r))`.
  linear_combination mul_nonneg hn (mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 (hr.trans h₁)))

/-- The inventor gets `K * e ^ 2 * n / (n + 1)` for the best payment. -/
theorem royaltyRevenue_self (e K n : ℝ) :
    royaltyRevenue e K n e = e ^ 2 * (n * K / (n + 1)) := by
  rw [royaltyRevenue]
  ring

/-- **When is an auction better than a payment for each unit?** This is true if `K` is an integer or
`n + 1 ≤ 2 * K`.

Reference: Kamien, *Patent Licensing* (1992), Proposition 3. There, the number of licenses is
treated as a real number, and there is no condition on `K`. -/
theorem royaltyRevenue_lt_auctionRevenue (he : 0 < e) (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n)
    (h : (∃ m : ℕ, K = m ∧ m ≤ n) ∨ (n : ℝ) + 1 ≤ 2 * K) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ royaltyRevenue e K n e < auctionRevenue e K n k := by
  have hn₀ : (0 : ℝ) < n + 1 := by positivity
  have key (k : ℕ) (hk : (k : ℝ) ≤ K) (h : n * K < k * (n + 1 + 2 * (K - k))) :
      royaltyRevenue e K n e < auctionRevenue e K n k := by
    rw [royaltyRevenue_self, auctionRevenue_of_le (Nat.cast_nonneg n) hk]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h hn₀) (by positivity)
  rcases h with ⟨m, rfl, hm⟩ | h
  · refine ⟨m, by exact_mod_cast hK, hm, key m le_rfl ?_⟩
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = (n + 1) / 2 := ⟨_, rfl⟩
    have hk₂ : 2 * k = n ∨ 2 * k = n + 1 := by omega
    have hkK : (k : ℝ) ≤ K := by
      have : (2 * k : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : 2 * k ≤ n + 1)
      linarith
    refine ⟨k, by omega, by omega, key k hkK ?_⟩
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases hk₂ with h₂ | h₂
    · have h₃ : (n : ℝ) = 2 * k := by exact_mod_cast h₂.symm
      rw [h₃] at hn₁ ⊢
      linarith
    · have h₃ : (n : ℝ) = 2 * k - 1 := by
        have : (2 * k : ℝ) = n + 1 := by exact_mod_cast h₂
        linarith
      rw [h₃]
      linarith

/-- **Sometimes, a payment for each unit is better than an auction.** Let there be 100 firms and
let `K` be `19 / 10`. Then the inventor gets less in an auction, for every number of licenses.

So the comparison in Proposition 3 of Kamien, *Patent Licensing* (1992), needs that the number of
licenses is treated as a real number. -/
theorem auctionRevenue_lt_royaltyRevenue (he : 0 < e) {k : ℕ} (hk : 1 ≤ k) :
    auctionRevenue e (19 / 10) 100 k < royaltyRevenue e (19 / 10) 100 e := by
  rw [royaltyRevenue_self]
  rcases hk.eq_or_lt with rfl | hk
  · rw [auctionRevenue_of_le (by norm_num) (by norm_num)]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    norm_num
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [auctionRevenue_of_ge (by linarith) (by linarith)]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (sub_nonneg.2 hk') (sub_nonneg.2 hk')]

/-! ### The best possible revenue -/

/-- The profit of all firms before they pay the inventor.

Reference: Kamien, *Patent Licensing* (1992), equation (30). -/
noncomputable def industryProfit (e K n k : ℝ) : ℝ :=
  k * licensed e K n k ^ 2 + (n - k) * unlicensed e K n k ^ 2

/-- **An auction can be the best way to sell.** Let `1 ≤ K` and `2 * K ≤ n + 1`. For every number of
licenses, the profit of all firms is at most `K * e ^ 2`. If `K` is an integer, then the inventor
gets this amount in an auction, see `auctionRevenue_eq_iff`.

Reference: Kamien, *Patent Licensing* (1992), Proposition 4. -/
theorem industryProfit_le (he : 0 < e) (hK : 1 ≤ K) (hn : 2 * K ≤ n + 1) :
    industryProfit e K n k ≤ e ^ 2 * K := by
  rcases le_or_gt k K with hk | hk
  · have hn' : 0 < n + 1 := by linarith
    have hform : industryProfit e K n k =
        e ^ 2 * ((k * (n + 1 + 2 * (K - k)) * (n + 1) + n * (K - k) ^ 2) / (n + 1) ^ 2) := by
      rw [industryProfit, licensed, unlicensed, ite_eq_left hk, ite_eq_left hk]
      field_simp
      ring
    rw [hform]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h₁ : 0 ≤ (K - k) * (n + 1) * (n + 1 - 2 * K) :=
      mul_nonneg (mul_nonneg (by linarith) hn'.le) (by linarith)
    have h₂ : 0 ≤ (K - k) ^ 2 * (n + 2) := mul_nonneg (sq_nonneg _) (by linarith)
    linear_combination h₁ + h₂
  · have h₁ : industryProfit e K n k = auctionRevenue e K n k := by
      rw [industryProfit, auctionRevenue, licenseValue, unlicensed, ite_eq_right hk.not_ge]
      ring
    rw [h₁]
    exact (auctionRevenue_lt_of_gt he hK hk).le

end

end GameTheoryLib.Examples.Licensing
