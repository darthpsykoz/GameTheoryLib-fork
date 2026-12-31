module

public import GameTheoryLib.MathlibExtras.DiscountedStream

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Long averages and discounted averages

If the averages of a bounded sequence over many steps are small, then so are its discounted averages
for discount factors close to one. The bound is the same for all sequences with the same constants.
In particular, if the averages converge, then the discounted averages have the same limit.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Topology

variable {δ c M : ℝ} {r : ℕ → ℝ}

/-- If no partial sum is larger than `K`, then neither is the discounted sum. -/
private theorem tsum_le_of_partial_sums {K : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hs : Summable fun t : ℕ => δ ^ t * r t) (h : ∀ n, ∑ t ∈ Finset.range n, r t ≤ K) :
    ∑' t : ℕ, δ ^ t * r t ≤ K := by
  have key (n : ℕ) : ∑ t ∈ Finset.range n, δ ^ t * r t ≤
      K * (1 - δ ^ n) + δ ^ n * ∑ t ∈ Finset.range n, r t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h₂ : 0 ≤ (δ ^ n * (1 - δ)) * (K - ∑ t ∈ Finset.range (n + 1), r t) :=
        mul_nonneg (mul_nonneg (pow_nonneg h₀ n) (sub_nonneg.2 h₁.le)) (sub_nonneg.2 (h _))
      rw [Finset.sum_range_succ] at h₂ ⊢
      rw [pow_succ]
      linarith
  refine hs.tsum_le_of_sum_range_le fun n => (key n).trans ?_
  have := mul_le_mul_of_nonneg_left (h n) (pow_nonneg h₀ n)
  linarith

/-- If the sum of the first `n` numbers is at most `n * c + K` for every `n`, then the discounted
average is at most `c`, up to an error that vanishes for large discount factors. -/
theorem discountedAverage_le_of_sum_le {K : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hr : ∀ t, |r t| ≤ M)
    (h : ∀ n : ℕ, ∑ t ∈ Finset.range n, r t ≤ n * c + K) :
    discountedAverage δ r ≤ c + (1 - δ) * K := by
  have hs : Summable fun t : ℕ => δ ^ t * r t :=
    .of_norm_bounded ((summable_geometric_of_lt_one h₀ h₁).mul_right M) fun t => by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h₀ t)]
      exact mul_le_mul_of_nonneg_left (hr t) (pow_nonneg h₀ t)
  have hc : Summable fun t : ℕ => δ ^ t * c := (summable_geometric_of_lt_one h₀ h₁).mul_right c
  have hsum : ∑' t : ℕ, δ ^ t * (r t - c) ≤ K := by
    refine tsum_le_of_partial_sums h₀ h₁ (by simpa only [mul_sub] using hs.sub hc) fun n => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [h n]
  have hsplit : ∑' t : ℕ, δ ^ t * (r t - c) = ∑' t : ℕ, δ ^ t * r t - ∑' t : ℕ, δ ^ t * c := by
    rw [← hs.tsum_sub hc]
    simp only [mul_sub]
  have h₃ := mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 h₁.le)
  have h₄ := discountedAverage_const h₀ h₁ c
  rw [discountedAverage] at h₄ ⊢
  rw [hsplit, mul_sub, h₄] at h₃
  linarith

/-- If all averages over at least `n₀` steps are at most `c`, then the discounted average is at most
`c`, up to an error that vanishes for large discount factors.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.33. -/
theorem discountedAverage_le_of_average_le (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hr : ∀ t, |r t| ≤ M)
    {n₀ : ℕ} (h : ∀ n ≥ n₀, (∑ t ∈ Finset.range n, r t) / n ≤ c) :
    discountedAverage δ r ≤ c + (1 - δ) * (n₀ * (M + |c|)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hr 0)
  refine discountedAverage_le_of_sum_le h₀ h₁ hr fun n => ?_
  rcases lt_or_ge n n₀ with hn | hn
  · have h₂ : ∑ t ∈ Finset.range n, r t ≤ n * M :=
      (Finset.sum_le_card_nsmul _ _ M fun t _ => (abs_le.1 (hr t)).2).trans_eq (by simp)
    have h₃ : n * (M + |c|) ≤ n₀ * (M + |c|) := by gcongr
    have := mul_le_mul_of_nonneg_left (neg_abs_le c) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  · have h₂ : (0 : ℝ) ≤ n₀ * (M + |c|) := by positivity
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · simpa using h₂
    · have := (div_le_iff₀ (Nat.cast_pos.2 hn₀)).1 (h n hn)
      linarith

/-- For discount factors close to one, the bounds on long averages carry over to all sequences that
satisfy them, with the same error. -/
theorem eventually_discountedAverage_le (n₀ : ℕ) (c M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ r : ℕ → ℝ, (∀ t, |r t| ≤ M) →
      (∀ n ≥ n₀, (∑ t ∈ Finset.range n, r t) / n ≤ c) → discountedAverage δ r ≤ c + ε := by
  have hlim : Tendsto (fun δ : ℝ => (1 - δ) * (n₀ * (M + |c|))) (𝓝[<] 1) (𝓝 0) := by
    have : Continuous fun δ : ℝ => (1 - δ) * (n₀ * (M + |c|)) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with δ hδ h₁ h₀ r hr h
  exact (discountedAverage_le_of_average_le (le_of_lt h₀) h₁ hr h).trans (by linarith)

/-- **Abel's theorem for averages.** If the averages of a bounded sequence converge, then the
discounted averages converge to the same limit.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.33. -/
theorem tendsto_discountedAverage (hr : ∀ t, |r t| ≤ M)
    (h : Tendsto (fun n : ℕ => (∑ t ∈ Finset.range n, r t) / n) atTop (𝓝 c)) :
    Tendsto (fun δ => discountedAverage δ r) (𝓝[<] 1) (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h (ε / 2) (half_pos hε))
  filter_upwards [eventually_discountedAverage_le n₀ (c + ε / 2) M (show 0 < ε / 4 by positivity),
    eventually_discountedAverage_le n₀ (-c + ε / 2) M (show 0 < ε / 4 by positivity)] with δ h₁ h₂
  have h₃ := h₁ r hr fun n hn => by
    have := (abs_lt.1 (hn₀ n hn)).2
    linarith
  have h₄ := h₂ (fun t => -r t) (fun t => (abs_neg _).trans_le (hr t)) fun n hn => by
    have := (abs_lt.1 (hn₀ n hn)).1
    rw [Finset.sum_neg_distrib, neg_div]
    linarith
  have h₅ : discountedAverage δ (fun t => -r t) = -discountedAverage δ r := by
    simp only [discountedAverage, mul_neg, tsum_neg]
  rw [h₅] at h₄
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end

end GameTheoryLib.MathlibExtras
