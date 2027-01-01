module

public import GameTheoryLib.NormalForm.SavageProbability
public import Mathlib.Data.Nat.Count
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact

/-!
# A random whole number

Is it possible to choose a whole number such that all numbers are equally likely? With usual
probabilities, it is not: if each number has the probability zero, then so do all numbers together.
But Savage's theorem only needs that the probability of two events is a sum.

For a set `A` of numbers, look at the share of `A` among the first `n` numbers, and let `n` go to
infinity. Not all sets have such a limit. So we use an ultrafilter, which chooses a limit for each
set. This gives a probability (`isAdditiveProbability_share`), and the comparisons satisfy Savage's
conditions (`isFineComparison_share`). Each single number has the probability zero
(`share_singleton`), and the even numbers have the probability `1 / 2` (`share_even`).

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §6, for the theorem. The example is well known.
-/

namespace GameTheoryLib.Examples.RandomNumber

public section

open Filter Set
open scoped Topology

open scoped Classical in
/-- How many of the first `n` numbers are in `A`. -/
@[expose] noncomputable def count (A : Set ℕ) (n : ℕ) : ℕ := Nat.count (· ∈ A) n

/-- The limit of the share of `A` among the first `n` numbers. The ultrafilter chooses a limit if
there are several ones. -/
@[expose] noncomputable def share (A : Set ℕ) : ℝ :=
  limUnder (hyperfilter ℕ : Filter ℕ) fun n => (count A n : ℝ) / n

private theorem count_zero (A : Set ℕ) : count A 0 = 0 := by simp [count]

private theorem count_succ_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    count A (n + 1) = count A n + 1 := by
  unfold count
  rw [Nat.count_succ, ite_eq_left hn]

private theorem count_succ_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    count A (n + 1) = count A n := by
  unfold count
  rw [Nat.count_succ, ite_eq_right hn, add_zero]

private theorem count_le (A : Set ℕ) (n : ℕ) : count A n ≤ n := by
  classical exact Nat.count_le (· ∈ A)

private theorem tendsto_share (A : Set ℕ) :
    Tendsto (fun n => (count A n : ℝ) / n) (hyperfilter ℕ) (𝓝 (share A)) := by
  refine tendsto_nhds_limUnder ?_
  have hmem : ∀ n, (count A n : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast count_le A n) (by positivity)⟩
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => (count A n : ℝ) / n)
    (tendsto_principal.2 (Filter.Eventually.of_forall hmem))
  exact ⟨x, hx⟩

/-- If the shares have a usual limit, then this is the probability. -/
theorem share_eq {A : Set ℕ} {x : ℝ}
    (h : Tendsto (fun n => (count A n : ℝ) / n) atTop (𝓝 x)) : share A = x :=
  tendsto_nhds_unique (tendsto_share A) (h.mono_left Nat.hyperfilter_le_atTop)

private theorem eventually_pos : ∀ᶠ n : ℕ in (hyperfilter ℕ : Filter ℕ), 0 < n :=
  (eventually_gt_atTop 0).filter_mono Nat.hyperfilter_le_atTop

/-- The shares of all sets are a probability. -/
theorem isAdditiveProbability_share : IsAdditiveProbability share where
  nonneg A := ge_of_tendsto' (tendsto_share A) fun n => by positivity
  univ := by
    refine tendsto_nhds_unique (tendsto_share univ)
      (tendsto_const_nhds.congr' (eventually_pos.mono fun n hn => ?_))
    have : count univ n = n := by simp [count]
    change 1 = (count univ n : ℝ) / n
    rw [this, div_self (by positivity)]
  union A B hd := by
    refine tendsto_nhds_unique (tendsto_share _)
      (((tendsto_share A).add (tendsto_share B)).congr fun n => ?_)
    have : count (A ∪ B) n = count A n + count B n := by
      induction n with
      | zero => rw [count_zero, count_zero, count_zero]
      | succ n ih =>
        by_cases hA : n ∈ A
        · rw [count_succ_of_mem (Or.inl hA), count_succ_of_mem hA,
            count_succ_of_notMem (Set.disjoint_left.1 hd hA), ih]
          ring
        · by_cases hB : n ∈ B
          · rw [count_succ_of_mem (Or.inr hB), count_succ_of_mem hB, count_succ_of_notMem hA, ih]
            ring
          · rw [count_succ_of_notMem (show n ∉ A ∪ B from fun h => h.elim hA hB),
              count_succ_of_notMem hA,
              count_succ_of_notMem hB, ih]
    rw [this, Nat.cast_add, add_div]

/-- Each set has parts with all smaller probabilities. Number the elements of the set, and take an
element if the number of the chosen elements is otherwise too small. -/
theorem exists_subset_share (A : Set ℕ) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    ∃ B ⊆ A, share B = c * share A := by
  let B : Set ℕ := {n | n ∈ A ∧ ⌊c * count A n⌋₊ < ⌊c * (count A n + 1)⌋₊}
  have hcount (n) : count B n = ⌊c * count A n⌋₊ := by
    induction n with
    | zero => simp [count_zero]
    | succ n ih =>
      by_cases hn : n ∈ A
      · have hle : ⌊c * (count A n + 1)⌋₊ ≤ ⌊c * count A n⌋₊ + 1 := by
          rw [← Nat.floor_add_one (by positivity)]
          exact Nat.floor_le_floor (by linarith)
        have hge : ⌊c * count A n⌋₊ ≤ ⌊c * (count A n + 1)⌋₊ :=
          Nat.floor_le_floor (by linarith)
        rw [count_succ_of_mem hn]
        push_cast
        by_cases hlt : ⌊c * count A n⌋₊ < ⌊c * (count A n + 1)⌋₊
        · rw [count_succ_of_mem (show n ∈ B from ⟨hn, hlt⟩), ih]
          omega
        · rw [count_succ_of_notMem (show n ∉ B from fun h => hlt h.2), ih]
          omega
      · rw [count_succ_of_notMem (show n ∉ B from fun h => hn h.1), count_succ_of_notMem hn, ih]
  refine ⟨B, fun n hn => hn.1, ?_⟩
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have h₁ := (tendsto_share A).const_mul c
  refine tendsto_nhds_unique (tendsto_share B) (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ => c * ((count A n : ℝ) / n) - 1 / n)
    (by simpa only [sub_zero] using h₁.sub hinv) h₁ (fun n => ?_) fun n => ?_)
  · change c * ((count A n : ℝ) / n) - 1 / n ≤ (count B n : ℝ) / n
    rw [hcount, ← mul_div_assoc, ← sub_div]
    gcongr
    linarith [Nat.lt_floor_add_one (c * count A n)]
  · change (count B n : ℝ) / n ≤ c * ((count A n : ℝ) / n)
    rw [hcount, ← mul_div_assoc]
    gcongr
    exact Nat.floor_le (by positivity)

/-- The comparisons of the shares satisfy Savage's conditions. -/
theorem isFineComparison_share : IsFineComparison fun A B => share B < share A :=
  isAdditiveProbability_share.isFineComparison fun A =>
    exists_subset_share A (by norm_num) (by norm_num)

/-- Each single number has the probability zero. So the probabilities of infinitely many events do
not have to add up. -/
theorem share_singleton (m : ℕ) : share {m} = 0 := by
  have hone (n : ℕ) : count {m} n ≤ if m < n then 1 else 0 := by
    induction n with
    | zero => simp [count_zero]
    | succ n ih =>
      by_cases h : n = m
      · subst h
        rw [count_succ_of_mem (mem_singleton n)]
        simpa using ih
      · rw [count_succ_of_notMem (show n ∉ ({m} : Set ℕ) from h)]
        refine ih.trans ?_
        split_ifs <;> omega
  refine share_eq (squeeze_zero (fun n => by positivity) (fun n => ?_)
    tendsto_one_div_atTop_nhds_zero_nat)
  gcongr
  exact_mod_cast (hone n).trans (by split_ifs <;> simp)

/-- The even numbers have the probability `1 / 2`. -/
theorem share_even : share {n | Even n} = 1 / 2 := by
  have hcount (n) : count {n | Even n} n = (n + 1) / 2 := by
    induction n with
    | zero => simp [count_zero]
    | succ n ih =>
      by_cases hn : Even n
      · rw [count_succ_of_mem (show n ∈ {n | Even n} from hn), ih]
        rw [Nat.even_iff] at hn
        omega
      · rw [count_succ_of_notMem (show n ∉ {n | Even n} from hn), ih]
        rw [Nat.even_iff] at hn
        omega
  refine share_eq (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun n : ℕ => 1 / 2 + (1 / 2) * (1 / (n : ℝ))) ?_ ?_ ?_)
  · have := (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)).const_add (1 / 2)
    rwa [mul_zero, add_zero] at this
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hcount, le_div_iff₀ hn']
    have : n ≤ 2 * ((n + 1) / 2) := by omega
    have : (n : ℝ) ≤ 2 * ((n + 1) / 2 : ℕ) := by exact_mod_cast this
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hcount, div_le_iff₀ hn', add_mul, mul_assoc, one_div_mul_cancel hn'.ne']
    have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    have : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast this
    linarith

end

end GameTheoryLib.Examples.RandomNumber
