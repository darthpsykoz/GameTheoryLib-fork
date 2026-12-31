module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A limited number of inspections

An inspectee acts at `n` stages and can break the rules at up to `k` of them. The inspector can
inspect at `m` of the stages. Both choose at the same time and see afterwards what happened. A
violation without an inspection gives the inspectee one unit. If the inspector catches a violation,
then the game ends and the inspectee pays a penalty `b`. The inspectee keeps what they got before.

The value of this game has an explicit formula with binomial coefficients. The optimal probability
of an inspection only depends on the numbers of remaining stages and inspections. So the inspector
does not need to know whether there were violations at the stages without an inspection, or how many
violations are still possible. The first model of this kind is due to Dresher, with one violation
and `b = 1`. The formula for several violations is due to von Stengel.
-/

open Finset

namespace GameTheoryLib.SequentialInspection

public section

/-- What happened at one stage: whether there was an inspection, and whether there was a
violation. -/
abbrev Stage := Bool × Bool

/-- A strategy gives the probability of an inspection or of a violation after each history. The last
stage is the first entry of the list. -/
abbrev Strategy := List Stage → unitInterval

/-- What the inspectee gets on average from the inspector in `n` stages with `m` inspections and up
to `k` violations, after the history `h`. Without inspections or violations left, the strategies
have no effect.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), §4.1, Figure 4. The source gives the payoffs to the inspector. -/
@[expose]
noncomputable def cost (b : ℝ) (σ τ : Strategy) : ℕ → ℕ → ℕ → List Stage → ℝ
  | 0, _, _, _ => 0
  | n + 1, m, k, h =>
    let p : ℝ := if m = 0 then 0 else σ h
    let q : ℝ := if k = 0 then 0 else τ h
    p * (q * -b + (1 - q) * cost b σ τ n (m - 1) k ((true, false) :: h)) +
      (1 - p) * (q * (1 + cost b σ τ n m (k - 1) ((false, true) :: h)) +
        (1 - q) * cost b σ τ n m k ((false, false) :: h))

/-- The zero-sum game with `n` stages, `m` inspections, up to `k` violations, and the penalty
`b`. The inspector is the minimizer. -/
@[expose]
noncomputable def game (b : ℝ) (n m k : ℕ) : ZeroSumGame Strategy Strategy ℝ where
  cost σ τ := cost b σ τ n m k []

/-- The number `∑ i ≤ m, n.choose i * b ^ (m - i)` in the formula for the value. -/
@[expose]
noncomputable def weight (b : ℝ) (n m : ℕ) : ℝ := ∑ i ∈ range (m + 1), n.choose i * b ^ (m - i)

/-- The value of the game for the inspectee.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Theorem 4.2. -/
@[expose]
noncomputable def value (b : ℝ) (n m k : ℕ) : ℝ :=
  (n.choose (m + 1) - (n - k).choose (m + 1)) / weight b n m

/-- The optimal probability of an inspection with `n` stages and `m` inspections left. If there are
enough inspections for all stages, then there is always an inspection.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Theorem 4.2. -/
@[expose]
noncomputable def inspectProb (b : ℝ) (n m : ℕ) : ℝ :=
  if n ≤ m then 1 else if m = 0 then 0 else weight b (n - 1) (m - 1) / weight b n m

/-- The optimal probability of a violation. It makes the inspector indifferent. Without inspections
left, there is always a violation. -/
@[expose]
noncomputable def violateProb (b : ℝ) (n m k : ℕ) : ℝ :=
  if m = 0 then 1 else
    (value b (n - 1) (m - 1) k - value b (n - 1) m k) /
      (value b (n - 1) (m - 1) k - value b (n - 1) m k + (1 + b + value b (n - 1) m (k - 1)))

variable {b : ℝ} {n m k : ℕ}

theorem weight_zero_right (b : ℝ) (n : ℕ) : weight b n 0 = 1 := by simp [weight]

/-- Pascal's rule for the weights. -/
theorem weight_succ_succ (b : ℝ) (n m : ℕ) :
    weight b (n + 1) (m + 1) = weight b n m + weight b n (m + 1) := by
  simp only [weight]
  rw [sum_range_succ', sum_range_succ' (n := m + 1), ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
    push_cast
    ring
  · simp

/-- One more inspection multiplies the weight by `b`, up to a binomial coefficient. -/
theorem weight_succ_right (b : ℝ) (n m : ℕ) :
    weight b n (m + 1) = b * weight b n m + n.choose (m + 1) := by
  rw [weight, sum_range_succ, Nat.sub_self, pow_zero, mul_one, weight, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hi)), pow_succ]
  ring

theorem weight_self (b : ℝ) (n : ℕ) : weight b n n = (1 + b) ^ n := by
  rw [add_pow, weight]
  exact sum_congr rfl fun i _ => by rw [one_pow, one_mul, mul_comm]

/-- The weights are positive, also for a small negative `b`. -/
theorem weight_pos_of_neg_one_lt (hb : -1 < b) (h : m ≤ n) : 0 < weight b n m := by
  induction n generalizing m with
  | zero =>
    obtain rfl := Nat.le_zero.1 h
    rw [weight_zero_right]
    exact one_pos
  | succ n ih =>
    rcases m with _ | m
    · rw [weight_zero_right]
      exact one_pos
    rcases (Nat.succ_le_succ_iff.1 h).eq_or_lt with rfl | h
    · rw [weight_self]
      exact pow_pos (by linarith) _
    · rw [weight_succ_succ]
      exact add_pos (ih h.le) (ih h)

theorem weight_pos (hb : 0 ≤ b) (h : m ≤ n) : 0 < weight b n m :=
  weight_pos_of_neg_one_lt (by linarith) h

private theorem weight_nonneg (hb : 0 ≤ b) (n m : ℕ) : 0 ≤ weight b n m :=
  sum_nonneg fun i _ => by positivity

theorem value_nonneg (hb : 0 ≤ b) (n m k : ℕ) : 0 ≤ value b n m k :=
  div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (Nat.choose_le_choose _ (Nat.sub_le n k))))
    (weight_nonneg hb n m)

@[simp]
theorem value_zero_right (b : ℝ) (n m : ℕ) : value b n m 0 = 0 := by simp [value]

/-- If every stage can be inspected, then the inspectee gets nothing. -/
theorem value_of_le (h : n ≤ m) : value b n m k = 0 := by
  rw [value, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Without inspections, the inspectee gets one unit from each possible violation. -/
theorem value_no_inspection (b : ℝ) (n k : ℕ) : value b n 0 k = min n k := by
  rw [value, weight_zero_right, div_one, zero_add, Nat.choose_one_right, Nat.choose_one_right,
    ← Nat.cast_sub (Nat.sub_le n k)]
  congr 1
  omega

/-- With one possible violation, the value is a quotient with a single binomial coefficient.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), §4.1. For `b = 1`, this is Dresher's formula. -/
theorem value_one (b : ℝ) (n m : ℕ) : value b (n + 1) m 1 = n.choose m / weight b (n + 1) m := by
  rw [value, Nat.choose_succ_succ, Nat.add_sub_cancel]
  push_cast
  rw [add_sub_cancel_right]

/-- More than `n - m` possible violations do not help the inspectee.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), §4.1. -/
theorem value_eq_of_le (h : n ≤ m + k) : value b n m k = n.choose (m + 1) / weight b n m := by
  rw [value, Nat.choose_eq_zero_of_lt (show n - k < m + 1 by omega), Nat.cast_zero, sub_zero]

/-- With the optimal probability of an inspection, legal behavior keeps the value. -/
theorem value_legal (hb : -1 < b) (h : m + 1 ≤ n) (k : ℕ) :
    weight b n m / weight b (n + 1) (m + 1) * value b n m k +
      (1 - weight b n m / weight b (n + 1) (m + 1)) * value b n (m + 1) k =
        value b (n + 1) (m + 1) k := by
  have h₀ := (weight_pos_of_neg_one_lt hb (Nat.le_of_succ_le h)).ne'
  have h₁ := (weight_pos_of_neg_one_lt hb h).ne'
  have h₂ := (weight_pos_of_neg_one_lt hb (Nat.succ_le_succ (Nat.le_of_succ_le h))).ne'
  have hc : ((n + 1 - k).choose (m + 2) : ℝ) = (n - k).choose (m + 1) + (n - k).choose (m + 2) := by
    rcases le_or_gt k n with hk | hk
    · rw [Nat.succ_sub hk, Nat.choose_succ_succ]
      push_cast
      ring
    · rw [show n + 1 - k = 0 by omega, show n - k = 0 by omega]
      simp
  have hs : 1 - weight b n m / weight b (n + 1) (m + 1) =
      weight b n (m + 1) / weight b (n + 1) (m + 1) := by
    rw [eq_div_iff h₂, sub_mul, one_mul, div_mul_cancel₀ _ h₂, weight_succ_succ]
    ring
  rw [hs, value, value, value, hc, Nat.choose_succ_succ n (m + 1)]
  push_cast
  field_simp
  ring

/-- With the optimal probability of an inspection, a violation keeps the value. -/
theorem value_violation (hb : -1 < b) (h : m + 1 ≤ n) (k : ℕ) :
    weight b n m / weight b (n + 1) (m + 1) * -b +
      (1 - weight b n m / weight b (n + 1) (m + 1)) * (1 + value b n (m + 1) k) =
        value b (n + 1) (m + 1) (k + 1) := by
  have h₁ := (weight_pos_of_neg_one_lt hb h).ne'
  have h₂ := (weight_pos_of_neg_one_lt hb (Nat.succ_le_succ (Nat.le_of_succ_le h))).ne'
  have hs : 1 - weight b n m / weight b (n + 1) (m + 1) =
      weight b n (m + 1) / weight b (n + 1) (m + 1) := by
    rw [eq_div_iff h₂, sub_mul, one_mul, div_mul_cancel₀ _ h₂, weight_succ_succ]
    ring
  rw [hs, value, value, Nat.add_sub_add_right, Nat.choose_succ_succ n (m + 1), mul_add, mul_one,
    div_mul_div_comm, mul_comm (weight b n (m + 1)) (_ - _), mul_div_mul_right _ _ h₁,
    div_mul_eq_mul_div, ← add_div, ← add_div]
  congr 1
  rw [weight_succ_right b n m]
  push_cast
  ring

/-- The two rows of the first stage for the probability `q` of a violation. -/
private noncomputable def rows (b : ℝ) (n m k : ℕ) (q : ℝ) : ℝ × ℝ :=
  (q * -b + (1 - q) * value b n m (k + 1),
    q * (1 + value b n (m + 1) k) + (1 - q) * value b n (m + 1) (k + 1))

private theorem rows_mix (hb : 0 ≤ b) (h : m + 1 ≤ n) (k : ℕ) (q : ℝ) :
    weight b n m / weight b (n + 1) (m + 1) * (rows b n m k q).1 +
      (1 - weight b n m / weight b (n + 1) (m + 1)) * (rows b n m k q).2 =
        value b (n + 1) (m + 1) (k + 1) := by
  calc _ = q * (weight b n m / weight b (n + 1) (m + 1) * -b +
        (1 - weight b n m / weight b (n + 1) (m + 1)) * (1 + value b n (m + 1) k)) +
      (1 - q) * (weight b n m / weight b (n + 1) (m + 1) * value b n m (k + 1) +
        (1 - weight b n m / weight b (n + 1) (m + 1)) * value b n (m + 1) (k + 1)) := by
        simp only [rows]
        ring
    _ = _ := by
        rw [value_violation (by linarith) h, value_legal (by linarith) h]
        ring

private theorem violateProb_mem (hb : 0 ≤ b)
    (hle : value b n (m + 1) (k + 1) ≤ value b n m (k + 1)) :
    violateProb b (n + 1) (m + 1) (k + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ := sub_nonneg.2 hle
  have h₂ := value_nonneg hb n (m + 1) k
  simp only [violateProb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private theorem rows_eq (hb : 0 ≤ b) (hle : value b n (m + 1) (k + 1) ≤ value b n m (k + 1)) :
    (rows b n m k (violateProb b (n + 1) (m + 1) (k + 1))).1 =
      (rows b n m k (violateProb b (n + 1) (m + 1) (k + 1))).2 := by
  have h₁ := sub_nonneg.2 hle
  have h₂ := value_nonneg hb n (m + 1) k
  simp only [rows, violateProb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  have : 0 < value b n m (k + 1) - value b n (m + 1) (k + 1) + (1 + b + value b n (m + 1) k) := by
    positivity
  field_simp
  ring

/-- With the optimal probability of a violation, both choices of the inspector give the value. -/
private theorem rows_violateProb (hb : 0 ≤ b) (h : m + 1 ≤ n)
    (hle : value b n (m + 1) (k + 1) ≤ value b n m (k + 1)) :
    (rows b n m k (violateProb b (n + 1) (m + 1) (k + 1))).1 = value b (n + 1) (m + 1) (k + 1) ∧
      (rows b n m k (violateProb b (n + 1) (m + 1) (k + 1))).2 =
        value b (n + 1) (m + 1) (k + 1) := by
  have h₁ := rows_mix hb h k (violateProb b (n + 1) (m + 1) (k + 1))
  have h₂ := rows_eq hb hle
  rw [h₂] at h₁ ⊢
  have : (rows b n m k (violateProb b (n + 1) (m + 1) (k + 1))).2 =
      value b (n + 1) (m + 1) (k + 1) := by
    rw [← h₁]
    ring
  exact ⟨this, this⟩

private theorem ratio_mem (hb : 0 ≤ b) (h : m ≤ n) :
    weight b n m / weight b (n + 1) (m + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (weight_nonneg hb _ _) (weight_nonneg hb _ _), ?_⟩
  rw [div_le_one (weight_pos hb (Nat.succ_le_succ h)), weight_succ_succ]
  linarith [weight_nonneg hb n (m + 1)]

/-- One more inspection never helps the inspectee. -/
theorem value_succ_le (hb : 0 ≤ b) (n m k : ℕ) : value b n (m + 1) k ≤ value b n m k := by
  induction n generalizing m k with
  | zero => rw [value_of_le (Nat.zero_le _), value_of_le (Nat.zero_le _)]
  | succ n ih =>
    rcases le_or_gt (n + 1) (m + 1) with h | h
    · rw [value_of_le h]
      exact value_nonneg hb _ _ _
    have h : m + 1 ≤ n := Nat.lt_succ_iff.1 h
    rcases k with _ | k
    · simp
    set q := violateProb b (n + 1) (m + 1) (k + 1)
    obtain ⟨hq₀, hq₁⟩ : q ∈ Set.Icc (0 : ℝ) 1 := violateProb_mem hb (ih m (k + 1))
    obtain ⟨h₁, h₂⟩ := rows_violateProb hb h (ih m (k + 1))
    have hq₁' := sub_nonneg.2 hq₁
    simp only [rows] at h₁ h₂
    -- Keep the probability `q`. With one inspection less, both rows are at least as good.
    have hrow₂ : value b (n + 1) (m + 1) (k + 1) ≤
        q * (1 + value b n m k) + (1 - q) * value b n m (k + 1) := by
      rw [← h₂]
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [ih m k]) hq₀)
        (mul_le_mul_of_nonneg_left (ih m (k + 1)) hq₁')
    rcases m with _ | m
    · have h₃ : value b (n + 1) 0 (k + 1) = 1 + value b n 0 k := by
        rw [value_no_inspection, value_no_inspection, Nat.succ_min_succ]
        push_cast
        ring
      have h₄ : value b n 0 (k + 1) ≤ 1 + value b n 0 k := by
        rw [value_no_inspection, value_no_inspection]
        exact_mod_cast (by omega : min n (k + 1) ≤ 1 + min n k)
      rw [h₃]
      refine hrow₂.trans ?_
      calc _ ≤ q * (1 + value b n 0 k) + (1 - q) * (1 + value b n 0 k) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left h₄ hq₁')
        _ = _ := by ring
    · have hm : m + 1 ≤ n := by omega
      obtain ⟨hp₀, hp₁⟩ := ratio_mem hb (show m ≤ n by omega)
      rw [← rows_mix hb hm k q]
      have hrow₁ : value b (n + 1) (m + 1 + 1) (k + 1) ≤ (rows b n m k q).1 := by
        rw [← h₁]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih m (k + 1)) hq₁')
      calc _ = weight b n m / weight b (n + 1) (m + 1) * value b (n + 1) (m + 1 + 1) (k + 1) +
            (1 - weight b n m / weight b (n + 1) (m + 1)) *
              value b (n + 1) (m + 1 + 1) (k + 1) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hrow₁ hp₀)
            (mul_le_mul_of_nonneg_left hrow₂ (sub_nonneg.2 hp₁))

theorem inspectProb_mem (hb : 0 ≤ b) (n m : ℕ) : inspectProb b n m ∈ unitInterval := by
  rw [inspectProb]
  split_ifs with h h'
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ratio_mem hb (by omega)

/-- The optimal strategy of the inspector, for `n` stages and `m` inspections at the start. It only
uses the number of stages and the number of inspections so far. -/
@[expose]
noncomputable def inspector (b : ℝ) (n m : ℕ) : Strategy := fun h =>
  Set.projIcc 0 1 zero_le_one (inspectProb b (n - h.length) (m - h.countP (·.1)))

/-- The optimal strategy of the inspectee, for `n` stages, `m` inspections and up to `k` violations
at the start. -/
@[expose]
noncomputable def inspectee (b : ℝ) (n m k : ℕ) : Strategy := fun h =>
  Set.projIcc 0 1 zero_le_one
    (violateProb b (n - h.length) (m - h.countP (·.1)) (k - h.countP (·.2)))

/-- The optimal strategy of the inspector guarantees the value. -/
private theorem cost_inspector_le (hb : 0 ≤ b) (τ : Strategy) (N M : ℕ) (n m k : ℕ)
    (h : List Stage) (hn : N - h.length = n) (hm : M - h.countP (·.1) = m) :
    cost b (inspector b N M) τ n m k h ≤ value b n m k := by
  induction n generalizing m k h with
  | zero => rw [cost, value_of_le (Nat.zero_le _)]
  | succ n ih =>
    have hσ : (inspector b N M h : ℝ) = inspectProb b (n + 1) m := by
      rw [inspector, hn, hm, Set.projIcc_of_mem zero_le_one (inspectProb_mem hb _ _)]
    have h₁ (k : ℕ) := ih (m - 1) k ((true, false) :: h) (by simp; omega) (by simp; omega)
    have h₂ (k : ℕ) := ih m k ((false, true) :: h) (by simp; omega) (by simpa using hm)
    have h₃ (k : ℕ) := ih m k ((false, false) :: h) (by simp; omega) (by simpa using hm)
    have hq : (if k = 0 then 0 else (τ h : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      split
      exacts [⟨le_rfl, zero_le_one⟩, (τ h).2]
    rw [cost, hσ]
    generalize hq' : (if k = 0 then 0 else (τ h : ℝ)) = q at hq
    obtain ⟨hq₀, hq₁⟩ := hq
    have hq₁' := sub_nonneg.2 hq₁
    rcases m with _ | m
    · -- There is no inspection left.
      rw [ite_eq_left rfl, zero_mul, zero_add, sub_zero, one_mul]
      rcases k with _ | k
      · rw [ite_eq_left rfl] at hq'
        subst hq'
        simpa using h₃ 0
      · have h₄ : value b (n + 1) 0 (k + 1) = 1 + value b n 0 k := by
          rw [value_no_inspection, value_no_inspection, Nat.succ_min_succ]
          push_cast
          ring
        have h₅ : value b n 0 (k + 1) ≤ 1 + value b n 0 k := by
          rw [value_no_inspection, value_no_inspection]
          exact_mod_cast (by omega : min n (k + 1) ≤ 1 + min n k)
        rw [h₄]
        calc _ ≤ q * (1 + value b n 0 k) + (1 - q) * (1 + value b n 0 k) :=
              add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h₂ k)) hq₀)
                (mul_le_mul_of_nonneg_left ((h₃ (k + 1)).trans h₅) hq₁')
          _ = _ := by ring
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    rcases le_or_gt (n + 1) (m + 1) with hnm | hnm
    · -- There are enough inspections.
      rw [inspectProb, ite_eq_left hnm, value_of_le hnm, sub_self, zero_mul, add_zero, one_mul]
      have h₄ := (h₁ k).trans_eq (value_of_le (Nat.succ_le_succ_iff.1 hnm))
      have h₅ := mul_nonneg hq₀ hb
      have h₆ := mul_nonpos_of_nonneg_of_nonpos hq₁' h₄
      linarith
    have hnm : m + 1 ≤ n := Nat.lt_succ_iff.1 hnm
    rw [inspectProb, ite_eq_right (by omega), ite_eq_right (Nat.succ_ne_zero m),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
    obtain ⟨hp₀, hp₁⟩ := ratio_mem hb (show m ≤ n by omega)
    have hp₁' := sub_nonneg.2 hp₁
    rcases k with _ | k
    · rw [ite_eq_left rfl] at hq'
      subst hq'
      have h₄ := mul_le_mul_of_nonneg_left (h₁ 0) hp₀
      have h₅ := mul_le_mul_of_nonneg_left (h₃ 0) hp₁'
      simp only [value_zero_right, mul_zero, Nat.add_sub_cancel] at h₄ h₅ ⊢
      linarith
    · rw [← rows_mix hb hnm k q]
      simp only [rows]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (h₁ (k + 1)) hq₁')) hp₀)
        (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h₂ k)) hq₀)
          (mul_le_mul_of_nonneg_left (h₃ (k + 1)) hq₁')) hp₁')

/-- The optimal strategy of the inspectee guarantees the value. -/
private theorem le_cost_inspectee (hb : 0 ≤ b) (σ : Strategy) (N M K : ℕ) (n m k : ℕ)
    (h : List Stage) (hn : N - h.length = n) (hm : M - h.countP (·.1) = m)
    (hk : K - h.countP (·.2) = k) :
    value b n m k ≤ cost b σ (inspectee b N M K) n m k h := by
  induction n generalizing m k h with
  | zero => rw [cost, value_of_le (Nat.zero_le _)]
  | succ n ih =>
    have h₁ := ih (m - 1) k ((true, false) :: h) (by simp; omega) (by simp; omega)
      (by simpa using hk)
    have h₂ := ih m (k - 1) ((false, true) :: h) (by simp; omega) (by simpa using hm)
      (by simp; omega)
    have h₃ := ih m k ((false, false) :: h) (by simp; omega) (by simpa using hm) (by simpa using hk)
    have hp : (if m = 0 then 0 else (σ h : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      split
      exacts [⟨le_rfl, zero_le_one⟩, (σ h).2]
    rw [cost]
    generalize hp' : (if m = 0 then 0 else (σ h : ℝ)) = p at hp
    obtain ⟨hp₀, hp₁⟩ := hp
    have hp₁' := sub_nonneg.2 hp₁
    rcases k with _ | k
    · simp only [↓reduceIte, zero_mul, zero_add, sub_zero, one_mul]
      rw [value_zero_right] at h₁ h₃ ⊢
      positivity
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    rcases m with _ | m
    · -- Without inspections, there is always a violation.
      have hτ : (inspectee b N M K h : ℝ) = 1 := by
        rw [inspectee, hn, hm, hk, violateProb, ite_eq_left rfl,
          Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]
      rw [ite_eq_left rfl] at hp'
      subst hp'
      rw [hτ, value_no_inspection, Nat.succ_min_succ]
      rw [value_no_inspection] at h₂
      push_cast at h₂ ⊢
      linarith
    have hle := value_succ_le hb n m (k + 1)
    have hq := violateProb_mem hb hle
    have hτ : (inspectee b N M K h : ℝ) = violateProb b (n + 1) (m + 1) (k + 1) := by
      rw [inspectee, hn, hm, hk, Set.projIcc_of_mem zero_le_one hq]
    rw [hτ]
    rcases le_or_gt (n + 1) (m + 1) with hnm | hnm
    · -- With enough inspections, there is no violation.
      have hq0 : violateProb b (n + 1) (m + 1) (k + 1) = 0 := by
        rw [violateProb, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, Nat.add_sub_cancel,
          value_of_le (Nat.succ_le_succ_iff.1 hnm), value_of_le (by omega)]
        simp
      rw [hq0, value_of_le hnm]
      have h₄ := (value_nonneg hb _ _ _).trans h₁
      have h₅ := (value_nonneg hb _ _ _).trans h₃
      simp only [zero_mul, zero_add, sub_zero, one_mul]
      positivity
    obtain ⟨hr₁, hr₂⟩ := rows_violateProb hb (Nat.lt_succ_iff.1 hnm) hle
    set q := violateProb b (n + 1) (m + 1) (k + 1)
    have hq₁' := sub_nonneg.2 hq.2
    simp only [rows] at hr₁ hr₂
    simp only [Nat.add_sub_cancel] at h₁ h₂ ⊢
    calc _ = p * value b (n + 1) (m + 1) (k + 1) +
          (1 - p) * value b (n + 1) (m + 1) (k + 1) := by ring
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hp₀) (mul_le_mul_of_nonneg_left ?_ hp₁')
          · rw [← hr₁]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hq₁')
          · rw [← hr₂]
            exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) hq.1)
              (mul_le_mul_of_nonneg_left h₃ hq₁')

/-- **Optimal inspections.** The two strategies form a saddle point.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Theorem 4.2. -/
theorem isSaddlePoint (hb : 0 ≤ b) (n m k : ℕ) :
    (game b n m k).IsSaddlePoint (inspector b n m) (inspectee b n m k) := fun σ τ =>
  (cost_inspector_le hb τ n m n m k [] (by simp) (by simp)).trans
    (le_cost_inspectee hb σ n m k n m k [] (by simp) (by simp) (by simp))

/-- The value of the game.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Theorem 4.2. -/
theorem cost_optimal (hb : 0 ≤ b) (n m k : ℕ) :
    (game b n m k).cost (inspector b n m) (inspectee b n m k) = value b n m k :=
  (cost_inspector_le hb _ n m n m k [] (by simp) (by simp)).antisymm
    (le_cost_inspectee hb _ n m k n m k [] (by simp) (by simp) (by simp))

/-- The game in which the inspector only knows at which stages there was an inspection. The
inspector does not see violations at the other stages. -/
@[expose]
noncomputable def blindGame (b : ℝ) (n m k : ℕ) :
    ZeroSumGame (List Bool → unitInterval) Strategy ℝ where
  cost σ τ := (game b n m k).cost (fun h => σ (h.map Prod.fst)) τ

/-- The optimal strategy of the inspector as a function of the inspections so far. -/
@[expose]
noncomputable def blindInspector (b : ℝ) (n m : ℕ) : List Bool → unitInterval := fun h =>
  Set.projIcc 0 1 zero_le_one (inspectProb b (n - h.length) (m - h.countP id))

private theorem blindInspector_map (b : ℝ) (n m : ℕ) :
    (fun h : List Stage => blindInspector b n m (h.map Prod.fst)) = inspector b n m := by
  funext h
  simp only [blindInspector, inspector, List.length_map, List.countP_map]
  rfl

/-- The value does not change if only the inspectee knows about undetected violations. -/
theorem cost_optimal_blindGame (hb : 0 ≤ b) (n m k : ℕ) :
    (blindGame b n m k).cost (blindInspector b n m) (inspectee b n m k) = value b n m k := by
  simp only [blindGame, blindInspector_map]
  exact cost_optimal hb n m k

/-- **The inspector does not need to know about violations that were not detected.** The saddle
point is the same if only the inspectee knows about them.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), §4.1. -/
theorem isSaddlePoint_blindGame (hb : 0 ≤ b) (n m k : ℕ) :
    (blindGame b n m k).IsSaddlePoint (blindInspector b n m) (inspectee b n m k) := by
  intro σ τ
  simp only [blindGame, blindInspector_map]
  exact isSaddlePoint hb n m k _ τ

end

end GameTheoryLib.SequentialInspection
