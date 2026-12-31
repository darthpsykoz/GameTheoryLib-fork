module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaving crowded places

Many users share finitely many places. The users at the place `j` have enough if the load `x j` is
at most `M j`. In each step, some users leave the places with too many users, and choose a new place
by chance. They do not know the other loads.

Suppose that there is room for all users. Let the number of users who leave a place be at most its
excess `x j - M j`, and at least `c` times this excess. With `n` places, the sum of all excesses
then shrinks by the factor `1 - c / n` in each step. So the loads converge, and in the limit, all
users have enough. If more users leave than necessary, then they can go back and forth forever, see
`GameTheoryLib.Examples.Population.CrowdedChannels`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §6.8.
-/

namespace GameTheoryLib.CrowdedPlaces

public section

open Filter Topology

variable {R : Type*} [Fintype R]

/-- The loads after one step. From the place `j`, the number `w j (x j)` of users leave. Each place,
also the old one, gets the same share of them. -/
@[expose] noncomputable def step (w : R → ℝ → ℝ) (x : R → ℝ) : R → ℝ := fun j =>
  x j - w j (x j) + (∑ k, w k (x k)) / Fintype.card R

/-- The number of users over the limits `M`. -/
@[expose] noncomputable def excess (M x : R → ℝ) : ℝ := ∑ j, max 0 (x j - M j)

/-- Users only leave a place over the limit. Up to the load `T`, the number of these users is
between `c` times the excess and the excess. -/
structure IsCautious (M : R → ℝ) (T c : ℝ) (w : R → ℝ → ℝ) : Prop where
  /-- Nobody leaves a place within the limit. -/
  eq_zero : ∀ j y, 0 ≤ y → y ≤ M j → w j y = 0
  /-- Enough users leave. -/
  mul_le : ∀ j y, M j ≤ y → y ≤ T → c * (y - M j) ≤ w j y
  /-- Not too many users leave. -/
  le_sub : ∀ j y, M j ≤ y → y ≤ T → w j y ≤ y - M j

variable {M x : R → ℝ} {T c : ℝ} {w : R → ℝ → ℝ}

/-- The excess is not negative. -/
theorem excess_nonneg : 0 ≤ excess M x :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- There is no excess if and only if all users have enough. -/
theorem excess_eq_zero_iff : excess M x = 0 ↔ ∀ j, x j ≤ M j := by
  rw [excess, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => le_max_left _ _]
  simp

/-- The number of users does not change. -/
theorem sum_step (w : R → ℝ → ℝ) (x : R → ℝ) : ∑ j, step w x j = ∑ j, x j := by
  rcases isEmpty_or_nonempty R with h | h
  · simp
  · have hn : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [step, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn]
    ring

private theorem load_le (hx : ∀ j, 0 ≤ x j) (hT : ∑ j, x j = T) (j : R) : x j ≤ T :=
  hT ▸ Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ j)

omit [Fintype R] in
private theorem leave_nonneg (hw : IsCautious M T c w) (hc : 0 ≤ c) {j : R} {y : ℝ} (hy₀ : 0 ≤ y)
    (hy : y ≤ T) :
    0 ≤ w j y := by
  rcases le_total y (M j) with h | h
  · rw [hw.eq_zero j y hy₀ h]
  · exact (mul_nonneg hc (sub_nonneg.2 h)).trans (hw.mul_le j y h hy)

omit [Fintype R] in
private theorem leave_le (hw : IsCautious M T c w) {j : R} {y : ℝ} (hy₀ : 0 ≤ y)
    (hy : y ≤ T) :
    w j y ≤ max 0 (y - M j) := by
  rcases le_total y (M j) with h | h
  · rw [hw.eq_zero j y hy₀ h]
    exact le_max_left _ _
  · exact (hw.le_sub j y h hy).trans (le_max_right _ _)

omit [Fintype R] in
private theorem mul_le_leave (hw : IsCautious M T c w) {j : R} {y : ℝ} (hy₀ : 0 ≤ y)
    (hy : y ≤ T) :
    c * max 0 (y - M j) ≤ w j y := by
  rcases le_total y (M j) with h | h
  · rw [hw.eq_zero j y hy₀ h, max_eq_left (sub_nonpos.2 h), mul_zero]
  · rw [max_eq_right (sub_nonneg.2 h)]
    exact hw.mul_le j y h hy

/-- The loads stay nonnegative. -/
theorem step_nonneg (hw : IsCautious M T c w) (hc : 0 ≤ c) (hM : ∀ j, 0 ≤ M j)
    (hx : ∀ j, 0 ≤ x j) (hT : ∑ j, x j = T) (j : R) : 0 ≤ step w x j := by
  have h₁ : 0 ≤ (∑ k, w k (x k)) / Fintype.card R :=
    div_nonneg (Finset.sum_nonneg fun k _ => leave_nonneg hw hc (hx k) (load_le hx hT k))
      (Nat.cast_nonneg _)
  have h₂ : w j (x j) ≤ x j := (leave_le hw (hx j) (load_le hx hT j)).trans
    (max_le (hx j) (sub_le_self _ (hM j)))
  rw [step]
  linarith

/-- **The excess shrinks** by the factor `1 - c / n` in each step, if there is room for all
users. -/
theorem excess_step_le (hw : IsCautious M T c w) (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hx : ∀ j, 0 ≤ x j)
    (hT : ∑ j, x j = T) (hTM : T ≤ ∑ j, M j) :
    excess M (step w x) ≤ (1 - c / Fintype.card R) * excess M x := by
  classical
  rcases isEmpty_or_nonempty R with h | h
  · simp [excess]
  have hn : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
  have hxT := load_le hx hT
  let W : ℝ := ∑ k, w k (x k)
  let v : ℝ := W / Fintype.card R
  have hW : c * excess M x ≤ W := by
    rw [excess, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_leave hw (hx j) (hxT j)
  have hv : c / Fintype.card R * excess M x ≤ v := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hW hn.le
  have hv₀ : 0 ≤ v := (mul_nonneg (div_nonneg hc hn.le) excess_nonneg).trans hv
  -- Some place has room for a fair share of the excess.
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, excess M x / Fintype.card R ≤ max 0 (M i - x i) := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
    have h₁ : ∑ j, (max 0 (M j - x j) - max 0 (x j - M j)) = ∑ j, (M j - x j) :=
      Finset.sum_congr rfl fun j _ => by
        rcases le_total (x j) (M j) with h | h
        · rw [max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h), sub_zero]
        · rw [max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]
          ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hT] at h₁
    change _ - excess M x = _ at h₁
    linarith
  -- Each place gets the share `v`, but the room at `i` is not lost.
  have hstep (j : R) : max 0 (step w x j - M j) ≤ max 0 (x j - M j) - w j (x j) + v -
      if j = i then min v (max 0 (M i - x i)) else 0 := by
    have hj : step w x j = x j - w j (x j) + v := rfl
    have h₁ := leave_le (j := j) hw (hx j) (hxT j)
    split_ifs with hji
    · subst hji
      rcases le_total (x j) (M j) with h | h
      · rw [hj, hw.eq_zero j _ (hx j) h, max_eq_left (sub_nonpos.2 h),
          max_eq_right (sub_nonneg.2 h)]
        refine max_le ?_ ?_
        · linarith [min_le_left v (M j - x j)]
        · linarith [min_le_right v (M j - x j)]
      · rw [max_eq_left (sub_nonpos.2 h), min_eq_right hv₀, hj]
        refine max_le (by linarith) ?_
        linarith [le_max_right 0 (x j - M j)]
    · rw [hj]
      exact max_le (by linarith) (by linarith [le_max_right 0 (x j - M j)])
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq'
    Finset.univ i, ite_eq_left (Finset.mem_univ i), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hn.ne'] at hsum
  change excess M (step w x) ≤ excess M x - W + W - _ at hsum
  have hmin : c / Fintype.card R * excess M x ≤ min v (max 0 (M i - x i)) := by
    refine le_min hv (le_trans ?_ hi)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left excess_nonneg hc₁) hn.le
  linarith

section Iterate

variable (hw : IsCautious M T c w) (hc : 0 < c) (hc₁ : c ≤ 1) (hM : ∀ j, 0 ≤ M j)
  (hx : ∀ j, 0 ≤ x j) (hT : ∑ j, x j = T) (hTM : T ≤ ∑ j, M j)

include hw hc hM hx hT

/-- The loads stay nonnegative, and the number of users does not change. -/
theorem iterate_nonneg_and_sum (t : ℕ) :
    (∀ j, 0 ≤ (step w)^[t] x j) ∧ ∑ j, (step w)^[t] x j = T := by
  induction t with
  | zero => exact ⟨hx, hT⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_nonneg hw hc.le hM ih.1 ih.2, (sum_step _ _).trans ih.2⟩

include hc₁ hTM

/-- **The excess goes to zero exponentially.** -/
theorem excess_iterate_le (t : ℕ) :
    excess M ((step w)^[t] x) ≤ (1 - c / Fintype.card R) ^ t * excess M x := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨h₁, h₂⟩ := iterate_nonneg_and_sum hw hc hM hx hT t
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine (excess_step_le hw hc.le hc₁ h₁ h₂ hTM).trans (mul_le_mul_of_nonneg_left ih ?_)
    rcases isEmpty_or_nonempty R with h | h
    · simp
    · have hn : (1 : ℝ) ≤ Fintype.card R := Nat.one_le_cast.2 Fintype.card_pos
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith

/-- **The time.** After `n / c * log (excess M x / η)` steps, at most `η` users are over the
limits.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Proposition
175. There, the order of the time is `n / η ^ 2`, but the assumption on the users who leave is
missing. -/
theorem excess_iterate_le_of_le {η : ℝ} (hη : 0 < η) {t : ℕ}
    (ht : Fintype.card R / c * Real.log (excess M x / η) ≤ t) :
    excess M ((step w)^[t] x) ≤ η := by
  rcases excess_nonneg (M := M) (x := x) |>.eq_or_lt with h₀ | h₀
  · have := excess_iterate_le hw hc hc₁ hM hx hT hTM t
    rw [← h₀, mul_zero] at this
    exact this.trans hη.le
  rcases isEmpty_or_nonempty R with h | h
  · simp [excess, hη.le]
  have hn : (1 : ℝ) ≤ Fintype.card R := Nat.one_le_cast.2 Fintype.card_pos
  have hr : 0 ≤ 1 - c / Fintype.card R := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have h₁ : (1 - c / Fintype.card R) ^ t ≤ Real.exp (-(c / Fintype.card R * t)) := by
    rw [← neg_mul, mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hr (Real.one_sub_le_exp_neg _) t
  have h₂ : Real.log (excess M x / η) ≤ c / Fintype.card R * t := by
    have := mul_le_mul_of_nonneg_left ht (show 0 ≤ c / Fintype.card R by positivity)
    rwa [← mul_assoc, div_mul_div_cancel₀ (by positivity), div_self hc.ne', one_mul] at this
  refine (excess_iterate_le hw hc hc₁ hM hx hT hTM t).trans
    ((mul_le_mul_of_nonneg_right h₁ h₀.le).trans ?_)
  have h₃ : Real.exp (-(c / Fintype.card R * t)) ≤ (excess M x / η)⁻¹ := by
    rw [← Real.exp_log (show 0 < (excess M x / η)⁻¹ by positivity), Real.log_inv]
    exact Real.exp_le_exp.2 (neg_le_neg h₂)
  refine (mul_le_mul_of_nonneg_right h₃ h₀.le).trans_eq ?_
  field_simp

/-- **The users settle down.** The loads converge, and in the limit, all users have enough. -/
theorem exists_tendsto_iterate : ∃ y : R → ℝ, Tendsto (fun t => (step w)^[t] x) atTop (𝓝 y) ∧
    (∀ j, 0 ≤ y j ∧ y j ≤ M j) ∧ ∑ j, y j = T := by
  rcases isEmpty_or_nonempty R with h | h
  · exact ⟨x, by simp [Subsingleton.elim _ x], fun j => h.elim j, hT⟩
  have hn : (1 : ℝ) ≤ Fintype.card R := Nat.one_le_cast.2 Fintype.card_pos
  let r : ℝ := 1 - c / Fintype.card R
  have hr₀ : 0 ≤ r := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hr₁ : r < 1 := sub_lt_self _ (by positivity)
  have hexc := excess_iterate_le hw hc hc₁ hM hx hT hTM
  have hdist (t : ℕ) : dist ((step w)^[t] x) ((step w)^[t + 1] x) ≤ 2 * excess M x * r ^ t := by
    obtain ⟨h₁, h₂⟩ := iterate_nonneg_and_sum hw hc hM hx hT t
    have ht := hexc t
    rw [Function.iterate_succ_apply']
    generalize (step w)^[t] x = z at h₁ h₂ ht ⊢
    have hz := load_le h₁ h₂
    have hW₀ : 0 ≤ ∑ k, w k (z k) :=
      Finset.sum_nonneg fun k _ => leave_nonneg hw hc.le (h₁ k) (hz k)
    have hW : ∑ k, w k (z k) ≤ excess M z := Finset.sum_le_sum fun k _ => leave_le hw (h₁ k) (hz k)
    have hW₁ : (∑ k, w k (z k)) / Fintype.card R ≤ ∑ k, w k (z k) := div_le_self hW₀ hn
    refine (dist_pi_le_iff (by positivity [excess_nonneg (M := M) (x := x)])).2 fun j => ?_
    have hj : w j (z j) ≤ ∑ k, w k (z k) :=
      Finset.single_le_sum (f := fun k => w k (z k))
        (fun k _ => leave_nonneg hw hc.le (h₁ k) (hz k)) (Finset.mem_univ j)
    have hj₀ := leave_nonneg hw hc.le (h₁ j) (hz j) (j := j)
    have hv₀ : 0 ≤ (∑ k, w k (z k)) / Fintype.card R := by positivity
    rw [Real.dist_eq, step, abs_le]
    have : r ^ t * excess M x = excess M x * r ^ t := mul_comm _ _
    change excess M z ≤ r ^ t * _ at ht
    constructor <;> linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr₁ hdist)
  have hyj := tendsto_pi_nhds.1 hy
  refine ⟨y, hy, fun j => ⟨ge_of_tendsto' (hyj j) fun t =>
    (iterate_nonneg_and_sum hw hc hM hx hT t).1 j, ?_⟩, ?_⟩
  · have h₁ : Tendsto (fun t => r ^ t * excess M x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const (excess M x)
    have h₂ : y j - M j ≤ 0 := le_of_tendsto_of_tendsto' ((hyj j).sub_const (M j)) h₁ fun t =>
      ((le_max_right 0 _).trans (Finset.single_le_sum (f := fun j =>
        max 0 ((step w)^[t] x j - M j)) (fun _ _ => le_max_left _ _) (Finset.mem_univ j))).trans
        (hexc t)
    exact sub_nonpos.1 h₂
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => hyj j) ?_
    simp only [(iterate_nonneg_and_sum hw hc hM hx hT _).2, tendsto_const_nhds]

end Iterate

end

end GameTheoryLib.CrowdedPlaces
