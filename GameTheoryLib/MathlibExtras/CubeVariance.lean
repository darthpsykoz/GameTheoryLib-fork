module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.SymmDiff

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small effects of single coordinates on a cube

Let `f` be a function on the subsets of a finite set `N`, that is, on the corners of a cube. Each
corner has the same probability. The effect of the coordinate `i` on `f` is the difference
`cubeDiff i f` between two neighbors.

If the variance of `f` is `v`, then the squares of all effects have at least the mean sum `v`, up to
a constant. The main result improves this if the mean effects are small. Let `b i` be one half of
the mean of `|cubeDiff i f|`, and let `B` be the sum of the numbers `b i ^ 2`. Then the mean sum of
the squares is at least `v * log (v / B)` (`cubeVariance_mul_log_le`).

The proof does not use Fourier analysis. It has two parts.

- The entropy of `f ^ 2` is at most the mean sum of the squares of the effects
  (`mean_sq_mul_log_le`). This is a logarithmic Sobolev inequality.
- Take the averages over the coordinates one after the other. The changes of `f` in these steps
  are orthogonal. Use the first part for each change.

The idea of the second part is due to Falik and Samorodnitsky (2007) and Rossignol (2006).
-/

namespace GameTheoryLib.MathlibExtras

public section

open Finset
open scoped symmDiff

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The mean of a function on the cube. -/
@[expose] noncomputable def cubeMean (g : Finset N → ℝ) : ℝ := (∑ S, g S) / 2 ^ Fintype.card N

omit [Fintype N] in
/-- The difference between the values at a corner and at its neighbor in the direction `i`. -/
@[expose] def cubeDiff (i : N) (g : Finset N → ℝ) (S : Finset N) : ℝ := g S - g (S ∆ {i})

/-- The variance of a function on the cube. -/
@[expose] noncomputable def cubeVariance (g : Finset N → ℝ) : ℝ :=
  cubeMean (fun S => g S ^ 2) - cubeMean g ^ 2

section Mean

variable {g h : Finset N → ℝ}

omit [DecidableEq N] in
private theorem mean_add : cubeMean (fun S => g S + h S) = cubeMean g + cubeMean h := by
  rw [cubeMean, sum_add_distrib, add_div, cubeMean, cubeMean]

omit [DecidableEq N] in
private theorem mean_mul (c : ℝ) : cubeMean (fun S => c * g S) = c * cubeMean g := by
  rw [cubeMean, ← mul_sum, mul_div_assoc, cubeMean]

omit [DecidableEq N] in
private theorem mean_mono (h' : ∀ S, g S ≤ h S) : cubeMean g ≤ cubeMean h :=
  div_le_div_of_nonneg_right (sum_le_sum fun S _ => h' S) (by positivity)

omit [DecidableEq N] in
private theorem mean_const (c : ℝ) : cubeMean (fun _ : Finset N => c) = c := by
  rw [cubeMean, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ c (by positivity)

omit [DecidableEq N] in
private theorem mean_nonneg (h' : ∀ S, 0 ≤ g S) : 0 ≤ cubeMean g :=
  div_nonneg (sum_nonneg fun S _ => h' S) (by positivity)

omit [DecidableEq N] in
private theorem eq_zero_of_mean_eq_zero (h' : ∀ S, 0 ≤ g S) (h₀ : cubeMean g = 0) (S : Finset N) :
    g S = 0 := by
  rw [cubeMean, div_eq_zero_iff, or_iff_left (by positivity)] at h₀
  exact (sum_eq_zero_iff_of_nonneg fun S _ => h' S).1 h₀ S (mem_univ S)

/-- The mean does not change if we replace each corner by its neighbor. -/
theorem cubeMean_symmDiff (g : Finset N → ℝ) (i : N) :
    cubeMean (fun S => g (S ∆ {i})) = cubeMean g := by
  rw [cubeMean, cubeMean]
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm (fun S : Finset N => S ∆ {i})
    fun S => symmDiff_symmDiff_cancel_right _ _) g

/-- One can take the average over the two neighbors first. -/
private theorem mean_pair (g : Finset N → ℝ) (i : N) :
    cubeMean (fun S => (g S + g (S ∆ {i})) / 2) = cubeMean g := by
  have h₁ : (fun S => (g S + g (S ∆ {i})) / 2) = fun S => 2⁻¹ * (g S + g (S ∆ {i})) := by
    funext S
    ring
  rw [h₁, mean_mul, mean_add, cubeMean_symmDiff]
  ring

end Mean

omit [Fintype N] in
private theorem flip_comm (S : Finset N) (i j : N) : S ∆ {i} ∆ {j} = S ∆ {j} ∆ {i} :=
  symmDiff_right_comm _ _ _

omit [Fintype N] in
private theorem flip_flip (S : Finset N) (i : N) : S ∆ {i} ∆ {i} = S :=
  symmDiff_symmDiff_cancel_right _ _

/-- A function that does not change in any direction is constant. -/
private theorem eq_of_forall_flip {g : Finset N → ℝ} (h : ∀ i S, g (S ∆ {i}) = g S)
    (S : Finset N) : g S = cubeMean g := by
  have key (S : Finset N) : g S = g ∅ := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert i S hi ih =>
      have h₁ : insert i S = S ∆ {i} := by
        ext k
        by_cases hk : k = i
        · simp [hk, hi, mem_symmDiff]
        · simp [hk, mem_symmDiff]
      rw [h₁, h, ih]
  have h₁ : g = fun _ => g ∅ := funext key
  rw [key S]
  conv_rhs => rw [h₁]
  rw [mean_const]

/-! ### The logarithmic Sobolev inequality -/

/-- The inequality for two points. -/
private theorem two_points {a b : ℝ} : (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 ≤
    (a ^ 2 + b ^ 2) / 2 * Real.log ((a ^ 2 + b ^ 2) / 2) + (a - b) ^ 2 := by
  set m := (a ^ 2 + b ^ 2) / 2 with hm
  rcases (show 0 ≤ m by positivity).eq_or_lt with h | hpos
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [← h, ha, hb]
  have key (x : ℝ) : x ^ 2 * Real.log (x ^ 2) ≤ x ^ 2 * Real.log m + x ^ 2 * (x ^ 2 / m - 1) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : 0 < x ^ 2 := by positivity
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hx' hpos)
    rw [Real.log_div hx'.ne' hpos.ne'] at h₁
    nlinarith
  have h₁ : a ^ 2 * (a ^ 2 / m - 1) + b ^ 2 * (b ^ 2 / m - 1) ≤ 2 * (a - b) ^ 2 := by
    have h₂ : a ^ 2 * (a ^ 2 / m - 1) + b ^ 2 * (b ^ 2 / m - 1) =
        (a ^ 2 - b ^ 2) ^ 2 / (a ^ 2 + b ^ 2) := by
      have h₃ : a ^ 2 + b ^ 2 ≠ 0 := by linarith
      rw [hm]
      field_simp
      ring
    rw [h₂, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (a - b))]
  have h₂ := key a
  have h₃ := key b
  have h₄ : a ^ 2 * Real.log m + b ^ 2 * Real.log m = 2 * (m * Real.log m) := by
    rw [hm]
    ring
  linarith

/-- The triangle inequality for the root of the mean of two squares. -/
private theorem sqrt_sub_sq_le (a b c d : ℝ) :
    (√((a ^ 2 + b ^ 2) / 2) - √((c ^ 2 + d ^ 2) / 2)) ^ 2 ≤ ((a - c) ^ 2 + (b - d) ^ 2) / 2 := by
  have h₁ := Real.sq_sqrt (show 0 ≤ (a ^ 2 + b ^ 2) / 2 by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ (c ^ 2 + d ^ 2) / 2 by positivity)
  have h₃ : (a * c + b * d) / 2 ≤ √((a ^ 2 + b ^ 2) / 2) * √((c ^ 2 + d ^ 2) / 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (a * d - b * c)]
  nlinarith

/-- **A logarithmic Sobolev inequality for the cube.** The entropy of `g ^ 2` is at most the mean
sum of the squares of all differences between neighbors. The constant is not the best one. -/
theorem mean_sq_mul_log_le (g : Finset N → ℝ) :
    cubeMean (fun S => g S ^ 2 * Real.log (g S ^ 2)) ≤
      cubeMean (fun S => g S ^ 2) * Real.log (cubeMean fun S => g S ^ 2) +
        ∑ i, cubeMean fun S => cubeDiff i g S ^ 2 := by
  -- Replace `g ^ 2` by its averages over more and more coordinates.
  have key (V : Finset N) : ∃ h : Finset N → ℝ, (∀ i ∈ V, ∀ S, h (S ∆ {i}) = h S) ∧
      cubeMean (fun S => h S ^ 2) = cubeMean (fun S => g S ^ 2) ∧
      (∀ i, cubeMean (fun S => cubeDiff i h S ^ 2) ≤ cubeMean fun S => cubeDiff i g S ^ 2) ∧
      cubeMean (fun S => g S ^ 2 * Real.log (g S ^ 2)) ≤
        cubeMean (fun S => h S ^ 2 * Real.log (h S ^ 2)) +
          ∑ i ∈ V, cubeMean fun S => cubeDiff i g S ^ 2 := by
    induction V using Finset.induction_on with
    | empty => exact ⟨g, by simp, rfl, fun _ => le_rfl, by simp⟩
    | insert j V hj ih =>
      obtain ⟨h, hinv, hmean, hdiff, hlog⟩ := ih
      let k : Finset N → ℝ := fun S => √((h S ^ 2 + h (S ∆ {j}) ^ 2) / 2)
      have hk (S : Finset N) : k S ^ 2 = (h S ^ 2 + h (S ∆ {j}) ^ 2) / 2 :=
        Real.sq_sqrt (by positivity)
      refine ⟨k, fun i hi S => ?_, ?_, fun i => ?_, ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · simp only [k, flip_flip, add_comm]
        · simp only [k, flip_comm S i j, hinv i hi]
      · rw [← hmean, ← mean_pair (fun S => h S ^ 2) j]
        exact congrArg cubeMean (funext hk)
      · refine le_trans ?_ (hdiff i)
        rw [← mean_pair (fun S => cubeDiff i h S ^ 2) j]
        refine mean_mono fun S => ?_
        simp only [cubeDiff, k, flip_comm S i j]
        exact sqrt_sub_sq_le _ _ _ _
      · rw [sum_insert hj]
        have h₁ : cubeMean (fun S => h S ^ 2 * Real.log (h S ^ 2)) ≤
            cubeMean (fun S => k S ^ 2 * Real.log (k S ^ 2)) +
              cubeMean fun S => cubeDiff j h S ^ 2 := by
          rw [← mean_pair _ j, ← mean_add]
          refine mean_mono fun S => ?_
          rw [hk]
          exact two_points
        linarith [hdiff j]
  obtain ⟨h, hinv, hmean, -, hlog⟩ := key univ
  have h₁ (S : Finset N) : h S ^ 2 = cubeMean fun S => g S ^ 2 := by
    rw [← hmean]
    exact eq_of_forall_flip (g := fun S => h S ^ 2)
      (fun i S => by simp only [hinv i (mem_univ i)]) S
  simp only [h₁, mean_const] at hlog
  exact hlog

/-- If a function has a small mean but not a small mean square, then it changes a lot. -/
private theorem mul_log_le_of_mean_abs_le {g : Finset N → ℝ} {a b c : ℝ}
    (ha : a = cubeMean fun S => g S ^ 2) (hb : cubeMean (fun S => |g S|) ≤ b) (hc : 0 < c) :
    a * Real.log c ≤ (∑ i, cubeMean fun S => cubeDiff i g S ^ 2) + c * b ^ 2 - a := by
  have ha₀ : 0 ≤ a := ha ▸ mean_nonneg fun S => sq_nonneg _
  have hb₀ : 0 ≤ cubeMean fun S => |g S| := mean_nonneg fun S => abs_nonneg _
  have henergy : 0 ≤ ∑ i, cubeMean fun S => cubeDiff i g S ^ 2 :=
    sum_nonneg fun i _ => mean_nonneg fun S => sq_nonneg _
  rcases ha₀.eq_or_lt with h | hpos
  · rw [← h]
    have : 0 ≤ c * b ^ 2 := by positivity
    linarith
  set b' := cubeMean fun S => |g S|
  have hb' : 0 < b' := by
    refine hb₀.lt_of_ne fun h => hpos.ne ?_
    have h₁ := eq_zero_of_mean_eq_zero (fun S => abs_nonneg (g S)) h.symm
    have h₂ : (fun S => g S ^ 2) = fun _ => 0 := funext fun S => by
      rw [abs_eq_zero.1 (h₁ S), sq, zero_mul]
    rw [ha, h₂, mean_const]
  -- The entropy is large if the mean is small.
  have hent : a * Real.log (a ^ 2 / b' ^ 2) ≤ cubeMean fun S => g S ^ 2 * Real.log (g S ^ 2) := by
    have h₁ (S : Finset N) : Real.log (a ^ 2 / b' ^ 2) * g S ^ 2 + 2 * g S ^ 2 ≤
        g S ^ 2 * Real.log (g S ^ 2) + 2 * (a / b') * |g S| := by
      rcases eq_or_ne (g S) 0 with h | h
      · simp [h]
      have hg : 0 < |g S| := abs_pos.2 h
      have h₂ := Real.log_le_sub_one_of_pos (show 0 < a / (b' * |g S|) by positivity)
      have h₃ : Real.log (a ^ 2 / b' ^ 2) = 2 * Real.log (a / (b' * |g S|)) +
          Real.log (g S ^ 2) := by
        rw [← sq_abs (g S), ← div_pow, Real.log_pow, Real.log_pow, Real.log_div hpos.ne'
          hb'.ne', Real.log_div hpos.ne' (by positivity), Real.log_mul hb'.ne' hg.ne']
        push_cast
        ring
      have h₄ : g S ^ 2 * (a / (b' * |g S|)) = a / b' * |g S| := by
        rw [← sq_abs (g S)]
        field_simp
      have h₅ : 0 < g S ^ 2 := by positivity
      rw [h₃]
      nlinarith [mul_le_mul_of_nonneg_left h₂ h₅.le]
    have h₂ := mean_mono h₁
    rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul, ← ha] at h₂
    have h₃ : 2 * (a / b') * b' = 2 * a := by field_simp
    linarith
  have h₁ := hent.trans (mean_sq_mul_log_le g)
  rw [← ha] at h₁
  have h₂ : Real.log (a ^ 2 / b' ^ 2) = Real.log a + Real.log (a / b' ^ 2) := by
    rw [← Real.log_mul hpos.ne' (by positivity)]
    congr 1
    ring
  have h₃ := Real.log_le_sub_one_of_pos (show 0 < c / (a / b' ^ 2) by positivity)
  rw [Real.log_div hc.ne' (by positivity)] at h₃
  have h₄ : a * (c / (a / b' ^ 2)) = c * b' ^ 2 := by field_simp
  have h₅ : c * b' ^ 2 ≤ c * b ^ 2 := by gcongr
  rw [h₂] at h₁
  nlinarith [mul_le_mul_of_nonneg_left h₃ hpos.le]

/-! ### Orthogonal changes -/

/-- The mean square of a function has a part for the average over one direction and a part for the
rest. -/
private theorem mean_sq_eq (g : Finset N → ℝ) (j : N) : cubeMean (fun S => g S ^ 2) =
    cubeMean (fun S => ((g S + g (S ∆ {j})) / 2) ^ 2) +
      cubeMean fun S => ((g S - g (S ∆ {j})) / 2) ^ 2 := by
  rw [← mean_add, ← mean_pair (fun S => g S ^ 2) j]
  exact congrArg cubeMean (funext fun S => by ring)

/-- **Small effects need many coordinates.** Let `v` be the variance of `f`, and let `b i` be one
half of the mean of `|cubeDiff i f|`. Then the mean sum of the squares of all differences between
neighbors is at least `v * log (v / ∑ i, b i ^ 2)`. -/
theorem cubeVariance_mul_log_le (f : Finset N → ℝ) :
    cubeVariance f * Real.log (cubeVariance f / ∑ i, (cubeMean (fun S => |cubeDiff i f S|) / 2) ^ 2)
      ≤ ∑ i, cubeMean fun S => cubeDiff i f S ^ 2 := by
  -- Average over the coordinates one after the other.
  have key (V : Finset N) : ∃ (g : Finset N → ℝ) (d : N → Finset N → ℝ),
      (∀ i ∈ V, ∀ S, g (S ∆ {i}) = g S) ∧ cubeMean g = cubeMean f ∧
      (∀ i, cubeMean (fun S => |cubeDiff i g S|) ≤ cubeMean fun S => |cubeDiff i f S|) ∧
      (∀ i ∈ V, cubeMean (fun S => |d i S|) ≤ cubeMean (fun S => |cubeDiff i f S|) / 2) ∧
      cubeMean (fun S => f S ^ 2) = cubeMean (fun S => g S ^ 2) +
        ∑ j ∈ V, cubeMean (fun S => d j S ^ 2) ∧
      ∀ i, cubeMean (fun S => cubeDiff i f S ^ 2) = cubeMean (fun S => cubeDiff i g S ^ 2) +
        ∑ j ∈ V, cubeMean fun S => cubeDiff i (d j) S ^ 2 := by
    induction V using Finset.induction_on with
    | empty => exact ⟨f, fun _ => 0, by simp, rfl, fun _ => le_rfl, by simp, by simp, by simp⟩
    | insert j V hj ih =>
      obtain ⟨g, d, hinv, hmean, habs, hd, hsq, hdiff⟩ := ih
      have hdV (i : N) (hi : i ∈ V) :
          Function.update d j (fun S => cubeDiff j g S / 2) i = d i :=
        Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
      refine ⟨fun S => (g S + g (S ∆ {j})) / 2,
        Function.update d j fun S => cubeDiff j g S / 2, fun i hi S => ?_, ?_, fun i => ?_,
        fun i hi => ?_, ?_, fun i => ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · simp only [flip_flip, add_comm]
        · simp only [flip_comm S i j, hinv i hi]
      · rw [mean_pair, hmean]
      · refine le_trans ?_ (habs i)
        rw [← mean_pair (fun S => |cubeDiff i g S|) j]
        refine mean_mono fun S => ?_
        simp only [cubeDiff, flip_comm S i j]
        have h₁ := abs_add_le (g S - g (S ∆ {i})) (g (S ∆ {j}) - g (S ∆ {j} ∆ {i}))
        rw [show (g S + g (S ∆ {j})) / 2 - (g (S ∆ {i}) + g (S ∆ {j} ∆ {i})) / 2 =
          ((g S - g (S ∆ {i})) + (g (S ∆ {j}) - g (S ∆ {j} ∆ {i}))) / 2 by ring, abs_div, abs_two]
        gcongr
      · rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]
          have h₁ : (fun S => |cubeDiff i g S / 2|) = fun S => 2⁻¹ * |cubeDiff i g S| := by
            funext S
            rw [abs_div, abs_two]
            ring
          rw [h₁, mean_mul]
          linarith [habs i]
        · rw [Function.update_of_ne hij]
          exact hd i ((mem_insert.1 hi).resolve_left hij)
      · rw [sum_insert hj, Function.update_self, sum_congr rfl fun i hi => by rw [hdV i hi], hsq,
          mean_sq_eq g j]
        simp only [cubeDiff]
        ring
      · rw [sum_insert hj, Function.update_self, sum_congr rfl fun k hk => by rw [hdV k hk],
          hdiff i, mean_sq_eq (cubeDiff i g) j]
        have h₁ : (fun S => ((cubeDiff i g S + cubeDiff i g (S ∆ {j})) / 2) ^ 2) =
            fun S => cubeDiff i (fun S => (g S + g (S ∆ {j})) / 2) S ^ 2 := by
          funext S
          simp only [cubeDiff, flip_comm S i j]
          ring
        have h₂ : (fun S => ((cubeDiff i g S - cubeDiff i g (S ∆ {j})) / 2) ^ 2) =
            fun S => cubeDiff i (fun S => cubeDiff j g S / 2) S ^ 2 := by
          funext S
          simp only [cubeDiff, flip_comm S i j]
          ring
        rw [h₁, h₂]
        ring
  obtain ⟨g, d, hinv, hmean, -, hd, hsq, hdiff⟩ := key univ
  have hg (S : Finset N) : g S = cubeMean f :=
    hmean ▸ eq_of_forall_flip (fun i S => hinv i (mem_univ i) S) S
  have hvar : cubeVariance f = ∑ j, cubeMean fun S => d j S ^ 2 := by
    rw [cubeVariance, hsq]
    simp only [hg, mean_const]
    ring
  have henergy : ∑ i, cubeMean (fun S => cubeDiff i f S ^ 2) =
      ∑ j, ∑ i, cubeMean fun S => cubeDiff i (d j) S ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [hdiff i]
    simp [cubeDiff, hg, mean_const]
  set v := cubeVariance f
  set B := ∑ i, (cubeMean (fun S => |cubeDiff i f S|) / 2) ^ 2
  have hv : 0 ≤ v := hvar ▸ sum_nonneg fun j _ => mean_nonneg fun S => sq_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun i _ => sq_nonneg _
  have hnonneg : 0 ≤ ∑ i, cubeMean fun S => cubeDiff i f S ^ 2 :=
    sum_nonneg fun i _ => mean_nonneg fun S => sq_nonneg _
  rcases hv.eq_or_lt with h | hv
  · simpa [← h] using hnonneg
  rcases hB.eq_or_lt with h | hB
  · simpa [← h] using hnonneg
  -- Use the inequality for each change, and add.
  have h₁ := sum_le_sum fun j (_ : j ∈ (univ : Finset N)) =>
    mul_log_le_of_mean_abs_le (g := d j) rfl (hd j (mem_univ j)) (div_pos hv hB)
  rw [← sum_mul, ← hvar, sum_sub_distrib, sum_add_distrib, ← henergy, ← mul_sum, ← hvar,
    div_mul_cancel₀ v hB.ne'] at h₁
  linarith

end

end GameTheoryLib.MathlibExtras
