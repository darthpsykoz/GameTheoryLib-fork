module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Increasing affine functions with bounds

The function `clampedAffine c d w m` is `w + m * x`, cut off below at `c` and above at `d`. We find
all its fixed points for `0 ≤ m`. There are one, two, three or infinitely many of them. The iterates
from every start converge to a fixed point.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Function Set Topology

variable {c d w m : ℝ}

/-- The function `w + m * x`, cut off below at `c` and above at `d`. -/
@[expose]
def clampedAffine (c d w m x : ℝ) : ℝ :=
  max c (min d (w + m * x))

/-- A cut-off affine function is monotone. -/
theorem monotone_clampedAffine (hm : 0 ≤ m) : Monotone (clampedAffine c d w m) := fun _ _ h =>
  max_le_max_left c (min_le_min_left d (by gcongr))

/-- A cut-off affine function is continuous. -/
theorem continuous_clampedAffine : Continuous (clampedAffine c d w m) := by
  unfold clampedAffine
  fun_prop

/-- The values are between the two bounds. -/
theorem clampedAffine_mem_Icc (hcd : c ≤ d) (x : ℝ) : clampedAffine c d w m x ∈ Icc c d :=
  ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩

/-- A fixed point is the lower bound, the upper bound, or a fixed point of the affine function. -/
theorem isFixedPt_clampedAffine_iff (hcd : c ≤ d) {x : ℝ} :
    IsFixedPt (clampedAffine c d w m) x ↔
      x = c ∧ w + m * c ≤ c ∨ x = d ∧ d ≤ w + m * d ∨ x ∈ Icc c d ∧ w + m * x = x := by
  simp only [IsFixedPt, clampedAffine, mem_Icc]
  constructor
  · intro h
    rcases le_total (w + m * x) c with h₁ | h₁
    · rw [min_eq_right (h₁.trans hcd), max_eq_left h₁] at h
      subst h
      exact .inl ⟨rfl, h₁⟩
    rcases le_total d (w + m * x) with h₂ | h₂
    · rw [min_eq_left h₂, max_eq_right hcd] at h
      subst h
      exact .inr (.inl ⟨rfl, h₂⟩)
    · rw [min_eq_right h₂, max_eq_right h₁] at h
      exact .inr (.inr ⟨h ▸ ⟨h₁, h₂⟩, h⟩)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨⟨h₁, h₂⟩, h⟩)
    · rw [min_eq_right (h.trans hcd), max_eq_left h]
    · rw [min_eq_left h, max_eq_right hcd]
    · rw [h, min_eq_right h₂, max_eq_right h₁]

/-- **The iterates from every start converge to a fixed point.** They are monotone from the second
one on. -/
theorem exists_tendsto_iterate_clampedAffine (hcd : c ≤ d) (hm : 0 ≤ m) (x : ℝ) :
    ∃ y, IsFixedPt (clampedAffine c d w m) y ∧
      Tendsto (fun n => (clampedAffine c d w m)^[n] x) atTop (𝓝 y) := by
  set f := clampedAffine c d w m
  have hf : Monotone f := monotone_clampedAffine hm
  have hmem (n : ℕ) : f^[n] (f x) ∈ Icc c d := by
    rw [← iterate_succ_apply, iterate_succ_apply']
    exact clampedAffine_mem_Icc hcd _
  suffices h : ∃ y, Tendsto (fun n => f^[n] (f x)) atTop (𝓝 y) by
    obtain ⟨y, hy⟩ := h
    have hy' : Tendsto (fun n => f^[n] x) atTop (𝓝 y) := (tendsto_add_atTop_iff_nat 1).1 hy
    exact ⟨y, isFixedPt_of_tendsto_iterate hy' continuous_clampedAffine.continuousAt, hy'⟩
  rcases le_total (f x) (f (f x)) with h | h
  · exact ⟨_, tendsto_atTop_ciSup (hf.monotone_iterate_of_le_map h)
      ⟨d, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩⟩
  · exact ⟨_, tendsto_atTop_ciInf (hf.antitone_iterate_of_map_le h)
      ⟨c, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩⟩

/-- For a slope below one there is only one fixed point. -/
theorem fixedPoints_clampedAffine_subsingleton (hcd : c ≤ d) (hm : m < 1) :
    (fixedPoints (clampedAffine c d w m)).Subsingleton := by
  intro x hx y hy
  rw [mem_fixedPoints, isFixedPt_clampedAffine_iff hcd] at hx hy
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨⟨hx, hx₁⟩, hx'⟩ <;>
    rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨⟨hy, hy₁⟩, hy'⟩ <;>
    nlinarith

/-- If the affine function is the identity, then the fixed points form an interval. -/
theorem fixedPoints_clampedAffine_zero_one (hcd : c ≤ d) :
    fixedPoints (clampedAffine c d 0 1) = Icc c d := by
  ext x
  rw [mem_fixedPoints, isFixedPt_clampedAffine_iff hcd]
  refine ⟨?_, fun hx => .inr (.inr ⟨hx, by ring⟩)⟩
  rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hx, -⟩)
  exacts [⟨le_rfl, hcd⟩, ⟨hcd, le_rfl⟩, hx]

/-- For a slope above one, the affine function has the fixed point `z`. If `z` is between the
bounds, then the fixed points are `z` and the two bounds. -/
theorem fixedPoints_clampedAffine_of_one_lt (hm : 1 < m) {z : ℝ} (hz : z ∈ Icc c d)
    (hw : w + m * z = z) : fixedPoints (clampedAffine c d w m) = {c, z, d} := by
  ext x
  rw [mem_fixedPoints, isFixedPt_clampedAffine_iff (hz.1.trans hz.2)]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, hx⟩)
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · refine .inr (.inl ?_)
      have : (m - 1) * (x - z) = 0 := by linear_combination hx - hw
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_pos.2 hm).ne')
  · rintro (rfl | rfl | rfl)
    · exact .inl ⟨rfl, by nlinarith [hz.1]⟩
    · exact .inr (.inr ⟨hz, hw⟩)
    · exact .inr (.inl ⟨rfl, by nlinarith [hz.2]⟩)

/-- For a slope above one, if the fixed point `z` of the affine function is not between the bounds,
then there is only one fixed point. -/
theorem fixedPoints_clampedAffine_of_notMem (hcd : c ≤ d) (hm : 1 < m) {z : ℝ} (hz : z ∉ Icc c d)
    (hw : w + m * z = z) :
    fixedPoints (clampedAffine c d w m) = {if z < c then d else c} := by
  have key {x : ℝ} (hx : w + m * x = x) : x = z := by
    have : (m - 1) * (x - z) = 0 := by linear_combination hx - hw
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_pos.2 hm).ne')
  ext x
  rw [mem_fixedPoints, isFixedPt_clampedAffine_iff hcd, mem_singleton_iff]
  split_ifs with h
  · constructor
    · rintro (⟨-, hx⟩ | ⟨hx, -⟩ | ⟨hx, hx'⟩)
      · nlinarith
      · exact hx
      · exact absurd (key hx' ▸ hx) hz
    · exact fun hx => .inr (.inl ⟨hx, by nlinarith⟩)
  · have h' : d < z := by
      by_contra! h'
      exact hz ⟨not_lt.1 h, h'⟩
    constructor
    · rintro (⟨hx, -⟩ | ⟨-, hx⟩ | ⟨hx, hx'⟩)
      · exact hx
      · nlinarith
      · exact absurd (key hx' ▸ hx) hz
    · exact fun hx => .inl ⟨hx, by nlinarith⟩

/-- **The number of fixed points.** There are one, two, three or infinitely many fixed points. -/
theorem fixedPoints_clampedAffine_infinite_or (hcd : c ≤ d) (hm : 0 ≤ m) :
    (fixedPoints (clampedAffine c d w m)).Infinite ∨
      (fixedPoints (clampedAffine c d w m)).ncard ∈ ({1, 2, 3} : Set ℕ) := by
  obtain ⟨y, hy, -⟩ := exists_tendsto_iterate_clampedAffine (w := w) hcd hm c
  by_cases h : m = 1 ∧ w = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [fixedPoints_clampedAffine_zero_one hcd]
    rcases hcd.eq_or_lt with rfl | hcd'
    · exact .inr (by simp)
    · exact .inl (Icc_infinite hcd')
  -- Otherwise the affine function has at most one fixed point.
  right
  have hsub : fixedPoints (clampedAffine c d w m) ⊆ {c, w / (1 - m), d} := by
    intro x hx
    rw [mem_fixedPoints, isFixedPt_clampedAffine_iff hcd] at hx
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, hx⟩
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · refine .inr (.inl ?_)
      have hm' : 1 - m ≠ 0 := fun h₀ => by
        obtain rfl : m = 1 := by linarith
        exact h ⟨rfl, by linarith⟩
      rw [eq_div_iff hm']
      linear_combination -hx
  have hfin := (toFinite ({c, w / (1 - m), d} : Set ℝ)).subset hsub
  have h₁ := (ncard_pos hfin).2 ⟨y, hy⟩
  have h₂ := (ncard_le_ncard hsub).trans (ncard_insert_le _ _)
  have h₃ := ncard_insert_le (w / (1 - m)) {d}
  rw [ncard_singleton] at h₃
  simp only [mem_insert_iff, mem_singleton_iff]
  omega

end

end GameTheoryLib.MathlibExtras
