module

public import GameTheoryLib.NormalForm.ZeroSum.CommonPoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A relay between three roads

Three straight roads are the sides of a triangle with the corners `(0, 0)`, `(4, 0)` and `(0, 3)`. A
relay serves users on the roads, and its distance to the farthest road should be small. Each two
roads meet, but the three roads have no common point. The best place is `(1, 1)`, the center of the
circle that touches all three roads. The distance to each road is `1` there.

The proof uses the optimal random choice of a road, with probabilities in the ratio of the lengths
`4`, `3` and `5`. The union of the roads is not convex. Otherwise Berge's theorem would give a
common point.
-/

namespace GameTheoryLib.Examples.ThreeRoads

public section

open Metric

/-- A place in the plane. -/
abbrev Place := EuclideanSpace ℝ (Fin 2)

/-- The three roads. They have the lengths `4`, `3` and `5`. -/
@[expose]
noncomputable def road : Fin 3 → Set Place
  | 0 => segment ℝ !₂[0, 0] !₂[4, 0]
  | 1 => segment ℝ !₂[0, 0] !₂[0, 3]
  | 2 => segment ℝ !₂[4, 0] !₂[0, 3]

/-- The place of the relay. -/
@[expose]
noncomputable def relay : Place := !₂[1, 1]

/-- The distance is at least the difference in each direction. -/
private theorem le_dist {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (y s : Place) :
    a * (y 0 - s 0) + b * (y 1 - s 1) ≤ dist y s := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a * (y 1 - s 1) - b * (y 0 - s 0))]

private theorem isCompact_segment (x y : Place) : IsCompact (segment ℝ x y) := by
  rw [← convexHull_pair]
  exact (Set.toFinite _).isCompact_convexHull ℝ

private theorem road_nonempty (i : Fin 3) : (road i).Nonempty := by
  fin_cases i <;> exact ⟨_, left_mem_segment ℝ _ _⟩

/-- The distance to the first road is at least the height. -/
private theorem le_infDist_zero (y : Place) : y 1 ≤ infDist y (road 0) := by
  refine (le_infDist (road_nonempty 0)).2 fun s hs => ?_
  obtain ⟨a, b, -, -, -, rfl⟩ := hs
  refine le_trans ?_ (le_dist (a := 0) (b := 1) (by norm_num) y _)
  simp

private theorem le_infDist_one (y : Place) : y 0 ≤ infDist y (road 1) := by
  refine (le_infDist (road_nonempty 1)).2 fun s hs => ?_
  obtain ⟨a, b, -, -, -, rfl⟩ := hs
  refine le_trans ?_ (le_dist (a := 1) (b := 0) (by norm_num) y _)
  simp

private theorem le_infDist_two (y : Place) :
    (12 - 3 * y 0 - 4 * y 1) / 5 ≤ infDist y (road 2) := by
  refine (le_infDist (road_nonempty 2)).2 fun s hs => ?_
  obtain ⟨a, b, -, -, hab, rfl⟩ := hs
  refine le_trans ?_ (le_dist (a := -3 / 5) (b := -4 / 5) (by norm_num) y _)
  simp
  linarith

/-- **The best weights of the roads.** For each place, the average distance to the roads with the
weights `4`, `3` and `5` is at least `1`. -/
theorem le_weighted_infDist (y : Place) :
    12 ≤ 4 * infDist y (road 0) + 3 * infDist y (road 1) + 5 * infDist y (road 2) := by
  linarith [le_infDist_zero y, le_infDist_one y, le_infDist_two y]

/-- **The relay has the distance `1` to all roads.** -/
theorem infDist_relay (i : Fin 3) : infDist relay (road i) = 1 := by
  have hle (s : Place) (hs : s ∈ road i) (h : dist relay s = 1) : infDist relay (road i) ≤ 1 :=
    h ▸ infDist_le_dist_of_mem hs
  have hd (a b : ℝ) (h : (1 - a) ^ 2 + (1 - b) ^ 2 = 1) : dist relay !₂[a, b] = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    simp [relay, h]
  fin_cases i
  · refine (hle !₂[1, 0] ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
      (hd _ _ (by norm_num))).antisymm (by simpa [relay] using le_infDist_zero relay)
    ext j
    fin_cases j <;> norm_num
  · refine (hle !₂[0, 1] ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
      (hd _ _ (by norm_num))).antisymm (by simpa [relay] using le_infDist_one relay)
    ext j
    fin_cases j <;> norm_num
  · refine (hle !₂[8 / 5, 9 / 5] ⟨2 / 5, 3 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
      (hd _ _ (by norm_num))).antisymm ((le_infDist_two relay).trans' (by norm_num [relay]))
    ext j
    fin_cases j <;> norm_num

/-- **No place is better.** Each place has at least the distance `1` to some road. -/
theorem exists_le_infDist (y : Place) : ∃ i, 1 ≤ infDist y (road i) := by
  by_contra! h
  linarith [le_weighted_infDist y, h 0, h 1, h 2]

/-- Without any one of the roads, the other two have a common point. -/
theorem nonempty_iInter_ne (i : Fin 3) : (⋂ j, ⋂ (_ : j ≠ i), road j).Nonempty := by
  fin_cases i
  · refine ⟨!₂[0, 3], Set.mem_iInter₂.2 fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact right_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  · refine ⟨!₂[4, 0], Set.mem_iInter₂.2 fun j hj => ?_⟩
    fin_cases j
    · exact right_mem_segment ℝ _ _
    · exact absurd rfl hj
    · exact left_mem_segment ℝ _ _
  · refine ⟨!₂[0, 0], Set.mem_iInter₂.2 fun j hj => ?_⟩
    fin_cases j
    · exact left_mem_segment ℝ _ _
    · exact left_mem_segment ℝ _ _
    · exact absurd rfl hj

/-- The three roads have no common point. -/
theorem iInter_road : ⋂ i, road i = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨i, hi⟩ := exists_le_infDist y
  rw [infDist_zero_of_mem (Set.mem_iInter.1 hy i)] at hi
  exact absurd hi (by norm_num)

/-- **Berge's theorem needs a convex union.** The union of the roads is not convex. -/
theorem not_convex_iUnion_road : ¬ Convex ℝ (⋃ i, road i) := fun h => by
  have hS (i : Fin 3) : IsCompact (road i) := by
    fin_cases i <;> exact isCompact_segment _ _
  have hC (i : Fin 3) : Convex ℝ (road i) := by
    fin_cases i <;> exact convex_segment _ _
  exact (nonempty_iInter_of_convex_iUnion hS hC nonempty_iInter_ne h).ne_empty iInter_road

end

end GameTheoryLib.Examples.ThreeRoads
