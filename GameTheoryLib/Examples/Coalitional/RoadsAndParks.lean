module

public import GameTheoryLib.Coalitional.IssueByIssue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Roads and parks

Three members of a council decide by majority, and they look ahead.

**Three roads.** Each member wants a road in the own district, with the benefit `4`. The roads cost
`3`, `6` and `9`, and all members share the costs. With votes on amendments, the two cheapest roads
win (`winner_amendments`). The third member loses more than the two others gain together
(`gains_lt_zero`). With votes road by road, no road is built (`winner_roadByRoad`).

**Two parks.** The council decides about the sizes of two parks. The ideal sizes are `(0, 10)`,
`(5, 0)` and `(10, 5)`, and each member dislikes the squared distance from the ideal. The medians
are `(5, 5)`. Votes on one park after the other cannot change these sizes (`winner_parkByPark`). But
a majority prefers the package `(3, 4)` (`package_defeats`).

Reference: Banks, *Strategic aspects of political systems*, in: *Handbook of Game Theory* 3 (2002),
ch. 59, §§3–4, for the models. The numbers are our own.
-/

namespace GameTheoryLib.Examples.RoadsAndParks

public section

open CoalitionalGame

/-! ### Three roads -/

/-- The benefits and the costs of the three roads. -/
@[expose] def roads : Projects 1 where
  benefit _ := 4
  cost := ![3, 6, 9]
  cost_pos i := by fin_cases i <;> norm_num
  strictMono_cost := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num

/-- With the two cheapest roads, two members gain `1`, and the third member loses `3`. -/
theorem utility_cheapest :
    roads.utility 0 (Projects.cheapest 1) = 1 ∧ roads.utility 1 (Projects.cheapest 1) = 1 ∧
      roads.utility 2 (Projects.cheapest 1) = -3 := by
  have h : roads.share (Projects.cheapest 1) = 3 := by
    simp [Projects.share, Projects.cheapest, roads, Fin.sum_univ_succ]
    norm_num
  refine ⟨?_, ?_, ?_⟩ <;> rw [Projects.utility, h] <;> simp [Projects.cheapest, roads] <;> norm_num

/-- With votes on amendments, the two cheapest roads win, for each order of the other options. -/
theorem winner_amendments {x : Fin 3 → Bool} {l : List (Fin 3 → Bool)}
    (hx : Projects.nothing 1 ∉ x :: l) (hl : Projects.cheapest 1 ∈ x :: l) :
    (Agenda.amendments x (l ++ [Projects.nothing 1])).winner roads.Defeats =
      Projects.cheapest 1 := by
  refine Projects.winner_amendments (fun i hi => ?_) hx hl
  obtain ⟨h₀, h₁, -⟩ := utility_cheapest
  fin_cases i
  · exact h₀ ▸ one_pos
  · exact h₁ ▸ one_pos
  · simp [Projects.cheapest] at hi

/-- All members together lose with the two cheapest roads. -/
theorem gains_lt_zero : ∑ i, roads.utility i (Projects.cheapest 1) < 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := utility_cheapest
  have h := Fin.sum_univ_three fun i : Fin 3 => roads.utility i (Projects.cheapest 1)
  refine h.trans_lt ?_
  rw [h₀, h₁, h₂]
  norm_num

/-- With votes road by road, no road is built, for each order of the roads. -/
theorem winner_roadByRoad {l : List (Fin 3)} (hl : l.Nodup) :
    (Agenda.issueByIssue (fun _ => true) l (Projects.nothing 1)).winner roads.Defeats =
      Projects.nothing 1 :=
  Projects.winner_issueByIssue one_pos hl

/-! ### Two parks -/

/-- The ideal sizes of the two parks for each member. -/
@[expose] def ideal : Fin 3 → Fin 2 → ℝ := ![![0, 10], ![5, 0], ![10, 5]]

/-- A member dislikes the squared distance from the ideal sizes. -/
@[expose] def value (i : Fin 3) (x : Fin 2 → ℝ) : ℝ :=
  -((x 0 - ideal i 0) ^ 2 + (x 1 - ideal i 1) ^ 2)

/-- An outcome defeats another one if two members like it better. -/
@[expose] def Beats : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop :=
  (majorityGame 2 two_pos fun _ : Fin 3 => 1).Defeats value

private theorem isSinglePeaked_sq (c d : ℝ) : IsSinglePeaked (fun v => -((v - c) ^ 2 + d)) c :=
  ⟨fun {a b} h h' => by nlinarith, fun {a b} h h' => by nlinarith⟩

private theorem isSinglePeaked_value (i : Fin 3) (z : Fin 2 → ℝ) (k : Fin 2) :
    IsSinglePeaked (fun v => value i (Function.update z k v)) (ideal i k) := by
  fin_cases k
  · simpa [value] using isSinglePeaked_sq (ideal i 0) ((z 1 - ideal i 1) ^ 2)
  · simpa [value, add_comm] using isSinglePeaked_sq (ideal i 1) ((z 0 - ideal i 0) ^ 2)

/-- Votes on one park after the other do not change the medians. -/
theorem winner_parkByPark (y : Fin 2 → ℝ) {l : List (Fin 2)} (hl : l.Nodup) :
    (Agenda.issueByIssue y l ![5, 5]).winner Beats = ![5, 5] := by
  refine winner_issueByIssue_of_isMedian (by simp) isSinglePeaked_value (fun k => ?_) y hl
  have h (P : Fin 3 → Prop) [DecidablePred P] (i j : Fin 3) (hij : i ≠ j) (hi : P i) (hj : P j) :
      Fintype.card (Fin 3) ≤ 2 * ({i | P i} : Finset (Fin 3)).card := by
    have h₂ : 2 ≤ ({i | P i} : Finset (Fin 3)).card := Finset.one_lt_card.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, j,
        Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, hij⟩
    rw [Fintype.card_fin]
    omega
  fin_cases k
  · exact ⟨h _ 0 1 (by decide) (by norm_num [ideal]) (by norm_num [ideal]),
      h _ 1 2 (by decide) (by norm_num [ideal]) (by norm_num [ideal])⟩
  · exact ⟨h _ 1 2 (by decide) (by norm_num [ideal]) (by norm_num [ideal]),
      h _ 0 2 (by decide) (by norm_num [ideal]) (by norm_num [ideal])⟩

/-- But two members like the package `(3, 4)` better. -/
theorem package_defeats : Beats ![3, 4] ![5, 5] := by
  refine ⟨{0, 1}, by simp [majorityGame], fun i hi => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · norm_num [value, ideal]
  · rw [Finset.mem_singleton.1 hi]
    norm_num [value, ideal]

end

end GameTheoryLib.Examples.RoadsAndParks
