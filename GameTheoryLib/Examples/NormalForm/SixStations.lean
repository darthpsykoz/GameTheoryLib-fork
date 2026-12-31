module

public import GameTheoryLib.NormalForm.PlacesOnLine
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Six radio stations on a road

Six providers put one station each at a road. The users are spread evenly along the road, and each
user takes the nearest station.

- There are infinitely many equilibria (`isNashEquilibrium_six`).
- The source has a list of four conditions for the equilibria: at most two sellers have the same
  place, the sellers at the borders are not alone, all sellers with company have equal shares, and
  each seller who is alone has at least this share, and at most two times this share. These
  conditions are necessary, but they are not enough (`conditions_not_enough`).

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1.
-/

namespace GameTheoryLib.Examples.SixStations

public section

open Finset

/-- Two stations at `a`, one at `b`, and the same from the other end. -/
@[expose]
noncomputable def places (a b : ℝ) : Fin 6 → ℝ := ![a, a, b, 1 - b, 1 - a, 1 - a]

private theorem places_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (i : Fin 6) :
    places a b i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp [places] <;> constructor <;> linarith

/-- For `1 / 8 ≤ a < 1 / 6`, the places `a`, `a`, `3 * a`, `1 - 3 * a`, `1 - a` and `1 - a` are
balanced. -/
theorem isBalanced_six {a : ℝ} (h1 : 1 / 8 ≤ a) (h2 : a < 1 / 6) :
    IsBalanced (places a (3 * a)) := by
  have hx := places_mem (a := a) (b := 3 * a) (by linarith) (by linarith) (by linarith)
  have hl (i : Fin 6) (hi : i ≠ 3) : a ≤ leftMarket (places a (3 * a)) i := by
    refine (le_leftMarket_iff hx i a).2 ⟨?_, fun j hj => ?_⟩
    · fin_cases i <;> simp [places] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp [places] at hi hj ⊢ <;> linarith
  have hr (i : Fin 6) (hi : i ≠ 2) : a ≤ rightMarket (places a (3 * a)) i := by
    refine (le_rightMarket_iff hx i a).2 ⟨?_, fun j hj => ?_⟩
    · fin_cases i <;> simp [places] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp [places] at hi hj ⊢ <;> linarith
  refine isBalanced_of_le (p := a) (fun i => (leftMarket_le_iff hx i a).2 ?_)
    (fun i => (rightMarket_le_iff hx i a).2 ?_) (fun i => ?_) (fun i hi => ?_) fun i hi => ?_
  · by_cases hi : i.val < 2
    · exact Or.inl (by fin_cases i <;> simp [places] at hi ⊢)
    · refine Or.inr ⟨![0, 0, 0, 2, 3, 3] i, ?_, ?_⟩ <;>
        fin_cases i <;> simp [places] at hi ⊢ <;> linarith
  · by_cases hi : 3 < i.val
    · exact Or.inl (by fin_cases i <;> simp [places] at hi ⊢)
    · refine Or.inr ⟨![2, 2, 3, 4, 0, 0] i, ?_, ?_⟩ <;>
        fin_cases i <;> simp [places] at hi ⊢ <;> linarith
  · by_cases hi : i = 2 ∨ i = 3
    · rw [nearestShare_of_alone fun j hj => ?_]
      · rcases hi with rfl | rfl
        · linarith [hl 2 (by decide), rightMarket_nonneg (places a (3 * a)) 2]
        · linarith [hr 3 (by decide), leftMarket_nonneg (places a (3 * a)) 3]
      · rcases hi with rfl | rfl <;> fin_cases j <;> simp [places] at hj ⊢ <;> linarith
    · push Not at hi
      rw [nearestShare_of_pair (k := ![1, 0, 2, 3, 5, 4] i)]
      · linarith [hl i hi.2, hr i hi.1]
      · fin_cases i <;> simp at hi ⊢
      · fin_cases i <;> simp [places] at hi ⊢
      · intro j hj
        fin_cases i <;> fin_cases j <;> simp [places] at hi hj ⊢ <;> linarith
  · have := hi 0
    refine ⟨![1, 0, 0, 0, 0, 0] i, ?_, ?_⟩ <;>
      fin_cases i <;> simp [places] at this ⊢ <;> linarith
  · have := hi 5
    refine ⟨![5, 5, 5, 5, 5, 4] i, ?_, ?_⟩ <;>
      fin_cases i <;> simp [places] at this ⊢ <;> linarith

/-- **Infinitely many equilibria.** For all `a` with `1 / 8 ≤ a < 1 / 6`, there is an
equilibrium with two stations at `a`, two at `1 - a`, and one each at `3 * a` and `1 - 3 * a`.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1. -/
theorem isNashEquilibrium_six {x : Fin 6 → Set.Icc (0 : ℝ) 1} {a : ℝ} (h1 : 1 / 8 ≤ a)
    (h2 : a < 1 / 6) (h : ∀ i, (x i : ℝ) = places a (3 * a) i) :
    (placesGame (Fin 6)).IsNashEquilibrium x := by
  rw [isNashEquilibrium_placesGame_iff, funext h]
  exact isBalanced_six h1 h2

/-- The stations are at `1 / 4`, `1 / 4`, `1 / 3`, `2 / 3`, `3 / 4` and `3 / 4`. Then the four
stations with company have the share `7 / 48`, and the other two have `5 / 24`. So all four
conditions of the source are true. But this is not an equilibrium, because a station a little to the
left of `1 / 4` gets nearly `1 / 4`.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1,
conditions (i) to (iv). -/
theorem conditions_not_enough :
    (∀ i, nearestShare (places (1 / 4) (1 / 3)) i =
      ![7 / 48, 7 / 48, 5 / 24, 5 / 24, 7 / 48, 7 / 48] i) ∧
    ∀ x : Fin 6 → Set.Icc (0 : ℝ) 1, (∀ i, (x i : ℝ) = places (1 / 4) (1 / 3) i) →
      ¬ (placesGame (Fin 6)).IsNashEquilibrium x := by
  have hx := places_mem (a := 1 / 4) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hl (i : Fin 6) : leftMarket (places (1 / 4) (1 / 3)) i =
      ![1 / 4, 1 / 4, 1 / 24, 1 / 6, 1 / 24, 1 / 24] i := by
    refine le_antisymm ((leftMarket_le_iff hx i _).2 ?_) ((le_leftMarket_iff hx i _).2 ⟨?_, ?_⟩)
    · fin_cases i <;> norm_num [places, Fin.exists_fin_succ]
    · fin_cases i <;> norm_num [places]
    · fin_cases i <;> norm_num [places, Fin.forall_fin_succ]
  have hr (i : Fin 6) : rightMarket (places (1 / 4) (1 / 3)) i =
      ![1 / 24, 1 / 24, 1 / 6, 1 / 24, 1 / 4, 1 / 4] i := by
    refine le_antisymm ((rightMarket_le_iff hx i _).2 ?_) ((le_rightMarket_iff hx i _).2 ⟨?_, ?_⟩)
    · fin_cases i <;> norm_num [places, Fin.exists_fin_succ]
    · fin_cases i <;> norm_num [places]
    · fin_cases i <;> norm_num [places, Fin.forall_fin_succ]
  have hs (i : Fin 6) : nearestShare (places (1 / 4) (1 / 3)) i =
      ![7 / 48, 7 / 48, 5 / 24, 5 / 24, 7 / 48, 7 / 48] i := by
    by_cases hi : i = 2 ∨ i = 3
    · rw [nearestShare_of_alone, hl, hr]
      · rcases hi with rfl | rfl <;> norm_num
      · rcases hi with rfl | rfl <;> norm_num [places, Fin.forall_fin_succ]
    · rw [nearestShare_of_pair (k := ![1, 0, 2, 3, 5, 4] i), hl, hr]
      · fin_cases i <;> first | (norm_num at hi; done) | norm_num
      · fin_cases i <;> simp at hi ⊢
      · fin_cases i <;> simp [places] at hi ⊢
      · fin_cases i <;>
          first | (norm_num at hi; done) | norm_num [places, Fin.forall_fin_succ]
  refine ⟨hs, fun x h hN => ?_⟩
  rw [isNashEquilibrium_placesGame_iff, funext h] at hN
  have := hN.1 0 0
  rw [hl, hs] at this
  norm_num at this

end

end GameTheoryLib.Examples.SixStations
