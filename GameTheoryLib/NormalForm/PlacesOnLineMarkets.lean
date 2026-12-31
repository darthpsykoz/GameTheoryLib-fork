module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-!
# The markets of sellers who only choose a place

The customers are spread evenly over the interval `[0, 1]`. Each seller chooses a place on this
line. All prices are equal, so each customer goes to the nearest seller. Sellers at the same place
share their customers equally.

The *left market* of a seller are the customers to the left who have no nearer seller. The *right
market* is defined in the same way. This file has the game and formulas for the markets and for the
shares. The file `PlacesOnLine` finds the equilibria.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1.
-/

namespace GameTheoryLib

open Finset Function MeasureTheory

public section

variable {N : Type*}

/-- The customers who go to the place of seller `i`, divided by the number of sellers there.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1. -/
@[expose]
noncomputable def nearestShare [Fintype N] (x : N → ℝ) (i : N) : ℝ :=
  volume.real {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - x i| ≤ |z - x j|} / #{j | x j = x i}

/-- The left market: the customers to the left of seller `i` who have no nearer seller. -/
@[expose]
noncomputable def leftMarket (x : N → ℝ) (i : N) : ℝ :=
  volume.real {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ j, |z - x i| ≤ |z - x j|) ∧ z ≤ x i}

/-- The right market: the customers to the right of seller `i` who have no nearer seller. -/
@[expose]
noncomputable def rightMarket (x : N → ℝ) (i : N) : ℝ :=
  volume.real {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ j, |z - x i| ≤ |z - x j|) ∧ x i ≤ z}

/-- The game in which each seller only chooses a place on the line. -/
@[expose]
noncomputable def placesGame (N : Type*) [Fintype N] : StrategicGame N ℝ where
  strategy _ := Set.Icc (0 : ℝ) 1
  payoff x i := nearestShare (fun j => (x j : ℝ)) i

variable {x : N → ℝ} {i : N}

private theorem abs_le_left {a y z : ℝ} (ha : a < y) : |z - y| ≤ |z - a| ↔ (a + y) / 2 ≤ z := by
  rw [← sq_le_sq]
  constructor <;> intro h <;> nlinarith

private theorem abs_le_right {a y z : ℝ} (ha : y < a) : |z - y| ≤ |z - a| ↔ z ≤ (a + y) / 2 := by
  rw [← sq_le_sq]
  constructor <;> intro h <;> nlinarith

/-- The left market reaches to the border or to the middle between seller `i` and the next seller on
the left. -/
theorem leftMarket_cases [Finite N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N) :
    ((∀ j, x i ≤ x j) ∧ leftMarket x i = x i) ∨
      ∃ j, x j < x i ∧ (∀ k, x k < x i → x k ≤ x j) ∧ leftMarket x i = (x i - x j) / 2 := by
  classical
  have := Fintype.ofFinite N
  by_cases h : ∀ j, x i ≤ x j
  · refine Or.inl ⟨h, ?_⟩
    have : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ j, |z - x i| ≤ |z - x j|) ∧ z ≤ x i} =
        Set.Icc 0 (x i) := by
      ext z
      refine ⟨fun hz => ⟨hz.1.1, hz.2.2⟩, fun hz =>
        ⟨⟨hz.1, hz.2.trans (hx i).2⟩, fun j => ?_, hz.2⟩⟩
      rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith [hz.2, h j])]
      linarith [h j]
    rw [leftMarket, this, Real.volume_real_Icc_of_le (hx i).1, sub_zero]
  · push Not at h
    obtain ⟨j, hj, hmax⟩ := (univ.filter fun j => x j < x i).exists_max_image x
      (h.imp fun j hj => by simpa using hj)
    simp only [mem_filter, mem_univ, true_and] at hj hmax
    refine Or.inr ⟨j, hj, hmax, ?_⟩
    have : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ j, |z - x i| ≤ |z - x j|) ∧ z ≤ x i} =
        Set.Icc ((x j + x i) / 2) (x i) := by
      ext z
      refine ⟨fun hz => ⟨(abs_le_left hj).1 (hz.2.1 j), hz.2.2⟩, fun hz =>
        ⟨⟨by linarith [hz.1, (hx i).1, (hx j).1], hz.2.trans (hx i).2⟩, fun k => ?_, hz.2⟩⟩
      rcases lt_or_ge (x k) (x i) with hk | hk
      · exact (abs_le_left hk).2 (by linarith [hmax k hk, hz.1])
      · rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith [hz.2])]
        linarith
    rw [leftMarket, this, Real.volume_real_Icc_of_le (by linarith)]
    ring

/-- The line looks the same from both ends. -/
theorem rightMarket_eq (x : N → ℝ) (i : N) :
    rightMarket x i = leftMarket (fun j => 1 - x j) i := by
  have habs (z w : ℝ) : |1 - z - (1 - w)| = |z - w| := by
    rw [show 1 - z - (1 - w) = -(z - w) by ring, abs_neg]
  have hpre : (fun z : ℝ => 1 - z) ⁻¹' {z | z ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ j, |z - (1 - x i)| ≤ |z - (1 - x j)|) ∧ z ≤ 1 - x i} =
      {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ j, |z - x i| ≤ |z - x j|) ∧ x i ≤ z} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, habs, Set.mem_Icc]
    refine and_congr ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
      (and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩)
    · linarith [h.2]
    · linarith [h.1]
    · linarith [h.2]
    · linarith [h.1]
    · linarith
    · linarith
  have hmp := (Measure.measurePreserving_sub_left volume (1 : ℝ))
  rw [rightMarket, leftMarket, ← hpre]
  exact congrArg ENNReal.toReal
    (hmp.measure_preimage_equiv (f := MeasurableEquiv.subLeft (1 : ℝ)) _)

/-- The left market is the right market on the other side. -/
theorem leftMarket_eq (x : N → ℝ) (i : N) :
    leftMarket x i = rightMarket (fun j => 1 - x j) i := by
  rw [rightMarket_eq]
  simp

/-- The right market reaches to the border or to the middle between seller `i` and the next seller
on the right. -/
theorem rightMarket_cases [Finite N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N) :
    ((∀ j, x j ≤ x i) ∧ rightMarket x i = 1 - x i) ∨
      ∃ j, x i < x j ∧ (∀ k, x i < x k → x j ≤ x k) ∧ rightMarket x i = (x j - x i) / 2 := by
  rw [rightMarket_eq]
  rcases leftMarket_cases (x := fun j => 1 - x j)
    (fun j => ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩) i with ⟨h, he⟩ | ⟨j, hj, hmax, he⟩
  · exact Or.inl ⟨fun j => by linarith [h j], he⟩
  · refine Or.inr ⟨j, by linarith, fun k hk => by linarith [hmax k (by linarith)], ?_⟩
    rw [he]
    ring

/-- The share of a seller consists of the left and the right market. -/
theorem nearestShare_eq [Fintype N] (x : N → ℝ) (i : N) :
    nearestShare x i = (leftMarket x i + rightMarket x i) / #{j | x j = x i} := by
  rw [nearestShare]
  congr 1
  set S := {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - x i| ≤ |z - x j|}
  have hfin : volume S ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hz => hz.1) (by simp : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤)
  rw [← measureReal_inter_add_sdiff (s := S) (measurableSet_Iic (a := x i)) hfin]
  congr 1
  · refine congrArg volume.real ?_
    ext z
    exact and_assoc
  · refine measureReal_congr ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (x i))] with z hz
    refine ⟨fun h => ⟨h.1.1, h.1.2, (not_le.1 h.2).le⟩, fun h => ⟨⟨h.1, h.2.1⟩, ?_⟩⟩
    exact not_le.2 (h.2.2.lt_of_ne fun h' => hz h'.symm)

/-- The shares are the same if we look from the other end. -/
theorem nearestShare_one_sub [Fintype N] (x : N → ℝ) (i : N) :
    nearestShare (fun j => 1 - x j) i = nearestShare x i := by
  rw [nearestShare_eq, nearestShare_eq, ← rightMarket_eq, ← leftMarket_eq, add_comm]
  simp

private theorem one_sub_mem (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (j : N) :
    1 - x j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩

/-- The left market is not negative. -/
theorem leftMarket_nonneg (x : N → ℝ) (i : N) : 0 ≤ leftMarket x i := measureReal_nonneg

/-- The right market is not negative. -/
theorem rightMarket_nonneg (x : N → ℝ) (i : N) : 0 ≤ rightMarket x i := measureReal_nonneg

/-- When is the left market at most `s`? -/
theorem leftMarket_le_iff [Finite N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N) (s : ℝ) :
    leftMarket x i ≤ s ↔ x i ≤ s ∨ ∃ j, x j < x i ∧ (x i - x j) / 2 ≤ s := by
  rcases leftMarket_cases hx i with ⟨h, he⟩ | ⟨j, hj, hmax, he⟩ <;> rw [he]
  · exact ⟨Or.inl, fun h' => h'.elim id fun ⟨j, hj, _⟩ => absurd (h j) (not_le.2 hj)⟩
  · refine ⟨fun h => Or.inr ⟨j, hj, h⟩, fun h => ?_⟩
    rcases h with h | ⟨k, hk, h⟩
    · linarith [(hx j).1, (hx i).1]
    · linarith [hmax k hk]

/-- When is the left market at least `s`? -/
theorem le_leftMarket_iff [Finite N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N) (s : ℝ) :
    s ≤ leftMarket x i ↔ s ≤ x i ∧ ∀ j, x j < x i → s ≤ (x i - x j) / 2 := by
  rcases leftMarket_cases hx i with ⟨h, he⟩ | ⟨j, hj, hmax, he⟩ <;> rw [he]
  · exact ⟨fun h' => ⟨h', fun j hj => absurd (h j) (not_le.2 hj)⟩, And.left⟩
  · refine ⟨fun h => ⟨?_, fun k hk => ?_⟩, fun h => h.2 j hj⟩
    · linarith [(hx j).1, (hx i).1]
    · linarith [hmax k hk]

/-- When is the right market at most `s`? -/
theorem rightMarket_le_iff [Finite N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N) (s : ℝ) :
    rightMarket x i ≤ s ↔ 1 - x i ≤ s ∨ ∃ j, x i < x j ∧ (x j - x i) / 2 ≤ s := by
  rw [rightMarket_eq, leftMarket_le_iff (one_sub_mem hx)]
  refine or_congr_right (exists_congr fun j => ?_)
  rw [sub_lt_sub_iff_left, show 1 - x i - (1 - x j) = x j - x i by ring]

/-- When is the right market at least `s`? -/
theorem le_rightMarket_iff [Finite N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N) (s : ℝ) :
    s ≤ rightMarket x i ↔ s ≤ 1 - x i ∧ ∀ j, x i < x j → s ≤ (x j - x i) / 2 := by
  rw [rightMarket_eq, le_leftMarket_iff (one_sub_mem hx)]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rw [sub_lt_sub_iff_left, show 1 - x i - (1 - x j) = x j - x i by ring]

end

end GameTheoryLib
