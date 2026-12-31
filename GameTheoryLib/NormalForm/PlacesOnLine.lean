module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Many sellers who only choose a place

The customers are spread evenly over the interval `[0, 1]`. Each seller chooses a place on this
line. All prices are equal, so each customer goes to the nearest seller. Sellers at the same place
share their customers equally.

The *left market* of a seller are the customers to the left who have no nearer seller. The *right
market* is defined in the same way.

- `isNashEquilibrium_placesGame_iff`: the choices are an equilibrium if and only if no share is
  smaller than any left or right market, and the first and the last seller are not alone.
- `IsBalanced.card_le_two`, `IsBalanced.markets_eq`, `IsBalanced.share_le_two_mul`: in an
  equilibrium, at most two sellers have the same place. Two such sellers have equal left and right
  markets, and their shares are the smallest ones. All other sellers get at most twice as much.

The file `PlacesOnLineCount` finds out for which numbers of sellers there is an equilibrium.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1. The
source refers to papers of Eaton and Lipsey (1975) and others for the proofs.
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

/-! ### The markets -/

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

/-! ### The equilibria -/

/-- The places are *balanced* if no share is smaller than any left or right market, and if no seller
at a border of the group is alone. -/
@[expose]
def IsBalanced [Fintype N] (x : N → ℝ) : Prop :=
  (∀ i j, leftMarket x j ≤ nearestShare x i) ∧ (∀ i j, rightMarket x j ≤ nearestShare x i) ∧
    (∀ i, (∀ j, x i ≤ x j) → ∃ j, j ≠ i ∧ x j = x i) ∧
      ∀ i, (∀ j, x j ≤ x i) → ∃ j, j ≠ i ∧ x j = x i

private theorem IsBalanced.one_sub [Fintype N] (h : IsBalanced x) :
    IsBalanced fun j => 1 - x j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i j => ?_, fun i j => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← rightMarket_eq, nearestShare_one_sub]
    exact h2 i j
  · rw [← leftMarket_eq, nearestShare_one_sub]
    exact h1 i j
  · obtain ⟨j, hj, he⟩ := h4 i fun j => by linarith [hi j]
    exact ⟨j, hj, congrArg (1 - ·) he⟩
  · obtain ⟨j, hj, he⟩ := h3 i fun j => by linarith [hi j]
    exact ⟨j, hj, congrArg (1 - ·) he⟩

/-- A seller who is alone gets the left and the right market. -/
theorem nearestShare_of_alone [Fintype N] (h : ∀ j, x j = x i → j = i) :
    nearestShare x i = leftMarket x i + rightMarket x i := by
  have : (univ.filter fun j => x j = x i) = {i} := by
    ext j
    simpa using ⟨h j, fun h => h ▸ rfl⟩
  rw [nearestShare_eq, this]
  simp

private theorem share_le_of_alone [Fintype N] (x : N → ℝ) (i : N) :
    nearestShare x i ≤ leftMarket x i + rightMarket x i := by
  rw [nearestShare_eq]
  refine div_le_self (add_nonneg (leftMarket_nonneg x i) (rightMarket_nonneg x i)) ?_
  exact_mod_cast card_pos.2 ⟨i, by simp⟩

/-- Two sellers at the same place share the left and the right market. -/
theorem nearestShare_of_pair [Fintype N] {k : N} (hki : k ≠ i) (hk : x k = x i)
    (h : ∀ j, x j = x i → j = i ∨ j = k) :
    nearestShare x i = (leftMarket x i + rightMarket x i) / 2 := by
  classical
  have : (univ.filter fun j => x j = x i) = {i, k} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨h j, by rintro (rfl | rfl); exacts [rfl, hk]⟩
  rw [nearestShare_eq, this, card_pair hki.symm]
  norm_num

private theorem share_le_half [Fintype N] {j : N} (hji : j ≠ i) (hj : x j = x i) :
    nearestShare x i ≤ (leftMarket x i + rightMarket x i) / 2 := by
  classical
  rw [nearestShare_eq]
  refine div_le_div_of_nonneg_left
    (add_nonneg (leftMarket_nonneg x i) (rightMarket_nonneg x i)) two_pos ?_
  have : 2 ≤ #{j | x j = x i} := by
    rw [← card_pair hji]
    exact card_le_card (by simp [insert_subset_iff, hj])
  exact_mod_cast this

private theorem share_nonneg [Fintype N] (x : N → ℝ) (i : N) : 0 ≤ nearestShare x i := by
  rw [nearestShare]
  positivity

private theorem share_pos [Fintype N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N) :
    0 < nearestShare x i := by
  have hl := leftMarket_nonneg x i
  have hr := rightMarket_nonneg x i
  rw [nearestShare_eq]
  refine div_pos ?_ (by exact_mod_cast card_pos.2 ⟨i, by simp⟩)
  rcases leftMarket_cases hx i with ⟨-, he⟩ | ⟨j, hj, -, he⟩
  · rcases rightMarket_cases hx i with ⟨-, he'⟩ | ⟨j, hj, -, he'⟩ <;> linarith
  · linarith

/-- At most two sellers have the same place.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1,
condition (i). -/
theorem IsBalanced.card_le_two [Fintype N] (h : IsBalanced x)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N) : #{j | x j = x i} ≤ 2 := by
  have hs := share_pos hx i
  have hc : (0 : ℝ) < #{j | x j = x i} := by exact_mod_cast card_pos.2 ⟨i, by simp⟩
  have he := (eq_div_iff hc.ne').1 (nearestShare_eq x i)
  have : (#{j | x j = x i} : ℝ) ≤ 2 := by nlinarith [h.1 i i, h.2.1 i i]
  exact_mod_cast this

/-- If two sellers have the same place, then the left and the right market are both equal to the
share of each of them. -/
theorem IsBalanced.markets_eq [Fintype N] (h : IsBalanced x) {i j : N} (hji : j ≠ i)
    (hj : x j = x i) : leftMarket x i = nearestShare x i ∧ rightMarket x i = nearestShare x i := by
  have h1 := share_le_half hji hj
  have h2 := h.1 i i
  have h3 := h.2.1 i i
  constructor <;> linarith

/-- A seller who is not alone has the smallest share, and all others get at most twice as much.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1,
conditions (iii) and (iv). -/
theorem IsBalanced.share_le_two_mul [Fintype N] (h : IsBalanced x) {i j : N} (hji : j ≠ i)
    (hj : x j = x i) (k : N) :
    nearestShare x i ≤ nearestShare x k ∧ nearestShare x k ≤ 2 * nearestShare x i := by
  refine ⟨(h.markets_eq hji hj).1.symm.trans_le (h.1 k i), ?_⟩
  linarith [share_le_of_alone x k, h.1 i k, h.2.1 i k]

/-- The order of the sellers does not matter. -/
theorem nearestShare_comp_equiv [Fintype N] (x : N → ℝ) (e : N ≃ N) (i : N) :
    nearestShare (x ∘ e) i = nearestShare x (e i) := by
  have h1 : #{j | (x ∘ e) j = (x ∘ e) i} = #{j | x j = x (e i)} := card_equiv e (by simp)
  have h2 : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - (x ∘ e) i| ≤ |z - (x ∘ e) j|} =
      {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - x (e i)| ≤ |z - x j|} := by
    ext z
    exact and_congr_right fun _ => e.forall_congr_left.trans (by simp)
  rw [nearestShare, nearestShare, h1, h2]

/-- The order of the sellers does not matter for the left market. -/
theorem leftMarket_comp_equiv (x : N → ℝ) (e : N ≃ N) (i : N) :
    leftMarket (x ∘ e) i = leftMarket x (e i) := by
  rw [leftMarket, leftMarket]
  refine congrArg volume.real (Set.ext fun z => and_congr_right fun _ => and_congr_left fun _ => ?_)
  exact e.forall_congr_left.trans (by simp)

/-- The order of the sellers does not matter for balanced places. -/
theorem IsBalanced.comp_equiv [Fintype N] (h : IsBalanced x) (e : N ≃ N) : IsBalanced (x ∘ e) := by
  have hr (i : N) : rightMarket (x ∘ e) i = rightMarket x (e i) := by
    rw [rightMarket_eq, rightMarket_eq, ← leftMarket_comp_equiv]
    rfl
  refine ⟨fun i j => ?_, fun i j => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [leftMarket_comp_equiv, nearestShare_comp_equiv]
    exact h.1 _ _
  · rw [hr, nearestShare_comp_equiv]
    exact h.2.1 _ _
  · obtain ⟨j, hj, he⟩ := h.2.2.1 (e i) fun j => by simpa using hi (e.symm j)
    exact ⟨e.symm j, by rwa [ne_eq, e.symm_apply_eq], by simpa using he⟩
  · obtain ⟨j, hj, he⟩ := h.2.2.2 (e i) fun j => by simpa using hi (e.symm j)
    exact ⟨e.symm j, by rwa [ne_eq, e.symm_apply_eq], by simpa using he⟩

/-- A test for balanced places: all left and right markets are at most `p`, and all shares are at
least `p`. -/
theorem isBalanced_of_le [Fintype N] {p : ℝ} (hl : ∀ i, leftMarket x i ≤ p)
    (hr : ∀ i, rightMarket x i ≤ p) (hp : ∀ i, p ≤ nearestShare x i)
    (h1 : ∀ i, (∀ j, x i ≤ x j) → ∃ j, j ≠ i ∧ x j = x i)
    (h2 : ∀ i, (∀ j, x j ≤ x i) → ∃ j, j ≠ i ∧ x j = x i) : IsBalanced x :=
  ⟨fun i j => (hl j).trans (hp i), fun i j => (hr j).trans (hp i), h1, h2⟩

variable [DecidableEq N]

private theorem update_mem (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (j : N) : update x i w j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne j i with rfl | h
  · rwa [update_self]
  · rw [update_of_ne h]
    exact hx j

/-- If a seller goes to the place of another seller, then the left market is not too large. -/
private theorem left_same_place [Fintype N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (h : IsBalanced x) {j : N} (hji : j ≠ i) :
    leftMarket (update x i (x j)) i ≤ nearestShare x i := by
  rw [leftMarket_le_iff (update_mem hx (hx j)), update_self]
  rcases (leftMarket_le_iff hx j _).1 (h.1 i j) with hle | ⟨k, hk, hle⟩
  · exact Or.inl hle
  rcases eq_or_ne k i with rfl | hki
  · -- The next seller on the left goes away.
    by_cases hal : ∀ l, x l = x k → l = k
    · have hs := nearestShare_of_alone hal
      rcases leftMarket_cases hx k with ⟨hl, -⟩ | ⟨a, ha, -, hla⟩
      · obtain ⟨l, hl, hl'⟩ := h.2.2.1 k hl
        exact absurd (hal l hl') hl
      rcases rightMarket_cases hx k with ⟨hr, -⟩ | ⟨b, hb, hmin, hrb⟩
      · exact absurd (hr j) (not_le.2 hk)
      have hbj := hmin j hk
      rcases hbj.eq_or_lt with hbj | hbj
      · refine Or.inr ⟨a, ?_⟩
        rw [update_of_ne (by rintro rfl; exact ha.false)]
        exact ⟨ha.trans hk, by rw [hs, hla, hrb]; linarith⟩
      · refine Or.inr ⟨b, ?_⟩
        rw [update_of_ne (by rintro rfl; exact hb.false)]
        exact ⟨hbj, by linarith⟩
    · push Not at hal
      obtain ⟨l, hl, hlk⟩ := hal
      refine Or.inr ⟨l, ?_⟩
      rw [update_of_ne hlk, hl]
      exact ⟨hk, hle⟩
  · refine Or.inr ⟨k, ?_⟩
    rw [update_of_ne hki]
    exact ⟨hk, hle⟩

private theorem update_one_sub (x : N → ℝ) (i : N) (w : ℝ) :
    update (fun j => 1 - x j) i (1 - w) = fun j => 1 - update x i w j := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

omit [DecidableEq N] in
/-- If there is nobody on the left of the new place, then the new share is not too large. -/
private theorem left_border [Fintype N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (h : IsBalanced x)
    {w : ℝ} {b : N} (hb : w < x b) (hbi : b ≠ i) (hmin : ∀ k, k ≠ i → x b ≤ x k) :
    (w + x b) / 2 ≤ nearestShare x i := by
  suffices x b ≤ nearestShare x i by linarith
  rcases (leftMarket_le_iff hx b _).1 (h.1 i b) with hle | ⟨k, hk, -⟩
  · exact hle
  obtain rfl : k = i := by
    by_contra hki
    exact absurd (hmin k hki) (not_le.2 hk)
  obtain ⟨l, hl, hl'⟩ := h.2.2.1 k fun l => by
    rcases eq_or_ne l k with rfl | hl
    · exact le_rfl
    · exact hk.le.trans (hmin l hl)
  exact absurd (hmin l hl) (by rw [hl']; exact not_le.2 hk)

/-- A new place does not help if the places are balanced. -/
private theorem IsBalanced.share_update_le [Fintype N] [Nontrivial N]
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (h : IsBalanced x) (i : N) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : nearestShare (update x i w) i ≤ nearestShare x i := by
  have hx' := update_mem (i := i) hx hw
  by_cases hj : ∃ j, j ≠ i ∧ x j = w
  · obtain ⟨j, hji, rfl⟩ := hj
    have h1 := left_same_place hx h hji
    have h2 := left_same_place (one_sub_mem hx) h.one_sub hji
    rw [update_one_sub, ← rightMarket_eq, nearestShare_one_sub] at h2
    have h3 := share_le_half (x := update x i (x j)) hji (by simp [hji])
    linarith
  push Not at hj
  have hne {k : N} (hk : k ≠ i) : update x i w k = x k := update_of_ne hk _ _
  have hkey := share_le_of_alone (update x i w) i
  refine hkey.trans ?_
  rcases leftMarket_cases hx' i with ⟨hl, hla⟩ | ⟨a, ha, hmax, hla⟩ <;>
    rcases rightMarket_cases hx' i with ⟨hr, hrb⟩ | ⟨b, hb, hmin, hrb⟩ <;>
    rw [hla, hrb, update_self]
  · obtain ⟨k, hk⟩ := exists_ne i
    have h1 := hl k
    have h2 := hr k
    rw [update_self, hne hk] at h1 h2
    exact absurd (le_antisymm h2 h1) (hj k hk)
  · have hbi : b ≠ i := by
      rintro rfl
      exact hb.false
    rw [update_self, hne hbi] at hb
    rw [hne hbi]
    have := left_border hx h hb hbi fun k hk => by
      have h1 := hl k
      have h2 := hmin k
      rw [update_self, hne hk] at h1 h2
      rw [hne hbi] at h2
      exact h2 (h1.lt_of_ne (hj k hk).symm)
    linarith
  · have hai : a ≠ i := by
      rintro rfl
      exact ha.false
    rw [update_self, hne hai] at ha
    rw [hne hai]
    have := left_border (w := 1 - w) (i := i) (one_sub_mem hx) h.one_sub
      (show 1 - w < 1 - x a by linarith) hai fun k hk => by
        have h1 := hr k
        have h2 := hmax k
        rw [update_self, hne hk] at h1 h2
        rw [hne hai] at h2
        linarith [h2 (h1.lt_of_ne (hj k hk))]
    rw [nearestShare_one_sub] at this
    linarith
  · have hai : a ≠ i := by
      rintro rfl
      exact ha.false
    have hbi : b ≠ i := by
      rintro rfl
      exact hb.false
    rw [update_self, hne hai] at ha
    rw [update_self, hne hbi] at hb
    rw [hne hai, hne hbi]
    -- There is no other seller between `a` and `b`.
    have hgap (k : N) (hk : k ≠ i) (h1 : x a < x k) : x b ≤ x k := by
      have h2 := hmax k
      have h3 := hmin k
      rw [update_self, hne hk] at h2 h3
      rw [hne hai] at h2
      rw [hne hbi] at h3
      rcases lt_trichotomy (x k) w with h4 | h4 | h4
      · exact absurd (h2 h4) (not_le.2 h1)
      · exact absurd h4 (hj k hk)
      · exact h3 h4
    rcases (rightMarket_le_iff hx a _).1 (h.2.1 i a) with hle | ⟨k, hk, hle⟩
    · linarith [(hx b).2]
    rcases le_or_gt (x b) (x k) with hbk | hbk
    · linarith
    obtain rfl : k = i := by
      by_contra hki
      exact absurd (hgap k hki hk) (not_le.2 hbk)
    -- The seller was already between `a` and `b`, and alone.
    have hal : ∀ l, x l = x k → l = k := fun l hl => by
      by_contra hlk
      exact absurd (hgap l hlk (hl ▸ hk)) (by rw [hl]; exact not_le.2 hbk)
    have h1 : (x k - x a) / 2 ≤ leftMarket x k := by
      rcases leftMarket_cases hx k with ⟨hl, -⟩ | ⟨c, hc, -, he⟩
      · exact absurd (hl a) (not_le.2 hk)
      · have : x c ≤ x a := by
          by_contra! hlt
          exact absurd (hgap c (by rintro rfl; exact hc.false) hlt) (not_le.2 (hc.trans hbk))
        linarith
    have h2 : (x b - x k) / 2 ≤ rightMarket x k := by
      rcases rightMarket_cases hx k with ⟨hr, -⟩ | ⟨c, hc, -, he⟩
      · exact absurd (hr b) (not_le.2 hbk)
      · linarith [hgap c (by rintro rfl; exact hc.false) (hk.trans hc)]
    rw [nearestShare_of_alone hal]
    linarith

/-- If all other sellers are outside of the open interval from `u` to `v`, then a seller in this
interval gets at least half of it. -/
private theorem half_le_share [Fintype N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) {u v w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hv : v ≤ 1) (huw : u < w) (hwv : w < v)
    (h : ∀ j, j ≠ i → x j ≤ u ∨ v ≤ x j) : (v - u) / 2 ≤ nearestShare (update x i w) i := by
  have hx' := update_mem (i := i) hx hw
  have hne {k : N} (hk : k ≠ i) : update x i w k = x k := update_of_ne hk _ _
  rw [nearestShare_of_alone]
  · have h1 : (w - u) / 2 ≤ leftMarket (update x i w) i := by
      rcases leftMarket_cases hx' i with ⟨-, he⟩ | ⟨a, ha, -, he⟩ <;> rw [he, update_self]
      · linarith
      · have hai : a ≠ i := by
          rintro rfl
          exact ha.false
        rw [update_self, hne hai] at ha
        rw [hne hai]
        rcases h a hai with h | h <;> linarith
    have h2 : (v - w) / 2 ≤ rightMarket (update x i w) i := by
      rcases rightMarket_cases hx' i with ⟨-, he⟩ | ⟨a, ha, -, he⟩ <;> rw [he, update_self]
      · linarith
      · have hai : a ≠ i := by
          rintro rfl
          exact ha.false
        rw [update_self, hne hai] at ha
        rw [hne hai]
        rcases h a hai with h | h <;> linarith
    linarith
  · intro k hk
    by_contra hki
    rw [update_self, hne hki] at hk
    rcases h k hki with h | h <;> linarith

/-- If all other sellers are at `v` or on the right of it, then a seller on the left of `v` gets all
customers up to the middle. -/
private theorem border_le_share [Fintype N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) {v w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hv : v ≤ 1) (hwv : w < v)
    (h : ∀ j, j ≠ i → v ≤ x j) : (w + v) / 2 ≤ nearestShare (update x i w) i := by
  have hx' := update_mem (i := i) hx hw
  have hne {k : N} (hk : k ≠ i) : update x i w k = x k := update_of_ne hk _ _
  rw [nearestShare_of_alone]
  · have h1 : w ≤ leftMarket (update x i w) i := by
      rcases leftMarket_cases hx' i with ⟨-, he⟩ | ⟨a, ha, -, he⟩
      · rw [he, update_self]
      · have hai : a ≠ i := by
          rintro rfl
          exact ha.false
        rw [update_self, hne hai] at ha
        linarith [h a hai]
    have h2 : (v - w) / 2 ≤ rightMarket (update x i w) i := by
      rcases rightMarket_cases hx' i with ⟨-, he⟩ | ⟨a, ha, -, he⟩ <;> rw [he, update_self]
      · linarith
      · have hai : a ≠ i := by
          rintro rfl
          exact ha.false
        rw [hne hai]
        linarith [h a hai]
    linarith
  · intro k hk
    by_contra hki
    rw [update_self, hne hki] at hk
    linarith [h k hki]

/-- If no seller gains by a new place, then no share is smaller than any left market. -/
private theorem left_le_of_forall [Fintype N] (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) {i : N}
    (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, nearestShare (update x i w) i ≤ nearestShare x i) (j : N) :
    leftMarket x j ≤ nearestShare x i := by
  have h0 := share_nonneg x i
  rcases leftMarket_cases hx j with ⟨hl, he⟩ | ⟨a, ha, hmax, he⟩
  · rw [he]
    by_contra! hlt
    have hw : nearestShare x i ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, hlt.le.trans (hx j).2⟩
    linarith [h _ hw, border_le_share (i := i) hx hw (hx j).2 hlt fun k _ => hl k]
  · rw [he]
    have hw : (x a + x j) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hx a).1, (hx j).1], by linarith [(hx a).2, (hx j).2]⟩
    exact (half_le_share (i := i) hx hw (hx a).1 (hx j).2 (by linarith) (by linarith) fun k _ =>
      (lt_or_ge (x k) (x j)).imp (hmax k) id).trans (h _ hw)

/-- If no seller gains by a new place, then the first seller is not alone. -/
private theorem not_alone_of_forall [Fintype N] [Nontrivial N]
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) {i : N}
    (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, nearestShare (update x i w) i ≤ nearestShare x i)
    (hi : ∀ j, x i ≤ x j) : ∃ j, j ≠ i ∧ x j = x i := by
  by_contra! hal
  have hs := nearestShare_of_alone fun j hj => by_contra fun hji => hal j hji hj
  rcases leftMarket_cases hx i with ⟨-, hl⟩ | ⟨a, ha, -⟩
  swap
  · exact absurd (hi a) (not_le.2 ha)
  rcases rightMarket_cases hx i with ⟨hr, -⟩ | ⟨b, hb, hmin, hr⟩
  · obtain ⟨k, hk⟩ := exists_ne i
    exact hal k hk (le_antisymm (hr k) (hi k))
  have hw : (x i + x b) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [(hx i).1, (hx b).1], by linarith [(hx i).2, (hx b).2]⟩
  have := border_le_share (i := i) hx hw (hx b).2 (by linarith) fun k hk =>
    hmin k ((hi k).lt_of_ne (hal k hk).symm)
  linarith [h _ hw]

/-- **The equilibria of the places.** Let there be at least two sellers. The places are an
equilibrium if and only if no share is smaller than any left or right market, and no seller at a
border of the group is alone.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1, which
only has some of these conditions. -/
theorem isNashEquilibrium_placesGame_iff [Fintype N] [Nontrivial N]
    (x : N → Set.Icc (0 : ℝ) 1) :
    (placesGame N).IsNashEquilibrium x ↔ IsBalanced fun j => (x j : ℝ) := by
  have hx (j : N) := (x j).2
  have key : (placesGame N).IsNashEquilibrium x ↔ ∀ i, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      nearestShare (update (fun j => (x j : ℝ)) i w) i ≤ nearestShare (fun j => (x j : ℝ)) i := by
    have hup (i : N) (w : Set.Icc (0 : ℝ) 1) :
        (fun j => ((update x i w j : Set.Icc (0 : ℝ) 1) : ℝ)) =
          update (fun j => (x j : ℝ)) i w := by
      ext j
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [h]
    refine forall_congr' fun i => ⟨fun h w hw => ?_, fun h w => ?_⟩
    · rw [← hup i ⟨w, hw⟩]
      exact h ⟨w, hw⟩
    · let w' : Set.Icc (0 : ℝ) 1 := w
      have := h w' w'.2
      rw [← hup i w'] at this
      exact this
  rw [key]
  refine ⟨fun h => ?_, fun h i w hw => h.share_update_le hx i hw⟩
  have h' (i : N) : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      nearestShare (update (fun j => 1 - (x j : ℝ)) i w) i ≤
        nearestShare (fun j => 1 - (x j : ℝ)) i := fun w hw => by
    have := h i (1 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
    rw [← nearestShare_one_sub, ← update_one_sub, sub_sub_cancel] at this
    rwa [nearestShare_one_sub (fun j => (x j : ℝ))]
  refine ⟨fun i j => left_le_of_forall hx (h i) j, fun i j => ?_,
    fun i hi => not_alone_of_forall hx (h i) hi, fun i hi => ?_⟩
  · have := left_le_of_forall (one_sub_mem hx) (h' i) j
    rwa [← rightMarket_eq, nearestShare_one_sub (fun j => (x j : ℝ))] at this
  · obtain ⟨j, hj, he⟩ := not_alone_of_forall (one_sub_mem hx) (h' i) fun j => by linarith [hi j]
    exact ⟨j, hj, by linarith⟩

end

end GameTheoryLib
