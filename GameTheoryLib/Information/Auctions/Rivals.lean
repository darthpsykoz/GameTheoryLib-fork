module

public import GameTheoryLib.Information.Auctions.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# The highest value of the other buyers

A buyer wins an auction when the bids of all others are lower. If higher values bid more, this
depends only on the highest value `Y` of the others. This file defines the law of `Y` and shows that
`Y` has no atoms if the values have none. It also bounds the integral of `Y` over an interval.
-/

namespace GameTheoryLib

public section

open Function MeasureTheory Set

variable {N : Type*}

section Pointwise

variable [Finite N] {i j : N} {w : N → ℝ} {c : ℝ}

/-- No other buyer has a value above the highest one. -/
theorem le_rivalMax (hj : j ≠ i) : w j ≤ rivalMax i w :=
  le_ciSup (f := fun j : {j // j ≠ i} => w j) (finite_range _).bddAbove ⟨j, hj⟩

omit [Finite N] in
/-- The highest value of the others does not depend on the value of `i`. -/
@[simp]
theorem rivalMax_update [DecidableEq N] (x : ℝ) : rivalMax i (update w i x) = rivalMax i w :=
  iSup_congr fun j => update_of_ne j.2 _ _

variable [Nontrivial N]

/-- One of the other buyers has the highest value. -/
theorem exists_rivalMax_eq (i : N) (w : N → ℝ) : ∃ j, j ≠ i ∧ w j = rivalMax i w := by
  obtain ⟨k, hk⟩ := exists_ne i
  have : Nonempty {j // j ≠ i} := ⟨⟨k, hk⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j // j ≠ i} => w j)
  exact ⟨j, j.2, hj⟩

/-- The highest value of the others is below `c` if and only if all their values are. -/
theorem rivalMax_lt_iff : rivalMax i w < c ↔ ∀ j, j ≠ i → w j < c := by
  refine ⟨fun h j hj => (le_rivalMax hj).trans_lt h, fun h => ?_⟩
  obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
  exact he ▸ h j hj

/-- A strategy that is monotone on `V` commutes with the maximum. -/
theorem rivalMax_comp {V : Set ℝ} {b : ℝ → ℝ} (hb : MonotoneOn b V) (hw : ∀ j, w j ∈ V) :
    rivalMax i (fun j => b (w j)) = b (rivalMax i w) := by
  obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
  obtain ⟨k, hk, hk'⟩ := exists_rivalMax_eq i fun j => b (w j)
  refine le_antisymm ?_ (he ▸ le_rivalMax (w := fun j => b (w j)) hj)
  rw [← hk', ← he]
  exact hb (hw k) (hw j) (he ▸ le_rivalMax hk)

end Pointwise

/-- The set `V` of possible values is an interval that starts at zero, and every buyer has a value
in `V` with probability one. It can be bounded or not. -/
structure IsValueSpace (μ : N → Measure ℝ) (V : Set ℝ) : Prop where
  /-- `V` is an interval. -/
  ordConnected : V.OrdConnected
  /-- Zero is a possible value. -/
  zero_mem : 0 ∈ V
  /-- Values are nonnegative. -/
  nonneg : ∀ v ∈ V, 0 ≤ v
  /-- The values lie in `V`. -/
  ae_mem : ∀ i, ∀ᵐ v ∂μ i, v ∈ V

/-- Everything between zero and a possible value is a possible value. -/
theorem IsValueSpace.mem_of_le {μ : N → Measure ℝ} {V : Set ℝ} (h : IsValueSpace μ V) {x v : ℝ}
    (hv : v ∈ V) (hx : 0 ≤ x) (hxv : x ≤ v) : x ∈ V :=
  h.ordConnected.out h.zero_mem hv ⟨hx, hxv⟩

/-- The highest value of the others is a measurable function of all values. -/
theorem measurable_rivalMax [Finite N] (i : N) : Measurable (rivalMax i) :=
  .iSup fun j => measurable_pi_apply j.1

variable [Fintype N]

/-- The law of the highest value of the buyers other than `i`. -/
@[expose]
noncomputable def rivalLaw (μ : N → Measure ℝ) (i : N) : Measure ℝ :=
  (Measure.pi μ).map (rivalMax i)

variable {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {V : Set ℝ} {i : N}

instance : IsProbabilityMeasure (rivalLaw μ i) :=
  inferInstanceAs (IsProbabilityMeasure ((Measure.pi μ).map (rivalMax i)))

/-- All values lie in `V`, almost surely. -/
theorem IsValueSpace.ae_pi (h : IsValueSpace μ V) : ∀ᵐ w ∂Measure.pi μ, ∀ j, w j ∈ V :=
  ae_all_iff.2 fun j => (measurePreserving_eval μ j).quasiMeasurePreserving.ae (h.ae_mem j)

/-- If the values have no atoms, then almost surely no value equals `c`. -/
theorem ae_pi_ne [∀ i, NullSingletonClass (μ i)] (c : ℝ) : ∀ᵐ w ∂Measure.pi μ, ∀ j, w j ≠ c :=
  ae_all_iff.2 fun j => (measurePreserving_eval μ j).quasiMeasurePreserving.ae
    (compl_mem_ae_iff.2 (measure_singleton c))

variable [Nontrivial N]

/-- The highest value of the others has no atoms if the values have none. -/
instance [∀ i, NullSingletonClass (μ i)] : NullSingletonClass (rivalLaw μ i) where
  measure_singleton c := by
    rw [rivalLaw, Measure.map_apply (measurable_rivalMax i) (measurableSet_singleton c)]
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 (ae_pi_ne (μ := μ) c))
    intro hne
    obtain ⟨j, -, hj⟩ := exists_rivalMax_eq i w
    exact hne j (hj.trans hw)

/-- The highest value of the others lies in `V`. -/
theorem IsValueSpace.ae_rivalLaw (h : IsValueSpace μ V) : ∀ᵐ y ∂rivalLaw μ i, y ∈ V := by
  refine (ae_map_iff (measurable_rivalMax i).aemeasurable h.ordConnected.measurableSet).2 ?_
  filter_upwards [h.ae_pi] with w hw
  obtain ⟨j, -, hj⟩ := exists_rivalMax_eq i w
  exact hj ▸ hw j

/-- The highest value of the others can be integrated up to any value `v`. -/
theorem IsValueSpace.integrableOn_id (h : IsValueSpace μ V) (v : ℝ) :
    IntegrableOn (fun y => y) (Iic v) (rivalLaw μ i) := by
  refine Measure.integrableOn_of_bounded (M := |v|) (measure_ne_top _ _)
    measurable_id.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  filter_upwards [h.ae_rivalLaw] with y hy hyv
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg y hy)]
  exact (mem_Iic.1 hyv).trans (le_abs_self v)

omit [Nontrivial N] in
/-- The increment of the probability on an interval. -/
theorem rivalLaw_real_Ioc {x y : ℝ} (hxy : x ≤ y) :
    (rivalLaw μ i).real (Ioc x y) = (rivalLaw μ i).real (Iic y) - (rivalLaw μ i).real (Iic x) := by
  rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hxy) measurableSet_Iic]

/-- The increment of the integral on an interval lies between the increments of the probability
times the two ends. -/
theorem IsValueSpace.mul_sub_le_integral (h : IsValueSpace μ V) {x y : ℝ} (hxy : x ≤ y) :
    x * ((rivalLaw μ i).real (Iic y) - (rivalLaw μ i).real (Iic x)) ≤
        ∫ t in Iic y, t ∂rivalLaw μ i - ∫ t in Iic x, t ∂rivalLaw μ i ∧
      ∫ t in Iic y, t ∂rivalLaw μ i - ∫ t in Iic x, t ∂rivalLaw μ i ≤
        y * ((rivalLaw μ i).real (Iic y) - (rivalLaw μ i).real (Iic x)) := by
  have hint := h.integrableOn_id (i := i) y
  rw [← rivalLaw_real_Ioc hxy, ← setIntegral_sdiff measurableSet_Iic hint (Iic_subset_Iic.2 hxy),
    Iic_sdiff_Iic]
  have hint' := hint.mono_set (Ioc_subset_Iic_self (a := x))
  have hc (c : ℝ) : c * (rivalLaw μ i).real (Ioc x y) = ∫ _ in Ioc x y, c ∂rivalLaw μ i := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hc, hc]
  exact ⟨setIntegral_mono_on (integrable_const _) hint' measurableSet_Ioc fun t ht => ht.1.le,
    setIntegral_mono_on hint' (integrable_const _) measurableSet_Ioc fun t ht => ht.2⟩

end

end GameTheoryLib
