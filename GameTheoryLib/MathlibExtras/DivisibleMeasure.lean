module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

import GameTheoryLib.MathlibExtras.Atomless
import Mathlib.Data.Fintype.Lattice
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measures that can be cut into parts of any size

Mathlib says that a measure has *no atoms* if each measurable set with a positive measure has a
measurable subset with a smaller positive measure (`MeasureTheory.NoAtoms`). By a theorem of
Sierpiński, each measurable set then has measurable subsets of *every* smaller size
(`exists_subset_measureReal_eq`). We prove this for finite measures: add small sets again and again,
and always take at least half of what is possible.

On a standard Borel space, for example on the real line, a finite measure has no atoms if each point
has the measure zero (`noAtoms_of_standardBorelSpace`).

Without atoms, we can choose disjoint small subsets of finitely many sets, such that their sizes
have given proportions (`exists_disjoint_subsets_measureReal_eq`).
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory Set

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

section Sierpinski

variable [IsFiniteMeasure μ] [NoAtoms μ]

/-- Each set with a positive measure has a subset with a small positive measure. -/
private theorem exists_small_subset {B : Set T} (hB : MeasurableSet B) (hpos : 0 < μ.real B)
    {ε : ℝ} (hε : 0 < ε) : ∃ F ⊆ B, MeasurableSet F ∧ 0 < μ.real F ∧ μ.real F < ε := by
  have half {C : Set T} (hC : MeasurableSet C) (hC₀ : 0 < μ.real C) :
      ∃ F ⊆ C, MeasurableSet F ∧ 0 < μ.real F ∧ μ.real F ≤ μ.real C / 2 := by
    obtain ⟨F, hF, hm, h₀, h₁⟩ := NoAtoms.exists_measurable_subset_lt hC
      (ENNReal.toReal_pos_iff.1 hC₀).1
    have h₂ : 0 < μ.real F := ENNReal.toReal_pos h₀.ne' (measure_ne_top _ _)
    have h₃ : μ.real F < μ.real C :=
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 h₁
    have h₄ : μ.real (C \ F) = μ.real C - μ.real F := measureReal_sdiff hF hm
    rcases le_total (μ.real F) (μ.real C / 2) with h | h
    · exact ⟨F, hF, hm, h₂, h⟩
    · exact ⟨C \ F, sdiff_subset, hC.diff hm, by linarith, by linarith⟩
  have key (n : ℕ) : ∃ F ⊆ B, MeasurableSet F ∧ 0 < μ.real F ∧ μ.real F ≤ μ.real B / 2 ^ n := by
    induction n with
    | zero => exact ⟨B, Subset.rfl, hB, hpos, by simp⟩
    | succ n ih =>
      obtain ⟨F, hF, hm, h₀, h₁⟩ := ih
      obtain ⟨F', hF', hm', h₀', h₁'⟩ := half hm h₀
      refine ⟨F', hF'.trans hF, hm', h₀', h₁'.trans ?_⟩
      rw [pow_succ, ← div_div]
      linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (μ.real B / ε) (one_lt_two (α := ℝ))
  obtain ⟨F, hF, hm, h₀, h₁⟩ := key n
  refine ⟨F, hF, hm, h₀, h₁.trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  linarith

/-- **Sierpiński's theorem.** For a finite measure without atoms, each measurable set has a
measurable subset of each smaller size. -/
theorem exists_subset_measureReal_eq {A : Set T} (hA : MeasurableSet A) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c ≤ μ.real A) : ∃ S ⊆ A, MeasurableSet S ∧ μ.real S = c := by
  -- The sets that are not too large, and what can be added to them.
  let X := {S : Set T // S ⊆ A ∧ MeasurableSet S ∧ μ.real S ≤ c}
  let more (S : X) : Set ℝ :=
    {x | ∃ F ⊆ A \ S.1, MeasurableSet F ∧ μ.real S.1 + μ.real F ≤ c ∧ x = μ.real F}
  have hmore (S : X) : (more S).Nonempty :=
    ⟨0, ∅, empty_subset _, .empty, by simpa using S.2.2.2, by simp⟩
  have hbdd (S : X) : BddAbove (more S) := ⟨μ.real univ, by
    rintro _ ⟨F, -, -, -, rfl⟩
    exact measureReal_mono (subset_univ F)⟩
  have hstep (S : X) : ∃ S' : X, S.1 ⊆ S'.1 ∧ μ.real S.1 + sSup (more S) / 2 ≤ μ.real S'.1 := by
    have h₀ : 0 ≤ sSup (more S) := Real.sSup_nonneg (by
      rintro _ ⟨F, -, -, -, rfl⟩
      exact measureReal_nonneg)
    obtain ⟨x, ⟨F, hF, hm, hle, rfl⟩, hx⟩ : ∃ x ∈ more S, sSup (more S) / 2 ≤ x := by
      rcases h₀.eq_or_lt with h | h
      · obtain ⟨x, hx⟩ := hmore S
        refine ⟨x, hx, ?_⟩
        obtain ⟨F, -, -, -, rfl⟩ := hx
        rw [← h, zero_div]
        exact measureReal_nonneg
      · obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup (hmore S) (half_lt_self h)
        exact ⟨x, hx, hlt.le⟩
    have hdisj : Disjoint S.1 F := disjoint_left.2 fun t ht ht' => (hF ht').2 ht
    have hunion : μ.real (S.1 ∪ F) = μ.real S.1 + μ.real F := measureReal_union hdisj hm
    exact ⟨⟨S.1 ∪ F, union_subset S.2.1 (hF.trans sdiff_subset), S.2.2.1.union hm,
      hunion.trans_le hle⟩, subset_union_left, by rw [hunion]; linarith⟩
  choose next hnext hgain using hstep
  let S (n : ℕ) : X := next^[n] ⟨∅, empty_subset _, .empty, by simpa using hc₀⟩
  have hS (n : ℕ) : S (n + 1) = next (S n) := Function.iterate_succ_apply' ..
  have hmono : Monotone fun n => (S n).1 := monotone_nat_of_le_succ fun n => by
    rw [hS]
    exact hnext _
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hmono)
  have hU : MeasurableSet (⋃ n, (S n).1) := .iUnion fun n => (S n).2.2.1
  have hUc : μ.real (⋃ n, (S n).1) ≤ c := le_of_tendsto' hlim fun n => (S n).2.2.2
  refine ⟨⋃ n, (S n).1, iUnion_subset fun n => (S n).2.1, hU, hUc.antisymm ?_⟩
  by_contra! hlt
  -- Otherwise, the same small set could be added in each step.
  have hrest : 0 < μ.real (A \ ⋃ n, (S n).1) := by
    rw [measureReal_sdiff (iUnion_subset fun n => (S n).2.1) hU]
    linarith
  obtain ⟨F, hF, hm, h₀, h₁⟩ := exists_small_subset (hA.diff hU) hrest (sub_pos.2 hlt)
  have hbig (n : ℕ) : n * (μ.real F / 2) ≤ μ.real (S n).1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₂ : μ.real F ≤ sSup (more (S n)) := by
        refine le_csSup (hbdd _) ⟨F, hF.trans (sdiff_subset_sdiff_right
          (subset_iUnion (fun n => (S n).1) n)), hm, ?_, rfl⟩
        have := measureReal_mono (μ := μ) (subset_iUnion (fun n => (S n).1) n)
        linarith
      have h₃ := hgain (S n)
      rw [hS]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (μ.real F / 2))
  rw [div_lt_iff₀ (half_pos h₀)] at hn
  linarith [hbig n, (S n).2.2.2]

end Sierpinski

/-- On a standard Borel space, a finite measure has no atoms if each point has the measure zero. -/
theorem noAtoms_of_standardBorelSpace [StandardBorelSpace T] [IsFiniteMeasure μ]
    [NullSingletonClass μ] : NoAtoms μ := by
  refine NoAtoms.mk' fun A hA hpos => ?_
  have hpos' : 0 < μ.real A := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  set c := μ.real A / 2 with hc'
  have hc₀ : 0 < c := half_pos hpos'
  have hc : c < μ.real A := half_lt_self hpos'
  -- Move the part of the measure on `A` to the real line.
  let φ := embeddingReal T
  have hφ : MeasurableEmbedding φ := measurableEmbedding_embeddingReal T
  let ν := (μ.restrict A).map φ
  have hν (s : Set ℝ) (hs : MeasurableSet s) : ν.real s = μ.real (φ ⁻¹' s ∩ A) := by
    rw [measureReal_def, Measure.map_apply hφ.measurable hs,
      Measure.restrict_apply (hφ.measurable hs), measureReal_def]
  have h₀ (x : ℝ) : ν.real {x} = 0 := by
    rw [hν _ (measurableSet_singleton x), measureReal_def]
    have h₁ : (φ ⁻¹' {x}).Subsingleton := fun a ha b hb => hφ.injective (ha.trans hb.symm)
    rw [(h₁.anti inter_subset_left).measure_zero, ENNReal.toReal_zero]
  obtain ⟨x, hx⟩ : c ∈ range fun x => ν.real (Iic x) := by
    have htop : Filter.Tendsto (fun x => ν.real (Iic x)) Filter.atTop (nhds (ν.real univ)) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop ν)
    have hbot : Filter.Tendsto (fun x => ν.real (Iic x)) Filter.atBot (nhds 0) := by
      have h := tendsto_measure_iInter_atBot (μ := ν) (s := fun x : ℝ => Iic x)
        (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h)
        ⟨0, measure_ne_top _ _⟩
      rw [iInter_Iic_eq_empty_iff.2 (by simp), measure_empty] at h
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    have huniv : ν.real univ = μ.real A := by rw [hν _ .univ, preimage_univ, univ_inter]
    exact mem_range_of_exists_le_of_exists_ge (continuous_measureReal_Iic h₀)
      (hbot.eventually_le_const hc₀).exists
      (htop.eventually_const_le (huniv ▸ hc)).exists
  have hx' : μ.real (φ ⁻¹' Iic x ∩ A) = c := (hν _ measurableSet_Iic).symm.trans hx
  refine ⟨φ ⁻¹' Iic x ∩ A, inter_subset_right, ?_, ?_⟩
  · exact (ENNReal.toReal_pos_iff.1 (hx'.symm ▸ hc₀ : 0 < μ.real _)).1
  · exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      (hx'.trans_lt hc)

/-- **Small disjoint parts.** Let `μ` have no atoms. Take finitely many sets with a positive
measure, and weights that add up to one. Then there are disjoint subsets whose sizes are
proportional to the weights. -/
theorem exists_disjoint_subsets_measureReal_eq [IsFiniteMeasure μ] [NoAtoms μ] {ι : Type*}
    [Fintype ι] {A : ι → Set T} (hA : ∀ j, MeasurableSet (A j)) (hpos : ∀ j, 0 < μ.real (A j))
    {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1) :
    ∃ δ > 0, ∃ S : ι → Set T, (∀ j, S j ⊆ A j) ∧ (∀ j, MeasurableSet (S j)) ∧
      Pairwise (Function.onFun Disjoint S) ∧ ∀ j, μ.real (S j) = δ * w j := by
  classical
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw₁
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => μ.real (A j)
  let δ := μ.real (A j₀) / 2
  have hδ : 0 < δ := half_pos (hpos j₀)
  have key (s : Finset ι) : ∃ S : ι → Set T, (∀ j ∈ s, S j ⊆ A j ∧ MeasurableSet (S j) ∧
      μ.real (S j) = δ * w j) ∧ (s : Set ι).PairwiseDisjoint S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | insert k s hk ih =>
      obtain ⟨S, hS, hdisj⟩ := ih
      let B := ⋃ j ∈ s, S j
      have hB : MeasurableSet B := Finset.measurableSet_biUnion _ fun j hj => (hS j hj).2.1
      have hBδ : μ.real B ≤ δ := by
        refine (measureReal_biUnion_finset_le s S).trans ?_
        rw [Finset.sum_congr rfl fun j hj => (hS j hj).2.2, ← Finset.mul_sum]
        refine mul_le_of_le_one_right hδ.le ?_
        rw [← hw₁]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun j _ _ => hw₀ j
      have hwk : w k ≤ 1 := by
        rw [← hw₁]
        exact Finset.single_le_sum (fun j _ => hw₀ j) (Finset.mem_univ k)
      have hrest : δ * w k ≤ μ.real (A k \ B) := by
        have h₁ : μ.real (A k) ≤ μ.real (A k \ B) + μ.real B :=
          (measureReal_mono (by rw [sdiff_union_self]; exact subset_union_left)).trans
            (measureReal_union_le _ _)
        have h₂ := hj₀ k
        have h₃ : δ * w k ≤ δ := mul_le_of_le_one_right hδ.le hwk
        simp only [δ] at *
        linarith
      obtain ⟨S', hS', hm, hc⟩ := exists_subset_measureReal_eq ((hA k).diff hB)
        (mul_nonneg hδ.le (hw₀ k)) hrest
      have hne {j : ι} (hj : j ∈ s) : j ≠ k := ne_of_mem_of_not_mem hj hk
      refine ⟨Function.update S k S', fun j hj => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [Function.update_self]
          exact ⟨hS'.trans sdiff_subset, hm, hc⟩
        · rw [Function.update_of_ne (hne hj)]
          exact hS j hj
      · rw [Finset.coe_insert, pairwiseDisjoint_insert_of_notMem (by simpa using hk)]
        refine ⟨fun i hi j hj hij => ?_, fun j hj => ?_⟩
        · simp only [Function.onFun]
          rw [Function.update_of_ne (hne hi), Function.update_of_ne (hne hj)]
          exact hdisj hi hj hij
        · rw [Function.update_self, Function.update_of_ne (hne hj)]
          refine disjoint_left.2 fun t ht ht' => (hS' ht).2 ?_
          exact mem_biUnion (x := j) hj ht'
  obtain ⟨S, hS, hdisj⟩ := key Finset.univ
  exact ⟨δ, hδ, S, fun j => (hS j (Finset.mem_univ j)).1, fun j => (hS j (Finset.mem_univ j)).2.1,
    fun i j hij => hdisj (Finset.mem_coe.2 (Finset.mem_univ i))
      (Finset.mem_coe.2 (Finset.mem_univ j)) hij, fun j => (hS j (Finset.mem_univ j)).2.2⟩

end

end GameTheoryLib.MathlibExtras
