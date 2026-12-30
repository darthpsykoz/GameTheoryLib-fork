module

public import GameTheoryLib.Coalitional.Nucleolus
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The least core

In the `ε`-core, all players share their worth, and each other coalition gets at least its worth
minus `ε`. We can think of `ε` as the cost of leaving the other players. The core is the `0`-core.
With at least two players, there is a smallest `ε` for which the `ε`-core is not empty. This is the
least core. It lies in the core if the core is not empty.

The prenucleolus lies in every nonempty `ε`-core, so it lies in the least core. The nucleolus has to
give every player at least what they are worth alone. It lies in every `ε`-core that contains an
imputation.
-/

open Set

namespace GameTheoryLib.CoalitionalGame

public section

open MathlibExtras

variable {N : Type*} [Fintype N]

/-- The **`ε`-core**: all players share their worth, and each other nonempty coalition gets at least
its worth minus `ε`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.33. -/
@[expose]
def epsilonCore (G : CoalitionalGame N ℝ) (ε : ℝ) : Set (N → ℝ) :=
  {x | ∑ i, x i = G.worth Finset.univ ∧
    ∀ S : Finset N, S.Nonempty → S ≠ Finset.univ → G.worth S - ε ≤ ∑ i ∈ S, x i}

/-- The smallest `ε` for which the `ε`-core is not empty.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.33. -/
@[expose]
noncomputable def leastCoreValue (G : CoalitionalGame N ℝ) : ℝ :=
  sInf {ε | (G.epsilonCore ε).Nonempty}

/-- The **least core** is the `ε`-core for the smallest `ε` for which it is not empty.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.33. -/
@[expose]
noncomputable def leastCore (G : CoalitionalGame N ℝ) : Set (N → ℝ) :=
  G.epsilonCore G.leastCoreValue

variable {G : CoalitionalGame N ℝ} {ε δ : ℝ} {x : N → ℝ}

/-- The core is the `ε`-core for `ε = 0`. -/
theorem epsilonCore_zero (G : CoalitionalGame N ℝ) : G.epsilonCore 0 = G.core := by
  ext x
  refine and_congr_right fun hx => ⟨fun h S => ?_, fun h S _ _ => (sub_zero _).trans_le (h S)⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rcases eq_or_ne S Finset.univ with rfl | hS'
  · exact hx.ge
  · simpa using h S hS hS'

theorem epsilonCore_mono (h : ε ≤ δ) : G.epsilonCore ε ⊆ G.epsilonCore δ :=
  fun _ hx => ⟨hx.1, fun S hS hS' => (sub_le_sub_left h _).trans (hx.2 S hS hS')⟩

theorem convex_epsilonCore (G : CoalitionalGame N ℝ) (ε : ℝ) : Convex ℝ (G.epsilonCore ε) := by
  intro x hx y hy a b ha hb hab
  have hsum (S : Finset N) : ∑ i ∈ S, (a • x + b • y) i = a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨?_, fun S hS hS' => ?_⟩
  · rw [hsum, hx.1, hy.1, ← add_mul, hab, one_mul]
  · rw [hsum]
    calc G.worth S - ε = a * (G.worth S - ε) + b * (G.worth S - ε) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 S hS hS') ha)
          (mul_le_mul_of_nonneg_left (hy.2 S hS hS') hb)

/-- The `ε`-core is compact.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.33 (a). -/
theorem isCompact_epsilonCore (G : CoalitionalGame N ℝ) (ε : ℝ) : IsCompact (G.epsilonCore ε) := by
  classical
  have hcont (S : Finset N) : Continuous fun x : N → ℝ => ∑ i ∈ S, x i :=
    continuous_finsetSum S fun i _ => continuous_apply i
  have hclosed : IsClosed (G.epsilonCore ε) := by
    have h : IsClosed {x : N → ℝ | ∀ S : Finset N, S.Nonempty → S ≠ Finset.univ →
        G.worth S - ε ≤ ∑ i ∈ S, x i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (hcont S)
    exact (isClosed_eq (hcont Finset.univ) continuous_const).inter h
  -- The lower bounds for a single player and for all other players give two-sided bounds.
  have hlow {y : N → ℝ} (hy : y ∈ G.epsilonCore ε) {S : Finset N} (hS : S.Nonempty) :
      G.worth S - |ε| ≤ ∑ i ∈ S, y i := by
    rcases eq_or_ne S Finset.univ with rfl | hS'
    · linarith [hy.1, abs_nonneg ε]
    · linarith [hy.2 S hS hS', le_abs_self ε]
  refine (isCompact_Icc (a := fun i => G.worth {i} - |ε|)
    (b := fun i => G.worth Finset.univ - G.worth (Finset.univ.erase i) + |ε|)).of_isClosed_subset
      hclosed fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · simpa using hlow hx (Finset.singleton_nonempty i)
  · have h := Finset.add_sum_erase _ x (Finset.mem_univ i)
    rw [hx.1] at h
    change x i ≤ G.worth Finset.univ - G.worth (Finset.univ.erase i) + |ε|
    rcases (Finset.univ.erase i).eq_empty_or_nonempty with h' | h'
    · rw [h', Finset.sum_empty] at h
      rw [h', G.worth_empty]
      linarith [abs_nonneg ε]
    · linarith [hlow hx h']

/-- If `y` lies in the `ε`-core and `x` does not, then the excesses of `y` are better. -/
private theorem sortedValues_lt_of_mem_epsilonCore {y : N → ℝ} (hy : y ∈ G.epsilonCore ε)
    (hx : ∑ i, x i = G.worth Finset.univ) (hx' : x ∉ G.epsilonCore ε) :
    sortedValues (G.excess y) < sortedValues (G.excess x) := by
  classical
  have : ∃ S : Finset N, S.Nonempty ∧ S ≠ Finset.univ ∧ ε < G.excess x S := by
    by_contra! h
    refine hx' ⟨hx, fun S hS hS' => ?_⟩
    have := h S hS hS'
    rw [excess] at this
    linarith
  obtain ⟨S, hS, hS', hlt⟩ := this
  have huniv {z : N → ℝ} (hz : ∑ i, z i = G.worth Finset.univ) : G.excess z Finset.univ = 0 := by
    rw [excess, hz, sub_self]
  -- Compare the coalitions on which the excess of `x` is at least the one of `S`.
  have hproper {T : Finset N} (hT : T.Nonempty) (hT' : T ≠ Finset.univ) :
      G.excess y T < G.excess x S := by
    have := hy.2 T hT hT'
    refine lt_of_le_of_lt ?_ hlt
    rw [excess]
    linarith
  let D : Finset (Finset N) := {T | G.excess x S ≤ G.excess x T}
  have hD {T : Finset N} : T ∈ D ↔ G.excess x S ≤ G.excess x T := by simp [D]
  have hle (T : Finset N) (hT : T ∈ D) : G.excess y T ≤ G.excess x T := by
    rcases T.eq_empty_or_nonempty with rfl | hT₀
    · simp
    rcases eq_or_ne T Finset.univ with rfl | hT₁
    · rw [huniv hy.1, huniv hx]
    · exact ((hproper hT₀ hT₁).trans_le (hD.1 hT)).le
  refine sortedValues_lt_of_forall (D := D) hle ⟨S, hD.2 le_rfl, hproper hS hS'⟩ fun T hT R hR => ?_
  have hT := lt_of_not_ge (mt hD.2 hT)
  refine lt_of_lt_of_le ?_ (hD.1 hR)
  rcases T.eq_empty_or_nonempty with rfl | hT₀
  · simpa using hT
  rcases eq_or_ne T Finset.univ with rfl | hT₁
  · rwa [huniv hx, ← huniv hy.1] at hT
  · exact hproper hT₀ hT₁

/-- **The prenucleolus lies in every nonempty `ε`-core.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 21.27, which states this for
the nucleolus. That can fail, see `plans/MSZ20-errata.md`. -/
theorem mem_epsilonCore_of_mem_prenucleolus (h : (G.epsilonCore ε).Nonempty)
    (hx : x ∈ G.prenucleolus) : x ∈ G.epsilonCore ε := by
  obtain ⟨y, hy⟩ := h
  by_contra hx'
  exact (hx.2 y hy.1).not_gt (sortedValues_lt_of_mem_epsilonCore hy hx.1 hx')

/-- The nucleolus lies in every `ε`-core that contains an imputation.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 21.27, which has no condition
on imputations. It can fail then, see `plans/MSZ20-errata.md`. -/
theorem mem_epsilonCore_of_mem_nucleolus (h : (G.epsilonCore ε ∩ G.imputations).Nonempty)
    (hx : x ∈ G.nucleolus) : x ∈ G.epsilonCore ε := by
  obtain ⟨y, hy, hy'⟩ := h
  by_contra hx'
  exact (hx.2 y hy').not_gt (sortedValues_lt_of_mem_epsilonCore hy hx.1.1 hx')

/-- With at least two players, there is a smallest `ε` for which the `ε`-core is not empty.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.33 (b). -/
theorem isLeast_leastCoreValue [Nontrivial N] (G : CoalitionalGame N ℝ) :
    IsLeast {ε | (G.epsilonCore ε).Nonempty} G.leastCoreValue := by
  classical
  obtain ⟨x, hx, -⟩ := G.existsUnique_mem_prenucleolus
  obtain ⟨i⟩ : Nonempty N := inferInstance
  let P : Finset (Finset N) := {S | S.Nonempty ∧ S ≠ Finset.univ}
  have hP {S : Finset N} : S ∈ P ↔ S.Nonempty ∧ S ≠ Finset.univ := by simp [P]
  have hPne : P.Nonempty := by
    refine ⟨{i}, hP.2 ⟨Finset.singleton_nonempty i, fun h => ?_⟩⟩
    obtain ⟨j, hj⟩ := exists_ne i
    exact hj (Finset.mem_singleton.1 (h ▸ Finset.mem_univ j))
  -- The largest excess of the prenucleolus is the smallest possible `ε`.
  obtain ⟨S, hS, hmax⟩ := P.exists_max_image (G.excess x) hPne
  have hleast : IsLeast {ε | (G.epsilonCore ε).Nonempty} (G.excess x S) := by
    refine ⟨⟨x, hx.1, fun T hT hT' => ?_⟩, fun ε hε => ?_⟩
    · have := hmax T (hP.2 ⟨hT, hT'⟩)
      rw [excess] at this
      linarith
    · have := (mem_epsilonCore_of_mem_prenucleolus hε hx).2 S (hP.1 hS).1 (hP.1 hS).2
      rw [excess]
      linarith
  rwa [leastCoreValue, hleast.csInf_eq]

/-- The least core is not empty.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.33 (b). -/
theorem leastCore_nonempty [Nontrivial N] (G : CoalitionalGame N ℝ) : G.leastCore.Nonempty :=
  G.isLeast_leastCoreValue.1

/-- The prenucleolus lies in the least core. -/
theorem mem_leastCore_of_mem_prenucleolus [Nontrivial N] (hx : x ∈ G.prenucleolus) :
    x ∈ G.leastCore :=
  mem_epsilonCore_of_mem_prenucleolus G.leastCore_nonempty hx

/-- The core is not empty if and only if the smallest `ε` is not positive. -/
theorem core_nonempty_iff_leastCoreValue_nonpos [Nontrivial N] :
    G.core.Nonempty ↔ G.leastCoreValue ≤ 0 := by
  rw [← epsilonCore_zero]
  exact ⟨fun h => G.isLeast_leastCoreValue.2 h, fun h => G.leastCore_nonempty.mono
    (epsilonCore_mono h)⟩

/-- If the core is not empty, it contains the least core. -/
theorem leastCore_subset_core [Nontrivial N] (h : G.core.Nonempty) : G.leastCore ⊆ G.core := by
  rw [← epsilonCore_zero]
  exact epsilonCore_mono (core_nonempty_iff_leastCoreValue_nonpos.1 h)

end

end GameTheoryLib.CoalitionalGame
