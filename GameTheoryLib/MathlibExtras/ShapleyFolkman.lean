module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-!
# The Shapley–Folkman theorem

Take a point in the convex hull of a sum of `n` sets in a space of dimension `d`. Then it is a sum
of `n` points, one from the convex hull of each set, and all but at most `d` of these points are in
the sets themselves (`exists_sum_eq_of_mem_convexHull_sum`). So a sum of many sets is almost convex,
even if the sets are not convex.

For the proof, add a coordinate for each set, and use Carathéodory's theorem. We get at most `n + d`
points. Each set needs at least one of them, so at most `d` sets need more than one.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, §5.1, names the theorem and uses it. The proof here is a standard one.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Finset
open scoped Pointwise

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- An affinely independent family of points in `E × (ι → ℝ)` whose second components are unit
vectors has at most `dim E + |ι|` points. -/
private theorem card_le_of_affineIndependent [FiniteDimensional ℝ E] [DecidableEq ι] {κ : Type*}
    [Fintype κ] {v : κ → E} {τ : κ → ι}
    (h : AffineIndependent ℝ fun k => (v k, (Pi.single (τ k) 1 : ι → ℝ))) :
    Fintype.card κ ≤ Module.finrank ℝ E + Fintype.card ι := by
  have hlin : LinearIndependent ℝ fun k => (v k, (Pi.single (τ k) 1 : ι → ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    refine h.eq_zero_of_sum_eq_zero (s := univ) ?_ hg k (mem_univ k)
    have h₂ := congrArg (fun q : E × (ι → ℝ) => ∑ i, q.2 i) hg
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Prod.snd_zero, Pi.zero_apply, sum_const_zero] at h₂
    rw [sum_comm] at h₂
    simpa [← mul_sum, Pi.single_apply] using h₂
  have := hlin.fintype_card_le_finrank
  rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at this

/-- **The Shapley–Folkman theorem.** Let `x` be in the convex hull of a sum of sets. Then `x` is a
sum of points from the convex hulls of the sets, and at most `dim E` of these points are not in the
sets themselves.

Reference: used in Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game
Theory* 1 (1992), ch. 14, §5.1. -/
theorem exists_sum_eq_of_mem_convexHull_sum [FiniteDimensional ℝ E] (s : ι → Set E) {x : E}
    (hx : x ∈ convexHull ℝ (∑ i, s i)) :
    ∃ y : ι → E, (∀ i, y i ∈ convexHull ℝ (s i)) ∧ ∑ i, y i = x ∧
      {i | y i ∉ s i}.ncard ≤ Module.finrank ℝ E := by
  classical
  rw [convexHull_sum, Set.mem_fintype_sum] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨a, ha, rfl, by simp [Set.eq_empty_of_isEmpty]⟩
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- Add a coordinate for each set.
  let T : Set (E × (ι → ℝ)) := ⋃ i, s i ×ˢ {Pi.single i 1}
  have hmem (i : ι) : (a i, (Pi.single i 1 : ι → ℝ)) ∈ convexHull ℝ T := by
    refine convexHull_mono (Set.subset_iUnion (fun i => s i ×ˢ {(Pi.single i 1 : ι → ℝ)}) i) ?_
    rw [convexHull_prod, convexHull_singleton]
    exact ⟨ha i, rfl⟩
  have havg : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (a i, (Pi.single i 1 : ι → ℝ)) ∈ convexHull ℝ T :=
    (convex_convexHull ℝ T).sum_mem (fun _ _ => by positivity) (by simp) fun i _ => hmem i
  obtain ⟨κ, _, q, w, hq, hind, hw, -, hsum⟩ := eq_pos_convex_span_of_mem_convexHull havg
  have hq' (k : κ) : ∃ i, (q k).1 ∈ s i ∧ (q k).2 = Pi.single i 1 := by
    simpa [T] using hq ⟨k, rfl⟩
  choose τ hτ hτ' using hq'
  have hqk (k : κ) : q k = ((q k).1, Pi.single (τ k) 1) := Prod.ext rfl (hτ' k)
  have hcard := card_le_of_affineIndependent (v := fun k => (q k).1) (τ := τ) (by
    rwa [← funext hqk])
  let c (k : κ) : ℝ := Fintype.card ι * w k
  have hc (k : κ) : 0 < c k := mul_pos hn (hw k)
  have hsum' : ∑ k, c k • q k = ∑ i, (a i, (Pi.single i 1 : ι → ℝ)) := by
    simp only [c, mul_smul]
    rw [← smul_sum, hsum, ← smul_sum, smul_inv_smul₀ hn.ne']
  have h₁ : ∑ k, c k • (q k).1 = ∑ i, a i := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hsum'
  have h₂ (i : ι) : ∑ k with τ k = i, c k = 1 := by
    have := congrFun (congrArg Prod.snd hsum') i
    simpa [Prod.snd_sum, Finset.sum_apply, hτ', Pi.single_apply, sum_filter, eq_comm] using this
  have hne (i : ι) : 1 ≤ #{k | τ k = i} := by
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    intro h
    have := h₂ i
    simp [h] at this
  refine ⟨fun i => ∑ k with τ k = i, c k • (q k).1, fun i => ?_, ?_, ?_⟩
  · refine (convex_convexHull ℝ (s i)).sum_mem (fun k _ => (hc k).le) (h₂ i) fun k hk => ?_
    exact subset_convexHull ℝ _ ((mem_filter.1 hk).2 ▸ hτ k)
  · exact (sum_fiberwise univ τ fun k => c k • (q k).1).trans h₁
  · -- A set that needs only one point contains this point.
    have hbad : {i | ∑ k with τ k = i, c k • (q k).1 ∉ s i} ⊆
        (({i | 2 ≤ #{k | τ k = i}} : Finset ι) : Set ι) := by
      intro i hi
      rw [mem_coe, mem_filter_univ]
      by_contra hlt
      obtain ⟨k, hk⟩ := card_eq_one.1 (le_antisymm (by lia) (hne i))
      have h₃ := h₂ i
      have h₄ : τ k = i := by simpa using hk.symm.subset (mem_singleton_self k)
      rw [hk, sum_singleton] at h₃
      refine hi ?_
      rw [hk, sum_singleton, h₃, one_smul]
      exact h₄ ▸ hτ k
    refine (Set.ncard_le_ncard hbad (finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    have h₃ : Fintype.card κ = ∑ i, #{k | τ k = i} :=
      card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)
    have h₄ : ∑ i : ι, (1 + if 2 ≤ #{k | τ k = i} then 1 else 0) ≤ ∑ i, #{k | τ k = i} :=
      sum_le_sum fun i _ => by
        have := hne i
        split_ifs <;> lia
    rw [sum_add_distrib, ← card_filter, sum_const, card_univ, smul_eq_mul, mul_one] at h₄
    lia

end

end GameTheoryLib.MathlibExtras
