module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edges of simple polytopes

A polytope in `n` dimensions is given by finitely many linear inequalities. It is *simple* if at
most `n` inequalities are tight at each point. Then the points with `n` tight inequalities are the
vertices. If one of these inequalities is dropped, one can walk along an edge to exactly one other
vertex (`exists_unique_other_vertex`).

Let the inequalities now come in pairs, one pair for each of `n` labels. Then the number of points
at which each pair has a tight inequality is even (`even_ncard_complementary`). This is the argument
of Lemke and Howson: drop a label `k`, and look at the vertices at which all other labels are
present. Each edge has two ends. A vertex with label `k` is on one edge, and a vertex without label
`k` is on two edges.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Finset Module

variable {ι κ : Type*} [Fintype κ]

/-- The points that satisfy all inequalities `f c z ≤ b c`. -/
@[expose]
def feasibleSet (f : κ → (ι → ℝ) →ₗ[ℝ] ℝ) (b : κ → ℝ) : Set (ι → ℝ) := {z | ∀ c, f c z ≤ b c}

open Classical in
/-- The inequalities that are equalities at `z`. -/
@[expose]
noncomputable def tightSet (f : κ → (ι → ℝ) →ₗ[ℝ] ℝ) (b : κ → ℝ) (z : ι → ℝ) : Finset κ :=
  univ.filter fun c => f c z = b c

variable {f : κ → (ι → ℝ) →ₗ[ℝ] ℝ} {b : κ → ℝ} {z : ι → ℝ} {c : κ}

@[simp]
theorem mem_tightSet : c ∈ tightSet f b z ↔ f c z = b c := by simp [tightSet]

omit [Fintype κ] in
/-- In a bounded direction, one can walk until some new inequality is tight. -/
private theorem exists_move [Finite κ] (hrec : ∀ d ≠ 0, ∃ c, 0 < f c d) (hz : z ∈ feasibleSet f b)
    {d : ι → ℝ} (hd : d ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ z + t • d ∈ feasibleSet f b ∧
      ∃ c, 0 < f c d ∧ f c (z + t • d) = b c := by
  have := Fintype.ofFinite κ
  classical
  obtain ⟨c₀, hc₀⟩ := hrec d hd
  obtain ⟨c, hc, hmin⟩ := exists_min_image (univ.filter fun c => 0 < f c d)
    (fun c => (b c - f c z) / f c d) ⟨c₀, by simpa using hc₀⟩
  simp only [mem_filter, mem_univ, true_and] at hc hmin
  have ht : 0 ≤ (b c - f c z) / f c d := div_nonneg (sub_nonneg.2 (hz c)) hc.le
  refine ⟨_, ht, fun e => ?_, c, hc, ?_⟩
  · rw [map_add, map_smul, smul_eq_mul]
    rcases lt_or_ge 0 (f e d) with he | he
    · have := (le_div_iff₀ he).1 (hmin e he)
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos ht he
      linarith [hz e]
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc.ne']
    ring

/-- At a vertex, the tight inequalities leave no direction free. -/
private theorem eq_zero_of_tight {n : ℕ} (hrec : ∀ d ≠ 0, ∃ c, 0 < f c d)
    (hn : ∀ z ∈ feasibleSet f b, #(tightSet f b z) ≤ n) (hz : z ∈ feasibleSet f b)
    (hcard : #(tightSet f b z) = n) {d : ι → ℝ} (h : ∀ c ∈ tightSet f b z, f c d = 0) : d = 0 := by
  by_contra hd
  obtain ⟨t, -, hz', c, hc, hc'⟩ := exists_move hrec hz hd
  have hsub : tightSet f b z ⊆ tightSet f b (z + t • d) := fun e he => by
    have := h e he
    rw [mem_tightSet] at he ⊢
    rw [map_add, map_smul, this, smul_zero, add_zero, he]
  exact (hn _ hz').not_gt (hcard ▸ card_lt_card ((ssubset_iff_of_subset hsub).2
    ⟨c, mem_tightSet.2 hc', fun h' => hc.ne' (h c h')⟩))

/-- There are only finitely many vertices. -/
theorem finite_vertices {n : ℕ} (hrec : ∀ d ≠ 0, ∃ c, 0 < f c d)
    (hn : ∀ z ∈ feasibleSet f b, #(tightSet f b z) ≤ n) :
    {z ∈ feasibleSet f b | #(tightSet f b z) = n}.Finite := by
  refine Set.Finite.of_injOn (f := tightSet f b) (t := Set.univ) (fun _ _ => Set.mem_univ _)
    (fun z hz w hw h => ?_) Set.finite_univ
  refine (sub_eq_zero.1 (eq_zero_of_tight hrec hn hz.1 hz.2 fun c hc => ?_)).symm
  have hc' : c ∈ tightSet f b w := h ▸ hc
  rw [mem_tightSet] at hc hc'
  rw [map_sub, hc, hc', sub_self]

/-- **An edge has two ends.** In a simple polytope, drop one of the tight inequalities at a vertex.
Then the other ones are tight at exactly one other vertex. -/
theorem exists_unique_other_vertex [Fintype ι] (hrec : ∀ d ≠ 0, ∃ c, 0 < f c d)
    (hn : ∀ z ∈ feasibleSet f b, #(tightSet f b z) ≤ Fintype.card ι) (hz : z ∈ feasibleSet f b)
    (hcard : #(tightSet f b z) = Fintype.card ι) {L : Finset κ} (hL : L ⊆ tightSet f b z)
    (hLcard : #L + 1 = Fintype.card ι) :
    ∃ w ≠ z, ∀ u, (u ∈ feasibleSet f b ∧ #(tightSet f b u) = Fintype.card ι ∧
      L ⊆ tightSet f b u) ↔ u = z ∨ u = w := by
  classical
  obtain ⟨k, hkL, hk⟩ : ∃ k, k ∉ L ∧ insert k L = tightSet f b z := by
    obtain ⟨k, hk, hkL⟩ := exists_mem_notMem_of_card_lt_card (by omega : #L < #(tightSet f b z))
    exact ⟨k, hkL, eq_of_subset_of_card_le (insert_subset hk hL)
      (by rw [card_insert_of_notMem hkL]; omega)⟩
  -- There is a direction that keeps all inequalities in `L`, and it leaves the last one.
  obtain ⟨d, hdL, hdk⟩ : ∃ d, (∀ c ∈ L, f c d = 0) ∧ f k d < 0 := by
    have hker : LinearMap.ker (LinearMap.pi fun c : L => f c) ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_coe]
      omega
    obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 hker
    have hdL (c) (hc : c ∈ L) : f c d = 0 := congrFun (LinearMap.mem_ker.1 hd) ⟨c, hc⟩
    have hdk : f k d ≠ 0 := fun h => hd0 (eq_zero_of_tight hrec hn hz hcard fun c hc => by
      rcases mem_insert.1 (hk ▸ hc) with rfl | hc
      exacts [h, hdL c hc])
    rcases lt_or_gt_of_ne hdk with h | h
    · exact ⟨d, hdL, h⟩
    · exact ⟨-d, fun c hc => by rw [map_neg, hdL c hc, neg_zero], by rw [map_neg]; linarith⟩
  have hd0 : d ≠ 0 := fun h => by simp [h] at hdk
  have hkz : f k z = b k := mem_tightSet.1 (hk ▸ mem_insert_self k L)
  have hLz (c) (hc : c ∈ L) : f c z = b c := mem_tightSet.1 (hL hc)
  obtain ⟨t, ht, hw, c, hc, hcw⟩ := exists_move hrec hz hd0
  have hcL : c ∉ L := fun h => hc.ne' (hdL c h)
  have hck : c ≠ k := fun h => (h ▸ hc).not_gt hdk
  have hcz : f c z ≠ b c := fun h => by
    rcases mem_insert.1 (hk ▸ mem_tightSet.2 h) with h | h
    exacts [hck h, hcL h]
  have ht' : 0 < t := ht.lt_of_ne fun h => hcz (by rwa [← h, zero_smul, add_zero] at hcw)
  have hLw : L ⊆ tightSet f b (z + t • d) := fun e he => by
    rw [mem_tightSet, map_add, map_smul, hdL e he, smul_zero, add_zero, hLz e he]
  refine ⟨z + t • d, fun h => hcz (h ▸ hcw), fun u => ⟨fun ⟨hu, hucard, hLu⟩ => ?_, ?_⟩⟩
  · -- All such points are on the line.
    obtain ⟨s, hs⟩ : ∃ s : ℝ, u = z + s • d := by
      refine ⟨f k (u - z) / f k d, ?_⟩
      have := eq_zero_of_tight hrec hn hz hcard (d := u - z - (f k (u - z) / f k d) • d)
        fun c hc => by
          rcases mem_insert.1 (hk ▸ hc) with rfl | hc
          · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hdk.ne, sub_self]
          · rw [map_sub, map_smul, hdL c hc, smul_zero, map_sub, mem_tightSet.1 (hLu hc),
              hLz c hc, sub_self, sub_zero]
      rw [sub_eq_zero, sub_eq_iff_eq_add'] at this
      exact this
    subst hs
    have hval (e : κ) (r : ℝ) : f e (z + r • d) = f e z + r * f e d := by
      rw [map_add, map_smul, smul_eq_mul]
    have hs₀ : 0 ≤ s := by
      have := hu k
      rw [hval, hkz] at this
      by_contra! h
      linarith [mul_pos_of_neg_of_neg h hdk]
    have hst : s ≤ t := by
      have := hu c
      rw [← hcw, hval, hval] at this
      exact le_of_mul_le_mul_right (by linarith) hc
    rcases hs₀.eq_or_lt with rfl | hs₀
    · left
      rw [zero_smul, add_zero]
    rcases hst.eq_or_lt with rfl | hst
    · exact .inr rfl
    -- Between the two ends, no other inequality is tight.
    exfalso
    obtain ⟨e, he, heL⟩ := exists_mem_notMem_of_card_lt_card
      (by omega : #L < #(tightSet f b (z + s • d)))
    have h₁ := mem_tightSet.1 he
    have h₂ := hz e
    have h₃ := hw e
    rw [hval] at h₁ h₃
    have hg₀ : 0 ≤ f e d := by
      by_contra! h
      linarith [mul_neg_of_pos_of_neg hs₀ h]
    have hg₁ : f e d ≤ 0 := by
      by_contra! h
      linarith [mul_lt_mul_of_pos_right hst h]
    have hg := le_antisymm hg₁ hg₀
    rw [hg, mul_zero, add_zero] at h₁
    rcases mem_insert.1 (hk ▸ mem_tightSet.2 h₁) with rfl | h
    exacts [hdk.ne hg, heL h]
  · rintro (rfl | rfl)
    · exact ⟨hz, hcard, hL⟩
    · refine ⟨hw, (hn _ hw).antisymm ?_, hLw⟩
      rw [← hLcard, ← card_insert_of_notMem hcL]
      exact card_le_card (insert_subset (mem_tightSet.2 hcw) hLw)

/-- **Complementary points come in pairs.** In a simple polytope, let the inequalities come in
pairs, one pair for each dimension. Then the number of points at which each pair has a tight
inequality is finite and even.

Reference: von Stengel, *Computing Equilibria for Two-Person Games*, in: *Handbook of Game Theory* 3
(2002), ch. 45, Theorem 2.8. -/
theorem even_ncard_complementary [Fintype ι] [Nonempty ι] {f : ι × Bool → (ι → ℝ) →ₗ[ℝ] ℝ}
    {b : ι × Bool → ℝ} (hrec : ∀ d ≠ 0, ∃ c, 0 < f c d)
    (hn : ∀ z ∈ feasibleSet f b, #(tightSet f b z) ≤ Fintype.card ι) :
    {z ∈ feasibleSet f b | ∀ i, ∃ β, f (i, β) z = b (i, β)}.Finite ∧
      Even {z ∈ feasibleSet f b | ∀ i, ∃ β, f (i, β) z = b (i, β)}.ncard := by
  classical
  let m (z : ι → ℝ) (i : ι) : Finset Bool := univ.filter fun β => f (i, β) z = b (i, β)
  have hm (z : ι → ℝ) : #(tightSet f b z) = ∑ i, #(m z i) := by
    simp only [tightSet, m, card_filter, Fintype.sum_prod_type]
  have hfull {z} (hz : z ∈ feasibleSet f b) (h : ∀ i, ∃ β, f (i, β) z = b (i, β)) :
      #(tightSet f b z) = Fintype.card ι ∧ ∀ i, #(m z i) = 1 := by
    have h₁ (i) (_ : i ∈ univ) : 1 ≤ #(m z i) := by
      obtain ⟨β, hβ⟩ := h i
      exact card_pos.2 ⟨β, by simpa [m] using hβ⟩
    have h₂ : ∑ _i : ι, 1 = Fintype.card ι := by simp
    have h₃ : #(tightSet f b z) = Fintype.card ι :=
      (hn z hz).antisymm (by rw [← h₂, hm]; exact sum_le_sum h₁)
    exact ⟨h₃, fun i => ((sum_eq_sum_iff_of_le h₁).1 (by rw [h₂, ← hm, h₃]) i (mem_univ i)).symm⟩
  obtain ⟨k⟩ := ‹Nonempty ι›
  -- The vertices at which all labels except possibly `k` are present.
  have hV := finite_vertices hrec hn
  let W : Finset (ι → ℝ) := hV.toFinset.filter fun z => ∀ i ≠ k, ∃ β, f (i, β) z = b (i, β)
  have hW {z} : z ∈ W ↔ (z ∈ feasibleSet f b ∧ #(tightSet f b z) = Fintype.card ι) ∧
      ∀ i ≠ k, ∃ β, f (i, β) z = b (i, β) := by simp [W]
  have hset : {z ∈ feasibleSet f b | ∀ i, ∃ β, f (i, β) z = b (i, β)} =
      (W.filter fun z => ∀ i, ∃ β, f (i, β) z = b (i, β) : Finset (ι → ℝ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, coe_filter, hW]
    exact ⟨fun h => ⟨⟨⟨h.1, (hfull h.1 h.2).1⟩, fun i _ => h.2 i⟩, h.2⟩,
      fun h => ⟨h.1.1.1, h.2⟩⟩
  rw [hset, Set.ncard_coe_finset]
  refine ⟨finite_toSet _, ?_⟩
  -- An edge chooses an inequality for each label except `k`.
  let r (z : ι → ℝ) (s : {i // i ≠ k} → Bool) : Prop :=
    ∀ i : {i // i ≠ k}, f (i, s i) z = b (i, s i)
  have hcount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := univ) r
  have hright : Even (∑ s ∈ univ, #(bipartiteBelow r W s)) := by
    refine even_sum _ fun s _ => ?_
    rcases (bipartiteBelow r W s).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · simp [h]
    · rw [mem_bipartiteBelow, hW] at hz
      let L : Finset (ι × Bool) := univ.image fun i : {i // i ≠ k} => ((i : ι), s i)
      have hLcard : #L + 1 = Fintype.card ι := by
        rw [card_image_of_injective _ fun i j h => Subtype.ext (congrArg Prod.fst h), card_univ,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have := Fintype.card_pos_iff.2 ⟨k⟩
        omega
      have hL (u : ι → ℝ) : L ⊆ tightSet f b u ↔ r u s := by
        simp [L, image_subset_iff, r]
      obtain ⟨w, hw, huniq⟩ := exists_unique_other_vertex hrec hn hz.1.1.1 hz.1.1.2
        ((hL z).2 hz.2) hLcard
      have : bipartiteBelow r W s = {z, w} := by
        ext u
        rw [mem_bipartiteBelow, hW, mem_insert, mem_singleton, ← huniq, hL]
        exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩,
          fun h => ⟨⟨⟨h.1, h.2.1⟩, fun i hi => ⟨_, h.2.2 ⟨i, hi⟩⟩⟩, h.2.2⟩⟩
      rw [this, card_pair hw.symm]
      exact even_two
  rw [← hcount, ← Nat.not_odd_iff_even, odd_sum_iff_odd_card_odd, Nat.not_odd_iff_even] at hright
  convert hright using 3 with z hz
  have hr : #(bipartiteAbove r univ z) = ∏ i : {i // i ≠ k}, #(m z i) := by
    rw [← Fintype.card_piFinset]
    congr 1
    ext s
    simp [bipartiteAbove, r, m, Fintype.mem_piFinset]
  rw [hr]
  obtain ⟨⟨hz₁, hz₂⟩, hz₃⟩ := hW.1 hz
  constructor
  · intro h
    have h₁ : ∏ i : {i // i ≠ k}, #(m z i) = 1 := prod_eq_one fun i _ => (hfull hz₁ h).2 i
    exact h₁ ▸ odd_one
  · intro h
    by_contra hne
    -- If label `k` is missing, then another label is there twice.
    have hk : #(m z k) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro β _ hβ
      exact hne fun i => if hi : i = k then hi ▸ ⟨β, hβ⟩ else hz₃ i hi
    obtain ⟨i, hi⟩ : ∃ i : {i // i ≠ k}, 1 < #(m z i) := by
      by_contra! hle
      have h₁ := hm z
      rw [hz₂, ← add_sum_erase _ _ (mem_univ k), hk, zero_add] at h₁
      have h₂ : ∑ i ∈ univ.erase k, #(m z i) ≤ ∑ _i ∈ univ.erase k, 1 :=
        sum_le_sum fun i hi => hle ⟨i, ne_of_mem_erase hi⟩
      rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ k), card_univ] at h₂
      have := Fintype.card_pos_iff.2 ⟨k⟩
      omega
    have h₂ : #(m z i) = 2 := le_antisymm ((card_le_univ _).trans (by simp)) hi
    refine Nat.not_odd_iff_even.2 ?_ h
    exact (even_iff_two_dvd.2 (h₂ ▸ dvd_prod_of_mem (fun i : {i // i ≠ k} => #(m z i))
      (mem_univ i)))

end

end GameTheoryLib.MathlibExtras
