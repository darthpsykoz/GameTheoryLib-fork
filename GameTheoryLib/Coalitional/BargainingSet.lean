module

public import GameTheoryLib.Coalitional.CoalitionStructure
public import GameTheoryLib.Coalitional.Nucleolus

import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bargaining set

The players form a coalition structure, and every coalition of it shares its worth. A player `k` can
object against another member `l` of the same coalition: there is a coalition with `k` but without
`l` whose members can all get more. Player `l` can answer with a coalition with `l` but without `k`
that gives its members at least what they have now, and at least what the objection promises them.
The bargaining set contains the imputations at which every objection has such an answer.

It contains the core and the nucleolus. So it is not empty if there are any imputations, even if
the core is empty. For the coalition of all players, it is equal to the core if the game is convex
or if there is a veto player.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- An **objection** of player `k` against player `l` at `x`: the members of the coalition `C`,
which contains `k` but not `l`, can share its worth such that all of them get more than at `x`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 20.3. -/
@[expose]
def IsObjection (G : CoalitionalGame N ℝ) (x : N → ℝ) (k l : N) (C : Finset N) (y : N → ℝ) :
    Prop :=
  k ∈ C ∧ l ∉ C ∧ ∑ i ∈ C, y i = G.worth C ∧ ∀ i ∈ C, x i < y i

/-- A **counterobjection** of player `l` to the objection `(C, y)` of player `k`: the members of the
coalition `D`, which contains `l` but not `k`, can share its worth such that nobody gets less than
at `x`, and nobody in `C` gets less than at `y`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 20.7. -/
@[expose]
def IsCounterobjection (G : CoalitionalGame N ℝ) (x : N → ℝ) (k l : N) (C : Finset N) (y : N → ℝ)
    (D : Finset N) (z : N → ℝ) : Prop :=
  l ∈ D ∧ k ∉ D ∧ ∑ i ∈ D, z i = G.worth D ∧ (∀ i ∈ D \ C, x i ≤ z i) ∧ ∀ i ∈ D ∩ C, y i ≤ z i

/-- An objection is justified if there is no counterobjection.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 20.9. -/
@[expose]
def IsJustifiedObjection (G : CoalitionalGame N ℝ) (x : N → ℝ) (k l : N) (C : Finset N)
    (y : N → ℝ) : Prop :=
  G.IsObjection x k l C y ∧ ¬ ∃ D z, G.IsCounterobjection x k l C y D z

/-- The **bargaining set** for a coalition structure: the imputations at which no player has a
justified objection against a member of the same coalition.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 20.10. -/
@[expose]
def bargainingSet (G : CoalitionalGame N ℝ) (P : Finpartition (Finset.univ : Finset N)) :
    Set (N → ℝ) :=
  {x ∈ G.imputationsFor P | ∀ B ∈ P.parts, ∀ k ∈ B, ∀ l ∈ B, ∀ C y,
    ¬ G.IsJustifiedObjection x k l C y}

variable {G : CoalitionalGame N ℝ} {P : Finpartition (Finset.univ : Finset N)} {x y : N → ℝ}
  {k l : N} {C : Finset N}

omit [Fintype N] [DecidableEq N] in
/-- Only coalitions with a positive excess can be used for an objection. -/
theorem IsObjection.excess_pos (h : G.IsObjection x k l C y) : 0 < G.excess x C := by
  rw [excess, ← h.2.2.1, ← Finset.sum_sub_distrib]
  exact Finset.sum_pos (fun i hi => sub_pos.2 (h.2.2.2 i hi)) ⟨k, h.1⟩

omit [Fintype N] [DecidableEq N] in
private theorem exists_isObjection (hk : k ∈ C) (hl : l ∉ C) (h : 0 < G.excess x C) :
    ∃ y, G.IsObjection x k l C y := by
  have hC : (0 : ℝ) < C.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨k, hk⟩)
  refine ⟨fun i => x i + G.excess x C / C.card, hk, hl, ?_, fun i _ => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hC.ne', excess]
    ring
  · exact lt_add_of_pos_right _ (div_pos h hC)

/-- At a vector in the core there are no objections. -/
theorem not_isObjection_of_mem_coreFor (hx : x ∈ G.coreFor P) : ¬ G.IsObjection x k l C y :=
  fun h => h.excess_pos.not_ge (sub_nonpos.2 (hx.2 C))

/-- The bargaining set contains the core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 20.12. -/
theorem coreFor_subset_bargainingSet : G.coreFor P ⊆ G.bargainingSet P :=
  fun _ hx => ⟨coreFor_subset_imputationsFor hx,
    fun _ _ _ _ _ _ _ _ h => not_isObjection_of_mem_coreFor hx h.1⟩

/-- If there are no objections, then a coalition with a positive excess consists of whole coalitions
of the structure. So its members get what these coalitions are worth. -/
private theorem sum_eq_of_forall_not_isObjection {x' : N → ℝ}
    (h : ∀ B ∈ P.parts, ∀ k ∈ B, ∀ l ∈ B, ∀ C y, ¬ G.IsObjection x k l C y)
    (hC : 0 < G.excess x C) (hx : ∀ B ∈ P.parts, ∑ i ∈ B, x i = G.worth B)
    (hx' : ∀ B ∈ P.parts, ∑ i ∈ B, x' i = G.worth B) : ∑ i ∈ C, x i = ∑ i ∈ C, x' i := by
  have key (x : N → ℝ) : ∑ i ∈ C, x i = ∑ B ∈ P.parts, ∑ i ∈ B, if i ∈ C then x i else 0 := by
    rw [← sum_eq_sum_parts, Finset.sum_ite_mem, Finset.univ_inter]
  rw [key, key]
  refine Finset.sum_congr rfl fun B hB => ?_
  by_cases hBC : ∃ k ∈ B, k ∈ C
  · obtain ⟨k, hk, hkC⟩ := hBC
    have hsub (l) (hl : l ∈ B) : l ∈ C := by
      by_contra hlC
      obtain ⟨y, hy⟩ := exists_isObjection hkC hlC hC
      exact h B hB k hk l hl C y hy
    rw [Finset.sum_congr rfl fun l hl => ite_eq_left (hsub l hl),
      Finset.sum_congr rfl fun l hl => ite_eq_left (hsub l hl), hx B hB, hx' B hB]
  · push Not at hBC
    rw [Finset.sum_congr rfl fun l hl => ite_eq_right (hBC l hl),
      Finset.sum_congr rfl fun l hl => ite_eq_right (hBC l hl)]

/-- If the core is not empty, then it contains exactly the imputations without objections.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 20.6. -/
theorem mem_coreFor_iff_forall_not_isObjection (hne : (G.coreFor P).Nonempty) :
    x ∈ G.coreFor P ↔ x ∈ G.imputationsFor P ∧
      ∀ B ∈ P.parts, ∀ k ∈ B, ∀ l ∈ B, ∀ C y, ¬ G.IsObjection x k l C y := by
  refine ⟨fun hx => ⟨coreFor_subset_imputationsFor hx,
    fun _ _ _ _ _ _ _ _ => not_isObjection_of_mem_coreFor hx⟩, fun ⟨hx, h⟩ => ⟨hx.1, fun S => ?_⟩⟩
  obtain ⟨c, hc⟩ := hne
  by_contra! hS
  exact hS.not_ge ((hc.2 S).trans_eq
    (sum_eq_of_forall_not_isObjection h (sub_pos.2 hS) hx.1 hc.1).symm)

omit [DecidableEq N] in
/-- For the coalition of all players, the core contains exactly the imputations without objections,
even if it is empty.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 20.5. -/
theorem mem_core_iff_forall_not_isObjection :
    x ∈ G.core ↔ x ∈ G.imputations ∧ ∀ k l C y, ¬ G.IsObjection x k l C y := by
  classical
  constructor
  · intro hx
    rw [← coreFor_top] at hx
    exact ⟨imputationsFor_top G ▸ coreFor_subset_imputationsFor hx,
      fun _ _ _ _ => not_isObjection_of_mem_coreFor hx⟩
  · refine fun ⟨hx, h⟩ => ⟨hx.1, fun S => ?_⟩
    by_contra! hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp at hS
    · have hu (l : N) : l ∈ S := by
        by_contra hl
        obtain ⟨y, hy⟩ := exists_isObjection hk hl (sub_pos.2 hS)
        exact h k l S y hy
      rw [Finset.eq_univ_iff_forall.2 hu, hx.1] at hS
      exact hS.false

omit [Fintype N] in
/-- If player `k` has a justified objection with the coalition `C`, then all coalitions with `l` but
without `k` have a smaller excess.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 20.14. -/
theorem IsJustifiedObjection.excess_lt (h : G.IsJustifiedObjection x k l C y) {D : Finset N}
    (hl : l ∈ D) (hk : k ∉ D) : G.excess x D < G.excess x C := by
  obtain ⟨⟨hkC, hlC, hy, hlt⟩, hno⟩ := h
  by_contra! hle
  -- Player `l` keeps what remains if all others get what they ask for.
  let w (i : N) : ℝ := if i ∈ C then y i else x i
  let z : N → ℝ := Function.update w l (G.worth D - ∑ i ∈ D.erase l, w i)
  have hz (i : N) (hi : i ≠ l) : z i = w i := Function.update_of_ne hi _ _
  have hzl : z l = G.worth D - ∑ i ∈ D.erase l, w i := Function.update_self _ _ _
  have hw : ∑ i ∈ D, w i ≤ ∑ i ∈ D, x i + G.excess x C := by
    have h₁ : ∑ i ∈ D, (w i - x i) = ∑ i ∈ D ∩ C, (y i - x i) := by
      rw [← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ C <;> simp [w, hi]
    have h₂ : ∑ i ∈ D ∩ C, (y i - x i) ≤ ∑ i ∈ C, (y i - x i) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun i hi _ => (sub_pos.2 (hlt i hi)).le
    rw [← h₁, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hy] at h₂
    simp only [excess]
    linarith
  have hwl : w l = x l := by simp [w, hlC]
  refine hno ⟨D, z, hl, hk, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← Finset.add_sum_erase _ _ hl, hzl,
      Finset.sum_congr rfl fun i hi => hz i (Finset.ne_of_mem_erase hi)]
    ring
  · rw [Finset.mem_sdiff] at hi
    by_cases hil : i = l
    · subst hil
      rw [hzl]
      rw [← Finset.add_sum_erase _ _ hl, hwl] at hw
      simp only [excess] at hle hw
      linarith
    · rw [hz i hil]
      simp [w, hi.2]
  · rw [Finset.mem_inter] at hi
    rw [hz i fun h => hlC (h ▸ hi.2)]
    simp [w, hi.2]

omit [Fintype N] in
/-- Two players cannot have justified objections against each other.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 20.4. -/
theorem IsJustifiedObjection.not_symm (h : G.IsJustifiedObjection x k l C y) {D : Finset N}
    {z : N → ℝ} : ¬ G.IsJustifiedObjection x l k D z :=
  fun h' => (h.excess_lt h'.1.1 h'.1.2.1).asymm (h'.excess_lt h.1.1 h.1.2.1)

/-- At the nucleolus for a coalition structure, let the players `k` and `l` be in the same
coalition, and let `l` get more than the own worth. Then `l` has at least as strong complaints
against `k` as `k` against `l`. -/
theorem exists_excess_le_of_mem_nucleolusOn (hx : x ∈ G.nucleolusOn (G.imputationsFor P))
    {B : Finset N} (hB : B ∈ P.parts) (hk : k ∈ B) (hl : l ∈ B) (hxl : G.worth {l} < x l)
    (hkC : k ∈ C) (hlC : l ∉ C) : ∃ D, l ∈ D ∧ k ∉ D ∧ G.excess x C ≤ G.excess x D := by
  by_contra! h
  have hkl : k ≠ l := fun h' => hlC (h' ▸ hkC)
  -- Player `l` pays a small amount to player `k`.
  obtain ⟨D₀, hD₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun D : Finset N => l ∈ D ∧ k ∉ D) (G.excess x)
    ⟨{l}, by simpa using hkl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD₀ hmax
  have hlt := h D₀ hD₀.1 hD₀.2
  let ε := min ((G.excess x C - G.excess x D₀) / 2) (x l - G.worth {l})
  have hε : 0 < ε := lt_min (half_pos (sub_pos.2 hlt)) (sub_pos.2 hxl)
  have hε₁ : ε ≤ (G.excess x C - G.excess x D₀) / 2 := min_le_left _ _
  have hε₂ : ε ≤ x l - G.worth {l} := min_le_right _ _
  let z (i : N) : ℝ := x i + (if i = k then ε else 0) - if i = l then ε else 0
  have hsum (S : Finset N) : ∑ i ∈ S, z i =
      ∑ i ∈ S, x i + (if k ∈ S then ε else 0) - if l ∈ S then ε else 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hexc (S : Finset N) : G.excess z S =
      G.excess x S - (if k ∈ S then ε else 0) + if l ∈ S then ε else 0 := by
    simp only [excess, hsum]
    ring
  have hz : z ∈ G.imputationsFor P := by
    refine ⟨fun A hA => ?_, fun i => ?_⟩
    · have : k ∈ A ↔ l ∈ A := ⟨fun h => P.eq_of_mem_parts hB hA hk h ▸ hl,
        fun h => P.eq_of_mem_parts hB hA hl h ▸ hk⟩
      rw [hsum, ← hx.1.1 A hA]
      simp [this]
    · by_cases hil : i = l
      · subst hil
        simp only [z, hkl.symm, ↓reduceIte]
        linarith
      · have := hx.1.2 i
        simp only [z, hil, ↓reduceIte]
        split <;> linarith
  refine (hx.2 z hz).not_gt (MathlibExtras.sortedValues_lt_of_forall
    (D := Finset.univ.filter fun S => G.excess x C ≤ G.excess x S) ?_ ⟨C, by simp, ?_⟩ ?_)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [hexc]
    by_cases hkS : k ∈ S <;> by_cases hlS : l ∈ S <;> simp only [hkS, hlS, ↓reduceIte]
    · linarith
    · linarith
    · exact absurd (h S hlS hkS) hS.not_gt
    · linarith
  · rw [hexc]
    simp only [hkC, hlC, ↓reduceIte]
    linarith
  · intro S hS T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS hT
    rw [hexc]
    refine lt_of_lt_of_le ?_ hT
    by_cases hkS : k ∈ S <;> by_cases hlS : l ∈ S <;> simp only [hkS, hlS, ↓reduceIte]
    · linarith
    · linarith
    · have := hmax S ⟨hlS, hkS⟩
      linarith
    · linarith

/-- **The nucleolus is in the bargaining set.** This holds for every coalition structure, if the
nucleolus is taken relative to the imputations for this structure.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.21. -/
theorem mem_bargainingSet_of_mem_nucleolusOn (hx : x ∈ G.nucleolusOn (G.imputationsFor P)) :
    x ∈ G.bargainingSet P := by
  refine ⟨hx.1, fun B hB k hk l hl C y h => ?_⟩
  have hkl : k ≠ l := fun h' => h.1.2.1 (h' ▸ h.1.1)
  have hxl : G.worth {l} < x l := by
    by_contra! hle
    refine h.2 ⟨{l}, fun _ => G.worth {l}, by simp, by simpa using hkl, by simp, ?_, ?_⟩
    · simpa using fun _ => hle
    · simpa using fun hl => absurd hl h.1.2.1
  obtain ⟨D, hlD, hkD, hD⟩ := exists_excess_le_of_mem_nucleolusOn hx hB hk hl hxl h.1.1 h.1.2.1
  exact (h.excess_lt hlD hkD).not_ge hD

private theorem isClosed_imputationsFor : IsClosed (G.imputationsFor P) := by
  have h₁ : IsClosed {x : N → ℝ | ∀ B ∈ P.parts, ∑ i ∈ B, x i = G.worth B} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have h₂ : IsClosed {x : N → ℝ | ∀ i, G.worth {i} ≤ x i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact h₁.inter h₂

/-- The nucleolus relative to the imputations for a coalition structure is not empty, if there are
any imputations for the structure. -/
theorem nucleolusOn_imputationsFor_nonempty (h : (G.imputationsFor P).Nonempty) :
    (G.nucleolusOn (G.imputationsFor P)).Nonempty :=
  nucleolusOn_nonempty (G := G) isClosed_imputationsFor h
    (c := ∑ B ∈ P.parts, G.worth B) fun x hx =>
      (sum_eq_sum_parts P x).trans (Finset.sum_congr rfl hx.1)

/-- **The bargaining set is not empty** if there are any imputations for the coalition structure.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 20.19. -/
theorem bargainingSet_nonempty (h : (G.imputationsFor P).Nonempty) :
    (G.bargainingSet P).Nonempty :=
  (nucleolusOn_imputationsFor_nonempty h).mono fun _ => mem_bargainingSet_of_mem_nucleolusOn

/-- The nucleolus is in the bargaining set for the coalition of all players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.21. -/
theorem nucleolus_subset_bargainingSet : G.nucleolus ⊆ G.bargainingSet ⊤ := by
  intro x hx
  rw [nucleolus, ← imputationsFor_top] at hx
  exact mem_bargainingSet_of_mem_nucleolusOn hx

private theorem mem_core_of_mem_bargainingSet_top (hx : x ∈ G.bargainingSet ⊤)
    (h : (∃ S, 0 < G.excess x S) → ∃ k l C y, G.IsJustifiedObjection x k l C y) :
    x ∈ G.core := by
  have hx₁ := hx.1
  rw [imputationsFor_top] at hx₁
  refine ⟨hx₁.1, fun S => ?_⟩
  by_contra! hS
  obtain ⟨k, l, C, y, hC⟩ := h ⟨S, sub_pos.2 hS⟩
  obtain ⟨B, hB, hk⟩ := (⊤ : Finpartition (Finset.univ : Finset N)).exists_mem (Finset.mem_univ k)
  have hB' := Finset.mem_singleton.1 (Finpartition.parts_top_subset _ hB)
  exact hx.2 B hB k hk l (hB' ▸ Finset.mem_univ l) C y hC

/-- **In a convex game, the bargaining set is the core.** This is for the coalition of all players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 20.28. -/
theorem IsConvex.bargainingSet_eq_core (h : G.IsConvex) : G.bargainingSet ⊤ = G.core := by
  refine subset_antisymm (fun x hx => mem_core_of_mem_bargainingSet_top hx fun ⟨S₀, hS₀⟩ => ?_)
    (coreFor_top G ▸ coreFor_subset_bargainingSet)
  have hx₁ := hx.1
  rw [imputationsFor_top] at hx₁
  -- The excess is also a convex game.
  have hconv (S T : Finset N) :
      G.excess x S + G.excess x T ≤ G.excess x (S ∪ T) + G.excess x (S ∩ T) := by
    have h₁ := h S T
    have h₂ := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := x)
    simp only [excess]
    linarith
  -- Among the coalitions with the largest excess, take one with the most members.
  obtain ⟨C₁, hC₁⟩ := Finite.exists_max (G.excess x)
  obtain ⟨C, hC, hcard⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S => G.excess x C₁ ≤ G.excess x S) Finset.card ⟨C₁, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC hcard
  have hmax (S : Finset N) : G.excess x S ≤ G.excess x C := (hC₁ S).trans hC
  have hpos : 0 < G.excess x C := hS₀.trans_le (hmax S₀)
  have hsup {S : Finset N} (hS : C ⊂ S) : G.excess x S < G.excess x C := by
    by_contra! hle
    exact (Finset.card_lt_card hS).not_ge (hcard S (hC.trans hle))
  -- The largest excess of a part of a coalition inside `C` is again convex.
  let H : CoalitionalGame N ℝ :=
    { worth := fun S => (S ∩ C).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ (G.excess x)
      worth_empty := by simp }
  have hle {R S : Finset N} (hR : R ⊆ S ∩ C) : G.excess x R ≤ H.worth S :=
    Finset.le_sup' (G.excess x) (Finset.mem_powerset.2 hR)
  have hatt (S : Finset N) : ∃ R ⊆ S ∩ C, H.worth S = G.excess x R := by
    obtain ⟨R, hR, h⟩ := Finset.exists_mem_eq_sup' (s := (S ∩ C).powerset)
      ⟨∅, Finset.empty_mem_powerset _⟩ (G.excess x)
    exact ⟨R, Finset.mem_powerset.1 hR, h⟩
  have hH : H.IsConvex := by
    intro S T
    obtain ⟨R, hR, hS⟩ := hatt S
    obtain ⟨R', hR', hT⟩ := hatt T
    rw [hS, hT]
    refine (hconv R R').trans (add_le_add (hle ?_) (hle ?_))
    · rw [Finset.union_inter_distrib_right]
      exact Finset.union_subset_union hR hR'
    · rw [Finset.inter_inter_distrib_right]
      exact Finset.inter_subset_inter hR hR'
  obtain ⟨y, hy, hy'⟩ := hH.core_nonempty
  have hy0 (i : N) : 0 ≤ y i := by
    have h₁ := hle (S := {i}) (Finset.empty_subset _)
    have h₂ := hy' {i}
    rw [excess_empty] at h₁
    rw [Finset.sum_singleton] at h₂
    exact h₁.trans h₂
  have hyC : ∑ i ∈ C, y i = G.excess x C := by
    refine le_antisymm ?_ ((hle (S := C) (by simp)).trans (hy' C))
    refine (Finset.sum_le_univ_sum_of_nonneg hy0).trans ?_
    obtain ⟨R, -, hR⟩ := hatt Finset.univ
    rw [hy, hR]
    exact hmax R
  obtain ⟨k, hk, hyk⟩ : ∃ k ∈ C, 0 < y k := by
    by_contra! hle'
    exact (hyC ▸ hpos).not_ge (Finset.sum_nonpos hle')
  obtain ⟨l, hl⟩ : ∃ l, l ∉ C := by
    by_contra! hC'
    rw [Finset.eq_univ_iff_forall.2 hC', excess, hx₁.1, sub_self] at hpos
    exact hpos.false
  have hcC : (0 : ℝ) < C.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨k, hk⟩)
  -- Player `k` pays a small amount to each member of `C`.
  let ε : ℝ := y k / (2 * C.card)
  have hε : 0 < ε := by positivity
  have hεC : (C.card : ℝ) * ε = y k / 2 := by
    simp only [ε]
    field_simp
  let z (i : N) : ℝ := x i + y i + ε - if i = k then C.card * ε else 0
  refine ⟨k, l, C, z, ⟨hk, hl, ?_, fun i _ => ?_⟩, ?_⟩
  · simp only [z, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_eq', hk, ↓reduceIte, hyC, excess]
    ring
  · simp only [z]
    have := hy0 i
    split
    · subst_vars
      linarith
    · linarith
  · rintro ⟨D, w, hlD, hkD, hw, h₁, h₂⟩
    have hsum : ∑ i ∈ D, x i + G.excess x (D ∩ C) ≤ G.worth D := by
      calc ∑ i ∈ D, x i + G.excess x (D ∩ C) ≤ ∑ i ∈ D, x i + ∑ i ∈ D ∩ C, y i := by
            gcongr
            exact (hle (S := D ∩ C) (by simp)).trans (hy' _)
        _ = ∑ i ∈ D \ C, x i + ∑ i ∈ D ∩ C, (x i + y i) := by
            rw [Finset.sum_add_distrib, ← add_assoc, add_comm (∑ i ∈ D \ C, x i),
              Finset.sum_inter_add_sum_sdiff]
        _ ≤ ∑ i ∈ D \ C, w i + ∑ i ∈ D ∩ C, w i := by
            refine add_le_add (Finset.sum_le_sum h₁) (Finset.sum_le_sum fun i hi => ?_)
            have hik : i ≠ k := fun h => hkD (h ▸ (Finset.mem_inter.1 hi).1)
            have := h₂ i hi
            simp only [z, hik, ↓reduceIte] at this
            linarith
        _ = G.worth D := by rw [add_comm, Finset.sum_inter_add_sum_sdiff, hw]
    have h₃ := hconv D C
    have h₄ : G.excess x (D ∪ C) < G.excess x C := hsup
      (Finset.ssubset_iff_of_subset Finset.subset_union_right |>.2
        ⟨l, Finset.mem_union_left _ hlD, hl⟩)
    simp only [excess] at hsum h₃ h₄
    linarith

/-- **With a veto player, the bargaining set is the core.** Coalitions without player `k` are worth
nothing, and no coalition is worth more than all players together. This is for the coalition of all
players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 20.20. -/
theorem bargainingSet_eq_core_of_veto (hveto : ∀ S, k ∉ S → G.worth S = 0)
    (hle : ∀ S, G.worth S ≤ G.worth Finset.univ) : G.bargainingSet ⊤ = G.core := by
  refine subset_antisymm (fun x hx => mem_core_of_mem_bargainingSet_top hx fun ⟨S, hS⟩ => ?_)
    (coreFor_top G ▸ coreFor_subset_bargainingSet)
  have hx₁ := hx.1
  rw [imputationsFor_top] at hx₁
  have hx0 (i : N) (hi : i ≠ k) : 0 ≤ x i := by
    have := hx₁.2 i
    rwa [hveto {i} (by simpa using hi.symm)] at this
  have hkS : k ∈ S := by
    by_contra hk
    rw [excess, hveto S hk, zero_sub, neg_pos] at hS
    exact hS.not_ge (Finset.sum_nonneg fun i hi => hx0 i fun h => hk (h ▸ hi))
  -- Someone outside `S` gets something.
  obtain ⟨l, hl, hxl⟩ : ∃ l ∈ Sᶜ, 0 < x l := by
    by_contra! h
    have h₁ := Finset.sum_nonpos h
    have h₂ := Finset.sum_add_sum_compl S x
    have h₃ := hle S
    simp only [excess] at hS
    linarith [hx₁.1]
  rw [Finset.mem_compl] at hl
  obtain ⟨y, hy⟩ := exists_isObjection hkS hl hS
  refine ⟨k, l, S, y, hy, ?_⟩
  rintro ⟨D, z, hlD, hkD, hz, h₁, h₂⟩
  rw [hveto D hkD] at hz
  have hz' (i : N) (hi : i ∈ D) : x i ≤ z i := by
    by_cases hiS : i ∈ S
    · exact (hy.2.2.2 i hiS).le.trans (h₂ i (Finset.mem_inter.2 ⟨hi, hiS⟩))
    · exact h₁ i (Finset.mem_sdiff.2 ⟨hi, hiS⟩)
  have h₃ : 0 < ∑ i ∈ D, z i := Finset.sum_pos'
    (fun i hi => (hx0 i fun h => hkD (h ▸ hi)).trans (hz' i hi)) ⟨l, hlD, hxl.trans_le (hz' l hlD)⟩
  exact h₃.ne' hz

end

end GameTheoryLib.CoalitionalGame
