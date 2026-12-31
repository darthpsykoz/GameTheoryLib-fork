module

public import GameTheoryLib.Coalitional.Domination
public import GameTheoryLib.Coalitional.WeightedMajority
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFounded

/-!
# Stable sets of von Neumann and Morgenstern

Some outcomes are possible, and some of them dominate others. A set of outcomes is *stable* if no
outcome of the set dominates another one, and each other possible outcome is dominated by an outcome
of the set. Von Neumann and Morgenstern read a stable set as a standard of behavior: whoever accepts
it has no reason to leave it.

- `IsStableFor.eq_of_wellFounded` and `exists_isStableFor`: without cycles, there is exactly one
  stable set.
- `not_isStableFor_of_cycle`: if three outcomes dominate each other in a circle, then there can be
  no stable set.

For a coalitional game, the possible outcomes are the imputations. Voting games always have stable
sets.

- `isStableFor_face`: a minimal winning coalition shares everything in all possible ways.
- `isStableFor_mainSimple`: fixed prizes for the players, such that each minimal winning coalition
  can pay exactly the prizes of its members.

The file `Convex` proves that the core of a convex game is its only stable set. It uses all feasible
vectors instead of the imputations.
-/

namespace GameTheoryLib

public section

/-- The set `V` is stable in `A` if it consists of the elements of `A` that no element of `V`
dominates. The proposition `d x y` says that `x` dominates `y`.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992),
§2. -/
@[expose]
def IsStableFor {X : Type*} (d : X → X → Prop) (A V : Set X) : Prop :=
  ∀ x, x ∈ V ↔ x ∈ A ∧ ∀ y ∈ V, ¬ d y x

namespace IsStableFor

variable {X : Type*} {d : X → X → Prop} {A V W : Set X} {x y : X}

/-- The elements of a stable set are possible. -/
theorem subset (hV : IsStableFor d A V) : V ⊆ A := fun x hx => ((hV x).1 hx).1

/-- No element of a stable set dominates another one. -/
theorem not_dominates (hV : IsStableFor d A V) (hx : x ∈ V) (hy : y ∈ V) : ¬ d x y :=
  ((hV y).1 hy).2 x hx

/-- Each other possible element is dominated by an element of the stable set. -/
theorem exists_dominates (hV : IsStableFor d A V) (hx : x ∈ A) (hx' : x ∉ V) : ∃ y ∈ V, d y x := by
  by_contra! h
  exact hx' ((hV x).2 ⟨hx, h⟩)

/-- To be stable is the same as to be stable from the inside and from the outside.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992),
§2. -/
theorem _root_.GameTheoryLib.isStableFor_iff :
    IsStableFor d A V ↔
      V ⊆ A ∧ (∀ x ∈ V, ∀ y ∈ V, ¬ d x y) ∧ ∀ x ∈ A, x ∉ V → ∃ y ∈ V, d y x := by
  refine ⟨fun h => ⟨h.subset, fun x hx y hy => h.not_dominates hx hy, fun x hx hx' =>
    h.exists_dominates hx hx'⟩, fun ⟨h₁, h₂, h₃⟩ x => ⟨fun hx => ⟨h₁ hx, fun y hy => h₂ y hy x hx⟩,
      fun ⟨hx, h⟩ => ?_⟩⟩
  by_contra hx'
  obtain ⟨y, hy, hyx⟩ := h₃ x hx hx'
  exact h y hy hyx

/-- A stable set contains each possible element that no possible element dominates. These elements
are the core.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992),
§2. -/
theorem mem_of_forall (hV : IsStableFor d A V) (hx : x ∈ A) (h : ∀ y ∈ A, ¬ d y x) : x ∈ V :=
  (hV x).2 ⟨hx, fun y hy => h y (hV.subset hy)⟩

/-- A stable set that is part of another stable set is equal to it. -/
theorem eq_of_subset (hV : IsStableFor d A V) (hW : IsStableFor d A W) (h : V ⊆ W) : V = W := by
  refine h.antisymm fun x hx => ?_
  by_contra hx'
  obtain ⟨y, hy, hyx⟩ := hV.exists_dominates (hW.subset hx) hx'
  exact hW.not_dominates (h hy) hx hyx

/-- If one cannot always go on to a better element, then there is at most one stable set. -/
theorem eq_of_wellFounded (hd : WellFounded d) (hV : IsStableFor d A V)
    (hW : IsStableFor d A W) : V = W := by
  ext x
  induction x using hd.induction with
  | _ x ih =>
    rw [hV x, hW x]
    exact and_congr_right fun _ =>
      ⟨fun h y hy hyx => h y ((ih y hyx).2 hy) hyx, fun h y hy hyx => h y ((ih y hyx).1 hy) hyx⟩

end IsStableFor

/-- **Existence without cycles.** If one cannot always go on to a better element, then there is a
stable set. -/
theorem exists_isStableFor {X : Type*} {d : X → X → Prop} (hd : WellFounded d) (A : Set X) :
    ∃ V, IsStableFor d A V := by
  -- Decide about an element after all elements that dominate it.
  let P : X → Prop := hd.fix fun x ih => x ∈ A ∧ ∀ y, ∀ h : d y x, ¬ ih y h
  have hP (x : X) : P x ↔ x ∈ A ∧ ∀ y, d y x → ¬ P y := iff_of_eq (hd.fix_eq _ x)
  exact ⟨{x | P x}, fun x => (hP x).trans (and_congr_right fun _ =>
    ⟨fun h y hy hyx => h y hyx hy, fun h y hyx hy => h y hy hyx⟩)⟩

/-- For finitely many elements without cycles, there is exactly one stable set. -/
theorem existsUnique_isStableFor {X : Type*} [Finite X] {d : X → X → Prop}
    (hd : ∀ x, ¬ Relation.TransGen d x x) (A : Set X) : ∃! V, IsStableFor d A V := by
  have : IsStrictOrder X (Relation.TransGen d) :=
    { irrefl := hd, trans := fun _ _ _ => Relation.TransGen.trans }
  have hwf : WellFounded d :=
    Subrelation.wf (fun h => Relation.TransGen.single h)
      (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen d))
  obtain ⟨V, hV⟩ := exists_isStableFor hwf A
  exact ⟨V, hV, fun W hW => hW.eq_of_wellFounded hwf hV⟩

/-- **A circle of three.** Let three possible elements dominate each other in a circle, and let no
other possible element dominate one of them. Then there is no stable set.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992),
§2, Example 1. -/
theorem not_isStableFor_of_cycle {X : Type*} {d : X → X → Prop} {A : Set X} {a b c : X}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : d a b) (hbc : d b c) (hca : d c a)
    (ha' : ∀ y ∈ A, d y a → y = c) (hb' : ∀ y ∈ A, d y b → y = a)
    (hc' : ∀ y ∈ A, d y c → y = b) (V : Set X) : ¬ IsStableFor d A V := by
  intro hV
  -- An element with only one better element is in the set if and only if the better one is not.
  have key {x y : X} (hx : x ∈ A) (hyx : d y x) (h : ∀ z ∈ A, d z x → z = y) :
      x ∈ V ↔ y ∉ V := by
    refine ⟨fun hx' hy => hV.not_dominates hy hx' hyx, fun hy => (hV x).2 ⟨hx, fun z hz hzx => ?_⟩⟩
    exact hy (h z (hV.subset hz) hzx ▸ hz)
  have h₁ := key ha hca ha'
  have h₂ := key hb hab hb'
  have h₃ := key hc hbc hc'
  tauto

namespace CoalitionalGame

variable {N : Type*} [Fintype N] {G : CoalitionalGame N ℝ}

/-- **Each minimal winning coalition gives a stable set.** Its members share everything in all
possible ways, and the other players get nothing.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992),
§6.1. -/
theorem isStableFor_face (hG : G.IsVotingGame) (h₁ : G.worth Finset.univ = 1)
    (h₀ : ∀ i, G.worth {i} = 0) {M : Finset N} (hM : G.IsMinimalWinning M) :
    IsStableFor G.Dominates G.imputations {x | x ∈ G.imputations ∧ ∑ i ∈ M, x i = 1} := by
  classical
  have hnn {x : N → ℝ} (hx : x ∈ G.imputations) (i : N) : 0 ≤ x i := (h₀ i).symm.trans_le (hx.2 i)
  refine isStableFor_iff.2 ⟨fun x hx => hx.1, ?_, fun y hy hy' => ?_⟩
  · rintro x ⟨hx, hxM⟩ y ⟨hy, hyM⟩ ⟨S, hS, hle, hlt⟩
    have hsub : S ⊆ M := by
      intro i hi
      by_contra hiM
      have h₂ : ∑ j ∈ insert i M, x j ≤ ∑ j, x j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hnn hx j
      rw [Finset.sum_insert hiM, hxM, hx.1, h₁] at h₂
      linarith [hlt i hi, hnn hy i]
    have hpos : 0 < ∑ i ∈ S, x i := Finset.sum_pos (fun i hi => (hnn hy i).trans_lt (hlt i hi)) hS
    have hwin : G.worth S = 1 :=
      (hG.eq_zero_or_eq_one S).resolve_left fun h => (hpos.trans_le hle).ne' h
    rw [hsub.antisymm (hM.2 hwin hsub)] at hS hlt
    exact (Finset.sum_lt_sum_of_nonempty hS hlt).ne (hyM.trans hxM.symm)
  · -- The members of `M` share what they do not have yet.
    have hMne : M.Nonempty := hM.nonempty
    have hc : (0 : ℝ) < M.card := Nat.cast_pos.2 hMne.card_pos
    have hlt : ∑ i ∈ M, y i < 1 := by
      refine lt_of_le_of_ne ?_ fun h => hy' ⟨hy, h⟩
      rw [← h₁, ← hy.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hnn hy j
    have hgain : 0 < (1 - ∑ i ∈ M, y i) / M.card := div_pos (sub_pos.2 hlt) hc
    let x i := if i ∈ M then y i + (1 - ∑ i ∈ M, y i) / M.card else 0
    have hxM : ∑ i ∈ M, x i = 1 := by
      rw [Finset.sum_congr rfl fun i hi => ite_eq_left hi, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel₀ _ hc.ne', add_sub_cancel]
    refine ⟨x, ⟨⟨?_, fun i => ?_⟩, hxM⟩, M, hMne, (hxM.trans hM.1.symm).le, fun i hi => ?_⟩
    · rw [h₁, ← hxM]
      exact (Finset.sum_subset (Finset.subset_univ M) fun i _ hi => ite_eq_right hi).symm
    · rw [h₀]
      by_cases hi : i ∈ M
      · simp only [x, ite_eq_left hi]
        linarith [hnn hy i]
      · simp only [x, ite_eq_right hi, le_refl]
    · simp only [x, ite_eq_left hi]
      linarith

/-- The imputation in which the members of the coalition `M` get their prizes. -/
@[expose]
noncomputable def prizes [DecidableEq N] (w : N → ℝ) (M : Finset N) (i : N) : ℝ :=
  if i ∈ M then w i else 0

/-- **The main simple solution.** Let each player have a prize, and let the prizes of each minimal
winning coalition have the sum one. If one of two complementary coalitions always wins, then the
imputations in which one minimal winning coalition gets its prizes are a stable set. This set is
finite.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992),
§6.1 (von Neumann and Morgenstern). -/
theorem isStableFor_mainSimple [DecidableEq N] (hG : G.IsStrongVotingGame)
    (h₀ : ∀ i, G.worth {i} = 0) {w : N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hM : ∀ M, G.IsMinimalWinning M → ∑ i ∈ M, w i = 1) :
    IsStableFor G.Dominates G.imputations {x | ∃ M, G.IsMinimalWinning M ∧ x = prizes w M} := by
  have hnn {x : N → ℝ} (hx : x ∈ G.imputations) (i : N) : 0 ≤ x i := (h₀ i).symm.trans_le (hx.2 i)
  have hin {M : Finset N} {i : N} (hi : i ∈ M) : prizes w M i = w i := ite_eq_left hi
  have hout {M : Finset N} {i : N} (hi : i ∉ M) : prizes w M i = 0 := ite_eq_right hi
  have hsum {M : Finset N} (h : G.IsMinimalWinning M) : ∑ i ∈ M, prizes w M i = 1 :=
    (Finset.sum_congr rfl fun i hi => hin hi).trans (hM M h)
  have hpn (M : Finset N) (i : N) : 0 ≤ prizes w M i := by
    by_cases hi : i ∈ M
    · exact (hw i).trans_eq (hin hi).symm
    · exact (hout hi).ge
  refine isStableFor_iff.2 ⟨?_, ?_, fun y hy hy' => ?_⟩
  · rintro x ⟨M, h, rfl⟩
    refine ⟨?_, fun i => (h₀ i).trans_le (hpn M i)⟩
    rw [hG.worth_univ, ← hsum h]
    exact (Finset.sum_subset (Finset.subset_univ M) fun i _ hi => hout hi).symm
  · rintro x ⟨M, h, rfl⟩ y ⟨L, h', rfl⟩ ⟨S, hS, hle, hlt⟩
    have hsub : S ⊆ M := by
      intro i hi
      by_contra hiM
      have := hlt i hi
      rw [hout hiM] at this
      linarith [hpn L i]
    have hpos : 0 < ∑ i ∈ S, prizes w M i :=
      Finset.sum_pos (fun i hi => (hpn L i).trans_lt (hlt i hi)) hS
    have hwin : G.worth S = 1 :=
      (hG.eq_zero_or_eq_one S).resolve_left fun h => (hpos.trans_le hle).ne' h
    -- The other coalition has a common member with this one, and the prize is the same.
    have hSL : ¬ L ⊆ Sᶜ := fun hL =>
      hG.worth_compl_ne_one hwin (hG.worth_eq_one_of_subset hL h'.1)
    obtain ⟨i, hiL, hiS⟩ := Finset.not_subset.1 hSL
    have hiS : i ∈ S := by simpa using hiS
    have := hlt i hiS
    rw [hin hiL, hin (hsub hiS)] at this
    exact lt_irrefl _ this
  · by_cases hwin : G.worth {i | y i < w i} = 1
    · -- All players who are below their prize win together.
      obtain ⟨M, hMsub, h⟩ := exists_isMinimalWinning_subset hwin
      refine ⟨_, ⟨M, h, rfl⟩, M, h.nonempty, ((hsum h).trans h.1.symm).le, fun i hi => ?_⟩
      rw [hin hi]
      exact (Finset.mem_filter.1 (hMsub hi)).2
    · -- All others win together, and they get exactly their prizes.
      obtain ⟨M, hMsub, h⟩ := exists_isMinimalWinning_subset (hG.worth_compl_eq_one hwin)
      have hle (i : N) : prizes w M i ≤ y i := by
        by_cases hi : i ∈ M
        · rw [hin hi]
          simpa using hMsub hi
        · rw [hout hi]
          exact hnn hy i
      have heq : ∑ i, prizes w M i = ∑ i, y i := by
        rw [hy.1, hG.worth_univ, ← hsum h]
        exact (Finset.sum_subset (Finset.subset_univ M) fun i _ hi => hout hi).symm
      exact absurd ⟨M, h, funext fun i =>
        (((Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 heq) i (Finset.mem_univ i)).symm⟩ hy'

end CoalitionalGame

end

end GameTheoryLib
