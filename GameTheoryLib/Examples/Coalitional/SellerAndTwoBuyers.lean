module

public import GameTheoryLib.Coalitional.StableSet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# One seller and two buyers

A seller and one of two buyers can share one unit. Nothing is possible without the seller, or
without a buyer. In the core, the seller gets everything. But the buyers can also agree to act
together, and then they have a veto, too.

We find all stable sets. Each of them is a curve: the share of the seller goes from zero to one, and
if the seller gets more, then no buyer gets more. So a stable set says how the two buyers pay for
a larger share of the seller.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992), §4,
Example 3 (von Neumann and Morgenstern).
-/

namespace GameTheoryLib.Examples.SellerAndTwoBuyers

public section

open CoalitionalGame

/-- Player `1` is the seller. A coalition is worth `1` if it has the seller and at least one buyer,
and `0` otherwise. -/
@[expose]
def game : CoalitionalGame (Fin 3) ℝ where
  worth S := if 1 ∈ S ∧ 2 ≤ S.card then 1 else 0
  worth_empty := by simp

/-- If the seller gets `t`, then the first buyer gets `g t`, and the second buyer gets the rest.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992), §4,
Example 3. -/
@[expose]
def curve (g : ℝ → ℝ) : Set (Fin 3 → ℝ) := {x | x ∈ game.imputations ∧ x 0 = g (x 1)}

/-- If the seller gets more, then no buyer gets more. If the seller gets everything, then the first
buyer gets nothing.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992), §4,
Example 3. -/
structure IsBargainingCurve (g : ℝ → ℝ) : Prop where
  /-- The seller can get everything. -/
  apply_one : g 1 = 0
  /-- The first buyer does not get more. -/
  antitone : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → g t ≤ g s
  /-- The second buyer does not get more. -/
  le_add : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → g s ≤ g t + (t - s)

variable {V : Set (Fin 3 → ℝ)} {x y : Fin 3 → ℝ} {g : ℝ → ℝ}

/-- The imputations share one unit, and no part is negative. -/
theorem mem_imputations_iff :
    x ∈ game.imputations ↔ x 0 + x 1 + x 2 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  simp [imputations, game, Fin.sum_univ_three, Fin.forall_fin_succ]

/-- One imputation dominates another one if and only if the seller and at least one buyer get
more. -/
theorem dominates_iff (hx : x ∈ game.imputations) (hy : y ∈ game.imputations) :
    game.Dominates x y ↔ y 1 < x 1 ∧ (y 0 < x 0 ∨ y 2 < x 2) := by
  have hx₁ := mem_imputations_iff.1 hx
  have hy₁ := mem_imputations_iff.1 hy
  have hyn (i : Fin 3) : 0 ≤ y i := by
    fin_cases i
    exacts [hy₁.2.1, hy₁.2.2.1, hy₁.2.2.2]
  constructor
  · rintro ⟨S, hS, hle, hlt⟩
    have hwin : 1 ∈ S ∧ 2 ≤ S.card := by
      by_contra h
      rw [show game.worth S = 0 from ite_eq_right h] at hle
      exact hle.not_gt (Finset.sum_pos (fun i hi => (hyn i).trans_lt (hlt i hi)) hS)
    have h : ∀ S : Finset (Fin 3), 1 ∈ S ∧ 2 ≤ S.card → 0 ∈ S ∨ 2 ∈ S := by decide
    exact ⟨hlt 1 hwin.1, (h S hwin).imp (hlt 0) (hlt 2)⟩
  · rintro ⟨h₁, h | h⟩
    · refine ⟨{0, 1}, by simp, ?_, by simp [h, h₁]⟩
      rw [show game.worth {0, 1} = 1 by simp [game], Finset.sum_pair (by decide)]
      linarith
    · refine ⟨{1, 2}, by simp, ?_, by simp [h, h₁]⟩
      rw [show game.worth {1, 2} = 1 by simp [game], Finset.sum_pair (by decide)]
      linarith

private theorem mk_mem {p q r : ℝ} (h : p + q + r = 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ![p, q, r] ∈ game.imputations :=
  mem_imputations_iff.2 ⟨h, hp, hq, hr⟩

/-- Each curve of this kind is a stable set. -/
theorem IsBargainingCurve.isStableFor (hg : IsBargainingCurve g) :
    IsStableFor game.Dominates game.imputations (curve g) := by
  refine isStableFor_iff.2 ⟨fun x hx => hx.1, ?_, fun x hx hx' => ?_⟩
  · rintro x ⟨hx, hxg⟩ y ⟨hy, hyg⟩ h
    obtain ⟨h₁, h⟩ := (dominates_iff hx hy).1 h
    rw [mem_imputations_iff] at hx hy
    have g₁ := hg.antitone (y 1) (x 1) hy.2.2.1 h₁.le (by linarith)
    have g₂ := hg.le_add (y 1) (x 1) hy.2.2.1 h₁.le (by linarith)
    rcases h with h | h <;> linarith
  · have hne : x 0 ≠ g (x 1) := fun h => hx' ⟨hx, h⟩
    have hx₁ := mem_imputations_iff.1 hx
    have hle : x 1 ≤ 1 := by linarith
    have hg₀ := hg.antitone (x 1) 1 hx₁.2.2.1 hle le_rfl
    have hg₁ := hg.le_add (x 1) 1 hx₁.2.2.1 hle le_rfl
    rw [hg.apply_one] at hg₀ hg₁
    -- Give a little more to the seller.
    have hstep (t : ℝ) (ht : x 1 < t) (ht' : t ≤ 1) (h : x 0 < g t ∨ x 2 < 1 - t - g t) :
        ∃ y ∈ curve g, game.Dominates y x := by
      have h₀ := hg.antitone t 1 (by linarith) ht' le_rfl
      have h₁ := hg.le_add t 1 (by linarith) ht' le_rfl
      rw [hg.apply_one] at h₀ h₁
      have hmem : ![g t, t, 1 - t - g t] ∈ game.imputations :=
        mk_mem (by ring) h₀ (by linarith) (by linarith)
      exact ⟨_, ⟨hmem, rfl⟩, (dominates_iff hmem hx).2 ⟨ht, h⟩⟩
    rcases hne.lt_or_gt with h | h
    · have h₂ := hg.le_add (x 1) (x 1 + (g (x 1) - x 0) / 2) hx₁.2.2.1 (by linarith) (by linarith)
      exact hstep (x 1 + (g (x 1) - x 0) / 2) (by linarith) (by linarith) (.inl (by linarith))
    · have h₂ := hg.antitone (x 1) (x 1 + (x 0 - g (x 1)) / 2) hx₁.2.2.1 (by linarith)
        (by linarith)
      exact hstep (x 1 + (x 0 - g (x 1)) / 2) (by linarith) (by linarith) (.inr (by linarith))

/-- If the seller gets more, then no buyer gets more. -/
private theorem le_of_lt (hV : IsStableFor game.Dominates game.imputations V) (hx : x ∈ V)
    (hy : y ∈ V) (h : y 1 < x 1) : x 0 ≤ y 0 ∧ x 2 ≤ y 2 := by
  have := hV.not_dominates hx hy
  rw [dominates_iff (hV.subset hx) (hV.subset hy)] at this
  by_contra hno
  rw [not_and_or, not_le, not_le] at hno
  exact this ⟨h, hno⟩

/-- For each share of the seller, there is at most one imputation in a stable set. -/
private theorem eq_of_eq (hV : IsStableFor game.Dominates game.imputations V) (hx : x ∈ V)
    (hy : y ∈ V) (h : y 1 = x 1) : y 0 = x 0 := by
  have key {x y : Fin 3 → ℝ} (hx : x ∈ V) (hy : y ∈ V) (h : y 1 = x 1) (hlt : x 0 < y 0) :
      False := by
    have hx₁ := mem_imputations_iff.1 (hV.subset hx)
    have hy₁ := mem_imputations_iff.1 (hV.subset hy)
    -- This imputation is better for the seller, and for one buyer in each case.
    set d := (y 0 - x 0) / 3 with hd
    have hz : ![x 0 + d, x 1 + d, y 2 + d] ∈ game.imputations :=
      mk_mem (by linarith) (by linarith) (by linarith) (by linarith)
    have hzx : game.Dominates ![x 0 + d, x 1 + d, y 2 + d] x :=
      (dominates_iff hz (hV.subset hx)).2 ⟨lt_add_of_pos_right _ (by linarith),
        .inl (lt_add_of_pos_right _ (by linarith))⟩
    by_cases hzV : ![x 0 + d, x 1 + d, y 2 + d] ∈ V
    · exact hV.not_dominates hzV hx hzx
    · obtain ⟨w, hw, hwz⟩ := hV.exists_dominates hz hzV
      obtain ⟨h₁, h₂⟩ := (dominates_iff (hV.subset hw) hz).1 hwz
      have h₁ : x 1 + d < w 1 := h₁
      have g₁ := le_of_lt hV hw hx (by linarith)
      have g₂ := le_of_lt hV hw hy (by linarith)
      rcases h₂ with h₂ | h₂
      · have h₂ : x 0 + d < w 0 := h₂
        linarith
      · have h₂ : y 2 + d < w 2 := h₂
        linarith
  rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hlt
  · exact (key hx hy h hlt).elim
  · exact heq.symm
  · exact (key hy hx h.symm hlt).elim

/-- For each share of the seller, there is an imputation in a stable set. -/
private theorem exists_mem (hV : IsStableFor game.Dominates game.imputations V) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ∃ x ∈ V, x 1 = t := by
  have hcore : ![0, 1, 0] ∈ V := by
    have hmem : ![0, 1, 0] ∈ game.imputations :=
      mk_mem (by ring) le_rfl zero_le_one le_rfl
    refine hV.mem_of_forall hmem fun y hy h => ?_
    have h₁ : (1 : ℝ) < y 1 := ((dominates_iff hy hmem).1 h).1
    have hy₁ := mem_imputations_iff.1 hy
    linarith
  rcases ht'.eq_or_lt with rfl | ht'
  · exact ⟨_, hcore, rfl⟩
  -- Give each buyer at least as much as they can get if the seller gets more than `t`.
  let P (i : Fin 3) : Set ℝ := (fun x : Fin 3 → ℝ => x i) '' {x ∈ V | t < x 1}
  have hne (i : Fin 3) : (P i).Nonempty := ⟨_, _, ⟨hcore, ht'⟩, rfl⟩
  have hbdd (i : Fin 3) : BddAbove (P i) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    have := mem_imputations_iff.1 (hV.subset hx)
    fin_cases i
    exacts [show x 0 ≤ 1 by linarith, show x 1 ≤ 1 by linarith, show x 2 ≤ 1 by linarith]
  have hle (i : Fin 3) (x) (hx : x ∈ V) (h : t < x 1) : x i ≤ sSup (P i) :=
    le_csSup (hbdd i) ⟨x, ⟨hx, h⟩, rfl⟩
  have hsum : sSup (P 0) + sSup (P 2) ≤ 1 - t := by
    rw [← le_sub_iff_add_le]
    refine csSup_le (hne 0) ?_
    rintro _ ⟨x, ⟨hx, hxt⟩, rfl⟩
    rw [le_sub_comm]
    refine csSup_le (hne 2) ?_
    rintro _ ⟨y, ⟨hy, hyt⟩, rfl⟩
    have hx₁ := mem_imputations_iff.1 (hV.subset hx)
    have hy₁ := mem_imputations_iff.1 (hV.subset hy)
    change y 2 ≤ 1 - t - x 0
    rcases lt_trichotomy (x 1) (y 1) with h | h | h
    · linarith [(le_of_lt hV hy hx h).2]
    · linarith [eq_of_eq hV hx hy h.symm]
    · linarith [(le_of_lt hV hx hy h).1]
  have h₀ : 0 ≤ sSup (P 0) := hle 0 _ hcore ht'
  have h₂ : 0 ≤ sSup (P 2) := hle 2 _ hcore ht'
  have hz : ![sSup (P 0), t, 1 - t - sSup (P 0)] ∈ game.imputations :=
    mk_mem (by ring) h₀ ht (by linarith)
  refine ⟨_, (hV _).2 ⟨hz, fun y hy h => ?_⟩, rfl⟩
  obtain ⟨h₁, h⟩ := (dominates_iff (hV.subset hy) hz).1 h
  have h₁ : t < y 1 := h₁
  rcases h with h | h
  · exact (hle 0 y hy h₁).not_gt h
  · have h : 1 - t - sSup (P 0) < y 2 := h
    linarith [hle 2 y hy h₁]

/-- **All stable sets.** They are the curves on which the seller can get each share, and no buyer
gets more if the seller gets more.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992), §4,
Example 3 (von Neumann and Morgenstern). -/
theorem isStableFor_iff_exists_curve : IsStableFor game.Dominates game.imputations V ↔
    ∃ g, IsBargainingCurve g ∧ V = curve g := by
  refine ⟨fun hV => ?_, fun ⟨g, hg, h⟩ => h ▸ hg.isStableFor⟩
  have hex (t : ℝ) : ∃ p, ∀ x ∈ V, x 1 = t → x 0 = p := by
    by_cases h : ∃ x ∈ V, x 1 = t
    · obtain ⟨x, hx, rfl⟩ := h
      exact ⟨x 0, fun y hy h => eq_of_eq hV hx hy h⟩
    · exact ⟨0, fun x hx h' => (h ⟨x, hx, h'⟩).elim⟩
  choose g hg using hex
  have key (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      g t ≤ g s ∧ g s ≤ g t + (t - s) := by
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨x, hx, hxs⟩ := exists_mem hV hs (hst.trans ht)
    obtain ⟨y, hy, hyt⟩ := exists_mem hV (hs.trans hst) ht
    have h := le_of_lt hV hy hx (by rwa [hxs, hyt])
    have hx₁ := mem_imputations_iff.1 (hV.subset hx)
    have hy₁ := mem_imputations_iff.1 (hV.subset hy)
    rw [← hg s x hx hxs, ← hg t y hy hyt]
    exact ⟨h.1, by linarith⟩
  refine ⟨g, ⟨?_, fun s t hs hst ht => (key s t hs hst ht).1,
    fun s t hs hst ht => (key s t hs hst ht).2⟩, ?_⟩
  · obtain ⟨x, hx, h⟩ := exists_mem hV zero_le_one le_rfl
    have hx₁ := mem_imputations_iff.1 (hV.subset hx)
    rw [← hg 1 x hx h]
    linarith
  · refine Set.Subset.antisymm (fun x hx => ⟨hV.subset hx, hg _ x hx rfl⟩) ?_
    rintro x ⟨hx, hxg⟩
    have hx₁ := mem_imputations_iff.1 hx
    obtain ⟨y, hy, h⟩ := exists_mem hV hx₁.2.2.1 (by linarith : x 1 ≤ 1)
    have hy₁ := mem_imputations_iff.1 (hV.subset hy)
    have h₀ : x 0 = y 0 := hxg.trans (hg _ y hy h).symm
    have : x = y := by
      funext i
      fin_cases i
      exacts [h₀, h.symm, show x 2 = y 2 by linarith]
    exact this ▸ hy

/-- If the two buyers always get the same, then the set is stable. -/
theorem isStableFor_equal_buyers :
    IsStableFor game.Dominates game.imputations {x | x ∈ game.imputations ∧ x 0 = x 2} := by
  refine isStableFor_iff_exists_curve.2 ⟨fun t => (1 - t) / 2,
    ⟨by norm_num, fun _ _ _ _ _ => by linarith, fun _ _ _ _ _ => by linarith⟩, ?_⟩
  ext x
  refine and_congr_right fun hx => ?_
  have hx₁ := mem_imputations_iff.1 hx
  constructor <;> intro h
  · linarith
  · change x 0 = (1 - x 1) / 2 at h
    linarith

end

end GameTheoryLib.Examples.SellerAndTwoBuyers
