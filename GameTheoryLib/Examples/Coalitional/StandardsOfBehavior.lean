module

public import GameTheoryLib.Coalitional.StableSet
public import GameTheoryLib.Examples.Coalitional.Majority

import Mathlib.Tactic.Linarith

/-!
# Standards of behavior in a majority vote

Three players share one unit, and each two of them can decide. The core is empty. We find all stable
sets. There are two kinds of them.

- Two players share the unit equally, and the third one gets nothing. The stable set contains these
  three imputations.
- One player gets a fixed amount below one half. The two others share the rest in all possible ways.

So there is no single answer, but only a few kinds of behavior are stable.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992), §4,
Example 4 (von Neumann and Morgenstern).
-/

namespace GameTheoryLib.Examples.StandardsOfBehavior

public section

open CoalitionalGame

/-- The majority game with three players and real payoffs. -/
noncomputable abbrev game : CoalitionalGame (Fin 3) ℝ := Majority.game

/-- Player `i` gets nothing, and each of the two others gets one half. -/
@[expose]
noncomputable def equalSplit (i j : Fin 3) : ℝ := if j = i then 0 else 1 / 2

/-- Player `i` gets the amount `d`, and the two others share the rest. -/
@[expose]
def fixedShare (i : Fin 3) (d : ℝ) : Set (Fin 3 → ℝ) := {x | x ∈ game.imputations ∧ x i = d}

variable {V : Set (Fin 3 → ℝ)} {x y a b c : Fin 3 → ℝ} {i j k : Fin 3}

/-- The imputations share one unit, and no part is negative. -/
theorem mem_imputations_iff : x ∈ game.imputations ↔ ∑ i, x i = 1 ∧ ∀ i, 0 ≤ x i := by
  simp [imputations, game, Majority.game]

private theorem sum_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin 3 → ℝ) :
    ∑ l, x l = x i + x j + x k := by
  have h : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    decide
  rw [h i j k hij hik hjk, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

private theorem forall_iff (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p : Fin 3 → Prop} :
    (∀ l, p l) ↔ p i ∧ p j ∧ p k := by
  have h : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide
  refine ⟨fun h => ⟨h i, h j, h k⟩, fun ⟨h₁, h₂, h₃⟩ l => ?_⟩
  rcases h i j k hij hik hjk l with rfl | rfl | rfl <;> assumption

/-- One imputation dominates another one if and only if two players get more. -/
theorem dominates_iff (hx : x ∈ game.imputations) (hy : y ∈ game.imputations) :
    game.Dominates x y ↔ ∃ i j, i ≠ j ∧ y i < x i ∧ y j < x j := by
  rw [mem_imputations_iff] at hx hy
  constructor
  · rintro ⟨S, hS, hle, hlt⟩
    have hcard : 2 ≤ S.card := by
      by_contra h
      rw [show game.worth S = 0 from ite_eq_right h] at hle
      exact hle.not_gt (Finset.sum_pos (fun i hi => (hy.2 i).trans_lt (hlt i hi)) hS)
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hcard
    exact ⟨i, j, hij, hlt i hi, hlt j hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨{i, j}, by simp, ?_, by simp [hi, hj]⟩
    rw [show game.worth {i, j} = 1 from ite_eq_left (Finset.card_pair hij).ge, ← hx.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => hx.2 l

private theorem dominates_iff' (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : x ∈ game.imputations) (hy : y ∈ game.imputations) :
    game.Dominates x y ↔ (y i < x i ∧ y j < x j) ∨ (y i < x i ∧ y k < x k) ∨
      (y j < x j ∧ y k < x k) := by
  rw [dominates_iff hx hy]
  have h : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide
  constructor
  · rintro ⟨l, m, hlm, hl, hm⟩
    rcases h i j k hij hik hjk l with rfl | rfl | rfl <;>
      rcases h _ _ _ hij hik hjk m with rfl | rfl | rfl <;> tauto
  · rintro (h | h | h)
    exacts [⟨i, j, hij, h⟩, ⟨i, k, hik, h⟩, ⟨j, k, hjk, h⟩]

private theorem mem_iff (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    x ∈ game.imputations ↔ x i + x j + x k = 1 ∧ 0 ≤ x i ∧ 0 ≤ x j ∧ 0 ≤ x k := by
  rw [mem_imputations_iff, sum_eq hij hik hjk, forall_iff hij hik hjk]

/-- A payoff vector with given values for three different players. -/
private noncomputable def point (i j : Fin 3) (p q r : ℝ) (l : Fin 3) : ℝ :=
  if l = i then p else if l = j then q else r

private theorem point_apply (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p q r : ℝ) :
    point i j p q r i = p ∧ point i j p q r j = q ∧ point i j p q r k = r := by
  simp [point, hij.symm, hik.symm, hjk.symm]

private theorem exists_others : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

/-! ### The two kinds of stable sets -/

/-- The three equal splits are a stable set. -/
theorem isStableFor_equalSplit :
    IsStableFor game.Dominates game.imputations (Set.range equalSplit) := by
  have hmem (i : Fin 3) : equalSplit i ∈ game.imputations := by
    obtain ⟨j, k, hij, hik, hjk⟩ := exists_others i
    rw [mem_iff hij hik hjk]
    simp only [equalSplit, ite_true, ite_eq_right hij.symm, ite_eq_right hik.symm]
    norm_num
  refine isStableFor_iff.2 ⟨?_, ?_, fun y hy hy' => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hmem i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    obtain ⟨k, l, hkl, hk, hl⟩ := (dominates_iff (hmem i) (hmem j)).1 h
    have key (m : Fin 3) (h : equalSplit j m < equalSplit i m) : m = j := by
      by_contra hne
      rw [equalSplit, ite_eq_right hne, equalSplit] at h
      split_ifs at h <;> linarith
    exact hkl ((key k hk).trans (key l hl).symm)
  · by_contra! hno
    have key (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
        ¬ (y j < 1 / 2 ∧ y k < 1 / 2) := fun h => by
      refine hno _ ⟨i, rfl⟩ ((dominates_iff' hij hik hjk (hmem i) hy).2 (.inr (.inr ?_)))
      rwa [equalSplit, equalSplit, ite_eq_right hij.symm, ite_eq_right hik.symm]
    have h₀ := key 0 1 2 (by decide) (by decide) (by decide)
    have h₁ := key 1 0 2 (by decide) (by decide) (by decide)
    have h₂ := key 2 0 1 (by decide) (by decide) (by decide)
    obtain ⟨hs, n₀, n₁, n₂⟩ := (mem_iff (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (by decide)).1 hy
    have hget (i : Fin 3) (h : y 0 = equalSplit i 0 ∧ y 1 = equalSplit i 1 ∧
        y 2 = equalSplit i 2) : False :=
      hy' ⟨i, (funext ((forall_iff (by decide) (by decide) (by decide)).2 h)).symm⟩
    simp only [not_and_or, not_lt] at h₀ h₁ h₂
    by_cases g₀ : y 0 < 1 / 2
    · have g₁ := h₂.resolve_left g₀.not_ge
      have g₂ := h₁.resolve_left g₀.not_ge
      exact hget 0 ⟨by simp [equalSplit]; linarith, by simp [equalSplit]; linarith,
        by simp [equalSplit]; linarith⟩
    · by_cases g₁ : y 1 < 1 / 2
      · have g₂ := h₀.resolve_left g₁.not_ge
        exact hget 1 ⟨by simp [equalSplit]; linarith, by simp [equalSplit]; linarith,
        by simp [equalSplit]; linarith⟩
      · exact hget 2 ⟨by simp [equalSplit]; linarith, by simp [equalSplit]; linarith,
        by simp [equalSplit]; linarith⟩

/-- One player gets a fixed amount below one half. This is a stable set. -/
theorem isStableFor_fixedShare (i : Fin 3) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    IsStableFor game.Dominates game.imputations (fixedShare i d) := by
  obtain ⟨j, k, hij, hik, hjk⟩ := exists_others i
  have hA (p q r : ℝ) (h : p + q + r = 1 ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r) :
      point i j p q r ∈ game.imputations := by
    obtain ⟨h₁, h₂, h₃⟩ := point_apply hij hik hjk p q r
    rwa [mem_iff hij hik hjk, h₁, h₂, h₃]
  refine isStableFor_iff.2 ⟨fun x hx => hx.1, ?_, fun x hx hx' => ?_⟩
  · rintro x ⟨hx, hxd⟩ y ⟨hy, hyd⟩ h
    rw [dominates_iff' hij hik hjk hx hy] at h
    rw [mem_iff hij hik hjk] at hx hy
    rcases h with h | h | h <;> linarith
  · have hne : x i ≠ d := fun h => hx' ⟨hx, h⟩
    have hx₁ := (mem_iff hij hik hjk).1 hx
    have hstep (q r : ℝ) (h : d + q + r = 1 ∧ 0 ≤ d ∧ 0 ≤ q ∧ 0 ≤ r)
        (h' : (x i < d ∧ x j < q) ∨ (x i < d ∧ x k < r) ∨ (x j < q ∧ x k < r)) :
        ∃ y ∈ fixedShare i d, game.Dominates y x := by
      obtain ⟨h₁, h₂, h₃⟩ := point_apply hij hik hjk d q r
      refine ⟨_, ⟨hA d q r h, h₁⟩, (dominates_iff' hij hik hjk (hA d q r h) hx).2 ?_⟩
      rwa [h₁, h₂, h₃]
    rcases hne.lt_or_gt with h | h
    · by_cases hj : x j < 1 - d
      · exact hstep (1 - d) 0 ⟨by ring, hd, by linarith, le_rfl⟩ (.inl ⟨h, hj⟩)
      · exact hstep 0 (1 - d) ⟨by ring, hd, le_rfl, by linarith⟩ (.inr (.inl ⟨h, by linarith⟩))
    · exact hstep (x j + (x i - d) / 2) (x k + (x i - d) / 2)
        ⟨by linarith, hd, by linarith, by linarith⟩ (.inr (.inr ⟨by linarith, by linarith⟩))

/-! ### There are no others -/

private theorem eq_of_two (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : x ∈ game.imputations)
    (hy : y ∈ game.imputations) (hi : x i = y i) (hj : x j = y j) : x = y := by
  rw [mem_iff hij hik hjk] at hx hy
  exact funext ((forall_iff hij hik hjk).2 ⟨hi, hj, by linarith⟩)

/-- Two imputations of a stable set give the same to some player. -/
private theorem exists_eq (hV : IsStableFor game.Dominates game.imputations V) (hx : x ∈ V)
    (hy : y ∈ V) : ∃ i, x i = y i := by
  by_contra! hne
  have hx₁ := hV.subset hx
  have hy₁ := hV.subset hy
  have h₁ := hV.not_dominates hx hy
  have h₂ := hV.not_dominates hy hx
  rw [dominates_iff' (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hx₁ hy₁] at h₁
  rw [dominates_iff' (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hy₁ hx₁] at h₂
  have g₀ := (hne 0).lt_or_gt
  have g₁ := (hne 1).lt_or_gt
  have g₂ := (hne 2).lt_or_gt
  tauto

/-- Let three imputations of a stable set agree in pairs, but each pair for another player. Then
the three common values are one half. -/
private theorem eq_half (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hV : IsStableFor game.Dominates game.imputations V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hi : a i = b i) (hj : a j = c j) (hk : b k = c k) (hab : a ≠ b) :
    a i = 1 / 2 ∧ a j = 1 / 2 ∧ b k = 1 / 2 := by
  have hA {x : Fin 3 → ℝ} (hx : x ∈ V) := (mem_iff hij hik hjk).1 (hV.subset hx)
  have ha₁ := hA ha
  have hb₁ := hA hb
  have hc₁ := hA hc
  have hne : a k ≠ b k := fun h =>
    hab (eq_of_two hik hij hjk.symm (hV.subset ha) (hV.subset hb) hi h)
  have hthree : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide
  have hall (v) (hv : v ∈ V) : v = a ∨ v = b ∨ v = c := by
    by_contra! hno
    have hv₁ := hA hv
    have n {y : Fin 3 → ℝ} (hy : y ∈ V) (h : v ≠ y) : ¬ (v i = y i ∧ v j = y j) := fun h' =>
      h (eq_of_two hij hik hjk (hV.subset hv) (hV.subset hy) h'.1 h'.2)
    have na := n ha hno.1
    have nb := n hb hno.2.1
    have nc := n hc hno.2.2
    have e {y : Fin 3 → ℝ} (hy : y ∈ V) : v i = y i ∨ v j = y j ∨ v k = y k := by
      obtain ⟨l, hl⟩ := exists_eq hV hv hy
      rcases hthree i j k hij hik hjk l with rfl | rfl | rfl <;> tauto
    rcases hne.lt_or_gt with h | h <;>
      rcases e ha with h₁ | h₁ | h₁ <;> rcases e hb with h₂ | h₂ | h₂ <;>
      rcases e hc with h₃ | h₃ | h₃ <;>
      first
      | linarith
      | exact na ⟨by linarith, by linarith⟩
      | exact nb ⟨by linarith, by linarith⟩
      | exact nc ⟨by linarith, by linarith⟩
  -- An imputation that none of the three dominates is one of them.
  have hund (p q r : ℝ) (h : p + q + r = 1 ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r)
      (h' : ∀ y ∈ V, y = a ∨ y = b ∨ y = c →
        ¬ ((p < y i ∧ q < y j) ∨ (p < y i ∧ r < y k) ∨ (q < y j ∧ r < y k))) :
      (p = a i ∧ q = a j) ∨ (p = b i ∧ q = b j) ∨ (p = c i ∧ q = c j) := by
    obtain ⟨h₁, h₂, h₃⟩ := point_apply hij hik hjk p q r
    have hx : point i j p q r ∈ game.imputations := by
      rwa [mem_iff hij hik hjk, h₁, h₂, h₃]
    have hxV : point i j p q r ∈ V := (hV _).2 ⟨hx, fun y hy hd => by
      rw [dominates_iff' hij hik hjk (hV.subset hy) hx, h₁, h₂, h₃] at hd
      exact h' y hy (hall y hy) hd⟩
    rcases hall _ hxV with h | h | h
    · exact .inl (by rw [← h, h₁, h₂]; exact ⟨rfl, rfl⟩)
    · exact .inr (.inl (by rw [← h, h₁, h₂]; exact ⟨rfl, rfl⟩))
    · exact .inr (.inr (by rw [← h, h₁, h₂]; exact ⟨rfl, rfl⟩))
  rcases hne.lt_or_gt with h | h
  · have hk₀ : a k = 0 := by
      by_contra h₀
      have h₀ := ha₁.2.2.2.lt_of_ne' h₀
      rcases hund (a i + a k / 2) (a j) (a k / 2)
        ⟨by linarith, by linarith, by linarith, by linarith⟩ (by
          rintro y - (rfl | rfl | rfl) (h | h | h) <;> linarith) with h | h | h <;> linarith
    have hj₀ : b j = 0 := by
      by_contra h₀
      have h₀ := hb₁.2.2.1.lt_of_ne' h₀
      rcases hund (a i + b j / 2) (b j / 2) (b k)
        ⟨by linarith, by linarith, by linarith, by linarith⟩ (by
          rintro y - (rfl | rfl | rfl) (h | h | h) <;> linarith) with h | h | h <;> linarith
    have hi₀ : c i = 0 := by
      by_contra h₀
      have h₀ := hc₁.2.1.lt_of_ne' h₀
      rcases hund (c i / 2) (a j) (b k + c i / 2)
        ⟨by linarith, by linarith, by linarith, by linarith⟩ (by
          rintro y - (rfl | rfl | rfl) (h | h | h) <;> linarith) with h | h | h <;> linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  · -- The three imputations are around a small triangle, and they do not dominate its center.
    exfalso
    rcases hund (a i + (a k - b k) / 3) (a j + (a k - b k) / 3) (b k + (a k - b k) / 3)
      ⟨by linarith, by linarith, by linarith, by linarith⟩ (by
        rintro y - (rfl | rfl | rfl) (h | h | h) <;> linarith) with h | h | h <;> linarith

/-- **All stable sets.** They are the three equal splits, and the sets in which one player gets a
fixed amount below one half.

Reference: Lucas, *Von Neumann–Morgenstern stable sets*, in *Handbook of Game Theory* 1 (1992), §4,
Example 4 (von Neumann and Morgenstern). -/
theorem isStableFor_iff : IsStableFor game.Dominates game.imputations V ↔
    V = Set.range equalSplit ∨ ∃ i, ∃ d ∈ Set.Ico (0 : ℝ) (1 / 2), V = fixedShare i d := by
  constructor
  · intro hV
    have hthree : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide
    by_cases hcom : ∃ i, ∀ x ∈ V, ∀ y ∈ V, x i = y i
    · -- One player always gets the same.
      obtain ⟨i, hcom⟩ := hcom
      obtain ⟨j, k, hij, hik, hjk⟩ := exists_others i
      obtain ⟨v, hv⟩ : V.Nonempty := by
        obtain ⟨x, hx⟩ := Majority.imputations_nonempty (U := ℝ)
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        exact h ▸ (hV x).2 ⟨hx, by simp [h]⟩ |>.elim
      have hv₁ := (mem_iff hij hik hjk).1 (hV.subset hv)
      have heq : V = fixedShare i (v i) := by
        refine Set.Subset.antisymm (fun x hx => ⟨hV.subset hx, hcom x hx v hv⟩) ?_
        rintro x ⟨hx, hxv⟩
        refine (hV x).2 ⟨hx, fun y hy h => ?_⟩
        have hy₁ := (mem_iff hij hik hjk).1 (hV.subset hy)
        have hyv := hcom y hy v hv
        rw [dominates_iff' hij hik hjk (hV.subset hy) hx] at h
        rw [mem_iff hij hik hjk] at hx
        rcases h with h | h | h <;> linarith
      refine .inr ⟨i, v i, ⟨hv₁.2.1, ?_⟩, heq⟩
      by_contra! hd
      -- Otherwise the equal split of the two other players is not dominated.
      have hsplit : equalSplit i ∈ V := by
        refine (hV _).2 ⟨isStableFor_equalSplit.subset ⟨i, rfl⟩, fun y hy h => ?_⟩
        have hy₁ := (mem_iff hij hik hjk).1 (hV.subset hy)
        have hyv := hcom y hy v hv
        rw [dominates_iff' hij hik hjk (hV.subset hy) (isStableFor_equalSplit.subset ⟨i, rfl⟩)] at h
        simp only [equalSplit, ite_true, ite_eq_right hij.symm, ite_eq_right hik.symm] at h
        rcases h with h | h | h <;> linarith
      have := hcom _ hsplit v hv
      simp only [equalSplit, ite_true] at this
      linarith
    · -- No player always gets the same, so there are three imputations that agree in pairs.
      left
      push Not at hcom
      obtain ⟨a, ha, b, hb, hab₀⟩ := hcom 0
      have hab : a ≠ b := fun h => hab₀ (h ▸ rfl)
      obtain ⟨i, hi⟩ := exists_eq hV ha hb
      obtain ⟨c, hc, hci⟩ : ∃ c ∈ V, c i ≠ a i := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hcom i
        by_cases h : x i = a i
        · exact ⟨y, hy, fun h' => hxy (h.trans h'.symm)⟩
        · exact ⟨x, hx, h⟩
      obtain ⟨j, hj⟩ := exists_eq hV ha hc
      obtain ⟨k, hk⟩ := exists_eq hV hb hc
      have hij : i ≠ j := fun h => hci (h ▸ hj.symm)
      have hik : i ≠ k := fun h => hci (by rw [hi]; exact h ▸ hk.symm)
      have hjk : j ≠ k := by
        rintro rfl
        have hthird : ∀ i j : Fin 3, ∃ l, i ≠ l ∧ j ≠ l := by decide
        obtain ⟨l, hil, hjl⟩ := hthird i j
        exact hab (eq_of_two hij hil hjl (hV.subset ha) (hV.subset hb) hi (hj.trans hk.symm))
      obtain ⟨hi', hj', hk'⟩ := eq_half hij hik hjk hV ha hb hc hi hj hk hab
      have ha₁ := (mem_iff hij hik hjk).1 (hV.subset ha)
      have hb₁ := (mem_iff hij hik hjk).1 (hV.subset hb)
      have hc₁ := (mem_iff hij hik hjk).1 (hV.subset hc)
      -- These three are the equal splits, and one stable set cannot be part of another one.
      have hsplit (l : Fin 3) : equalSplit l ∈ V := by
        have hval (l m : Fin 3) (h : l ≠ m) : equalSplit l m = 1 / 2 := ite_eq_right h.symm
        rcases hthree i j k hij hik hjk l with rfl | rfl | rfl
        · convert hc
          refine eq_of_two hjk hij.symm hik.symm (isStableFor_equalSplit.subset ⟨_, rfl⟩)
            (hV.subset hc) ?_ ?_
          · rw [hval _ _ hij]; linarith
          · rw [hval _ _ hik]; linarith
        · convert hb
          refine eq_of_two hik hij hjk.symm (isStableFor_equalSplit.subset ⟨_, rfl⟩)
            (hV.subset hb) ?_ ?_
          · rw [hval _ _ hij.symm]; linarith
          · rw [hval _ _ hjk]; linarith
        · convert ha
          refine eq_of_two hij hik hjk (isStableFor_equalSplit.subset ⟨_, rfl⟩)
            (hV.subset ha) ?_ ?_
          · rw [hval _ _ hik.symm]; linarith
          · rw [hval _ _ hjk.symm]; linarith
      refine (isStableFor_equalSplit.eq_of_subset hV ?_).symm
      rintro _ ⟨l, rfl⟩
      exact hsplit l
  · rintro (rfl | ⟨i, d, hd, rfl⟩)
    · exact isStableFor_equalSplit
    · exact isStableFor_fixedShare i hd.1 hd.2

end

end GameTheoryLib.Examples.StandardsOfBehavior
