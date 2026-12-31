module

public import GameTheoryLib.NormalForm.PlacesOnLine

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# How many sellers can find a stable place?

This continues `PlacesOnLine`. The sellers only choose places on the line `[0, 1]`.

- `isNashEquilibrium_two_iff`: two sellers both go to the middle.
- `not_isNashEquilibrium_three`: for three sellers, there is no equilibrium.
- `isNashEquilibrium_four_iff`: with four sellers, two are at `1 / 4` and two at `3 / 4`.
- `isNashEquilibrium_five_iff`: with five sellers, two are at `1 / 6`, one at `1 / 2`, and two at
  `5 / 6`.
- `exists_isNashEquilibrium_places_iff`: there is an equilibrium for all numbers of sellers except
  three.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1.
-/

namespace GameTheoryLib

open Finset Function

public section

/-! ### Places with equal distances -/

/-- Take the middle points of `m` intervals of equal length. Put one or two sellers at each of them,
and two sellers at the first and at the last one. These places are balanced. -/
theorem isBalanced_of_middle {N : Type*} [Fintype N] {m : ℕ} (g : N → ℕ) (hg : ∀ i, g i < m)
    (hsurj : ∀ k < m, ∃ i, g i = k) (hcard : ∀ i, #{j | g j = g i} ≤ 2)
    (hfirst : ∀ i, g i = 0 → ∃ j, j ≠ i ∧ g j = 0)
    (hlast : ∀ i, g i + 1 = m → ∃ j, j ≠ i ∧ g j + 1 = m) :
    IsBalanced fun i => (2 * g i + 1 : ℝ) / (2 * m) := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => hN.elim i, fun i => hN.elim i, fun i => hN.elim i, fun i => hN.elim i⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le _).trans_lt (hg i₀)
  have hlt (i j : N) : (2 * g i + 1 : ℝ) / (2 * m) < (2 * g j + 1) / (2 * m) ↔ g i < g j := by
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    constructor
    · intro h
      exact_mod_cast (by linarith : (g i : ℝ) < g j)
    · intro h
      have : (g i : ℝ) < g j := by exact_mod_cast h
      linarith
  have heq (i j : N) : (2 * g i + 1 : ℝ) / (2 * m) = (2 * g j + 1) / (2 * m) ↔ g i = g j := by
    rw [div_left_inj₀ (by positivity)]
    constructor
    · intro h
      exact_mod_cast (by linarith : (g i : ℝ) = g j)
    · intro h
      rw [h]
  have hsucc (i : N) : (g i + 1 : ℝ) ≤ m := by exact_mod_cast hg i
  have hx (i : N) : (2 * g i + 1 : ℝ) / (2 * m) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [hsucc i])⟩
  have hdist (i j : N) : ((2 * g j + 1 : ℝ) / (2 * m) - (2 * g i + 1) / (2 * m)) / 2 =
      (g j - g i) / (2 * m) := by
    field_simp
    ring
  have hone (i : N) : 1 - (2 * g i + 1 : ℝ) / (2 * m) = (2 * (m - g i) - 1) / (2 * m) := by
    field_simp
    ring
  refine isBalanced_of_le (p := 1 / (2 * m)) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_) fun i hi => ?_
  · rw [leftMarket_le_iff hx]
    rcases Nat.eq_zero_or_pos (g i) with h0 | h0
    · exact Or.inl (by simp [h0])
    · obtain ⟨j, hj⟩ := hsurj (g i - 1) (by have := hg i; omega)
      refine Or.inr ⟨j, (hlt j i).2 (by omega), ?_⟩
      have : (g i : ℝ) = g j + 1 := by exact_mod_cast (by omega : g i = g j + 1)
      rw [hdist, this, add_sub_cancel_left]
  · rw [rightMarket_le_iff hx]
    rcases (Nat.succ_le_of_lt (hg i)).eq_or_lt with h0 | h0
    · have : (m : ℝ) = g i + 1 := by exact_mod_cast h0.symm
      refine Or.inl (le_of_eq ?_)
      rw [hone]
      congr 1
      rw [this]
      ring
    · obtain ⟨j, hj⟩ := hsurj (g i + 1) h0
      refine Or.inr ⟨j, (hlt i j).2 (by omega), ?_⟩
      have : (g j : ℝ) = g i + 1 := by exact_mod_cast hj
      rw [hdist, this, add_sub_cancel_left]
  · have h1 : 1 / (2 * m) ≤ leftMarket (fun i => (2 * g i + 1 : ℝ) / (2 * m)) i := by
      refine (le_leftMarket_iff hx i _).2 ⟨?_, fun j hj => ?_⟩
      · gcongr
        linarith [(g i).cast_nonneg (α := ℝ)]
      · have : (g j + 1 : ℝ) ≤ g i := by exact_mod_cast (hlt j i).1 hj
        rw [hdist]
        gcongr
        linarith
    have h2 : 1 / (2 * m) ≤ rightMarket (fun i => (2 * g i + 1 : ℝ) / (2 * m)) i := by
      refine (le_rightMarket_iff hx i _).2 ⟨?_, fun j hj => ?_⟩
      · rw [hone]
        gcongr
        linarith [hsucc i]
      · have : (g i + 1 : ℝ) ≤ g j := by exact_mod_cast (hlt i j).1 hj
        rw [hdist]
        gcongr
        linarith
    have hc : (#{j | (2 * g j + 1 : ℝ) / (2 * m) = (2 * g i + 1) / (2 * m)} : ℝ) ≤ 2 := by
      simp_rw [heq]
      exact_mod_cast hcard i
    have hc0 : (0 : ℝ) < #{j | (2 * g j + 1 : ℝ) / (2 * m) = (2 * g i + 1) / (2 * m)} := by
      exact_mod_cast card_pos.2 ⟨i, by simp⟩
    rw [nearestShare_eq, le_div_iff₀ hc0]
    have hp : (0 : ℝ) < 1 / (2 * m) := by positivity
    nlinarith
  · have h0 : g i = 0 := by
      obtain ⟨j, hj⟩ := hsurj 0 ((Nat.zero_le _).trans_lt (hg i))
      have := (hlt j i).not.1 (not_lt.2 (hi j))
      omega
    obtain ⟨j, hj, hj'⟩ := hfirst i h0
    exact ⟨j, hj, (heq j i).2 (hj'.trans h0.symm)⟩
  · have h0 : g i + 1 = m := by
      have h := hg i
      obtain ⟨j, hj⟩ := hsurj (m - 1) (by omega)
      have := (hlt i j).not.1 (not_lt.2 (hi j))
      omega
    obtain ⟨j, hj, hj'⟩ := hlast i h0
    exact ⟨j, hj, (heq j i).2 (by omega)⟩

/-- For two sellers and for at least four sellers, there are balanced places. -/
theorem exists_isBalanced {n : ℕ} (hn : 2 ≤ n) (hn3 : n ≠ 3) :
    ∃ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ IsBalanced x := by
  -- With an odd number, the seller number two is alone.
  let g (i : Fin n) : ℕ := if n % 2 = 1 ∧ 2 ≤ i.val then (i + 1) / 2 else i / 2
  have hg (i : Fin n) : g i < (n + 1) / 2 := by
    have := i.2
    simp only [g]
    split_ifs <;> omega
  refine ⟨fun i => (2 * g i + 1 : ℝ) / (2 * ((n + 1) / 2 : ℕ)), fun i => ?_,
    isBalanced_of_middle g hg (fun k hk => ?_) (fun i => ?_) (fun i hi => ?_) fun i hi => ?_⟩
  · have h1 : (g i + 1 : ℝ) ≤ ((n + 1) / 2 : ℕ) := by exact_mod_cast hg i
    have h2 : (0 : ℝ) ≤ g i := Nat.cast_nonneg _
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  · refine ⟨⟨2 * k, by omega⟩, ?_⟩
    simp only [g]
    split_ifs <;> omega
  · have : #{j | g j = g i} ≤
        #({2 * g i, if n % 2 = 1 ∧ 0 < g i then 2 * g i - 1 else 2 * g i + 1} : Finset ℕ) := by
      refine card_le_card_of_injOn Fin.val (fun j hj => ?_) Fin.val_injective.injOn
      have hj : g j = g i := by simpa using hj
      have h1 : g j = if n % 2 = 1 ∧ 2 ≤ j.val then (j.val + 1) / 2 else j.val / 2 := rfl
      rw [← hj]
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs at h1 ⊢ <;> omega
    exact this.trans card_le_two
  · have h1 : g i = if n % 2 = 1 ∧ 2 ≤ i.val then (i.val + 1) / 2 else i.val / 2 := rfl
    refine ⟨⟨1 - i.val, by omega⟩, fun h => ?_, ?_⟩
    · have := congrArg Fin.val h
      simp only at this
      omega
    · simp only [g]
      split_ifs <;> omega
  · have h1 : g i = if n % 2 = 1 ∧ 2 ≤ i.val then (i.val + 1) / 2 else i.val / 2 := rfl
    have h2 := i.2
    have h3 : n - 2 ≤ i.val := by split_ifs at h1 <;> omega
    refine ⟨⟨2 * n - 3 - i.val, by omega⟩, fun h => ?_, ?_⟩
    · have := congrArg Fin.val h
      simp only at this
      omega
    · simp only [g]
      split_ifs <;> omega

/-! ### Two to five sellers -/

section Small

variable {n : ℕ}

private theorem same_of_three {N : Type*} [Fintype N] {x : N → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (h : IsBalanced x) {i j k : N} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (h1 : x j = x i) (h2 : x k = x i) : False := by
  classical
  have h3 : #({i, j, k} : Finset N) ≤ #{l | x l = x i} :=
    card_le_card (by simp [insert_subset_iff, h1, h2])
  rw [card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩] at h3
  have := h3.trans (h.card_le_two hx i)
  omega

private theorem left_eq {N : Type*} [Finite N] {x : N → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    {i j : N} (hj : x j < x i) (h : ∀ k, x k < x i → x k ≤ x j) :
    leftMarket x i = (x i - x j) / 2 := by
  rcases leftMarket_cases hx i with ⟨h', -⟩ | ⟨k, hk, hmax, he⟩
  · exact absurd (h' j) (not_le.2 hj)
  · rw [he, le_antisymm (h k hk) (hmax j hj)]

private theorem right_eq {N : Type*} [Finite N] {x : N → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    {i j : N} (hj : x i < x j) (h : ∀ k, x i < x k → x j ≤ x k) :
    rightMarket x i = (x j - x i) / 2 := by
  rcases rightMarket_cases hx i with ⟨h', -⟩ | ⟨k, hk, hmax, he⟩
  · exact absurd (h' j) (not_le.2 hj)
  · rw [he, le_antisymm (h k hk) (hmax j hj)]

private theorem left_first {N : Type*} [Finite N] {x : N → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    {i : N} (h : ∀ k, x i ≤ x k) : leftMarket x i = x i := by
  rcases leftMarket_cases hx i with ⟨-, he⟩ | ⟨k, hk, -⟩
  · exact he
  · exact absurd (h k) (not_le.2 hk)

private theorem right_last {N : Type*} [Finite N] {x : N → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    {i : N} (h : ∀ k, x k ≤ x i) : rightMarket x i = 1 - x i := by
  rcases rightMarket_cases hx i with ⟨-, he⟩ | ⟨k, hk, -⟩
  · exact he
  · exact absurd (h k) (not_le.2 hk)

/-- The first two of at least two sellers have the same place. -/
private theorem first_pair {x : Fin (n + 2) → ℝ} (hm : Monotone x) (h : IsBalanced x) :
    x 1 = x 0 := by
  obtain ⟨j, hj, he⟩ := h.2.2.1 0 fun j => hm (Fin.zero_le j)
  exact le_antisymm ((hm (Fin.one_le_of_ne_zero hj)).trans_eq he) (hm (Fin.zero_le _))

/-- The last two of at least two sellers have the same place. -/
private theorem last_pair {x : Fin (n + 2) → ℝ} (hm : Monotone x) (h : IsBalanced x) :
    x (Fin.last n).castSucc = x (Fin.last (n + 1)) := by
  obtain ⟨j, hj, he⟩ := h.2.2.2 (Fin.last (n + 1)) fun j => hm (Fin.le_last j)
  refine le_antisymm (hm (Fin.le_last _)) (he.symm.trans_le (hm ?_))
  rw [Fin.le_def]
  have := Fin.val_lt_last hj
  simp only [Fin.val_castSucc, Fin.val_last]
  omega

/-- We can sort the sellers by their places. -/
private theorem exists_sort (x : Fin n → Set.Icc (0 : ℝ) 1) :
    ∃ e : Equiv.Perm (Fin n), Monotone fun i => (x (e i) : ℝ) :=
  ⟨_, Tuple.monotone_sort fun j => (x j : ℝ)⟩

/-- Two sellers both go to the middle.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1. -/
theorem isNashEquilibrium_two_iff (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    (placesGame (Fin 2)).IsNashEquilibrium x ↔ (x 0 : ℝ) = 1 / 2 ∧ (x 1 : ℝ) = 1 / 2 := by
  rw [isNashEquilibrium_placesGame_iff]
  have hx (j : Fin 2) := (x j).2
  constructor
  · intro h
    have he : (x 1 : ℝ) = x 0 := by
      rcases le_total (x 0 : ℝ) (x 1) with hle | hle
      · obtain ⟨j, hj, he⟩ := h.2.2.1 0 (Fin.forall_fin_two.2 ⟨le_rfl, hle⟩)
        rwa [Fin.eq_one_of_ne_zero j hj] at he
      · obtain ⟨j, hj, he⟩ := h.2.2.2 0 (Fin.forall_fin_two.2 ⟨le_rfl, hle⟩)
        rwa [Fin.eq_one_of_ne_zero j hj] at he
    have h1 := h.markets_eq (i := 0) (j := 1) (by decide) he
    rw [left_first hx (Fin.forall_fin_two.2 ⟨le_rfl, he.ge⟩)] at h1
    rw [right_last hx (Fin.forall_fin_two.2 ⟨le_rfl, he.le⟩)] at h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    have := isBalanced_of_middle (N := Fin 2) (m := 1) (fun _ => 0) (by simp) (by simp) (by simp)
      (by decide) (by decide)
    convert this using 2 with i
    fin_cases i <;> simp [h0, h1]

/-- For three sellers, there is no equilibrium.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1. -/
theorem not_isNashEquilibrium_three (x : Fin 3 → Set.Icc (0 : ℝ) 1) :
    ¬ (placesGame (Fin 3)).IsNashEquilibrium x := by
  rw [isNashEquilibrium_placesGame_iff]
  intro h
  obtain ⟨e, hm⟩ := exists_sort x
  have h' : IsBalanced fun i => (x (e i) : ℝ) := h.comp_equiv e
  have h1 := first_pair hm h'
  have h2 := last_pair hm h'
  exact same_of_three (fun j => (x (e j)).2) h' (i := 1) (j := 0) (k := 2) (by decide) (by decide)
    (by decide) h1.symm h2.symm

/-- The places are the numbers in a list, up to the order of the sellers. The numbers are balanced.
Then the places are an equilibrium. -/
private theorem isNashEquilibrium_of_perm [Nontrivial (Fin n)] {x : Fin n → Set.Icc (0 : ℝ) 1}
    {e : Equiv.Perm (Fin n)} {y : Fin n → ℝ} (hy : IsBalanced y) (h : ∀ i, (x (e i) : ℝ) = y i) :
    (placesGame (Fin n)).IsNashEquilibrium x := by
  rw [isNashEquilibrium_placesGame_iff]
  convert hy.comp_equiv e.symm using 1
  ext i
  rw [comp_apply, ← h, e.apply_symm_apply]

/-- The next place on the right in a sorted list. -/
private theorem next_right {x : Fin (n + 1) → ℝ} (hm : Monotone x) {i l : Fin (n + 1)}
    {j : Fin (n + 1)} (h : x l ≤ x i) (hj : j.val = l + 1 := by rfl) (k : Fin (n + 1))
    (hk : x i < x k) : x j ≤ x k := by
  refine hm (Fin.le_def.2 ?_)
  by_contra hlt
  exact absurd (hm (Fin.le_def.2 (by omega : k.val ≤ l.val))) (not_le.2 (h.trans_lt hk))

/-- The next place on the left in a sorted list. -/
private theorem next_left {x : Fin (n + 1) → ℝ} (hm : Monotone x) {i l : Fin (n + 1)}
    {j : Fin (n + 1)} (h : x i ≤ x l) (hj : l.val = j + 1 := by rfl) (k : Fin (n + 1))
    (hk : x k < x i) : x k ≤ x j := by
  refine hm (Fin.le_def.2 ?_)
  by_contra hlt
  exact absurd (hm (Fin.le_def.2 (by omega : l.val ≤ k.val))) (not_le.2 (hk.trans_le h))

private theorem four_eq {y : Fin 4 → ℝ} (hx : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (hm : Monotone y)
    (h : IsBalanced y) (i : Fin 4) : y i = ![1 / 4, 1 / 4, 3 / 4, 3 / 4] i := by
  have h1 : y 1 = y 0 := first_pair hm h
  have h2 : y 2 = y 3 := last_pair hm h
  have h12 : y 1 < y 2 := (hm (by decide)).lt_of_ne fun h12 =>
    same_of_three hx h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h1
      (h12.symm.trans h1)
  have a1 := h.markets_eq (i := 0) (j := 1) (by decide) h1
  have a2 := h.markets_eq (i := 3) (j := 2) (by decide) h2
  rw [left_first hx fun k => hm (Fin.zero_le k),
    right_eq hx (j := 2) (by linarith) (next_right hm (l := 1) h1.le)] at a1
  rw [right_last hx (i := 3) fun k => hm (Fin.le_last k),
    left_eq hx (j := 1) (by linarith) (next_left hm (l := 2) h2.ge)] at a2
  fin_cases i <;> simp <;> linarith

private theorem five_eq {y : Fin 5 → ℝ} (hx : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (hm : Monotone y)
    (h : IsBalanced y) (i : Fin 5) : y i = ![1 / 6, 1 / 6, 1 / 2, 5 / 6, 5 / 6] i := by
  have h1 : y 1 = y 0 := first_pair hm h
  have h2 : y 3 = y 4 := last_pair hm h
  have h12 : y 1 < y 2 := (hm (by decide)).lt_of_ne fun h12 =>
    same_of_three hx h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h1
      (h12.symm.trans h1)
  have h23 : y 2 < y 3 := (hm (by decide)).lt_of_ne fun h23 =>
    same_of_three hx h (i := 4) (j := 2) (k := 3) (by decide) (by decide) (by decide)
      (h23.trans h2) h2
  have a1 := h.markets_eq (i := 0) (j := 1) (by decide) h1
  have a2 := h.markets_eq (i := 4) (j := 3) (by decide) h2
  have a3 := (h.share_le_two_mul (i := 0) (j := 1) (by decide) h1 4).1
  have a4 := (h.share_le_two_mul (i := 4) (j := 3) (by decide) h2 0).1
  rw [left_first hx fun k => hm (Fin.zero_le k),
    right_eq hx (j := 2) (by linarith) (next_right hm (l := 1) h1.le)] at a1
  rw [right_last hx (i := 4) fun k => hm (Fin.le_last k),
    left_eq hx (j := 2) (by linarith) (next_left hm (l := 3) h2.ge)] at a2
  fin_cases i <;> simp <;> linarith

/-- With four sellers, two are at `1 / 4` and two at `3 / 4`.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1. -/
theorem isNashEquilibrium_four_iff (x : Fin 4 → Set.Icc (0 : ℝ) 1) :
    (placesGame (Fin 4)).IsNashEquilibrium x ↔
      ∃ e : Equiv.Perm (Fin 4), ∀ i, (x (e i) : ℝ) = ![1 / 4, 1 / 4, 3 / 4, 3 / 4] i := by
  constructor
  · rw [isNashEquilibrium_placesGame_iff]
    intro h
    obtain ⟨e, hm⟩ := exists_sort x
    refine ⟨e, ?_⟩
    have h' : IsBalanced fun i => (x (e i) : ℝ) := h.comp_equiv e
    exact four_eq (fun j => (x (e j)).2) hm h'
  · rintro ⟨e, he⟩
    refine isNashEquilibrium_of_perm ?_ he
    have := isBalanced_of_middle (N := Fin 4) (m := 2) (fun i => i / 2) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    convert this using 1
    ext i
    fin_cases i <;> norm_num

/-- With five sellers, two are at `1 / 6`, one is at `1 / 2`, and two are at `5 / 6`.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1. -/
theorem isNashEquilibrium_five_iff (x : Fin 5 → Set.Icc (0 : ℝ) 1) :
    (placesGame (Fin 5)).IsNashEquilibrium x ↔
      ∃ e : Equiv.Perm (Fin 5), ∀ i,
        (x (e i) : ℝ) = ![1 / 6, 1 / 6, 1 / 2, 5 / 6, 5 / 6] i := by
  constructor
  · rw [isNashEquilibrium_placesGame_iff]
    intro h
    obtain ⟨e, hm⟩ := exists_sort x
    refine ⟨e, ?_⟩
    have h' : IsBalanced fun i => (x (e i) : ℝ) := h.comp_equiv e
    exact five_eq (fun j => (x (e j)).2) hm h'
  · rintro ⟨e, he⟩
    refine isNashEquilibrium_of_perm ?_ he
    have := isBalanced_of_middle (N := Fin 5) (m := 3) (fun i => (i + i / 3) / 2) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    convert this using 1
    ext i
    fin_cases i <;> norm_num

/-- **For which numbers of sellers is there an equilibrium?** For all numbers except three.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1. -/
theorem exists_isNashEquilibrium_places_iff (n : ℕ) :
    (∃ x, (placesGame (Fin n)).IsNashEquilibrium x) ↔ n ≠ 3 := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    exact not_isNashEquilibrium_three x hx
  · intro hn
    rcases lt_or_ge n 2 with h | h
    · -- A single seller has all customers.
      have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
      refine ⟨fun _ => ⟨0, by simp⟩, fun i a => le_of_eq ?_⟩
      have hall (x : Fin n → ℝ) : nearestShare x i = 1 := by
        obtain rfl : n = 1 := by have := i.2; omega
        have (j : Fin 1) : j = i := Subsingleton.elim j i
        have h1 : {z : ℝ | 0 ≤ z ∧ z ≤ 1} = Set.Icc 0 1 := rfl
        simp [nearestShare, this, h1]
      have key (p : Fin n → Set.Icc (0 : ℝ) 1) : (placesGame (Fin n)).payoff p i = 1 :=
        hall fun j => (p j : ℝ)
      exact (key _).trans (key _).symm
    · obtain ⟨x, hx, hb⟩ := exists_isBalanced h hn
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h
      exact ⟨fun i => ⟨x i, hx i⟩, (isNashEquilibrium_placesGame_iff _).2 hb⟩

end Small

end

end GameTheoryLib
