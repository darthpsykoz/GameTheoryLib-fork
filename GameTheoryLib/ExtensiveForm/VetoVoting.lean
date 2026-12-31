module

public import GameTheoryLib.ExtensiveForm.Implementation
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Max

/-!
# Voting by veto

The voters strike out one option after another, in a fixed order. The last option wins. For example,
some users strike out channels until one channel is left.

If all voters are sincere, then each of them strikes out the worst option that is left. If they look
ahead, then the outcome is the same as for sincere voters in the reverse order. The next file,
`VetoCore`, is about voters who work together.
-/

namespace GameTheoryLib

public section

universe u v x

variable {N : Type u} {A : Type v} {U : Type x} [DecidableEq A]

/-! ### Sincere voters -/

/-- If sincere voters strike out options of `B` in the order `σ`, then the options `C` are left.
Each voter strikes out a worst option among those that are left. Voter `i` values the option `b` at
`u i b`.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §3.3. -/
@[expose]
def VetoLeaves [LE U] (u : N → A → U) : List N → Finset A → Finset A → Prop
  | [], B, C => C = B
  | i :: σ, B, C => ∃ b ∈ B, (∀ c ∈ B, u i b ≤ u i c) ∧ VetoLeaves u σ (B.erase b) C

namespace VetoLeaves

variable {u : N → A → U} {σ τ : List N} {B C D : Finset A}

theorem subset [LE U] (h : VetoLeaves u σ B C) : C ⊆ B := by
  induction σ generalizing B with
  | nil => exact h.subset
  | cons i σ ih =>
    obtain ⟨b, -, -, h⟩ := h
    exact (ih h).trans (Finset.erase_subset _ _)

theorem card_add_length [LE U] (h : VetoLeaves u σ B C) : C.card + σ.length = B.card := by
  induction σ generalizing B with
  | nil => simp [show C = B from h]
  | cons i σ ih =>
    obtain ⟨b, hb, -, h⟩ := h
    have := Finset.card_erase_add_one hb
    have := ih h
    rw [List.length_cons]
    omega

theorem append_iff [LE U] :
    VetoLeaves u (σ ++ τ) B D ↔ ∃ C, VetoLeaves u σ B C ∧ VetoLeaves u τ C D := by
  induction σ generalizing B with
  | nil => exact ⟨fun h => ⟨B, rfl, h⟩, fun ⟨C, hC, h⟩ => (show C = B from hC) ▸ h⟩
  | cons i σ ih =>
    simp only [List.cons_append, VetoLeaves, ih]
    constructor
    · rintro ⟨b, hb, hmin, C, h, h'⟩
      exact ⟨C, ⟨b, hb, hmin, h⟩, h'⟩
    · rintro ⟨C, ⟨b, hb, hmin, h⟩, h'⟩
      exact ⟨b, hb, hmin, C, h, h'⟩

variable [LinearOrder U]

/-- If there are enough options, then sincere voters leave some set of options. -/
theorem exists_of_length_le (h : σ.length ≤ B.card) : ∃ C, VetoLeaves u σ B C := by
  induction σ generalizing B with
  | nil => exact ⟨B, rfl⟩
  | cons i σ ih =>
    rw [List.length_cons] at h
    obtain ⟨b, hb, hmin⟩ := B.exists_min_image (u i) (Finset.card_pos.1 (by omega))
    have := Finset.card_erase_add_one hb
    obtain ⟨C, hC⟩ := ih (B := B.erase b) (by omega)
    exact ⟨C, b, hb, hmin, hC⟩

omit [DecidableEq A] in
/-- Without ties, there is only one worst option. -/
private theorem worst_unique (hu : ∀ i, Function.Injective (u i)) {i : N} {b c : A} (hb : b ∈ B)
    (hb' : ∀ d ∈ B, u i b ≤ u i d) (hc : c ∈ B) (hc' : ∀ d ∈ B, u i c ≤ u i d) : b = c :=
  hu i ((hb' c hc).antisymm (hc' b hb))

/-- Without ties, the options that are left are unique. -/
theorem unique (hu : ∀ i, Function.Injective (u i)) (hC : VetoLeaves u σ B C)
    (hD : VetoLeaves u σ B D) : C = D := by
  induction σ generalizing B with
  | nil => exact (show C = B from hC).trans (show D = B from hD).symm
  | cons i σ ih =>
    obtain ⟨b, hb, hmin, hC⟩ := hC
    obtain ⟨c, hc, hmin', hD⟩ := hD
    obtain rfl := worst_unique hu hb hmin hc hmin'
    exact ih hC hD

/-- An option that is left at the end does not change the choices of sincere voters. -/
theorem erase (h : VetoLeaves u σ B C) {y : A} (hy : y ∈ C) :
    VetoLeaves u σ (B.erase y) (C.erase y) := by
  induction σ generalizing B with
  | nil =>
    obtain rfl : C = B := h
    rfl
  | cons i σ ih =>
    obtain ⟨b, hb, hmin, h⟩ := h
    have hby : b ≠ y := (Finset.mem_erase.1 (h.subset hy)).1.symm
    refine ⟨b, Finset.mem_erase.2 ⟨hby, hb⟩, fun c hc => hmin c (Finset.mem_of_mem_erase hc), ?_⟩
    rw [Finset.erase_right_comm]
    exact ih h

/-- If one option is missing from the start, then no new options are left at the end. -/
theorem subset_of_erase (hu : ∀ i, Function.Injective (u i)) (hC : VetoLeaves u σ B C) {b : A}
    (hb : b ∈ B) (hD : VetoLeaves u σ (B.erase b) D) : D ⊆ C := by
  induction σ generalizing B b with
  | nil =>
    obtain rfl : C = B := hC
    exact (VetoLeaves.subset hD).trans (Finset.erase_subset _ _)
  | cons i σ ih =>
    obtain ⟨w, hw, hmin, hC⟩ := hC
    obtain ⟨w', hw', hmin', hD⟩ := hD
    by_cases hwb : w = b
    · subst hwb
      exact ih hC hw' hD
    · have hwB : w ∈ B.erase b := Finset.mem_erase.2 ⟨hwb, hw⟩
      obtain rfl := worst_unique hu hwB (fun d hd => hmin d (Finset.mem_of_mem_erase hd)) hw' hmin'
      rw [Finset.erase_right_comm] at hD
      exact ih hC (Finset.mem_erase.2 ⟨Ne.symm hwb, hb⟩) hD

end VetoLeaves

/-! ### Voters who look ahead -/

/-- The rules of voting by veto. The voters strike out options of `B` in the order `σ`. Then one of
the options that are left wins. We use the rules when only one option is left.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §3.3. -/
@[expose]
noncomputable def vetoRules : (σ : List N) → (B : Finset A) → σ.length < B.card →
    SequentialRules.{u, v, v} N A
  | [], _, h => .result (Finset.card_pos.1 h).choose
  | i :: σ, B, h => .ask i {b // b ∈ B} fun b => vetoRules σ (B.erase b) (by
      have := Finset.card_erase_add_one b.2
      rw [List.length_cons] at h
      omega)

/-- **Looking ahead reverses the order.** Let the preferences be without ties, and let exactly one
option be left at the end. If all voters look ahead, then the outcome is the same as for sincere
voters in the reverse order.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Lemma 3 (Mueller,
Moulin). -/
theorem isResult_vetoRules_iff [LinearOrder U] {u : N → A → U}
    (hu : ∀ i, Function.Injective (u i)) {σ : List N} {B : Finset A} (hB : σ.length + 1 = B.card)
    (h : σ.length < B.card) (a : A) :
    (vetoRules σ B h).IsResult u a ↔ VetoLeaves u σ.reverse B {a} := by
  induction σ generalizing B a with
  | nil =>
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hB.symm
    have hb := Finset.mem_singleton.1 (Finset.card_pos.1 h).choose_spec
    simp only [vetoRules, SequentialRules.IsResult, List.reverse_nil, VetoLeaves,
      Finset.singleton_inj]
    rw [hb]
  | cons i σ ih =>
    rw [List.length_cons] at hB
    have hcard (b : A) (hb : b ∈ B) : σ.length + 1 = (B.erase b).card := by
      have := Finset.card_erase_add_one hb
      omega
    -- After the other voters, two options are left. Voter `i` strikes out `y`.
    obtain ⟨D, hD⟩ := VetoLeaves.exists_of_length_le (u := u) (σ := σ.reverse) (B := B)
      (by rw [List.length_reverse]; omega)
    have hD2 := hD.card_add_length
    rw [List.length_reverse] at hD2
    obtain ⟨y, hy, hmin⟩ := D.exists_min_image (u i) (Finset.card_pos.1 (by omega))
    have hyD := Finset.card_erase_add_one hy
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (by omega : (D.erase y).card = 1)
    have hDxy (z : A) (hz : z ∈ D) : z = x ∨ z = y := by
      by_cases hzy : z = y
      · exact Or.inr hzy
      · exact Or.inl (Finset.mem_singleton.1 (hx ▸ Finset.mem_erase.2 ⟨hzy, hz⟩))
    have hxD : x ∈ D := Finset.mem_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
    have hyB := hD.subset hy
    have hyx : VetoLeaves u σ.reverse (B.erase y) {x} := hx ▸ hD.erase hy
    have hright (a : A) : VetoLeaves u (i :: σ).reverse B {a} ↔ a = x := by
      have hxl : VetoLeaves u (i :: σ).reverse B {x} := by
        rw [List.reverse_cons, VetoLeaves.append_iff]
        exact ⟨D, hD, y, hy, hmin, hx.symm⟩
      exact ⟨fun ha => Finset.singleton_injective (ha.unique hu hxl), fun ha => ha ▸ hxl⟩
    have hin (b : A) (hb : b ∈ B) (c : A) (hc : VetoLeaves u σ.reverse (B.erase b) {c}) :
        c ∈ D := hD.subset_of_erase hu hb hc (Finset.mem_singleton_self c)
    rw [hright]
    simp only [vetoRules, SequentialRules.IsResult]
    constructor
    · rintro ⟨r, hr, m, hm, rfl⟩
      have hr' (b : {b // b ∈ B}) := (ih (hcard b b.2) _ (r b)).1 (hr b)
      have hry : r ⟨y, hyB⟩ = x := Finset.singleton_injective ((hr' ⟨y, hyB⟩).unique hu hyx)
      rcases hDxy _ (hin m m.2 _ (hr' m)) with h | h
      · exact h
      · have h1 := hm ⟨y, hyB⟩
        rw [hry, h] at h1
        rw [h]
        exact hu i ((hmin x hxD).antisymm h1)
    · rintro rfl
      have hex (b : {b // b ∈ B}) : ∃ c, VetoLeaves u σ.reverse (B.erase b) {c} := by
        obtain ⟨C, hC⟩ := VetoLeaves.exists_of_length_le (u := u) (σ := σ.reverse) (B := B.erase b)
          (by rw [List.length_reverse, ← hcard b b.2]; omega)
        have h1 := hC.card_add_length
        rw [List.length_reverse, ← hcard b b.2] at h1
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 (by omega : C.card = 1)
        exact ⟨c, hC⟩
      choose r hr using hex
      have hry : r ⟨y, hyB⟩ = a := Finset.singleton_injective ((hr ⟨y, hyB⟩).unique hu hyx)
      refine ⟨r, fun b => (ih (hcard b b.2) _ (r b)).2 (hr b), ⟨y, hyB⟩, fun b => ?_, hry.symm⟩
      rw [hry]
      rcases hDxy _ (hin b b.2 _ (hr b)) with h | h
      · rw [h]
      · rw [h]
        exact hmin a hxD

end

end GameTheoryLib
