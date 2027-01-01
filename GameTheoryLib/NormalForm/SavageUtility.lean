module

public import GameTheoryLib.NormalForm.SavagePreference
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Savage's theorem: subjective expected utility

A player compares acts, which give an outcome in each state. We do not assume that the player uses
probabilities or utilities. If the preference satisfies Savage's conditions `P1` to `P6`
(`GameTheoryLib.IsSavagePreference`), then it looks as if the player does both: there are a
probability `π` on the events and a utility function `u` on the outcomes, such that the player
prefers the act with the larger expected utility (`IsSavagePreference.exists_actUtility`). The
probability is unique, and the utility function is unique up to its zero and its unit
(`IsSavagePreference.actUtility_unique`).

This holds for all acts with finitely many outcomes. For acts with infinitely many outcomes, Savage
has another condition `P7`; see `GameTheoryLib.NormalForm.SavageIntegral`. If there are only
finitely many outcomes at all, then the converse also holds (`isSavagePreference_iff`).

For the proof, replace all outcomes of an act by the best and the worst one, with the shares from
`IsSavagePreference.exists_share`. Then the act is a bet on an event, and the expected utility is
the probability of this event.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §7, Theorem 7.1, after Savage (1954).
-/

namespace GameTheoryLib

public section

open Set

variable {S X : Type*}

/-- The expected utility of an act with finitely many outcomes. The probability `π` of the events
and the utility `u` of the outcomes belong to the player. -/
@[expose] noncomputable def actUtility (π : Set S → ℝ) (u : X → ℝ) (f : S → X) : ℝ :=
  ∑ᶠ x, π (f ⁻¹' {x}) * u x

/-! ### Calculations with expected utility -/

section Utility

variable {π : Set S → ℝ} (hπ : IsAdditiveProbability π) {u : X → ℝ} {f : S → X}

include hπ

/-- The expected utility is a finite sum. -/
theorem actUtility_eq_sum {V : Finset X} (hV : ∀ s, f s ∈ V) :
    actUtility π u f = ∑ x ∈ V, π (f ⁻¹' {x}) * u x := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_contra hxV
  have : f ⁻¹' {x} = ∅ := eq_empty_of_forall_notMem fun s hs => hxV (by
    rw [← show f s = x from hs]
    exact hV s)
  rw [Function.mem_support, this, hπ.empty, zero_mul] at hx
  exact hx rfl

/-- The probability of finitely many outcomes is a sum. -/
theorem IsAdditiveProbability.sum_preimage (A : Set S) (V : Finset X) :
    ∑ x ∈ V, π (A ∩ f ⁻¹' {x}) = π (A ∩ f ⁻¹' V) := by
  classical
  induction V using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.coe_empty, preimage_empty, inter_empty, hπ.empty]
  | @insert x V hx ih =>
    rw [Finset.sum_insert hx, ih, Finset.coe_insert, insert_eq, preimage_union,
      inter_union_distrib_left, hπ.union]
    refine Disjoint.mono inter_subset_right inter_subset_right (disjoint_left.2 fun s hs hs' => ?_)
    rw [mem_preimage, mem_singleton_iff] at hs
    rw [mem_preimage, hs] at hs'
    exact hx hs'

/-- A utility function can get another zero and another unit. -/
theorem actUtility_mul_add (hf : (range f).Finite) (a b : ℝ) :
    actUtility π (fun x => a * u x + b) f = a * actUtility π u f + b := by
  have hV (s) : f s ∈ hf.toFinset := hf.mem_toFinset.2 (mem_range_self s)
  have hsum := hπ.sum_preimage (f := f) univ hf.toFinset
  simp only [univ_inter] at hsum
  rw [show f ⁻¹' (hf.toFinset : Set X) = univ from eq_univ_of_forall hV, hπ.univ] at hsum
  rw [actUtility_eq_sum hπ hV, actUtility_eq_sum hπ hV]
  calc ∑ x ∈ hf.toFinset, π (f ⁻¹' {x}) * (a * u x + b)
      = a * ∑ x ∈ hf.toFinset, π (f ⁻¹' {x}) * u x + (∑ x ∈ hf.toFinset, π (f ⁻¹' {x})) * b := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [hsum, one_mul]

/-- The expected utility of a bet. -/
theorem actUtility_bet (x y : X) (B : Set S) :
    actUtility π u (bet x B y) = π B * u x + (1 - π B) * u y := by
  classical
  have hB : π Bᶜ = 1 - π B := by
    have := hπ.union B Bᶜ disjoint_compl_right
    rw [union_compl_self, hπ.univ] at this
    linarith
  have hV (s) : bet x B y s ∈ ({x, y} : Finset X) := by
    by_cases hs : s ∈ B
    · rw [bet, splice_of_mem hs]
      exact Finset.mem_insert_self _ _
    · rw [bet, splice_of_notMem hs]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [actUtility_eq_sum hπ hV]
  by_cases hxy : x = y
  · subst hxy
    have : bet x B x ⁻¹' {x} = univ := eq_univ_of_forall fun s => by
      simpa using hV s
    rw [Finset.pair_eq_singleton, Finset.sum_singleton, this, hπ.univ]
    ring
  · have h₁ : bet x B y ⁻¹' {x} = B := by
      ext s
      by_cases hs : s ∈ B
      · simp [bet, splice_of_mem hs, hs]
      · simp [bet, splice_of_notMem hs, hs, Ne.symm hxy]
    have h₂ : bet x B y ⁻¹' {y} = Bᶜ := by
      ext s
      by_cases hs : s ∈ B
      · simp [bet, splice_of_mem hs, hs, hxy]
      · simp [bet, splice_of_notMem hs, hs]
    rw [Finset.sum_pair hxy, h₁, h₂, hB]

/-- The expected utility of a certain outcome. -/
theorem actUtility_const (x : X) : actUtility π u (fun _ => x) = u x := by
  rw [← bet_univ x x, actUtility_bet hπ, hπ.univ]
  ring

end Utility

/-- A bet has at most two outcomes. -/
theorem finite_range_bet (x : X) (B : Set S) (y : X) :
    (range (bet x B y)).Finite :=
  (Set.toFinite {x, y}).subset (range_subset_iff.2 fun s => by
    by_cases hs : s ∈ B
    · rw [bet, splice_of_mem hs]
      exact mem_insert _ _
    · rw [bet, splice_of_notMem hs]
      exact mem_insert_of_mem _ rfl)

/-! ### Uniqueness -/

/-- The utility function `u` describes the preference for all acts with finitely many outcomes, if
all outcomes are in `J`. -/
private def Describes (P : (S → X) → (S → X) → Prop) (π : Set S → ℝ) (J : Set X) (u : X → ℝ) :
    Prop :=
  ∀ f g : S → X, (range f).Finite → (range g).Finite → (∀ s, f s ∈ J) → (∀ s, g s ∈ J) →
    (P f g ↔ actUtility π u g < actUtility π u f)

section Unique

variable {P : (S → X) → (S → X) → Prop} {π : Set S → ℝ} (hπ : IsAdditiveProbability π)
  {J : Set X} {u v : X → ℝ} {x y z : X}

include hπ

private theorem Describes.bet_iff (hu : Describes P π J u) {x y x' y' : X} (hx : x ∈ J)
    (hy : y ∈ J) (hx' : x' ∈ J) (hy' : y' ∈ J) (A B : Set S) :
    P (bet x A y) (bet x' B y') ↔
      π B * u x' + (1 - π B) * u y' < π A * u x + (1 - π A) * u y := by
  have hmem {x y : X} (hx : x ∈ J) (hy : y ∈ J) (A : Set S) (s : S) : bet x A y s ∈ J := by
    by_cases hs : s ∈ A
    · rwa [bet, splice_of_mem hs]
    · rwa [bet, splice_of_notMem hs]
  rw [hu _ _ (finite_range_bet _ _ _) (finite_range_bet _ _ _) (hmem hx hy A) (hmem hx' hy' B),
    actUtility_bet hπ, actUtility_bet hπ]

private theorem Describes.not_lt (hdiv : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∃ B : Set S, π B = c)
    (hu : Describes P π J u) (hv : Describes P π J v) (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J)
    (hux : u x = 1) (huy : u y = 0) (hvx : v x = 1) (hvy : v y = 0) : ¬ u z < v z := by
  intro hlt
  have hiff {x y x' y' : X} (hx : x ∈ J) (hy : y ∈ J) (hx' : x' ∈ J) (hy' : y' ∈ J)
      (A B : Set S) := (hu.bet_iff hπ hx hy hx' hy' A B).symm.trans
    (hv.bet_iff hπ hx hy hx' hy' A B)
  by_cases h₁ : 1 < v z
  · -- Compare `x` with a bet on `z` against `y`.
    obtain ⟨B, hB⟩ := hdiv (1 / v z) (by positivity) (by
      rw [div_le_one (by linarith)]
      exact h₁.le)
    have := hiff hx hx hz hy univ B
    rw [hB, hπ.univ, hux, huy, hvx, hvy, one_div_mul_cancel (by linarith)] at this
    have h₂ : 1 / v z * u z < 1 := by
      rw [one_div_mul_eq_div, div_lt_one (by linarith)]
      exact hlt
    have := this.1 (by linarith)
    linarith
  · by_cases h₀ : 0 ≤ u z
    · -- Compare `z` with a bet on `x` against `y`.
      obtain ⟨B, hB⟩ := hdiv (u z) h₀ (by linarith)
      have := hiff hz hz hx hy univ B
      rw [hB, hπ.univ, hux, huy, hvx, hvy] at this
      have := this.2 (by linarith)
      linarith
    · by_cases h₂ : 0 ≤ v z
      · have := hiff hy hy hz hz univ univ
        rw [hπ.univ, huy, hvy] at this
        have := this.1 (by linarith)
        linarith
      · -- Compare `y` with a bet on `x` against `z`.
        push Not at h₀ h₂
        have hpos : 0 < 1 - v z := by linarith
        obtain ⟨B, hB⟩ := hdiv (-v z / (1 - v z)) (div_nonneg (by linarith) hpos.le)
          ((div_le_one hpos).2 (by linarith))
        have := hiff hy hy hx hz univ B
        rw [hB, hπ.univ, hux, huy, hvx, hvy] at this
        have h₃ : 1 - -v z / (1 - v z) = 1 / (1 - v z) := by
          field_simp
          ring
        have h₄ : -v z / (1 - v z) * 1 + 1 / (1 - v z) * v z = 0 := by ring
        have h₅ : 1 / (1 - v z) * u z < 1 / (1 - v z) * v z :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        rw [h₃, h₄] at this
        have := this.1 (by linarith)
        linarith

private theorem Describes.eq (hdiv : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∃ B : Set S, π B = c)
    (hu : Describes P π J u) (hv : Describes P π J v) (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J)
    (hux : u x = 1) (huy : u y = 0) (hvx : v x = 1) (hvy : v y = 0) : u z = v z :=
  le_antisymm (_root_.not_lt.1 (hv.not_lt hπ hdiv hu hx hy hz hvx hvy hux huy))
    (_root_.not_lt.1 (hu.not_lt hπ hdiv hv hx hy hz hux huy hvx hvy))

/-- A utility function can be changed such that two given outcomes have the utilities one and
zero. -/
private theorem Describes.normalize (hu : Describes P π J u) (hxy : u y < u x) :
    Describes P π J fun z => 1 / (u x - u y) * u z + -u y / (u x - u y) := by
  intro f g hf hg hfJ hgJ
  have : 0 < 1 / (u x - u y) := one_div_pos.2 (sub_pos.2 hxy)
  rw [hu f g hf hg hfJ hgJ, actUtility_mul_add hπ hf, actUtility_mul_add hπ hg,
    add_lt_add_iff_right, mul_lt_mul_iff_right₀ this]

omit hπ in
private theorem normalize_apply (hxy : u y < u x) :
    1 / (u x - u y) * u x + -u y / (u x - u y) = 1 ∧
      1 / (u x - u y) * u y + -u y / (u x - u y) = 0 := by
  have : u x - u y ≠ 0 := (sub_pos.2 hxy).ne'
  constructor
  · field_simp
    ring
  · field_simp
    ring

end Unique

/-! ### Existence -/

namespace IsSavagePreference

variable {P : (S → X) → (S → X) → Prop} (h : IsSavagePreference P) {x y : X}

include h

/-- Among finitely many outcomes, there is a best one. -/
private theorem exists_best (V : Finset X) (hV : V.Nonempty) :
    ∃ x ∈ V, ∀ z ∈ V, ¬ P (fun _ => z) fun _ => x := by
  classical
  induction hV using Finset.Nonempty.cons_induction with
  | singleton x => exact ⟨x, by simp, fun z hz => by
      rw [Finset.mem_singleton.1 hz]; exact h.le_refl _⟩
  | cons w V hw _ ih =>
    obtain ⟨x, hx, hmax⟩ := ih
    by_cases hwx : P (fun _ => w) fun _ => x
    · refine ⟨w, Finset.mem_cons_self w V, fun z hz => ?_⟩
      obtain rfl | hz := Finset.mem_cons.1 hz
      exacts [h.le_refl _, h.le_trans (hmax z hz) (h.asymm hwx)]
    · refine ⟨x, Finset.mem_cons_of_mem hx, fun z hz => ?_⟩
      obtain rfl | hz := Finset.mem_cons.1 hz
      exacts [hwx, hmax z hz]

/-- Among finitely many outcomes, there is a worst one. -/
private theorem exists_worst (V : Finset X) (hV : V.Nonempty) :
    ∃ x ∈ V, ∀ z ∈ V, ¬ P (fun _ => x) fun _ => z := by
  classical
  induction hV using Finset.Nonempty.cons_induction with
  | singleton x => exact ⟨x, by simp, fun z hz => by
      rw [Finset.mem_singleton.1 hz]; exact h.le_refl _⟩
  | cons w V hw _ ih =>
    obtain ⟨x, hx, hmin⟩ := ih
    by_cases hwx : P (fun _ => x) fun _ => w
    · refine ⟨w, Finset.mem_cons_self w V, fun z hz => ?_⟩
      obtain rfl | hz := Finset.mem_cons.1 hz
      exacts [h.le_refl _, h.le_trans (h.asymm hwx) (hmin z hz)]
    · refine ⟨x, Finset.mem_cons_of_mem hx, fun z hz => ?_⟩
      obtain rfl | hz := Finset.mem_cons.1 hz
      exacts [hwx, hmin z hz]

variable {π : Set S → ℝ} (hπ : IsAdditiveProbability π)
  (hP : ∀ x y, P (fun _ => x) (fun _ => y) → ∀ A B, P (bet x A y) (bet x B y) ↔ π B < π A)
  (hdiv : ∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A)

include hπ hP hdiv

/-- For outcomes between a good one and a bad one, there is a utility function. -/
private theorem exists_describes (hxy : P (fun _ => x) fun _ => y) :
    ∃ u, Describes P π {z | ¬ P (fun _ => z) (fun _ => x) ∧ ¬ P (fun _ => y) fun _ => z} u := by
  classical
  have hshare (z : X) : ∃ c, ¬ P (fun _ => z) (fun _ => x) → ¬ P (fun _ => y) (fun _ => z) →
      ∀ A, ∃ B ⊆ A, π B = c * π A ∧
        ∀ k, ¬ P (splice A (fun _ => z) k) (splice A (bet x B y) k) ∧
          ¬ P (splice A (bet x B y) k) (splice A (fun _ => z) k) := by
    by_cases hz : ¬ P (fun _ => z) (fun _ => x) ∧ ¬ P (fun _ => y) fun _ => z
    · obtain ⟨c, hc⟩ := h.exists_share hπ hP hdiv hxy hz.1 hz.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h₁ h₂ => (hz ⟨h₁, h₂⟩).elim⟩
  choose u hu using hshare
  refine ⟨u, ?_⟩
  -- Each act is as good as a bet on an event with the probability `actUtility π u f`.
  have key (f : S → X) (hf : (range f).Finite)
      (hfJ : ∀ s, ¬ P (fun _ => f s) (fun _ => x) ∧ ¬ P (fun _ => y) fun _ => f s) :
      ∃ B, π B = actUtility π u f ∧ ¬ P f (bet x B y) ∧ ¬ P (bet x B y) f := by
    have hstep (V : Finset X) : ∃ B ⊆ f ⁻¹' V, π B = ∑ z ∈ V, π (f ⁻¹' {z}) * u z ∧
        ¬ P f (splice (f ⁻¹' V) (bet x B y) f) ∧ ¬ P (splice (f ⁻¹' V) (bet x B y) f) f := by
      induction V using Finset.induction_on with
      | empty =>
        refine ⟨∅, empty_subset _, by rw [Finset.sum_empty, hπ.empty], ?_⟩
        have : splice (f ⁻¹' ((∅ : Finset X) : Set X)) (bet x ∅ y) f = f := by
          ext s
          rw [splice_of_notMem (by simp)]
        rw [this]
        exact ⟨h.le_refl f, h.le_refl f⟩
      | @insert z V hz ih =>
        obtain ⟨B, hB, hπB, h₁, h₂⟩ := ih
        by_cases hzf : ∃ s, f s = z
        · obtain ⟨s₀, hs₀⟩ := hzf
          obtain ⟨C, hC, hπC, hk⟩ := hu z (hs₀ ▸ (hfJ s₀).1) (hs₀ ▸ (hfJ s₀).2) (f ⁻¹' {z})
          have hd : Disjoint (f ⁻¹' {z}) (f ⁻¹' (V : Set X)) := disjoint_left.2 fun s hs hs' => by
            rw [mem_preimage, mem_singleton_iff] at hs
            rw [mem_preimage, hs] at hs'
            exact hz hs'
          have e₁ : splice (f ⁻¹' {z}) (fun _ => z) (splice (f ⁻¹' V) (bet x B y) f) =
              splice (f ⁻¹' V) (bet x B y) f := by
            ext s
            by_cases hs : s ∈ f ⁻¹' {z}
            · rw [splice_of_mem hs, splice_of_notMem (disjoint_left.1 hd hs)]
              exact Eq.symm hs
            · rw [splice_of_notMem hs]
          have e₂ : splice (f ⁻¹' {z}) (bet x C y) (splice (f ⁻¹' V) (bet x B y) f) =
              splice (f ⁻¹' (insert z V : Finset X)) (bet x (C ∪ B) y) f := by
            ext s
            by_cases hs : s ∈ f ⁻¹' {z}
            · have hs' : s ∈ f ⁻¹' ((insert z V : Finset X) : Set X) := by
                rw [Finset.coe_insert]
                exact Or.inl hs
              rw [splice_of_mem hs, splice_of_mem hs', ← splice_bet]
              by_cases hsC : s ∈ C
              · rw [splice_of_mem hsC, bet, splice_of_mem hsC]
              · rw [splice_of_notMem hsC, bet, splice_of_notMem hsC, bet,
                  splice_of_notMem fun h' => disjoint_left.1 hd hs (hB h')]
            · rw [splice_of_notMem hs]
              by_cases hsV : s ∈ f ⁻¹' (V : Set X)
              · have hs' : s ∈ f ⁻¹' ((insert z V : Finset X) : Set X) := by
                  rw [Finset.coe_insert]
                  exact Or.inr hsV
                rw [splice_of_mem hsV, splice_of_mem hs', ← splice_bet,
                  splice_of_notMem fun h' => hs (hC h')]
              · have hs' : s ∉ f ⁻¹' ((insert z V : Finset X) : Set X) := by
                  rw [Finset.coe_insert]
                  exact fun h' => h'.elim hs hsV
                rw [splice_of_notMem hsV, splice_of_notMem hs']
          obtain ⟨h₃, h₄⟩ := hk (splice (f ⁻¹' V) (bet x B y) f)
          rw [e₁, e₂] at h₃ h₄
          refine ⟨C ∪ B, ?_, ?_, h.le_trans h₁ h₃, h.le_trans h₄ h₂⟩
          · rw [Finset.coe_insert, insert_eq, preimage_union]
            exact union_subset_union hC hB
          · rw [Finset.sum_insert hz, hπ.union _ _ (hd.mono hC hB), hπB, hπC, mul_comm (u z)]
        · have he : f ⁻¹' {z} = ∅ := eq_empty_of_forall_notMem fun s hs => hzf ⟨s, hs⟩
          have he' : f ⁻¹' ((insert z V : Finset X) : Set X) = f ⁻¹' (V : Set X) := by
            rw [Finset.coe_insert, insert_eq, preimage_union, he, empty_union]
          rw [he', Finset.sum_insert hz, he, hπ.empty, zero_mul, zero_add]
          exact ⟨B, hB, hπB, h₁, h₂⟩
    obtain ⟨B, -, hπB, h₁, h₂⟩ := hstep hf.toFinset
    have hV (s) : f s ∈ hf.toFinset := hf.mem_toFinset.2 (mem_range_self s)
    have he : splice (f ⁻¹' hf.toFinset) (bet x B y) f = bet x B y :=
      funext fun s => splice_of_mem (hV s)
    rw [he] at h₁ h₂
    exact ⟨B, hπB.trans (actUtility_eq_sum hπ hV).symm, h₁, h₂⟩
  intro f g hf hg hfJ hgJ
  obtain ⟨B, hB, h₁, h₂⟩ := key f hf hfJ
  obtain ⟨C, hC, h₃, h₄⟩ := key g hg hgJ
  rw [← hB, ← hC, ← hP x y hxy]
  exact ⟨fun h' => h.lt_of_le_of_lt h₄ (h.lt_of_lt_of_le h' h₁),
    fun h' => h.lt_of_le_of_lt h₃ (h.lt_of_lt_of_le h' h₂)⟩

omit hπ hP hdiv in
/-- **Savage's theorem.** If a preference over acts satisfies the conditions `P1` to `P6`, then
there are a probability `π` and a utility function `u` such that the player prefers the act with the
larger expected utility. This is for acts with finitely many outcomes. Each event has parts of all
smaller probabilities.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.1. -/
theorem exists_actUtility : ∃ (π : Set S → ℝ) (u : X → ℝ), IsAdditiveProbability π ∧
    (∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A) ∧
    ∀ f g : S → X, (range f).Finite → (range g).Finite →
      (P f g ↔ actUtility π u g < actUtility π u f) := by
  classical
  obtain ⟨π, hπ, hP, hdiv⟩ := h.exists_probability
  obtain ⟨x, y, hxy⟩ := h.nontrivial
  have hdiv' (c : ℝ) (h₀ : 0 ≤ c) (h₁ : c ≤ 1) : ∃ B : Set S, π B = c := by
    obtain ⟨B, -, hB⟩ := hdiv univ c h₀ h₁
    exact ⟨B, by rw [hB, hπ.univ, mul_one]⟩
  -- For finitely many outcomes, there is a utility function with `u x = 1` and `u y = 0`.
  have hfin (V : Finset X) (hx : x ∈ V) (hy : y ∈ V) :
      ∃ u : X → ℝ, Describes P π V u ∧ u x = 1 ∧ u y = 0 := by
    obtain ⟨x', hx', hmax⟩ := h.exists_best V ⟨x, hx⟩
    obtain ⟨y', hy', hmin⟩ := h.exists_worst V ⟨x, hx⟩
    obtain ⟨u, hu⟩ := h.exists_describes hπ hP hdiv
      (h.lt_of_le_of_lt (hmin y hy) (h.lt_of_lt_of_le hxy (hmax x hx)))
    have hu' : Describes P π V u := fun f g hf hg hfV hgV =>
      hu f g hf hg (fun s => ⟨hmax _ (hfV s), hmin _ (hfV s)⟩)
        fun s => ⟨hmax _ (hgV s), hmin _ (hgV s)⟩
    have hlt : u y < u x := by
      have := (hu' _ _ (finite_range_const) (finite_range_const) (fun _ => hx) fun _ => hy).1 hxy
      rwa [actUtility_const hπ, actUtility_const hπ] at this
    exact ⟨_, hu'.normalize hπ hlt, normalize_apply hlt⟩
  choose! u hu hux huy using hfin
  refine ⟨π, fun z => u {z, x, y} z, hπ, hdiv, fun f g hf hg => ?_⟩
  set V : Finset X := insert x (insert y (hf.toFinset ∪ hg.toFinset)) with hV
  have hxV : x ∈ V := Finset.mem_insert_self _ _
  have hyV : y ∈ V := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfV (s) : f s ∈ V := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (hf.mem_toFinset.2 (mem_range_self s))))
  have hgV (s) : g s ∈ V := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (hg.mem_toFinset.2 (mem_range_self s))))
  have heq (z) (hz : z ∈ V) : u {z, x, y} z = u V z := by
    have hx' : x ∈ ({z, x, y} : Finset X) := by simp
    have hy' : y ∈ ({z, x, y} : Finset X) := by simp
    have hsub : (({z, x, y} : Finset X) : Set X) ⊆ V := by
      intro w hw
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hw
      obtain rfl | rfl | rfl := hw
      exacts [hz, hxV, hyV]
    have hres : Describes P π ({z, x, y} : Finset X) (u V) := fun f g hf hg hfJ hgJ =>
      hu V hxV hyV f g hf hg (fun s => hsub (hfJ s)) fun s => hsub (hgJ s)
    exact (hu _ hx' hy').eq hπ hdiv' hres hx' hy' (by simp) (hux _ hx' hy') (huy _ hx' hy')
      (hux V hxV hyV) (huy V hxV hyV)
  have hsum (f : S → X) (hfV : ∀ s, f s ∈ V) :
      actUtility π (fun z => u {z, x, y} z) f = actUtility π (u V) f := by
    rw [actUtility_eq_sum hπ hfV, actUtility_eq_sum hπ hfV]
    exact Finset.sum_congr rfl fun z hz => by rw [heq z hz]
  rw [hu V hxV hyV f g hf hg hfV hgV, hsum f hfV, hsum g hgV]

omit hπ hP hdiv in
/-- **The probability and the utility function are unique,** up to the zero and the unit of the
utility function.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.1. -/
theorem actUtility_unique {π π' : Set S → ℝ} {u u' : X → ℝ} (hπ : IsAdditiveProbability π)
    (hu : ∀ f g : S → X, (range f).Finite → (range g).Finite →
      (P f g ↔ actUtility π u g < actUtility π u f))
    (hπ' : IsAdditiveProbability π')
    (hu' : ∀ f g : S → X, (range f).Finite → (range g).Finite →
      (P f g ↔ actUtility π' u' g < actUtility π' u' f)) :
    π' = π ∧ ∃ a b : ℝ, 0 < a ∧ ∀ x, u' x = a * u x + b := by
  obtain ⟨x, y, hxy⟩ := h.nontrivial
  have hbet {π : Set S → ℝ} {u : X → ℝ} (hπ : IsAdditiveProbability π)
      (hu : ∀ f g : S → X, (range f).Finite → (range g).Finite →
        (P f g ↔ actUtility π u g < actUtility π u f)) :
      u y < u x ∧ ∀ A B, P (bet x A y) (bet x B y) ↔ π B < π A := by
    have hlt := (hu _ _ finite_range_const finite_range_const).1 hxy
    rw [actUtility_const hπ, actUtility_const hπ] at hlt
    refine ⟨hlt, fun A B => ?_⟩
    rw [hu _ _ (finite_range_bet _ _ _) (finite_range_bet _ _ _), actUtility_bet hπ,
      actUtility_bet hπ]
    have h₀ : 0 < u x - u y := sub_pos.2 hlt
    rw [← mul_lt_mul_iff_left₀ (b := π B) h₀]
    constructor <;> intro h' <;> linarith
  obtain ⟨hlt, h₁⟩ := hbet hπ hu
  obtain ⟨hlt', h₁'⟩ := hbet hπ' hu'
  have hfine := h.isFineComparison hxy
  obtain ⟨_, _, huniq⟩ := hfine.existsUnique_probability
  obtain rfl : π' = π := (huniq π' ⟨hπ', h₁'⟩).trans (huniq π ⟨hπ, h₁⟩).symm
  have hdiv (c : ℝ) (h₀ : 0 ≤ c) (hc : c ≤ 1) : ∃ B : Set S, π' B = c := by
    obtain ⟨B, -, hB⟩ := hfine.exists_subset_eq_mul hπ' h₁' univ h₀ hc
    exact ⟨B, by rw [hB, hπ'.univ, mul_one]⟩
  have hd : Describes P π' univ u := fun f g hf hg _ _ => hu f g hf hg
  have hd' : Describes P π' univ u' := fun f g hf hg _ _ => hu' f g hf hg
  refine ⟨rfl, (u' x - u' y) / (u x - u y), u' y - (u' x - u' y) / (u x - u y) * u y,
    div_pos (sub_pos.2 hlt') (sub_pos.2 hlt), fun z => ?_⟩
  have := (hd.normalize hπ' hlt).eq hπ' hdiv (hd'.normalize hπ' hlt') (mem_univ x) (mem_univ y)
    (mem_univ z) (normalize_apply hlt).1 (normalize_apply hlt).2 (normalize_apply hlt').1
    (normalize_apply hlt').2
  have h₀ : u x - u y ≠ 0 := (sub_pos.2 hlt).ne'
  have h₀' : u' x - u' y ≠ 0 := (sub_pos.2 hlt').ne'
  field_simp at this ⊢
  linarith

end IsSavagePreference

/-! ### The converse -/

section Converse

variable [Fintype X] {π : Set S → ℝ} (hπ : IsAdditiveProbability π) {u : X → ℝ} {f g : S → X}

/-- The part of the expected utility that comes from the event `A`. -/
private noncomputable def partUtility (π : Set S → ℝ) (u : X → ℝ) (A : Set S) (f : S → X) : ℝ :=
  ∑ x, π (A ∩ f ⁻¹' {x}) * u x

private theorem partUtility_congr {A : Set S} (hfg : EqOn f g A) :
    partUtility π u A f = partUtility π u A g := by
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  ext s
  exact and_congr_right fun hs => by rw [mem_preimage, mem_preimage, hfg hs]

include hπ

private theorem actUtility_eq_add (A : Set S) (f : S → X) :
    actUtility π u f = partUtility π u A f + partUtility π u Aᶜ f := by
  rw [actUtility_eq_sum hπ fun s => Finset.mem_univ (f s), partUtility, partUtility,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← add_mul, ← hπ.union _ _ (disjoint_compl_right.mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right, union_compl_self, univ_inter]

private theorem partUtility_const (A : Set S) (x : X) :
    partUtility π u A (fun _ => x) = π A * u x := by
  classical
  rw [partUtility, Finset.sum_eq_single x]
  · rw [show (fun _ : S => x) ⁻¹' {x} = univ from eq_univ_of_forall fun _ => rfl, inter_univ]
  · intro y _ hy
    rw [show (fun _ : S => x) ⁻¹' {y} = ∅ from eq_empty_of_forall_notMem fun _ h' => hy h'.symm,
      inter_empty, hπ.empty, zero_mul]
  · exact fun h' => (h' (Finset.mem_univ x)).elim

private theorem abs_partUtility_le {M : ℝ} (hM : ∀ x, |u x| ≤ M) (A : Set S) (f : S → X) :
    |partUtility π u A f| ≤ M * π A := by
  have hsum := hπ.sum_preimage (f := f) A Finset.univ
  rw [Finset.coe_univ, preimage_univ, inter_univ] at hsum
  rw [← hsum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (hπ.nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM x) (hπ.nonneg _)

private theorem actUtility_splice_sub (A : Set S) (f g : S → X) :
    actUtility π u (splice A f g) = partUtility π u A f + partUtility π u Aᶜ g := by
  rw [actUtility_eq_add hπ A, partUtility_congr (A := A) fun s hs => splice_of_mem hs,
    partUtility_congr (A := Aᶜ) fun s hs => splice_of_notMem hs]

omit [Fintype X] in
/-- Expected utility satisfies Savage's conditions, if there are finitely many outcomes, not all of
them have the same utility, and each event has a half of its probability. -/
theorem IsAdditiveProbability.isSavagePreference [Finite X]
    (hhalf : ∀ A, ∃ B ⊆ A, π B = 1 / 2 * π A)
    (hu : ∃ x y, u y < u x) :
    IsSavagePreference fun f g : S → X => actUtility π u g < actUtility π u f := by
  let := Fintype.ofFinite X
  exact {
    asymm := fun h' => h'.not_gt
    negTrans g h' := (lt_or_ge (actUtility π u g) _).imp_right h'.trans_le
    sureThing := by
      intro A f g f' g' h₁ h₂ h₃ h₄ h'
      rw [actUtility_eq_add hπ A g, actUtility_eq_add hπ A f] at h'
      rw [actUtility_eq_add hπ A g', actUtility_eq_add hπ A f']
      rw [partUtility_congr h₁, partUtility_congr h₂, partUtility_congr h₃] at h'
      rw [partUtility_congr h₄]
      linarith
    outcome := by
      intro A x y k hA
      have hpos : 0 < π A := by
        refine (hπ.nonneg A).lt_of_ne fun h₀ => hA fun f g hfg => ?_
        obtain ⟨M, hM⟩ := (Set.finite_range fun x => |u x|).bddAbove
        have hz (f : S → X) : partUtility π u A f = 0 := by
          have := abs_partUtility_le hπ (fun x => hM (mem_range_self x)) A f
          rw [← h₀, mul_zero] at this
          exact abs_nonpos_iff.1 this
        change ¬ actUtility π u g < actUtility π u f
        rw [actUtility_eq_add hπ A g, actUtility_eq_add hπ A f, hz, hz, partUtility_congr hfg]
        exact lt_irrefl _
      rw [actUtility_splice_sub hπ, actUtility_splice_sub hπ, partUtility_const hπ,
        partUtility_const hπ, actUtility_const hπ, actUtility_const hπ, add_lt_add_iff_right,
        mul_lt_mul_iff_right₀ hpos]
    prize := by
      intro A B x y x' y' h₁ h₂ h'
      rw [actUtility_const hπ, actUtility_const hπ] at h₁ h₂
      rw [actUtility_bet hπ, actUtility_bet hπ] at h' ⊢
      have h₃ : π B < π A := by
        by_contra! hle
        nlinarith
      nlinarith
    nontrivial := by
      obtain ⟨x, y, hxy⟩ := hu
      exact ⟨x, y, by rwa [actUtility_const hπ, actUtility_const hπ]⟩
    small := by
      intro f g hfg x
      obtain ⟨M, hM⟩ := (Set.finite_range fun x => |u x|).bddAbove
      have hM' (y) : |u y| ≤ M := hM (mem_range_self y)
      have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM' x)
      have hpos : 0 < (actUtility π u f - actUtility π u g) / (2 * M + 1) :=
        div_pos (sub_pos.2 hfg) (by linarith)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨T, hT, hTd, hT', hTC⟩ := hπ.exists_partition hhalf n Set.univ
      refine ⟨T, hT, hTd, hT', fun C hC => ?_⟩
      have hC' : (2 * M + 1) * π C < actUtility π u f - actUtility π u g := by
        have h₁ := hTC C hC
        rw [hπ.univ, ← one_div_pow] at h₁
        rw [mul_comm, ← lt_div_iff₀ (by linarith)]
        exact h₁.trans_lt hn
      have hdiff (k : S → X) :
          |actUtility π u (splice C (fun _ => x) k) - actUtility π u k| ≤ 2 * M * π C := by
        rw [actUtility_splice_sub hπ, actUtility_eq_add hπ C k, add_sub_add_right_eq_sub]
        have h₁ := abs_partUtility_le hπ hM' C fun _ => x
        have h₂ := abs_partUtility_le hπ hM' C k
        have h₃ := abs_sub (partUtility π u C fun _ => x) (partUtility π u C k)
        linarith
      have h₁ := abs_le.1 (hdiff f)
      have h₂ := abs_le.1 (hdiff g)
      have h₃ := hπ.nonneg C
      constructor <;> linarith }

end Converse

/-- **When choices come from expected utility.** Let there be finitely many outcomes. A preference
over acts satisfies Savage's conditions `P1` to `P6` if and only if it comes from a probability and
a utility function, such that each event has parts of all smaller probabilities and not all outcomes
have the same utility.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.1. -/
theorem isSavagePreference_iff [Finite X] {P : (S → X) → (S → X) → Prop} :
    IsSavagePreference P ↔ ∃ (π : Set S → ℝ) (u : X → ℝ), IsAdditiveProbability π ∧
      (∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A) ∧ (∃ x y, u y < u x) ∧
      ∀ f g, P f g ↔ actUtility π u g < actUtility π u f := by
  let := Fintype.ofFinite X
  constructor
  · intro h
    obtain ⟨π, u, hπ, hdiv, hu⟩ := h.exists_actUtility
    obtain ⟨x, y, hxy⟩ := h.nontrivial
    refine ⟨π, u, hπ, hdiv, ⟨x, y, ?_⟩, fun f g => hu f g (toFinite _) (toFinite _)⟩
    have := (hu _ _ (toFinite _) (toFinite _)).1 hxy
    rwa [actUtility_const hπ, actUtility_const hπ] at this
  · rintro ⟨π, u, hπ, hdiv, hxy, hu⟩
    rw [show P = fun f g => actUtility π u g < actUtility π u f from
      funext₂ fun f g => propext (hu f g)]
    exact hπ.isSavagePreference (fun A => hdiv A (1 / 2) (by norm_num) (by norm_num)) hxy

end

end GameTheoryLib
