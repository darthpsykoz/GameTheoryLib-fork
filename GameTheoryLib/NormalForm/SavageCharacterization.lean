module

public import GameTheoryLib.NormalForm.SavageIntegral

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# When choices between all acts come from expected utility

By Savage's theorem (`GameTheoryLib.IsSavagePreference.exists_meanValue`), the conditions `P1` to
`P7` lead to a probability and a bounded utility function. Here we show the converse. Let each event
have a half of its probability, and let the utility function be bounded and not constant. Then the
comparison of the expected utilities satisfies all seven conditions. So the conditions describe
exactly the players who maximize such an expected utility
(`isSavagePreference_and_isDominancePreference_iff`).

The probability is unique, and the utility function is unique up to its zero and its unit
(`IsSavagePreference.meanValue_unique`).

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §7, Theorem 7.1, after Savage (1954). The source does not state the converse.
-/

namespace GameTheoryLib

public section

open Set

variable {S X : Type*}

section Converse

variable {π : Set S → ℝ} (hπ : IsAdditiveProbability π) {u : X → ℝ} (hb : ∃ M, ∀ x, |u x| ≤ M)

include hπ hb

omit hπ in
private theorem bounded (f : S → X) : IsBoundedFunction fun s => u (f s) := by
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun s => hM (f s)⟩

private theorem splice_lt_iff (A : Set S) (f g k : S → X) :
    meanValue π (fun s => u (splice A g k s)) < meanValue π (fun s => u (splice A f k s)) ↔
      eventUtility π u A g < eventUtility π u A f := by
  rw [hπ.meanValue_splice (bounded hb g) (bounded hb k),
    hπ.meanValue_splice (bounded hb f) (bounded hb k), add_lt_add_iff_right]

private theorem eventUtility_of_null {A : Set S} (hA : π A = 0) (f : S → X) :
    eventUtility π u A f = 0 := by
  obtain ⟨M, hM⟩ := hb
  have hf : IsBoundedFunction fun s => u (f s) := ⟨M, fun s => hM (f s)⟩
  have h₁ := hπ.eventUtility_le hf (A := A) fun s _ => (abs_le.1 (hM (f s))).2
  have h₂ := hπ.le_meanValue_indicator hf (A := A) fun s _ => (abs_le.1 (hM (f s))).1
  rw [hA, zero_mul] at h₁ h₂
  exact le_antisymm h₁ h₂

/-- Expected utility satisfies Savage's conditions `P1` to `P6`, if the utility function is bounded
and not constant, and each event has a half of its probability. -/
theorem IsAdditiveProbability.isSavagePreference_meanValue
    (hhalf : ∀ A, ∃ B ⊆ A, π B = 1 / 2 * π A) (hu : ∃ x y, u y < u x) :
    IsSavagePreference fun f g : S → X =>
      meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s) where
  asymm := fun h' => h'.not_gt
  negTrans g h' := (lt_or_ge (meanValue π fun s => u (g s)) _).imp_right h'.trans_le
  sureThing := by
    intro A f g f' g' h₁ h₂ h₃ h₄ h'
    rw [hπ.meanValue_eq_eventUtility_add (bounded hb g) A,
      hπ.meanValue_eq_eventUtility_add (bounded hb f) A, eventUtility_congr h₁,
      eventUtility_congr h₂, eventUtility_congr h₃] at h'
    rw [hπ.meanValue_eq_eventUtility_add (bounded hb g') A,
      hπ.meanValue_eq_eventUtility_add (bounded hb f') A, eventUtility_congr h₄]
    linarith
  outcome := by
    intro A x y k hA
    have hpos : 0 < π A := by
      refine (hπ.nonneg A).lt_of_ne fun h₀ => hA fun f g hfg => ?_
      beta_reduce
      rw [hπ.meanValue_eq_eventUtility_add (bounded hb g) A,
        hπ.meanValue_eq_eventUtility_add (bounded hb f) A, eventUtility_congr hfg,
        eventUtility_of_null hπ hb h₀.symm, eventUtility_of_null hπ hb h₀.symm]
      exact lt_irrefl _
    rw [splice_lt_iff hπ hb, hπ.eventUtility_const, hπ.eventUtility_const, hπ.meanValue_const,
      hπ.meanValue_const, mul_lt_mul_iff_right₀ hpos]
  prize := by
    intro A B x y x' y' h₁ h₂ h'
    rw [hπ.meanValue_const, hπ.meanValue_const] at h₁ h₂
    have hbet (x y : X) (A : Set S) :
        meanValue π (fun s => u (bet x A y s)) = π A * u x + (1 - π A) * u y := by
      rw [← actUtility_bet hπ, ← hπ.actUtility_id (finite_range_bet x A y)]
      exact hπ.meanValue_eq (((finite_range_bet x A y).image u).subset
        (range_subset_iff.2 fun s => mem_image_of_mem u (mem_range_self s)))
    rw [hbet, hbet] at h' ⊢
    have h₃ : π B < π A := by
      by_contra! hle
      nlinarith
    nlinarith
  nontrivial := by
    obtain ⟨x, y, hxy⟩ := hu
    exact ⟨x, y, by rwa [hπ.meanValue_const, hπ.meanValue_const]⟩
  small := by
    intro f g hfg x
    have hb' := hb
    obtain ⟨M, hM⟩ := hb'
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM x)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 hfg)
      (show 0 < 2 * M + 1 by linarith)) (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨T, hT, hTd, hT', hTC⟩ := hπ.exists_partition hhalf n Set.univ
    refine ⟨T, hT, hTd, hT', fun C hC => ?_⟩
    have hC' : (2 * M + 1) * π C <
        meanValue π (fun s => u (f s)) - meanValue π fun s => u (g s) := by
      have h₁ := hTC C hC
      rw [hπ.univ, ← one_div_pow] at h₁
      rw [mul_comm, ← lt_div_iff₀ (by linarith)]
      exact h₁.trans_lt hn
    have hdiff (k : S → X) :
        |meanValue π (fun s => u (splice C (fun _ => x) k s)) - meanValue π fun s => u (k s)| ≤
          2 * M * π C := by
      rw [hπ.meanValue_splice (bounded hb _) (bounded hb k),
        hπ.meanValue_eq_eventUtility_add (bounded hb k) C, add_sub_add_right_eq_sub,
        hπ.eventUtility_const]
      have h₁ := hπ.eventUtility_le (bounded hb k) (A := C) fun s _ => (abs_le.1 (hM (k s))).2
      have h₂ : π C * -M ≤ eventUtility π u C k :=
        hπ.le_meanValue_indicator (bounded hb k) fun s _ => (abs_le.1 (hM (k s))).1
      have h₃ := mul_le_mul_of_nonneg_left (abs_le.1 (hM x)).1 (hπ.nonneg C)
      have h₄ := mul_le_mul_of_nonneg_left (abs_le.1 (hM x)).2 (hπ.nonneg C)
      rw [abs_le]
      constructor <;> linarith
    have h₁ := abs_le.1 (hdiff f)
    have h₂ := abs_le.1 (hdiff g)
    have h₃ := hπ.nonneg C
    constructor <;> linarith

/-- Expected utility satisfies Savage's condition `P7`, if the utility function is bounded. -/
theorem IsAdditiveProbability.isDominancePreference_meanValue :
    IsDominancePreference fun f g : S → X =>
      meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s) where
  left := by
    intro A f g hfg k
    rw [splice_lt_iff hπ hb, not_lt]
    rcases (hπ.nonneg A).eq_or_lt with h₀ | h₀
    · rw [eventUtility_of_null hπ hb h₀.symm, eventUtility_of_null hπ hb h₀.symm]
    · rw [← mul_div_cancel₀ (eventUtility π u A f) h₀.ne']
      refine hπ.eventUtility_le (bounded hb g) fun s hs => ?_
      have := hfg s hs k
      beta_reduce at this
      rw [splice_lt_iff hπ hb, hπ.eventUtility_const] at this
      rw [le_div_iff₀ h₀, mul_comm]
      exact this.le
  right := by
    intro A f g hfg k
    rw [splice_lt_iff hπ hb, not_lt]
    rcases (hπ.nonneg A).eq_or_lt with h₀ | h₀
    · rw [eventUtility_of_null hπ hb h₀.symm, eventUtility_of_null hπ hb h₀.symm]
    · rw [← mul_div_cancel₀ (eventUtility π u A g) h₀.ne']
      refine hπ.le_meanValue_indicator (bounded hb f) fun s hs => ?_
      have := hfg s hs k
      beta_reduce at this
      rw [splice_lt_iff hπ hb, hπ.eventUtility_const] at this
      rw [div_le_iff₀ h₀, mul_comm]
      exact this.le

end Converse

/-- **When choices between all acts come from expected utility.** A preference over acts satisfies
Savage's conditions `P1` to `P7` if and only if it comes from a probability and a bounded utility
function, such that each event has parts of all smaller probabilities and not all outcomes have the
same utility.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.1. -/
theorem isSavagePreference_and_isDominancePreference_iff {P : (S → X) → (S → X) → Prop} :
    IsSavagePreference P ∧ IsDominancePreference P ↔
      ∃ (π : Set S → ℝ) (u : X → ℝ), IsAdditiveProbability π ∧
        (∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A) ∧ (∃ M, ∀ x, |u x| ≤ M) ∧
        (∃ x y, u y < u x) ∧
        ∀ f g, P f g ↔ meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s) := by
  constructor
  · rintro ⟨h, h₇⟩
    obtain ⟨π, u, hπ, hdiv, hb, hu⟩ := h.exists_meanValue h₇
    obtain ⟨x, y, hxy⟩ := h.nontrivial
    refine ⟨π, u, hπ, hdiv, hb, ⟨x, y, ?_⟩, hu⟩
    have := (hu _ _).1 hxy
    rwa [hπ.meanValue_const, hπ.meanValue_const] at this
  · rintro ⟨π, u, hπ, hdiv, hb, hne, hu⟩
    rw [show P = fun f g => meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s) from
      funext₂ fun f g => propext (hu f g)]
    exact ⟨hπ.isSavagePreference_meanValue hb
      (fun A => hdiv A (1 / 2) (by norm_num) (by norm_num)) hne,
      hπ.isDominancePreference_meanValue hb⟩

/-- **The probability and the utility function are unique,** up to the zero and the unit of the
utility function.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.1. -/
theorem IsSavagePreference.meanValue_unique {P : (S → X) → (S → X) → Prop}
    (h : IsSavagePreference P) {π π' : Set S → ℝ} {u u' : X → ℝ} (hπ : IsAdditiveProbability π)
    (hu : ∀ f g, P f g ↔ meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s))
    (hπ' : IsAdditiveProbability π')
    (hu' : ∀ f g, P f g ↔ meanValue π' (fun s => u' (g s)) < meanValue π' fun s => u' (f s)) :
    π' = π ∧ ∃ a b : ℝ, 0 < a ∧ ∀ x, u' x = a * u x + b := by
  have hsimple {π : Set S → ℝ} (hπ : IsAdditiveProbability π) (u : X → ℝ) {f : S → X}
      (hf : (range f).Finite) : meanValue π (fun s => u (f s)) = actUtility π u f := by
    rw [hπ.meanValue_eq ((hf.image u).subset (range_subset_iff.2 fun s =>
      mem_image_of_mem u (mem_range_self s))), hπ.actUtility_id hf]
  exact h.actUtility_unique hπ (fun f g hf hg => by rw [hu, hsimple hπ u hf, hsimple hπ u hg]) hπ'
    fun f g hf hg => by rw [hu', hsimple hπ' u' hf, hsimple hπ' u' hg]

end

end GameTheoryLib
