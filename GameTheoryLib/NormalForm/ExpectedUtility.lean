module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Preferences over lotteries and expected utility

Payoffs in games are often random, and players compare them by their expected values. This needs a
reason: a player has preferences over lotteries, and not numbers. By a theorem of von Neumann and
Morgenstern, the preferences come from the expected value of a utility function if and only if they
satisfy three simple conditions (`isLotteryPreference_iff`):

* the player can compare all lotteries, without cycles,
* if the player likes `p` better than `q`, then the same is true after both are mixed with a third
  lottery in the same way (*independence*),
* no lottery is infinitely better or worse than others (*continuity*).

The utility function is unique up to its zero and its unit (`IsLinearUtility.exists_eq_mul_add`).

Lotteries are the points of a convex set `C` in a real vector space, and a mixture is a point of the
segment between two lotteries. A utility function that is linear in the probabilities is the same as
an expected value.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §4, with the conditions of Jensen (1967).
-/

namespace GameTheoryLib

public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The function `u` is linear in the probabilities: the value of a mixture is the mean value. -/
@[expose] def IsLinearUtility (C : Set E) (u : E → ℝ) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → u (t • p + (1 - t) • q) = t * u p + (1 - t) * u q

/-- The utility function `u` describes the preference `R` on `C`. Here `R p q` says that `p` is at
least as good as `q`. -/
@[expose] def IsUtilityFor (C : Set E) (u : E → ℝ) (R : E → E → Prop) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, R p q ↔ u q ≤ u p

/-- The conditions of von Neumann and Morgenstern in the form of Jensen. Here `R p q` says that `p`
is at least as good as `q`, so `¬ R q p` says that `p` is better than `q`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §4, A1–A3. -/
structure IsLotteryPreference (C : Set E) (R : E → E → Prop) : Prop where
  /-- All lotteries can be compared. -/
  total : ∀ p ∈ C, ∀ q ∈ C, R p q ∨ R q p
  /-- There are no cycles. -/
  trans : ∀ p ∈ C, ∀ q ∈ C, ∀ s ∈ C, R p q → R q s → R p s
  /-- Independence: a mixture with a third lottery does not change a strict preference. -/
  independence : ∀ p ∈ C, ∀ q ∈ C, ∀ s ∈ C, ∀ t : ℝ, 0 < t → t < 1 → ¬ R q p →
    ¬ R (t • q + (1 - t) • s) (t • p + (1 - t) • s)
  /-- Continuity: a small chance of `s` does not matter, and a small chance of `p` neither. -/
  continuity : ∀ p ∈ C, ∀ q ∈ C, ∀ s ∈ C, ¬ R q p → ¬ R s q →
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ ¬ R q (t • p + (1 - t) • s)) ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ¬ R (t • p + (1 - t) • s) q

variable {C : Set E} {R : E → E → Prop} {u v : E → ℝ}

private theorem mix_mem (hC : Convex ℝ C) {p q : E} (hp : p ∈ C) (hq : q ∈ C) {t : ℝ} (h₀ : 0 ≤ t)
    (h₁ : t ≤ 1) : t • p + (1 - t) • q ∈ C :=
  hC hp hq h₀ (sub_nonneg.2 h₁) (by ring)

/-- Preferences from a linear utility function satisfy the conditions. -/
theorem IsLinearUtility.isLotteryPreference (hC : Convex ℝ C) (hu : IsLinearUtility C u)
    (h : IsUtilityFor C u R) : IsLotteryPreference C R := by
  have hlt {p q : E} (hp : p ∈ C) (hq : q ∈ C) : ¬ R q p ↔ u q < u p := by rw [h q hq p hp, not_le]
  refine ⟨fun p hp q hq => ?_, fun p hp q hq s hs h₁ h₂ => ?_,
    fun p hp q hq s hs t h₀ h₁ hpq => ?_, fun p hp q hq s hs h₁ h₂ => ?_⟩
  · rw [h p hp q hq, h q hq p hp]
    exact le_total _ _
  · rw [h p hp q hq] at h₁
    rw [h q hq s hs] at h₂
    exact (h p hp s hs).2 (h₂.trans h₁)
  · rw [hlt hp hq] at hpq
    rw [hlt (mix_mem hC hp hs h₀.le h₁.le) (mix_mem hC hq hs h₀.le h₁.le),
      hu p hp s hs t h₀.le h₁.le, hu q hq s hs t h₀.le h₁.le]
    nlinarith
  · rw [hlt hp hq] at h₁
    rw [hlt hq hs] at h₂
    have hd : 0 < u p - u s := by linarith
    -- At `t = (u q - u s) / (u p - u s)`, the mixture is as good as `q`.
    have key (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) :
        u (t • p + (1 - t) • s) = u s + t * (u p - u s) := by
      rw [hu p hp s hs t h₀.le h₁.le]
      ring
    let c := (u q - u s) / (u p - u s)
    have hc₀ : 0 < c := div_pos (by linarith) hd
    have hc₁ : c < 1 := (div_lt_one hd).2 (by linarith)
    have hc : c * (u p - u s) = u q - u s := div_mul_cancel₀ _ hd.ne'
    refine ⟨⟨(c + 1) / 2, by linarith, by linarith, ?_⟩, c / 2, by linarith, by linarith, ?_⟩
    · rw [hlt (mix_mem hC hp hs (by linarith) (by linarith)) hq,
        key _ (by linarith) (by linarith)]
      nlinarith
    · rw [hlt hq (mix_mem hC hp hs (by linarith) (by linarith)),
        key _ (by linarith) (by linarith)]
      nlinarith

/-- Two linear utility functions for the same preference are equal if they agree at two lotteries
that are not equally good. -/
private theorem eq_of_isUtilityFor (hC : Convex ℝ C) (hu : IsLinearUtility C u)
    (hv : IsLinearUtility C v) (h : IsUtilityFor C u R) (h' : IsUtilityFor C v R) {p s : E}
    (hp : p ∈ C) (hs : s ∈ C) (hup : u p = 1) (hus : u s = 0) (hvp : v p = 1) (hvs : v s = 0)
    {q : E} (hq : q ∈ C) : u q = v q := by
  have heq {a b : E} (ha : a ∈ C) (hb : b ∈ C) (hab : u a = u b) : v a = v b :=
    ((h' b hb a ha).1 ((h b hb a ha).2 hab.le)).antisymm
      ((h' a ha b hb).1 ((h a ha b hb).2 hab.ge))
  rcases lt_or_ge (u q) 0 with h₀ | h₀
  · -- The lottery `s` is as good as a mixture of `p` and `q`.
    have hd : 0 < 1 - u q := by linarith
    have ht₀ : 0 ≤ -u q / (1 - u q) := div_nonneg (by linarith) hd.le
    have ht₁ : -u q / (1 - u q) ≤ 1 := (div_le_one hd).2 (by linarith)
    have hm := heq (mix_mem hC hp hq ht₀ ht₁) hs (by
      rw [hu p hp q hq _ ht₀ ht₁, hup, hus]
      field_simp
      ring)
    rw [hv p hp q hq _ ht₀ ht₁, hvp, hvs] at hm
    field_simp at hm
    linarith
  rcases le_or_gt (u q) 1 with h₁ | h₁
  · have hm := heq (mix_mem hC hp hs h₀ h₁) hq (by rw [hu p hp s hs _ h₀ h₁, hup, hus]; ring)
    rw [hv p hp s hs _ h₀ h₁, hvp, hvs] at hm
    linarith
  · -- The lottery `p` is as good as a mixture of `q` and `s`.
    have hd : 0 < u q := by linarith
    have ht₀ : 0 ≤ 1 / u q := by positivity
    have ht₁ : 1 / u q ≤ 1 := (div_le_one hd).2 h₁.le
    have hm := heq (mix_mem hC hq hs ht₀ ht₁) hp (by
      rw [hu q hq s hs _ ht₀ ht₁, hup, hus]
      field_simp
      ring)
    rw [hv q hq s hs _ ht₀ ht₁, hvp, hvs] at hm
    field_simp at hm
    linarith

/-- A utility function can get another zero and another unit. -/
theorem IsLinearUtility.mul_add (hu : IsLinearUtility C u) (a b : ℝ) :
    IsLinearUtility C fun p => a * u p + b := fun p hp q hq t h₀ h₁ => by
  simp only [hu p hp q hq t h₀ h₁]
  ring

/-- **The utility function is unique** up to its zero and its unit.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 4.1; Maschler, Solan &
Zamir, *Game Theory* (2nd ed.), Theorem 2.22. -/
theorem IsLinearUtility.exists_eq_mul_add (hC : Convex ℝ C) (hu : IsLinearUtility C u)
    (hv : IsLinearUtility C v) (h : IsUtilityFor C u R) (h' : IsUtilityFor C v R) :
    ∃ a b : ℝ, 0 < a ∧ ∀ p ∈ C, v p = a * u p + b := by
  by_cases hne : ∃ p ∈ C, ∃ s ∈ C, u s < u p
  · obtain ⟨p, hp, s, hs, hlt⟩ := hne
    have hlt' : v s < v p := by
      rw [← not_le, ← h' s hs p hp, h s hs p hp, not_le]
      exact hlt
    have hd : u p - u s ≠ 0 := by linarith
    have hd' : v p - v s ≠ 0 := by linarith
    have hpos : 0 < 1 / (u p - u s) := one_div_pos.2 (by linarith)
    have hpos' : 0 < 1 / (v p - v s) := one_div_pos.2 (by linarith)
    have hrep {w : E → ℝ} {a : ℝ} (ha : 0 < a) (b : ℝ) (hw : IsUtilityFor C w R) :
        IsUtilityFor C (fun p => a * w p + b) R := fun p hp q hq => by
      rw [hw p hp q hq, add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
    refine ⟨(v p - v s) / (u p - u s), v s - (v p - v s) / (u p - u s) * u s,
      div_pos (by linarith) (by linarith), fun q hq => ?_⟩
    have key := eq_of_isUtilityFor hC (hu.mul_add (1 / (u p - u s)) (-u s / (u p - u s)))
      (hv.mul_add (1 / (v p - v s)) (-v s / (v p - v s))) (hrep hpos _ h) (hrep hpos' _ h')
      hp hs (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
      (by field_simp; ring) hq
    field_simp at key ⊢
    linarith
  · push Not at hne
    rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨1, 0, one_pos, fun p hp => absurd hp (Set.notMem_empty p)⟩
    refine ⟨1, v p - u p, one_pos, fun q hq => ?_⟩
    have h₁ : u p = u q := (hne p hp q hq).antisymm (hne q hq p hp)
    have h₂ : v p = v q := ((h' q hq p hp).1 ((h q hq p hp).2 h₁.le)).antisymm
      ((h' p hp q hq).1 ((h p hp q hq).2 h₁.ge))
    linarith

namespace IsLotteryPreference

variable (h : IsLotteryPreference C R) (hC : Convex ℝ C)

include h

private theorem refl {p : E} (hp : p ∈ C) : R p p := (h.total p hp p hp).elim id id

private theorem of_not {p q : E} (hp : p ∈ C) (hq : q ∈ C) (hpq : ¬ R q p) : R p q :=
  (h.total p hp q hq).resolve_right hpq

/-- The opposite preference satisfies the same conditions. -/
private theorem flip : IsLotteryPreference C fun p q => R q p where
  total p hp q hq := h.total q hq p hp
  trans p hp q hq s hs h₁ h₂ := h.trans s hs q hq p hp h₂ h₁
  independence p hp q hq s hs t h₀ h₁ hpq := h.independence q hq p hp s hs t h₀ h₁ hpq
  continuity p hp q hq s hs h₁ h₂ := by
    obtain ⟨⟨a, ha₀, ha₁, ha⟩, b, hb₀, hb₁, hb⟩ := h.continuity s hs q hq p hp h₂ h₁
    have hswap (c : ℝ) : (1 - c) • p + (1 - (1 - c)) • s = c • s + (1 - c) • p := by module
    exact ⟨⟨1 - b, by linarith, by linarith, by rwa [hswap]⟩, 1 - a, by linarith, by linarith,
      by rwa [hswap]⟩

include hC

/-- A larger chance of the better lottery is better. -/
private theorem mix_lt {p s : E} (hp : p ∈ C) (hs : s ∈ C) (hps : ¬ R s p) {a b : ℝ} (hb : 0 ≤ b)
    (hba : b < a) (ha : a ≤ 1) : ¬ R (b • p + (1 - b) • s) (a • p + (1 - a) • s) := by
  have ha₀ : 0 < a := by linarith
  set x := a • p + (1 - a) • s with hx
  have hxC : x ∈ C := mix_mem hC hp hs ha₀.le ha
  have hxs : ¬ R s x := by
    rcases ha.eq_or_lt with rfl | ha
    · simpa [hx] using hps
    · have h₁ := h.independence p hp s hs s hs a ha₀ ha hps
      rwa [show a • s + (1 - a) • s = s by module] at h₁
  rcases hb.eq_or_lt with rfl | hb
  · simpa using hxs
  have h₁ := h.independence x hxC s hs x hxC (1 - b / a)
    (by rw [sub_pos, div_lt_one ha₀]; exact hba) (by linarith [div_pos hb ha₀]) hxs
  rw [show (1 - b / a) • x + (1 - (1 - b / a)) • x = x by module] at h₁
  rwa [show (1 - b / a) • s + (1 - (1 - b / a)) • x = b • p + (1 - b) • s by
    rw [hx]
    match_scalars <;> field_simp <;> ring] at h₁

/-- Between two lotteries, each lottery is as good as some mixture. -/
private theorem exists_mix {p q s : E} (hp : p ∈ C) (hq : q ∈ C) (hs : s ∈ C) (hps : ¬ R s p)
    (hpq : R p q) (hqs : R q s) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ R q (a • p + (1 - a) • s) ∧
      R (a • p + (1 - a) • s) q := by
  let A : Set ℝ := {a | 0 ≤ a ∧ a ≤ 1 ∧ R q (a • p + (1 - a) • s)}
  have h0 : (0 : ℝ) ∈ A := ⟨le_rfl, zero_le_one, by simpa using hqs⟩
  have hbdd : BddAbove A := ⟨1, fun a ha => ha.2.1⟩
  have hc₀ : 0 ≤ sSup A := le_csSup hbdd h0
  have hc₁ : sSup A ≤ 1 := csSup_le ⟨0, h0⟩ fun a ha => ha.2.1
  generalize hc : sSup A = c at hc₀ hc₁
  have hm := mix_mem hC hp hs hc₀ hc₁
  have hmix (a b t : ℝ) : t • (a • p + (1 - a) • s) + (1 - t) • (b • p + (1 - b) • s) =
      (t * a + (1 - t) * b) • p + (1 - (t * a + (1 - t) * b)) • s := by module
  by_cases hsq : R s q
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hqs, by simpa using hsq⟩
  by_cases hqp : R q p
  · exact ⟨1, zero_le_one, le_rfl, by simpa using hqp, by simpa using hpq⟩
  refine ⟨c, hc₀, hc₁, by_contra fun hn => ?_, by_contra fun hn => ?_⟩
  · -- The mixture at `c` is better than `q`, so a smaller `c` would be enough.
    obtain ⟨⟨t, ht₀, ht₁, ht⟩, -⟩ := h.continuity _ hm q hq s hs hn hsq
    have he : t • (c • p + (1 - c) • s) + (1 - t) • s = (t * c) • p + (1 - t * c) • s := by module
    rw [he] at ht
    have hc₂ : 0 < c := hc₀.lt_of_ne fun h₀ => hn (by rw [← h₀]; simpa using hqs)
    have hle : c ≤ t * c := hc ▸ csSup_le ⟨0, h0⟩ fun a ha => by
      by_contra! hlt
      rw [hc] at hlt
      have htc : 0 ≤ t * c := by positivity
      have h₁ := h.mix_lt hC hp hs hps htc hlt ha.2.1
      have ha' := mix_mem hC hp hs ha.1 ha.2.1
      have hm' := mix_mem hC hp hs htc (hlt.le.trans ha.2.1)
      exact ht (h.trans q hq _ ha' _ hm' ha.2.2 (h.of_not ha' hm' h₁))
    nlinarith
  · -- The lottery `q` is better than the mixture at `c`, so a larger `c` is possible.
    obtain ⟨-, t, ht₀, ht₁, ht⟩ := h.continuity p hp q hq _ hm hqp hn
    have he : t • p + (1 - t) • (c • p + (1 - c) • s) =
        (t + (1 - t) * c) • p + (1 - (t + (1 - t) * c)) • s := by module
    rw [he] at ht
    have hc₂ : c < 1 := hc₁.lt_of_ne fun h₀ => hn (by rw [h₀]; simpa using hpq)
    have h₁ : t + (1 - t) * c ≤ 1 := by nlinarith
    have h₂ : 0 ≤ t + (1 - t) * c := by nlinarith
    have hmem : t + (1 - t) * c ∈ A := ⟨h₂, h₁, h.of_not hq (mix_mem hC hp hs h₂ h₁) ht⟩
    have := hc ▸ le_csSup hbdd hmem
    nlinarith

/-- If two lotteries are equally good, then the same is true after both are mixed with a third
one. Here we assume that some lottery is better. -/
private theorem mix_congr_aux {p q s x : E} (hp : p ∈ C) (hq : q ∈ C) (hs : s ∈ C) (hx : x ∈ C)
    (hqp : R q p) (hxq : ¬ R q x) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    R (t • q + (1 - t) • s) (t • p + (1 - t) • s) := by
  by_contra hn
  have hA := mix_mem hC hp hs h₀.le h₁.le
  have hB := mix_mem hC hq hs h₀.le h₁.le
  have hX := mix_mem hC hx hs h₀.le h₁.le
  -- Replace `q` by a lottery that is a little better.
  have hbetter (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
      ¬ R (t • p + (1 - t) • s) (t • (a • x + (1 - a) • q) + (1 - t) • s) := by
    have hmem := mix_mem hC hx hq ha₀.le ha₁.le
    have h₂ := h.independence x hx q hq q hq a ha₀ ha₁ hxq
    rw [show a • q + (1 - a) • q = q by module] at h₂
    exact h.independence _ hmem p hp s hs t h₀ h₁ fun h₃ => h₂ (h.trans q hq p hp _ hmem hqp h₃)
  have hxp : ¬ R p x := fun h₃ => hxq (h.trans q hq p hp x hx hqp h₃)
  obtain ⟨-, a, ha₀, ha₁, ha⟩ := h.continuity _ hX _ hA _ hB
    (h.independence x hx p hp s hs t h₀ h₁ hxp) hn
  rw [show a • (t • x + (1 - t) • s) + (1 - a) • (t • q + (1 - t) • s) =
    t • (a • x + (1 - a) • q) + (1 - t) • s by module] at ha
  exact hbetter a ha₀ ha₁ (h.of_not hA
    (mix_mem hC (mix_mem hC hx hq ha₀.le ha₁.le) hs h₀.le h₁.le) ha)

private theorem mix_congr {p q s : E} (hp : p ∈ C) (hq : q ∈ C) (hs : s ∈ C) (hpq : R p q)
    (hqp : R q p) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    R (t • q + (1 - t) • s) (t • p + (1 - t) • s) := by
  rcases h₀.eq_or_lt with rfl | h₀
  · simpa using h.refl hs
  rcases h₁.eq_or_lt with rfl | h₁
  · simpa using hqp
  by_cases hx : ∃ x ∈ C, ¬ R q x
  · obtain ⟨x, hx, hxq⟩ := hx
    exact h.mix_congr_aux hC hp hq hs hx hqp hxq h₀ h₁
  by_cases hy : ∃ y ∈ C, ¬ R y p
  · obtain ⟨y, hy, hyp⟩ := hy
    exact h.flip.mix_congr_aux hC hq hp hs hy hqp hyp h₀ h₁
  · -- All lotteries are equally good.
    push Not at hx hy
    have hA := mix_mem hC hp hs h₀.le h₁.le
    have hB := mix_mem hC hq hs h₀.le h₁.le
    exact h.trans _ hB p hp _ hA (hy _ hB) (h.trans p hp q hq _ hA hpq (hx _ hA))

/-- A utility function for the lotteries between `s` and `p`, with the values `0` and `1` there. -/
private theorem exists_between {p s : E} (hp : p ∈ C) (hs : s ∈ C) (hps : ¬ R s p) :
    Convex ℝ {q | q ∈ C ∧ R p q ∧ R q s} ∧ ∃ f : E → ℝ,
      IsLinearUtility {q | q ∈ C ∧ R p q ∧ R q s} f ∧
      IsUtilityFor {q | q ∈ C ∧ R p q ∧ R q s} f R := by
  have hex (q : E) : ∃ a : ℝ, q ∈ C ∧ R p q ∧ R q s → 0 ≤ a ∧ a ≤ 1 ∧
      R q (a • p + (1 - a) • s) ∧ R (a • p + (1 - a) • s) q := by
    by_cases hq : q ∈ C ∧ R p q ∧ R q s
    · obtain ⟨a, ha⟩ := h.exists_mix hC hp hq.1 hs hps hq.2.1 hq.2.2
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose f hf using hex
  have hM {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) := mix_mem hC hp hs h₀ h₁
  have hmono {a b : ℝ} (hb₀ : 0 ≤ b) (ha₁ : a ≤ 1) (hba : b ≤ a) :
      R (a • p + (1 - a) • s) (b • p + (1 - b) • s) := by
    rcases hba.eq_or_lt with rfl | hlt
    · exact h.refl (hM hb₀ ha₁)
    · exact h.of_not (hM (hb₀.trans hba) ha₁) (hM hb₀ (hba.trans ha₁))
        (h.mix_lt hC hp hs hps hb₀ hlt ha₁)
  have hle {a b : ℝ} (ha₀ : 0 ≤ a) (hb₁ : b ≤ 1)
      (hR : R (a • p + (1 - a) • s) (b • p + (1 - b) • s)) : b ≤ a := by
    by_contra! hlt
    exact h.mix_lt hC hp hs hps ha₀ hlt hb₁ hR
  -- A mixture of two lotteries is as good as the mixture of their values.
  have hlin {q r : E} (hq : q ∈ C ∧ R p q ∧ R q s) (hr : r ∈ C ∧ R p r ∧ R r s) {t : ℝ}
      (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 ≤ t * f q + (1 - t) * f r ∧ t * f q + (1 - t) * f r ≤ 1 ∧
      R (t • q + (1 - t) • r)
        ((t * f q + (1 - t) * f r) • p + (1 - (t * f q + (1 - t) * f r)) • s) ∧
      R ((t * f q + (1 - t) * f r) • p + (1 - (t * f q + (1 - t) * f r)) • s)
        (t • q + (1 - t) • r) := by
    obtain ⟨hq₀, hq₁, hq₂, hq₃⟩ := hf q hq
    obtain ⟨hr₀, hr₁, hr₂, hr₃⟩ := hf r hr
    have hQ := hM hq₀ hq₁
    have hR := hM hr₀ hr₁
    have e : t • (f q • p + (1 - f q) • s) + (1 - t) • (f r • p + (1 - f r) • s) =
        (t * f q + (1 - t) * f r) • p + (1 - (t * f q + (1 - t) * f r)) • s := by module
    have h₂ : 0 ≤ 1 - t := by linarith
    have h₃ : 1 - t ≤ 1 := by linarith
    have hswap (a b : E) : (1 - t) • a + (1 - (1 - t)) • b = t • b + (1 - t) • a := by module
    have m₁ := mix_mem hC hq.1 hr.1 h₀ h₁
    have m₂ := mix_mem hC hQ hr.1 h₀ h₁
    have m₃ := mix_mem hC hQ hR h₀ h₁
    have a₁ := h.mix_congr hC hQ hq.1 hr.1 hq₃ hq₂ h₀ h₁
    have a₂ := h.mix_congr hC hq.1 hQ hr.1 hq₂ hq₃ h₀ h₁
    have b₁ := h.mix_congr hC hR hr.1 hQ hr₃ hr₂ h₂ h₃
    have b₂ := h.mix_congr hC hr.1 hR hQ hr₂ hr₃ h₂ h₃
    rw [hswap, hswap] at b₁ b₂
    rw [← e]
    refine ⟨by positivity, by nlinarith, h.trans _ m₁ _ m₂ _ m₃ a₁ b₁,
      h.trans _ m₃ _ m₂ _ m₁ b₂ a₂⟩
  have hconv : ∀ q ∈ {q | q ∈ C ∧ R p q ∧ R q s}, ∀ r ∈ {q | q ∈ C ∧ R p q ∧ R q s}, ∀ t : ℝ,
      0 ≤ t → t ≤ 1 → t • q + (1 - t) • r ∈ {q | q ∈ C ∧ R p q ∧ R q s} := by
    intro q hq r hr t h₀ h₁
    obtain ⟨c₀, c₁, hc₁, hc₂⟩ := hlin hq hr h₀ h₁
    have m := mix_mem hC hq.1 hr.1 h₀ h₁
    have hp' := hmono c₀ le_rfl c₁
    have hs' := hmono le_rfl c₁ c₀
    simp only [one_smul, sub_self, zero_smul, add_zero, sub_zero, zero_add] at hp' hs'
    exact ⟨m, h.trans p hp _ (hM c₀ c₁) _ m hp' hc₂, h.trans _ m _ (hM c₀ c₁) s hs hc₁ hs'⟩
  refine ⟨fun q hq r hr a b ha hb hab => ?_, f, fun q hq r hr t h₀ h₁ => ?_,
    fun q hq r hr => ⟨fun hR => ?_, fun hle' => ?_⟩⟩
  · obtain rfl : b = 1 - a := by linarith
    exact hconv q hq r hr a ha (by linarith)
  · obtain ⟨c₀, c₁, hc₁, hc₂⟩ := hlin hq hr h₀ h₁
    have hm := hconv q hq r hr t h₀ h₁
    obtain ⟨d₀, d₁, hd₁, hd₂⟩ := hf _ hm
    exact (hle c₀ d₁ (h.trans _ (hM c₀ c₁) _ hm.1 _ (hM d₀ d₁) hc₂ hd₁)).antisymm
      (hle d₀ c₁ (h.trans _ (hM d₀ d₁) _ hm.1 _ (hM c₀ c₁) hd₂ hc₁))
  · obtain ⟨q₀, q₁, hq₁, hq₂⟩ := hf q hq
    obtain ⟨r₀, r₁, hr₁, hr₂⟩ := hf r hr
    exact hle q₀ r₁ (h.trans _ (hM q₀ q₁) _ hq.1 _ (hM r₀ r₁) hq₂
      (h.trans q hq.1 r hr.1 _ (hM r₀ r₁) hR hr₁))
  · obtain ⟨q₀, q₁, hq₁, hq₂⟩ := hf q hq
    obtain ⟨r₀, r₁, hr₁, hr₂⟩ := hf r hr
    exact h.trans q hq.1 _ (hM q₀ q₁) r hr.1 hq₁
      (h.trans _ (hM q₀ q₁) _ (hM r₀ r₁) r hr.1 (hmono r₀ q₁ hle') hr₂)

/-- There is a linear utility function for the preference. -/
private theorem exists_isLinearUtility : ∃ u, IsLinearUtility C u ∧ IsUtilityFor C u R := by
  by_cases hne : ∃ p ∈ C, ∃ s ∈ C, ¬ R s p
  swap
  · push Not at hne
    exact ⟨fun _ => 0, fun p _ q _ t _ _ => by ring, fun p hp q hq => by simp [hne q hq p hp]⟩
  obtain ⟨p, hp, s, hs, hps⟩ := hne
  let D (a b : E) : Set E := {q | q ∈ C ∧ R a q ∧ R q b}
  -- On each interval around `s` and `p`, there is a utility function with the values `0` and `1`.
  have hD (a b : E) (ha : a ∈ C) (hb : b ∈ C) (hap : R a p) (hsb : R s b) :
      Convex ℝ (D a b) ∧ p ∈ D a b ∧ s ∈ D a b ∧ ∃ f : E → ℝ, IsLinearUtility (D a b) f ∧
        IsUtilityFor (D a b) f R ∧ f p = 1 ∧ f s = 0 := by
    have hpb : R p b := h.trans p hp s hs b hb (h.of_not hp hs hps) hsb
    have has : R a s := h.trans a ha p hp s hs hap (h.of_not hp hs hps)
    have hab : ¬ R b a := fun h' =>
      hps (h.trans s hs b hb p hp hsb (h.trans b hb a ha p hp h' hap))
    obtain ⟨hconv, f, hf, hf'⟩ := h.exists_between hC ha hb hab
    have hpD : p ∈ D a b := ⟨hp, hap, hpb⟩
    have hsD : s ∈ D a b := ⟨hs, has, hsb⟩
    have hlt : f s < f p := by
      rw [← not_le, ← hf' s hsD p hpD]
      exact hps
    have hd : 0 < f p - f s := by linarith
    refine ⟨hconv, hpD, hsD, fun q => 1 / (f p - f s) * f q + -f s / (f p - f s), hf.mul_add _ _,
      fun q hq r hr => ?_, ?_, ?_⟩
    · rw [hf' q hq r hr, add_le_add_iff_right, mul_le_mul_iff_right₀ (one_div_pos.2 hd)]
    · field_simp
      ring
    · field_simp
      ring
  have hmax (a b : E) (ha : a ∈ C) (hb : b ∈ C) : ∃ c ∈ C, R c a ∧ R c b := by
    rcases h.total a ha b hb with hab | hba
    exacts [⟨a, ha, h.refl ha, hab⟩, ⟨b, hb, hba, h.refl hb⟩]
  have hmin (a b : E) (ha : a ∈ C) (hb : b ∈ C) : ∃ c ∈ C, R a c ∧ R b c := by
    rcases h.total a ha b hb with hab | hba
    exacts [⟨b, hb, hab, h.refl hb⟩, ⟨a, ha, h.refl ha, hba⟩]
  have hex (q : E) : ∃ c : ℝ, q ∈ C → ∃ a ∈ C, ∃ b ∈ C, R a p ∧ R s b ∧ q ∈ D a b ∧
      ∃ f : E → ℝ, IsLinearUtility (D a b) f ∧ IsUtilityFor (D a b) f R ∧ f p = 1 ∧ f s = 0 ∧
        f q = c := by
    by_cases hq : q ∈ C
    · obtain ⟨a, ha, hap, haq⟩ := hmax p q hp hq
      obtain ⟨b, hb, hsb, hqb⟩ := hmin s q hs hq
      obtain ⟨-, -, -, f, h₁, h₂, h₃, h₄⟩ := hD a b ha hb hap hsb
      exact ⟨f q, fun _ => ⟨a, ha, b, hb, hap, hsb, ⟨hq, haq, hqb⟩, f, h₁, h₂, h₃, h₄, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose u hu using hex
  -- The values do not depend on the interval.
  have hval {a b : E} (ha : a ∈ C) (hb : b ∈ C) (hap : R a p) (hsb : R s b) {f : E → ℝ}
      (hf : IsLinearUtility (D a b) f) (hf' : IsUtilityFor (D a b) f R) (hfp : f p = 1)
      (hfs : f s = 0) {q : E} (hq : q ∈ D a b) : u q = f q := by
    obtain ⟨a', ha', b', hb', hap', hsb', hq', g, hg, hg', hgp, hgs, hgq⟩ := hu q hq.1
    obtain ⟨hc, hp₁, hs₁, -⟩ := hD a b ha hb hap hsb
    obtain ⟨hc', hp₂, hs₂, -⟩ := hD a' b' ha' hb' hap' hsb'
    rw [← hgq]
    exact eq_of_isUtilityFor (C := D a b ∩ D a' b') (R := R) (hc.inter hc')
      (fun x hx y hy => hg x hx.2 y hy.2) (fun x hx y hy => hf x hx.1 y hy.1)
      (fun x hx y hy => hg' x hx.2 y hy.2) (fun x hx y hy => hf' x hx.1 y hy.1)
      ⟨hp₁, hp₂⟩ ⟨hs₁, hs₂⟩ hgp hgs hfp hfs ⟨hq, hq'⟩
  have hcommon (q r : E) (hq : q ∈ C) (hr : r ∈ C) : ∃ D' : Set E, Convex ℝ D' ∧ q ∈ D' ∧
      r ∈ D' ∧ ∃ f : E → ℝ, IsLinearUtility D' f ∧ IsUtilityFor D' f R ∧ ∀ x ∈ D', u x = f x := by
    obtain ⟨a₁, ha₁, hap, haq⟩ := hmax p q hp hq
    obtain ⟨a, ha, haa, har⟩ := hmax a₁ r ha₁ hr
    obtain ⟨b₁, hb₁, hsb, hqb⟩ := hmin s q hs hq
    obtain ⟨b, hb, hbb, hrb⟩ := hmin b₁ r hb₁ hr
    have hap' := h.trans a ha a₁ ha₁ p hp haa hap
    have hsb' := h.trans s hs b₁ hb₁ b hb hsb hbb
    obtain ⟨hc, -, -, f, h₁, h₂, h₃, h₄⟩ := hD a b ha hb hap' hsb'
    exact ⟨D a b, hc, ⟨hq, h.trans a ha a₁ ha₁ q hq haa haq, h.trans q hq b₁ hb₁ b hb hqb hbb⟩,
      ⟨hr, har, hrb⟩, f, h₁, h₂, fun x hx => hval ha hb hap' hsb' h₁ h₂ h₃ h₄ hx⟩
  refine ⟨u, fun q hq r hr t h₀ h₁ => ?_, fun q hq r hr => ?_⟩
  · obtain ⟨D', hc, hq', hr', f, hf, -, hval'⟩ := hcommon q r hq hr
    rw [hval' _ (mix_mem hc hq' hr' h₀ h₁), hval' q hq', hval' r hr', hf q hq' r hr' t h₀ h₁]
  · obtain ⟨D', -, hq', hr', f, -, hf', hval'⟩ := hcommon q r hq hr
    rw [hval' q hq', hval' r hr', hf' q hq' r hr']

end IsLotteryPreference

/-- **The theorem of von Neumann and Morgenstern.** A preference over lotteries comes from a linear
utility function if and only if it satisfies the three conditions.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 4.1. For finitely many
outcomes, compare Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 2.18. -/
theorem isLotteryPreference_iff (hC : Convex ℝ C) :
    IsLotteryPreference C R ↔ ∃ u, IsLinearUtility C u ∧ IsUtilityFor C u R :=
  ⟨fun h => h.exists_isLinearUtility hC, fun ⟨_, hu, h⟩ => hu.isLotteryPreference hC h⟩

/-- A linear utility function gives the mean value also for mixtures of many lotteries. -/
theorem IsLinearUtility.map_sum {ι : Type*} (hC : Convex ℝ C) (hu : IsLinearUtility C u)
    {t : Finset ι} {w : ι → ℝ} {p : ι → E} (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ C) : u (∑ i ∈ t, w i • p i) = ∑ i ∈ t, w i * u (p i) := by
  have heq {x y : E} (hx : x ∈ C) (hy : y ∈ C) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1) : u (a • x + b • y) = a • u x + b • u y := by
    obtain rfl : b = 1 - a := by linarith
    exact hu x hx y hy a ha (by linarith)
  exact (ConvexOn.map_sum_le ⟨hC, fun x hx y hy a b ha hb hab => (heq hx hy ha hb hab).le⟩
    h₀ h₁ hp).antisymm (ConcaveOn.le_map_sum
      ⟨hC, fun x hx y hy a b ha hb hab => (heq hx hy ha hb hab).ge⟩ h₀ h₁ hp)

/-- The lotteries with finitely many outcomes, as vectors of probabilities. -/
@[expose] def lotteries (O : Type*) [Fintype O] : Set (O → ℝ) :=
  {p | (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1}

/-- A mixture of two lotteries is a lottery. -/
theorem convex_lotteries (O : Type*) [Fintype O] : Convex ℝ (lotteries O) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun o => add_nonneg (mul_nonneg ha (hp.1 o)) (mul_nonneg hb (hq.1 o)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

/-- A certain outcome is a lottery. -/
theorem single_mem_lotteries {O : Type*} [Fintype O] [DecidableEq O] (o : O) :
    Pi.single o 1 ∈ lotteries O :=
  ⟨fun o' => by rw [Pi.single_apply]; split_ifs <;> simp, by simp⟩

/-- **Expected utility.** Let there be finitely many outcomes, and let a lottery be a vector of
probabilities. A preference satisfies the three conditions if and only if it compares the expected
values of a payoff function on the outcomes.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §4; compare Maschler, Solan &
Zamir, *Game Theory* (2nd ed.), Theorem 2.18. -/
theorem isLotteryPreference_lotteries_iff {O : Type*} [Fintype O]
    {R : (O → ℝ) → (O → ℝ) → Prop} : IsLotteryPreference (lotteries O) R ↔
      ∃ U : O → ℝ, ∀ p ∈ lotteries O, ∀ q ∈ lotteries O,
        R p q ↔ ∑ o, q o * U o ≤ ∑ o, p o * U o := by
  classical
  rw [isLotteryPreference_iff (convex_lotteries O)]
  constructor
  · rintro ⟨u, hu, h⟩
    have key (p : O → ℝ) (hp : p ∈ lotteries O) :
        u p = ∑ o, p o * u (Pi.single o 1) := by
      rw [← hu.map_sum (convex_lotteries O) (fun o _ => hp.1 o) hp.2
        fun o _ => single_mem_lotteries o]
      congr 1
      ext o
      simp [Finset.sum_apply, Pi.single_apply]
    exact ⟨fun o => u (Pi.single o 1), fun p hp q hq => by rw [h p hp q hq, key p hp, key q hq]⟩
  · rintro ⟨U, hU⟩
    refine ⟨fun p => ∑ o, p o * U o, fun p _ q _ t _ _ => ?_, hU⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]

end

end GameTheoryLib
