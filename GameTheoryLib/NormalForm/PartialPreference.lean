module

public import GameTheoryLib.NormalForm.ExpectedUtility

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Players who cannot compare all lotteries

Some players cannot compare all lotteries. Then no utility function describes the preference
completely. But if the player follows two rules, then there is a linear utility function that gets
larger with every strict preference (`IsPartialLotteryPreference.exists_linearMap`).

* If `p` is better than `q` and `r` is better than `s`, then each mixture of `p` and `r` is better
  than the same mixture of `q` and `s`.
* In the same situation, some mixture of `p` and `s` is better than the same mixture of `q` and `r`.
  So a small chance of something worse does not matter.

For example, a group follows these rules if it only says that `p` is better than `q` if all members
agree (`isPartialLotteryPreference_of_forall`).

The differences `p - q` of comparable lotteries form a convex cone. The second rule says that it is
open in some sense. Then the extension theorem of Riesz gives the utility function.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §4. The chapter refers to another paper for the proof, and the proof here is our own.
-/

namespace GameTheoryLib

public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The rules for a player who cannot compare all lotteries. Here `P p q` says that `p` is better
than `q`. We do not need that the preference is transitive.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §4, A2' and A3'. -/
structure IsPartialLotteryPreference (C : Set E) (P : E → E → Prop) : Prop where
  /-- No lottery is better than itself. -/
  irrefl : ∀ p ∈ C, ¬ P p p
  /-- Independence: mixtures of better lotteries are better. -/
  independence : ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, ∀ s ∈ C, ∀ t : ℝ, 0 < t → t < 1 → P p q → P r s →
    P (t • p + (1 - t) • r) (t • q + (1 - t) • s)
  /-- Continuity: a small chance of something worse does not matter. -/
  continuity : ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, ∀ s ∈ C, P p q → P r s →
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P (t • p + (1 - t) • s) (t • q + (1 - t) • r)

variable {C : Set E} {P : E → E → Prop}

/-- The multiples of the differences of comparable lotteries. -/
private def gains (C : Set E) (P : E → E → Prop) : Set E :=
  {d | ∃ c : ℝ, 0 < c ∧ ∃ p ∈ C, ∃ q ∈ C, P p q ∧ d = c • (p - q)}

namespace IsPartialLotteryPreference

variable (h : IsPartialLotteryPreference C P) (hC : Convex ℝ C)

include h

private theorem zero_notMem : (0 : E) ∉ gains C P := by
  rintro ⟨c, hc, p, hp, q, hq, hpq, h₀⟩
  have := (smul_eq_zero.mp h₀.symm).resolve_left hc.ne'
  rw [sub_eq_zero] at this
  exact h.irrefl p hp (this ▸ hpq)

omit h in
private theorem smul_mem {d : E} (hd : d ∈ gains C P) {a : ℝ} (ha : 0 < a) :
    a • d ∈ gains C P := by
  obtain ⟨c, hc, p, hp, q, hq, hpq, rfl⟩ := hd
  exact ⟨a * c, mul_pos ha hc, p, hp, q, hq, hpq, smul_smul _ _ _⟩

include hC

private theorem add_mem {d e : E} (hd : d ∈ gains C P) (he : e ∈ gains C P) :
    d + e ∈ gains C P := by
  obtain ⟨a, ha, p, hp, q, hq, hpq, rfl⟩ := hd
  obtain ⟨b, hb, r, hr, s, hs, hrs, rfl⟩ := he
  have hab : 0 < a + b := add_pos ha hb
  have h₀ : 0 < a / (a + b) := div_pos ha hab
  have h₁ : a / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  refine ⟨a + b, hab, _, hC hp hr h₀.le (sub_nonneg.mpr h₁.le) (by ring), _,
    hC hq hs h₀.le (sub_nonneg.mpr h₁.le) (by ring),
    h.independence p hp q hq r hr s hs _ h₀ h₁ hpq hrs, ?_⟩
  match_scalars <;> field_simp <;> ring

/-- A small loss does not change a gain. -/
private theorem exists_sub_mem {d e : E} (hd : d ∈ gains C P) (he : e ∈ gains C P) :
    ∃ c : ℝ, 0 < c ∧ d - c • e ∈ gains C P := by
  obtain ⟨a, ha, p, hp, q, hq, hpq, rfl⟩ := hd
  obtain ⟨b, hb, r, hr, s, hs, hrs, rfl⟩ := he
  obtain ⟨t, h₀, h₁, ht⟩ := h.continuity p hp q hq r hr s hs hpq hrs
  have h₂ : 0 < 1 - t := sub_pos.mpr h₁
  refine ⟨a * (1 - t) / (t * b), by positivity, a / t, div_pos ha h₀, _,
    hC hp hs h₀.le h₂.le (by ring), _, hC hq hr h₀.le h₂.le (by ring), ht, ?_⟩
  match_scalars <;> field_simp

/-- **A linear utility function for a player who cannot compare all lotteries.** It is larger for
better lotteries. If the values of two lotteries differ, then the player may still not be able to
compare them.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 4.4. -/
theorem exists_linearMap :
    ∃ u : E →ₗ[ℝ] ℝ, ∀ p ∈ C, ∀ q ∈ C, P p q → u q < u p := by
  have hmem {p q : E} (hp : p ∈ C) (hq : q ∈ C) (hpq : P p q) : p - q ∈ gains C P :=
    ⟨1, one_pos, p, hp, q, hq, hpq, (one_smul ℝ _).symm⟩
  rcases (gains C P).eq_empty_or_nonempty with hemp | ⟨d, hd⟩
  · exact ⟨0, fun p hp q hq hpq => absurd (hemp ▸ hmem hp hq hpq) (Set.notMem_empty _)⟩
  have hd₀ : d ≠ 0 := fun h₀ => h.zero_notMem (h₀ ▸ hd)
  -- Work in the space of all differences of gains.
  let W : Submodule ℝ E := Submodule.span ℝ (gains C P)
  have hW (y : E) (hy : y ∈ W) : ∃ e ∈ gains C P, ∃ f ∈ gains C P, y = e - f := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨y + y, h.add_mem hC hy hy, y, hy, by simp⟩
    | zero => exact ⟨d, hd, d, hd, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨e, he, f, hf, rfl⟩ := hy
      obtain ⟨e', he', f', hf', rfl⟩ := hz
      exact ⟨e + e', h.add_mem hC he he', f + f', h.add_mem hC hf hf', by abel⟩
    | smul a y _ hy =>
      obtain ⟨e, he, f, hf, rfl⟩ := hy
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · exact ⟨-a • f, smul_mem hf (neg_pos.mpr ha), -a • e, smul_mem he (neg_pos.mpr ha),
          by module⟩
      · exact ⟨d, hd, d, hd, by simp⟩
      · exact ⟨a • e, smul_mem he ha, a • f, smul_mem hf ha, by module⟩
  let d' : W := ⟨d, Submodule.subset_span hd⟩
  have hd' : d' ≠ 0 := fun h₀ => hd₀ (congrArg Subtype.val h₀)
  let K : PointedCone ℝ W :=
    { carrier := {x | x = 0 ∨ (x : E) ∈ gains C P}
      zero_mem' := .inl rfl
      add_mem' := by
        rintro x y (rfl | hx) (rfl | hy)
        · exact .inl (add_zero 0)
        · exact .inr (by simpa using hy)
        · exact .inr (by simpa using hx)
        · exact .inr (h.add_mem hC hx hy)
      smul_mem' := by
        rintro ⟨a, ha⟩ x (rfl | hx)
        · exact .inl (smul_zero _)
        · rcases ha.eq_or_lt with h₀ | h₀
          · subst h₀
            exact .inl (zero_smul _ x)
          · exact .inr (smul_mem hx h₀) }
  have hneg (c : ℝ) (hc : c • d' ∈ K) : 0 ≤ c := by
    by_contra! hlt
    rcases hc with hc | hc
    · exact (smul_eq_zero.mp hc).elim hlt.ne hd'
    · refine h.zero_notMem ?_
      have := h.add_mem hC hc (smul_mem hd (neg_pos.mpr hlt))
      rwa [show ((c • d' : W) : E) + -c • d = 0 by simp [d']] at this
  obtain ⟨g, hg, hgK⟩ := riesz_extension K (LinearPMap.mkSpanSingleton d' (1 : ℝ) hd') (by
    rintro ⟨x, hx⟩ hxK
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    simpa using hneg c hxK) (by
    rintro ⟨y, hy⟩
    obtain ⟨e, he, f, hf, rfl⟩ := hW y hy
    obtain ⟨c, hc, hcf⟩ := h.exists_sub_mem hC hd hf
    refine ⟨⟨c⁻¹ • d', Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩, .inr ?_⟩
    have := h.add_mem hC (smul_mem hcf (inv_pos.mpr hc)) he
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
      show c⁻¹ • d - f + e = c⁻¹ • d + (e - f) by abel] at this)
  obtain ⟨u, hu⟩ := g.exists_extend
  have hug (x : W) : u x = g x := LinearMap.congr_fun hu x
  refine ⟨u, fun p hp q hq hpq => ?_⟩
  obtain ⟨c, hc, hcd⟩ := h.exists_sub_mem hC (hmem hp hq hpq) hd
  have h₁ : g d' = 1 := by
    have := hg ⟨d', Submodule.mem_span_singleton_self d'⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hd' 1
  have h₂ := hgK ⟨_, Submodule.subset_span hcd⟩ (.inr hcd)
  rw [← hug] at h₁ h₂
  simp only [d', map_sub, map_smul, smul_eq_mul] at h₁ h₂
  rw [h₁] at h₂
  linarith

end IsPartialLotteryPreference

/-- A group follows the rules if it only prefers `p` to `q` if all of its members do. Each member
`i` has the linear utility function `u i`. -/
theorem isPartialLotteryPreference_of_forall {ι : Type*} [Finite ι] [Nonempty ι]
    (u : ι → E →ₗ[ℝ] ℝ) :
    IsPartialLotteryPreference C fun p q => ∀ i, u i q < u i p := by
  have := Fintype.ofFinite ι
  refine ⟨fun p _ hp => lt_irrefl _ (hp (Classical.arbitrary ι)),
    fun p _ q _ r _ s _ t h₀ h₁ hpq hrs i => ?_, fun p _ q _ r _ s _ hpq hrs => ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    have := mul_lt_mul_of_pos_left (hpq i) h₀
    have := mul_lt_mul_of_pos_left (hrs i) (sub_pos.mpr h₁)
    linarith
  · -- The smallest gain of a member, and the largest loss.
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => u i p - u i q)
      Finset.univ_nonempty
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => u i r - u i s)
      Finset.univ_nonempty
    have h₁ := sub_pos.mpr (hpq j)
    have h₂ := sub_pos.mpr (hrs k)
    set a := u j p - u j q
    set b := u k r - u k s
    have hc : 0 < a + 2 * b := by linarith
    refine ⟨2 * b / (a + 2 * b), by positivity, (div_lt_one hc).mpr (by linarith), fun i => ?_⟩
    have h₃ : 1 - 2 * b / (a + 2 * b) = a / (a + 2 * b) := by
      field_simp
      ring
    have h₄ : 2 * b * a ≤ 2 * b * (u i p - u i q) :=
      mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ i)) (by linarith)
    have h₅ : a * (u i r - u i s) ≤ a * b :=
      mul_le_mul_of_nonneg_left (hk i (Finset.mem_univ i)) h₁.le
    have h₆ : 0 < a * b := mul_pos h₁ h₂
    rw [h₃]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [← sub_pos]
    have h₇ : 2 * b / (a + 2 * b) * u i p + a / (a + 2 * b) * u i s -
        (2 * b / (a + 2 * b) * u i q + a / (a + 2 * b) * u i r) =
        (2 * b * (u i p - u i q) - a * (u i r - u i s)) / (a + 2 * b) := by
      field_simp
      ring
    rw [h₇]
    exact div_pos (by linarith) hc

end

end GameTheoryLib
