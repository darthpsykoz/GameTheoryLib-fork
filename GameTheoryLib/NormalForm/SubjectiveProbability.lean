module

public import GameTheoryLib.NormalForm.ExpectedUtility

import GameTheoryLib.NormalForm.SocialUtility
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Subjective probabilities

Often nobody knows the probabilities, for example of the types of other players. A player still has
preferences over *acts*: an act gives a lottery for each state of the world. By a theorem of
Anscombe and Aumann, the player then behaves as if the states had probabilities, and maximizes an
expected utility (`isSubjectivePreference_iff`). This needs two conditions in addition to the ones
of von Neumann and Morgenstern: some lotteries are better than others, and a better lottery is not
worse in any state. The probabilities are unique (`IsSubjectiveUtility.prob_eq`). So they can be
found from the choices of the player. They are zero exactly for the states that do not matter
(`IsSubjectiveUtility.prob_eq_zero_iff`).

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §7, after Anscombe and Aumann (1963).
-/

namespace GameTheoryLib

public section

open Finset

variable {E S : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
  {R : (S → E) → (S → E) → Prop}

/-- An act gives a lottery in `C` for each state. -/
@[expose] def acts (S : Type*) (C : Set E) : Set (S → E) := {f | ∀ s, f s ∈ C}

/-- A preference over acts, with the conditions of von Neumann and Morgenstern, and two more.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §7, A1–A5. In place of A5, we use
a weaker condition. -/
structure IsSubjectivePreference [DecidableEq S] (C : Set E) (R : (S → E) → (S → E) → Prop) :
    Prop where
  /-- The conditions of von Neumann and Morgenstern for mixtures of acts. -/
  isLotteryPreference : IsLotteryPreference (acts S C) R
  /-- Some lottery is better than another one. -/
  exists_better : ∃ p ∈ C, ∃ q ∈ C, ¬ R (fun _ => q) fun _ => p
  /-- If `p` is at least as good as `q`, then this is also true in each single state. -/
  update : ∀ p ∈ C, ∀ q ∈ C, R (fun _ => p) (fun _ => q) → ∀ f ∈ acts S C, ∀ s,
    R (Function.update f s p) (Function.update f s q)

/-- The probabilities `π` of the states and the utility function `u` describe the preference `R`. -/
structure IsSubjectiveUtility [Fintype S] (C : Set E) (R : (S → E) → (S → E) → Prop) (π : S → ℝ)
    (u : E → ℝ) : Prop where
  /-- The probabilities of the states. -/
  mem_lotteries : π ∈ lotteries S
  /-- The utility of a lottery is a mean value. -/
  isLinearUtility : IsLinearUtility C u
  /-- Some lottery is better than another one. -/
  exists_lt : ∃ p ∈ C, ∃ q ∈ C, u q < u p
  /-- The player compares the expected utilities. -/
  iff_le : ∀ f ∈ acts S C, ∀ g ∈ acts S C, R f g ↔ ∑ s, π s * u (g s) ≤ ∑ s, π s * u (f s)

/-- Mixtures of acts are acts. -/
theorem convex_acts (hC : Convex ℝ C) : Convex ℝ (acts S C) :=
  fun _ hf _ hg _ _ ha hb hab s => hC (hf s) (hg s) ha hb hab

omit [AddCommGroup E] [Module ℝ E] in
private theorem update_mem [DecidableEq S] {f : S → E} (hf : f ∈ acts S C) {p : E} (hp : p ∈ C)
    (s : S) : Function.update f s p ∈ acts S C := fun t => by
  rcases eq_or_ne t s with rfl | h
  · rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hf t

private theorem update_mix [DecidableEq S] (f : S → E) (s : S) (p q : E) (t : ℝ) :
    Function.update f s (t • p + (1 - t) • q) =
      t • Function.update f s p + (1 - t) • Function.update f s q := by
  ext r
  rcases eq_or_ne r s with rfl | h
  · simp
  · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne h]
    module

variable [Fintype S]

/-- A linear utility function for acts is a sum over the states. -/
private theorem exists_eq_sum [DecidableEq S] [Nonempty S] (hC : Convex ℝ C) {W : (S → E) → ℝ}
    (hW : IsLinearUtility (acts S C) W) {c : E} (hc : c ∈ C) {f : S → E} (hf : f ∈ acts S C) :
    W f = ∑ s, W (Function.update (fun _ => c) s (f s)) -
      (Fintype.card S - 1) * W fun _ => c := by
  have hconst : (fun _ : S => c) ∈ acts S C := fun _ => hc
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  have hn' : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.2 Fintype.card_pos
  set n : ℝ := (Fintype.card S : ℝ) with hn_def
  have h₁ := hW.map_sum (convex_acts hC) (t := univ) (w := fun _ : S => 1 / n)
    (p := fun s => Function.update (fun _ => c) s (f s)) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hn_def, mul_one_div_cancel hn.ne'])
    fun s _ => update_mem hconst (hf s) s
  have h₂ := hW f hf _ hconst (1 / n) (by positivity) ((div_le_one hn).2 hn')
  have h₃ : ∑ s, (1 / n) • Function.update (fun _ => c) s (f s) =
      (1 / n) • f + (1 - 1 / n) • fun _ => c := by
    ext r
    have h (s : S) : Function.update (fun _ => c) s (f s) r = c + if s = r then f r - c else 0 := by
      rcases eq_or_ne s r with rfl | h
      · simp
      · simp [Function.update_of_ne h.symm, h]
    rw [Finset.sum_apply]
    simp only [Pi.add_apply, Pi.smul_apply, h]
    rw [← smul_sum, sum_add_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← hn_def,
      sum_ite_eq' univ r, ite_eq_left (mem_univ r)]
    match_scalars <;> field_simp; ring
  rw [h₃, h₂, ← mul_sum] at h₁
  field_simp at h₁
  linarith

/-- **The theorem of Anscombe and Aumann.** A preference over acts satisfies the conditions if and
only if the player has probabilities for the states and maximizes an expected utility.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.2, for finitely many
states. -/
theorem isSubjectivePreference_iff [DecidableEq S] (hC : Convex ℝ C) :
    IsSubjectivePreference C R ↔ ∃ π u, IsSubjectiveUtility C R π u := by
  constructor
  · rintro ⟨h, ⟨p₀, hp₀, q₀, hq₀, hpq⟩, hup⟩
    obtain ⟨W, hW, hW'⟩ := (isLotteryPreference_iff (convex_acts hC)).1 h
    have hconst {p : E} (hp : p ∈ C) : (fun _ : S => p) ∈ acts S C := fun _ => hp
    rw [hW' _ (hconst hq₀) _ (hconst hp₀), not_le] at hpq
    have hne : Nonempty S := by
      by_contra hS
      rw [not_nonempty_iff] at hS
      rw [Subsingleton.elim (fun _ : S => p₀) fun _ => q₀] at hpq
      exact hpq.false
    let u (p : E) : ℝ := W fun _ => p
    have hu : IsLinearUtility C u := fun p hp q hq t h₀ h₁ =>
      hW _ (hconst hp) _ (hconst hq) t h₀ h₁
    let w (s : S) (p : E) : ℝ := W (Function.update (fun _ => q₀) s p)
    have hw (s : S) : IsLinearUtility C (w s) := fun p hp q hq t h₀ h₁ => by
      simp only [w, update_mix]
      exact hW _ (update_mem (hconst hq₀) hp s) _ (update_mem (hconst hq₀) hq s) t h₀ h₁
    have hmono (s : S) {p q : E} (hp : p ∈ C) (hq : q ∈ C) (hle : u q ≤ u p) : w s q ≤ w s p :=
      (hW' _ (update_mem (hconst hq₀) hp s) _ (update_mem (hconst hq₀) hq s)).1
        (hup p hp q hq ((hW' _ (hconst hp) _ (hconst hq)).2 hle) _ (hconst hq₀) s)
    -- In each state, the utility is a multiple of the same function.
    have hex (s : S) : ∃ a b : ℝ, ∀ p ∈ C, w s p = a * u p + b := by
      obtain ⟨a, b, hab⟩ := exists_eq_sum_of_indifferent (N := Unit) (U := fun _ => u) hC
        (fun _ => hu) (hw s) fun p hp q hq heq =>
          (hmono s hq hp (heq ()).le).antisymm (hmono s hp hq (heq ()).ge)
      exact ⟨a (), b, fun p hp => by simpa using hab p hp⟩
    choose a b hab using hex
    have hd : 0 < u p₀ - u q₀ := sub_pos.2 hpq
    have ha (s : S) : 0 ≤ a s := by
      have h₁ := hmono s hp₀ hq₀ hpq.le
      rw [hab s _ hp₀, hab s _ hq₀] at h₁
      exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ a s * (u p₀ - u q₀)) hd
    -- All states together give the function itself.
    have hsum {f : S → E} (hf : f ∈ acts S C) : W f = ∑ s, a s * u (f s) +
        (∑ s, b s - (Fintype.card S - 1) * u q₀) := by
      rw [exists_eq_sum hC hW hq₀ hf, sum_congr rfl fun s _ => hab s _ (hf s), sum_add_distrib]
      ring
    have h₁ : u p₀ = (∑ s, a s) * u p₀ + (∑ s, b s - (Fintype.card S - 1) * u q₀) := by
      rw [sum_mul]
      exact hsum (hconst hp₀)
    have h₂ : u q₀ = (∑ s, a s) * u q₀ + (∑ s, b s - (Fintype.card S - 1) * u q₀) := by
      rw [sum_mul]
      exact hsum (hconst hq₀)
    have h₃ : ∑ s, a s = 1 := by
      have h₃ : (∑ s, a s - 1) * (u p₀ - u q₀) = 0 := by linarith
      linarith [(mul_eq_zero.1 h₃).resolve_right hd.ne']
    exact ⟨a, u, ⟨ha, h₃⟩, hu, ⟨p₀, hp₀, q₀, hq₀, hpq⟩, fun f hf g hg => by
      rw [hW' f hf g hg, hsum hf, hsum hg, add_le_add_iff_right]⟩
  · rintro ⟨π, u, hπ, hu, ⟨p₀, hp₀, q₀, hq₀, hpq⟩, h⟩
    have hconst {p : E} (hp : p ∈ C) : (fun _ : S => p) ∈ acts S C := fun _ => hp
    have hval (p : E) : ∑ s, π s * u p = u p := by rw [← sum_mul, hπ.2, one_mul]
    refine ⟨IsLinearUtility.isLotteryPreference (u := fun f => ∑ s, π s * u (f s)) (convex_acts hC)
      (fun f hf g hg t h₀ h₁ => ?_) h, ⟨p₀, hp₀, q₀, hq₀, ?_⟩, fun p hp q hq hR f hf s => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by rw [hu _ (hf s) _ (hg s) t h₀ h₁]; ring
    · rw [h _ (hconst hq₀) _ (hconst hp₀), hval, hval, not_le]
      exact hpq
    · rw [h _ (hconst hp) _ (hconst hq), hval, hval] at hR
      rw [h _ (update_mem hf hp s) _ (update_mem hf hq s)]
      refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hπ.1 r)
      rcases eq_or_ne r s with rfl | hr
      · simpa using hR
      · simp [Function.update_of_ne hr]

namespace IsSubjectiveUtility

variable {π π' : S → ℝ} {u u' : E → ℝ}

private theorem sum_update [DecidableEq S] (h : IsSubjectiveUtility C R π u) (p q : E) (s : S) :
    ∑ r, π r * u (Function.update (fun _ => q) s p r) = u q + π s * (u p - u q) := by
  have h₁ (r : S) : π r * u (Function.update (fun _ => q) s p r) =
      π r * u q + if r = s then π s * (u p - u q) else 0 := by
    rcases eq_or_ne r s with rfl | hr
    · simp only [Function.update_self, ite_true]
      ring
    · simp [hr]
  rw [sum_congr rfl fun r _ => h₁ r, sum_add_distrib, ← sum_mul, h.mem_lotteries.2, one_mul]
  simp

/-- **The probabilities are unique.**

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.2. -/
theorem prob_eq (hC : Convex ℝ C) (h : IsSubjectiveUtility C R π u)
    (h' : IsSubjectiveUtility C R π' u') : π = π' := by
  classical
  have hlin {π : S → ℝ} {u : E → ℝ} (h : IsSubjectiveUtility C R π u) :
      IsLinearUtility (acts S C) fun f => ∑ s, π s * u (f s) := fun f hf g hg t h₀ h₁ => by
    simp only [Pi.add_apply, Pi.smul_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by rw [h.isLinearUtility _ (hf s) _ (hg s) t h₀ h₁]; ring
  obtain ⟨a, b, ha, hab⟩ := (hlin h).exists_eq_mul_add (convex_acts hC) (hlin h') h.iff_le h'.iff_le
  obtain ⟨p, hp, q, hq, hpq⟩ := h.exists_lt
  have hconst {p : E} (hp : p ∈ C) : (fun _ : S => p) ∈ acts S C := fun _ => hp
  have h₁ := hab _ (hconst hp)
  have h₂ := hab _ (hconst hq)
  simp only [← sum_mul, h.mem_lotteries.2, h'.mem_lotteries.2, one_mul] at h₁ h₂
  ext s
  have h₃ := hab _ (update_mem (hconst hq) hp s)
  simp only [h.sum_update, h'.sum_update, h₁, h₂] at h₃
  have h₄ : (π s - π' s) * (a * (u p - u q)) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h₄).resolve_right (mul_pos ha (sub_pos.2 hpq)).ne')

/-- A state has the probability zero if and only if it does not matter for the player.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.2. -/
theorem prob_eq_zero_iff (h : IsSubjectiveUtility C R π u) (s : S) :
    π s = 0 ↔ ∀ f ∈ acts S C, ∀ g ∈ acts S C, (∀ r ≠ s, f r = g r) → R f g := by
  classical
  constructor
  · intro hs f hf g hg hfg
    rw [h.iff_le f hf g hg]
    refine (sum_congr rfl fun r _ => ?_).le
    rcases eq_or_ne r s with rfl | hr
    · rw [hs, zero_mul, zero_mul]
    · rw [hfg r hr]
  · intro hs
    obtain ⟨p, hp, q, hq, hpq⟩ := h.exists_lt
    have hq' : (fun _ : S => q) ∈ acts S C := fun _ => hq
    have h₁ := hs _ hq' _ (update_mem hq' hp s) fun r hr => by rw [Function.update_of_ne hr]
    rw [h.iff_le _ hq' _ (update_mem hq' hp s), h.sum_update, ← sum_mul, h.mem_lotteries.2,
      one_mul] at h₁
    have h₂ : 0 < u p - u q := sub_pos.2 hpq
    have h₃ := h.mem_lotteries.1 s
    by_contra hne
    have h₄ := mul_pos (h₃.lt_of_ne' hne) h₂
    linarith

end IsSubjectiveUtility

end

end GameTheoryLib
