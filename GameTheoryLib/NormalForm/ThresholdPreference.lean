module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Real.Basic

import GameTheoryLib.NormalForm.ChoiceFunctions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Countable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Preferences with a threshold

A player may not notice small differences. Then the player can be indifferent between `x` and `y`,
and between `y` and `z`, and still prefer `x` to `z`. One utility function cannot describe this. But
a utility function with a threshold can: the player prefers `x` to `y` if `x` is better by more than
the threshold of `y`.

* For countably many options, a preference has such a description if and only if it is an interval
  order (`isIntervalOrder_iff`).
* It is a semiorder if and only if, in addition, `u` and `u + p` sort the options in the same way
  (`isSemiorder_iff`).
* For finitely many options, a semiorder has a description with the constant threshold `1`
  (`isSemiorder_iff_of_finite`). This is the theorem of Scott and Suppes.

Here `r x y` means that the player strictly prefers `x` to `y`.

Reference: Fishburn, *Utility and Subjective Probability*, Handbook of Game Theory 2 (1994), ch. 39,
§3, Theorem 3.3. The chapter refers to other sources for the proofs, and the proofs here are our
own.
-/

namespace GameTheoryLib

public section

variable {X : Type*} {r : X → X → Prop}

/-- A strict preference is an interval order if `x ≻ a` and `y ≻ b` imply `x ≻ b` or `y ≻ a`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §3. -/
structure IsIntervalOrder (r : X → X → Prop) : Prop where
  /-- Nobody prefers an option to itself. -/
  irrefl : ∀ x, ¬ r x x
  /-- Two preferences give a third one across. -/
  cross : ∀ x y a b, r x a → r y b → r x b ∨ r y a

/-- An interval order is a semiorder if `x ≻ y` and `y ≻ z` imply `x ≻ a` or `a ≻ z` for each
option `a`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §3. -/
structure IsSemiorder (r : X → X → Prop) : Prop extends IsIntervalOrder r where
  /-- Each option is worse than the best or better than the worst of three options in a row. -/
  chain : ∀ x y z a, r x y → r y z → r x a ∨ r a z

theorem IsIntervalOrder.trans (h : IsIntervalOrder r) {x y z : X} (hxy : r x y) (hyz : r y z) :
    r x z :=
  (h.cross x y y z hxy hyz).resolve_right (h.irrefl y)

theorem IsIntervalOrder.asymm (h : IsIntervalOrder r) {x y : X} (hxy : r x y) : ¬ r y x :=
  fun hyx => h.irrefl x (h.trans hxy hyx)

/-- A countable partial order has a strictly increasing function to the rational numbers. -/
private theorem exists_strictMono (α : Type*) [PartialOrder α] [Countable α] :
    ∃ g : α → ℚ, StrictMono g := by
  have : Countable (LinearExtension α) := ‹Countable α›
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (LinearExtension α) ℚ
  refine ⟨fun a => e (toLinearExtension a), fun a b hab => e.strictMono ?_⟩
  exact lt_of_le_of_ne (toLinearExtension.monotone hab.le) fun h => hab.ne h

/-- **Interval orders are the preferences with a threshold**, for countably many options.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 3.3, the first part. -/
theorem isIntervalOrder_iff [Countable X] : IsIntervalOrder r ↔
    ∃ u p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∀ x y, r x y ↔ u y + p y < u x := by
  constructor
  · intro h
    -- `D x` contains the worse options, and `R y` all worse options of options not better than `y`.
    let D (x : X) : Set X := {y | r x y}
    let R (y : X) : Set X := ⋃ a ∈ {a | ¬ r a y}, D a
    have hD (x y : X) (hxy : r x y) : R y ⊂ D x := by
      refine ⟨Set.iUnion₂_subset fun a ha b hb => ?_, fun hsub => ?_⟩
      · exact (h.cross x a y b hxy hb).resolve_right ha
      · obtain ⟨a, ha, hy⟩ := Set.mem_iUnion₂.1 (hsub (show y ∈ D x from hxy))
        exact ha hy
    have hR (x y : X) (hxy : ¬ r x y) : D x ⊆ R y := Set.subset_biUnion_of_mem (u := D) hxy
    have : Countable (Set.range D ∪ Set.range R : Set (Set X)) :=
      ((Set.countable_range D).union (Set.countable_range R)).to_subtype
    obtain ⟨g, hg⟩ := exists_strictMono (Set.range D ∪ Set.range R : Set (Set X))
    let d (x : X) : (Set.range D ∪ Set.range R : Set (Set X)) := ⟨D x, .inl ⟨x, rfl⟩⟩
    let e (x : X) : (Set.range D ∪ Set.range R : Set (Set X)) := ⟨R x, .inr ⟨x, rfl⟩⟩
    have h₁ (x y : X) (hxy : r x y) : g (e y) < g (d x) := hg (hD x y hxy)
    have h₂ (x y : X) (hxy : ¬ r x y) : g (d x) ≤ g (e y) := hg.monotone (hR x y hxy)
    refine ⟨fun x => g (d x), fun x => g (e x) - g (d x), fun x => ?_, fun x y => ?_⟩
    · exact sub_nonneg.2 (Rat.cast_le.2 (h₂ x x (h.irrefl x)))
    · rw [add_sub_cancel, Rat.cast_lt]
      exact ⟨h₁ x y, fun hlt => by_contra fun hxy => (h₂ x y hxy).not_gt hlt⟩
  · rintro ⟨u, p, hp, h⟩
    refine ⟨fun x hx => ?_, fun x y a b hxa hyb => ?_⟩
    · linarith [(h x x).1 hx, hp x]
    · rw [h] at hxa hyb ⊢
      rw [h]
      by_contra! hnot
      linarith [hnot.1, hnot.2]

/-! ### Semiorders -/

/-- `x` is at most as good as `y` if all options worse than `x` are worse than `y`, and all options
better than `y` are better than `x`. -/
private def Weak (r : X → X → Prop) (x y : X) : Prop := (∀ a, r x a → r y a) ∧ ∀ a, r a y → r a x

private theorem Weak.trans {x y z : X} (h : Weak r x y) (h' : Weak r y z) : Weak r x z :=
  ⟨fun a ha => h'.1 a (h.1 a ha), fun a ha => h.2 a (h'.2 a ha)⟩

private theorem IsSemiorder.total (h : IsSemiorder r) (x y : X) : Weak r x y ∨ Weak r y x := by
  by_contra! hnot
  simp only [Weak, not_and_or, not_forall] at hnot
  obtain ⟨⟨a, hxa, hya⟩ | ⟨a, hay, hax⟩, ⟨b, hyb, hxb⟩ | ⟨b, hbx, hby⟩⟩ := hnot
  · exact (h.cross x y a b hxa hyb).elim hxb hya
  · exact (h.chain b x a y hbx hxa).elim hby hya
  · exact (h.chain a y b x hay hyb).elim hax hxb
  · exact (h.cross a b y x hay hbx).elim hax hby

/-- Each option is an interval. This is the order of the left ends `(x, false)` and the right ends
`(x, true)`. -/
private def endsLE (r : X → X → Prop) : X × Bool → X × Bool → Prop
  | (x, false), (y, false) => Weak r x y
  | (x, true), (y, true) => Weak r x y
  | (x, false), (y, true) => ¬ r x y
  | (y, true), (x, false) => r x y

private theorem endsLE_trans (h : IsSemiorder r) : ∀ a b c, endsLE r a b → endsLE r b c →
    endsLE r a c := by
  rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ ⟨z, _ | _⟩ h₁ h₂
  · exact h₁.trans h₂
  · exact fun hxz => h₂ (h₁.1 z hxz)
  · exact (h.total x z).resolve_right fun h₃ => h₁ (h₃.1 y h₂)
  · exact fun hxz => h₁ (h₂.2 x hxz)
  · exact h₂.1 x h₁
  · exact (h.total x z).resolve_right fun h₃ => h₂ (h₃.2 y h₁)
  · exact h₁.2 z h₂
  · exact h₁.trans h₂

private theorem endsLE_total (h : IsSemiorder r) : ∀ a b, endsLE r a b ∨ endsLE r b a := by
  rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩
  · exact h.total x y
  · exact (em (r x y)).symm
  · exact em (r y x)
  · exact h.total x y

/-- The ends of the intervals of a countable semiorder are rational numbers. -/
private theorem IsSemiorder.exists_ends [Countable X] (h : IsSemiorder r) :
    ∃ g : X × Bool → ℚ, ∀ a b, g a ≤ g b ↔ endsLE r a b :=
  exists_utility (endsLE_total h) (endsLE_trans h)

/-- **Semiorders are the preferences with a threshold for which `u` and `u + p` sort the options in
the same way**, for countably many options.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 3.3, the second part. -/
theorem isSemiorder_iff [Countable X] : IsSemiorder r ↔
    ∃ u p : X → ℝ, (∀ x, 0 ≤ p x) ∧ (∀ x y, r x y ↔ u y + p y < u x) ∧
      ∀ x y, u x < u y ↔ u x + p x < u y + p y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_ends
    have h₁ (x y : X) : g (x, false) ≤ g (y, true) ↔ ¬ r x y := hg _ _
    have h₂ (x y : X) : g (x, false) ≤ g (y, false) ↔ g (x, true) ≤ g (y, true) :=
      (hg (x, false) (y, false)).trans (hg (x, true) (y, true)).symm
    refine ⟨fun x => g (x, false), fun x => g (x, true) - g (x, false), fun x => ?_, fun x y => ?_,
      fun x y => ?_⟩
    · exact sub_nonneg.2 (Rat.cast_le.2 ((h₁ x x).2 (h.irrefl x)))
    · rw [add_sub_cancel, Rat.cast_lt, ← not_le, h₁, not_not]
    · rw [add_sub_cancel, add_sub_cancel, Rat.cast_lt, Rat.cast_lt, ← not_le, ← not_le, h₂]
  · rintro ⟨u, p, hp, h, h'⟩
    refine ⟨isIntervalOrder_iff.2 ⟨u, p, hp, h⟩, fun x y z a hxy hyz => ?_⟩
    rw [h] at hxy hyz ⊢
    rw [h]
    by_contra! hnot
    have h₁ : u a < u y := by linarith [hnot.1, hnot.2, hp z]
    linarith [(h' a y).1 h₁, hnot.1]

/-- Each finite set of options has a description with the threshold `1`, if the options are sorted.
Add the options from the worst one to the best one. -/
private theorem exists_threshold [LinearOrder X] (h₀ : ∀ x y, r x y → y < x)
    (h₁ : ∀ x x' y, x ≤ x' → r x y → r x' y) (h₂ : ∀ x y y', y' ≤ y → r x y → r x y')
    (s : Finset X) : ∃ u : X → ℝ, ∀ x ∈ s, ∀ y ∈ s, (x < y → u x < u y) ∧
      (r x y → u y + 1 < u x) ∧ (¬ r x y → u x < u y + 1) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert b s hb ih =>
    obtain ⟨u, hu⟩ := ih
    -- The new option gets a number above `l` and below `k`.
    obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, (∀ x ∈ s, u x < t ∧ (r b x → u x + 1 < t)) ∧
        ∀ x ∈ s, ¬ r b x → t < u x + 1 := by
      let A : Finset ℝ := s.image u ∪ (s.filter (r b)).image fun x => u x + 1
      let B : Finset ℝ := (s.filter fun x => ¬ r b x).image fun x => u x + 1
      obtain ⟨t, htA, htB⟩ := Order.exists_between_finsets (lo := A) (hi := B) (by
        intro a ha c hc
        simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at ha hc
        obtain ⟨y, ⟨hy, hby⟩, rfl⟩ := hc
        rcases ha with ⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hbx⟩, rfl⟩
        · exact (hu x hx y hy).2.2 fun hxy => hby (h₁ x b y (hb x hx).le hxy)
        · have hxy : x < y := not_le.1 fun hle => hby (h₂ b x y hle hbx)
          linarith [(hu x hx y hy).1 hxy])
      refine ⟨t, fun x hx => ⟨htA _ ?_, fun hbx => htA _ ?_⟩, fun x hx hbx => htB _ ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem u hx)
      · exact Finset.mem_union_right _ (Finset.mem_image.2
          ⟨x, Finset.mem_filter.2 ⟨hx, hbx⟩, rfl⟩)
      · exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hbx⟩, rfl⟩
    have hne {x : X} (hx : x ∈ s) : x ≠ b := (hb x hx).ne
    refine ⟨Function.update u b t, fun x hx y hy => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxs <;> rcases Finset.mem_insert.1 hy with rfl | hys
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd (h₀ _ _ h) (lt_irrefl _),
        fun _ => lt_add_one _⟩
    · rw [Function.update_self, Function.update_of_ne (hne hys)]
      exact ⟨fun h => absurd h (hb y hys).not_gt, (ht y hys).2, ht' y hys⟩
    · rw [Function.update_self, Function.update_of_ne (hne hxs)]
      refine ⟨fun _ => (ht x hxs).1, fun h => absurd (h₀ _ _ h) (hb x hxs).not_gt, fun _ => ?_⟩
      linarith [(ht x hxs).1]
    · rw [Function.update_of_ne (hne hxs), Function.update_of_ne (hne hys)]
      exact hu x hxs y hys

/-- **The theorem of Scott and Suppes.** For finitely many options, a preference is a semiorder if
and only if it is described by a utility function with the constant threshold `1`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 3.3, the last part. -/
theorem isSemiorder_iff_of_finite [Finite X] :
    IsSemiorder r ↔ ∃ u : X → ℝ, ∀ x y, r x y ↔ u y + 1 < u x := by
  constructor
  · intro h
    have := Fintype.ofFinite X
    obtain ⟨g, hg⟩ := h.exists_ends
    obtain ⟨ι, hι⟩ := exists_injective_nat X
    let _ : LinearOrder X := LinearOrder.lift' (fun x => toLex (g (x, false), ι x))
      fun x y hxy => hι (congrArg (fun p => (ofLex p).2) hxy)
    have hle {x y : X} (hxy : x ≤ y) : Weak r x y := by
      refine (hg (x, false) (y, false)).1 ?_
      rcases Prod.Lex.le_iff.1 (show toLex (g (x, false), ι x) ≤ toLex (g (y, false), ι y) from hxy)
        with h' | h'
      · exact h'.le
      · exact h'.1.le
    obtain ⟨u, hu⟩ := exists_threshold (r := r) (fun x y hxy => not_le.1 fun hle' =>
      h.irrefl y ((hle hle').1 y hxy)) (fun x x' y hx => (hle hx).1 y)
      (fun x y y' hy => (hle hy).2 x) Finset.univ
    refine ⟨u, fun x y => ⟨(hu x (Finset.mem_univ x) y (Finset.mem_univ y)).2.1, fun hlt => ?_⟩⟩
    exact by_contra fun hxy =>
      ((hu x (Finset.mem_univ x) y (Finset.mem_univ y)).2.2 hxy).not_gt hlt
  · rintro ⟨u, h⟩
    exact isSemiorder_iff.2 ⟨u, fun _ => 1, fun _ => zero_le_one, h, fun x y =>
      (add_lt_add_iff_right 1).symm⟩

end

end GameTheoryLib
