module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Extension.Linear

/-!
# Choices and preferences

We can observe what a player chooses, but not what the player prefers. A choice function gives, for
each finite menu of options, the options which the player is ready to choose.

* Suppose that the player can compare all options, and that the comparison is transitive. If there
  are countably many options, then a utility function describes the preference (`exists_utility`).
* Arrow's condition: if a menu gets smaller, and some chosen option stays on it, then the player
  now chooses exactly the chosen options which stay. It holds if and only if the player chooses the
  best options of a preference of this kind (`isArrowChoice_iff`).
* So, for countably many options, it holds if and only if the player maximizes a utility function
  (`isArrowChoice_iff_utility`).

Reference: Fishburn, *Utility and Subjective Probability*, Handbook of Game Theory 2 (1994), ch. 39,
§3, Corollary 3.1 for countable sets and the condition of Arrow on p. 1404. The chapter leaves the
proof for Arrow's condition to the reader.
-/

namespace GameTheoryLib

public section

variable {X : Type*}

/-- **A utility function.** A total and transitive preference on countably many options is described
by a utility function with rational values. Here `R x y` means that `y` is at least as good as `x`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Corollary 3.1, for a countable
set. -/
theorem exists_utility [Countable X] {R : X → X → Prop} (htotal : ∀ x y, R x y ∨ R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z) : ∃ u : X → ℚ, ∀ x y, u x ≤ u y ↔ R x y := by
  let _ : Preorder X :=
    { le := R, le_refl := fun x => (htotal x x).elim id id, le_trans := htrans }
  -- The classes of equally good options are linearly ordered.
  let Q := Antisymmetrization X (· ≤ ·)
  have : Countable (LinearExtension Q) := inferInstanceAs (Countable (Quotient _))
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (LinearExtension Q) ℚ
  let g (q : Q) : ℚ := e (toLinearExtension q)
  have hg : StrictMono g := fun a b hab => e.strictMono
    (lt_of_le_of_ne (toLinearExtension.monotone hab.le) fun h => hab.ne h)
  refine ⟨fun x => g (toAntisymmetrization _ x), fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
  · by_contra hnot
    exact hxy.not_gt (hg (toAntisymmetrization_lt_toAntisymmetrization_iff.2
      ⟨(htotal x y).resolve_left hnot, hnot⟩))
  · exact hg.monotone (toAntisymmetrization_le_toAntisymmetrization_iff.2 hxy)

variable [DecidableEq X]

/-- `C` is a choice function which satisfies the condition of Arrow. From each nonempty menu, the
player chooses something on the menu. If a menu gets smaller and a chosen option stays, then the
chosen options are exactly those which stay.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §3, p. 1404. -/
structure IsArrowChoice (C : Finset X → Finset X) : Prop where
  /-- The player chooses only options on the menu. -/
  subset : ∀ A, C A ⊆ A
  /-- The player chooses something. -/
  nonempty : ∀ A : Finset X, A.Nonempty → (C A).Nonempty
  /-- The condition of Arrow. -/
  inter : ∀ A B, A ⊆ B → (A ∩ C B).Nonempty → C A = A ∩ C B

/-- **The theorem of Arrow on choice functions.** A choice function satisfies the condition of Arrow
if and only if the player chooses the best options for a total and transitive preference. Here
`R x y` means that `y` is at least as good as `x`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §3, pp. 1404–1405. -/
theorem isArrowChoice_iff {C : Finset X → Finset X} : IsArrowChoice C ↔
    ∃ R : X → X → Prop, (∀ x y, R x y ∨ R y x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
      ∀ A x, x ∈ C A ↔ x ∈ A ∧ ∀ y ∈ A, R y x := by
  constructor
  · intro h
    -- `y` is at least as good as `x` if the player is ready to choose `y` from these two options.
    have key {A : Finset X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hyC : y ∈ C A) :
        x ∈ C {x, y} ↔ x ∈ C A := by
      rw [h.inter {x, y} A (by simp [Finset.insert_subset_iff, hx, hy]) ⟨y, by simp [hyC]⟩]
      simp
    have hself {A : Finset X} {x y : X} (hx : x ∈ C A) (hy : y ∈ A) : x ∈ C {x, y} := by
      rw [h.inter {x, y} A (by simp [Finset.insert_subset_iff, h.subset A hx, hy])
        ⟨x, by simp [hx]⟩]
      simp [hx]
    refine ⟨fun x y => y ∈ C {y, x}, fun x y => ?_, fun x y z hxy hyz => ?_, fun A x => ?_⟩
    · obtain ⟨w, hw⟩ := h.nonempty {y, x} ⟨y, by simp⟩
      rcases Finset.mem_insert.1 (h.subset _ hw) with rfl | hw'
      · exact .inl hw
      · rw [Finset.mem_singleton.1 hw', Finset.pair_comm] at hw
        exact .inr hw
    · obtain ⟨w, hw⟩ := h.nonempty {x, y, z} ⟨x, by simp⟩
      have hz : z ∈ C {x, y, z} := by
        have hyz' (hy : y ∈ C {x, y, z}) : z ∈ C {x, y, z} :=
          (key (by simp) (by simp) hy).1 hyz
        have hw' := h.subset _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with rfl | rfl | rfl
        · exact hyz' ((key (by simp) (by simp) hw).1 hxy)
        · exact hyz' hw
        · exact hw
      exact hself hz (by simp)
    · refine ⟨fun hx => ⟨h.subset A hx, fun y hy => hself hx hy⟩, fun ⟨hx, hbest⟩ => ?_⟩
      obtain ⟨w, hw⟩ := h.nonempty A ⟨x, hx⟩
      exact (key hx (h.subset A hw) hw).1 (hbest w (h.subset A hw))
  · rintro ⟨R, htotal, htrans, hC⟩
    refine ⟨fun A x hx => ((hC A x).1 hx).1, fun A hA => ?_, fun A B hAB ⟨w, hw⟩ => ?_⟩
    · obtain ⟨x, hx⟩ : ∃ x ∈ A, ∀ y ∈ A, R y x := by
        induction hA using Finset.Nonempty.cons_induction with
        | singleton a => exact ⟨a, by simp, by simpa using htotal a a⟩
        | cons a s ha hs ih =>
          obtain ⟨x, hx, hbest⟩ := ih
          rcases htotal a x with hax | hxa
          · exact ⟨x, by simp [hx], by simpa using ⟨hax, hbest⟩⟩
          · exact ⟨a, by simp, by
              simpa using ⟨(htotal a a).elim id id, fun y hy => htrans y x a (hbest y hy) hxa⟩⟩
      exact ⟨x, (hC A x).2 hx⟩
    · obtain ⟨hwA, hwB⟩ := Finset.mem_inter.1 hw
      ext x
      rw [Finset.mem_inter, hC, hC]
      exact ⟨fun ⟨hx, hbest⟩ => ⟨hx, hAB hx, fun y hy =>
          htrans y w x (((hC B w).1 hwB).2 y hy) (hbest w hwA)⟩,
        fun ⟨hx, _, hbest⟩ => ⟨hx, fun y hy => hbest y (hAB hy)⟩⟩

/-- **Arrow's condition is the maximization of a utility function**, for countably many options.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §3, Corollary 3.1 and
pp. 1404–1405. -/
theorem isArrowChoice_iff_utility [Countable X] {C : Finset X → Finset X} : IsArrowChoice C ↔
    ∃ u : X → ℚ, ∀ A x, x ∈ C A ↔ x ∈ A ∧ ∀ y ∈ A, u y ≤ u x := by
  rw [isArrowChoice_iff]
  constructor
  · rintro ⟨R, htotal, htrans, hC⟩
    obtain ⟨u, hu⟩ := exists_utility htotal htrans
    exact ⟨u, fun A x => by simp only [hC, hu]⟩
  · rintro ⟨u, hu⟩
    exact ⟨fun x y => u x ≤ u y, fun x y => le_total _ _, fun x y z => le_trans, hu⟩

end

end GameTheoryLib
