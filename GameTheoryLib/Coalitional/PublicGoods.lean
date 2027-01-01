module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Public goods and personal prices

All players use the same amount of a public good, for example clean air or a street lamp. A
coalition can use its private goods to produce public goods for its members. We look for *stable*
programs: no coalition can do better for all of its members with its own goods.

Market prices do not work here, since all players must accept the same amount. Lindahl's idea is to
have the same amount, but *personal prices*. Each player pays an own price for the public good. In a
Lindahl equilibrium, all players want the same amount at their own prices, and the producer gets the
sum of all personal prices.

Foley's theorem says that a Lindahl equilibrium is stable (`IsLindahl.isStable`). The reason is
that a coalition has to pay for the public good without the other players. In particular, no other
program is better for all players.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory* 2 (1994), ch. 33,
§2.1, after Foley (1970).
-/

namespace GameTheoryLib

public section

open Finset

/-- An economy with public goods. Bundles of private goods are vectors in `A`, and bundles of public
goods are vectors in `B`.

Reference: Kurz, *Game Theory and Public Economics* (1994), §2.1. -/
structure PublicEconomy (N A B : Type*) where
  /-- The bundles of private and public goods that a player can consume. -/
  consumption : N → Set (A × B)
  /-- The private goods that a player has at the beginning. -/
  endowment : N → A
  /-- The possible changes of the private goods, with the public goods that are produced. -/
  technology : Set (A × B)
  /-- The utility of private and public goods. -/
  utility : N → A → B → ℝ

namespace PublicEconomy

variable {N A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  (E : PublicEconomy N A B)

/-- The coalition `S` can give the private goods `x i` to its members, and produce the public goods
`y` for them, with its own private goods.

Reference: Kurz, *Game Theory and Public Economics* (1994), §2.1, conditions (i)–(iv). -/
@[expose] def IsProgram (S : Finset N) (x : N → A) (y : B) : Prop :=
  (∀ i ∈ S, (x i, y) ∈ E.consumption i) ∧
    (∑ i ∈ S, x i - ∑ i ∈ S, E.endowment i, y) ∈ E.technology

variable [Fintype N]

/-- **A stable program.** No coalition can do better for all of its members with its own goods. In
other words, the program is in the core.

Reference: Kurz, *Game Theory and Public Economics* (1994), §2.1. -/
@[expose] def IsStable (x : N → A) (y : B) : Prop :=
  E.IsProgram univ x y ∧ ∀ S : Finset N, S.Nonempty → ∀ x' y', E.IsProgram S x' y' →
    ∃ i ∈ S, E.utility i (x' i) y' ≤ E.utility i (x i) y

/-- **A Lindahl equilibrium.** The price of the private goods is `p`, and the player `i` pays the
personal price `q i` for the public goods. Nobody can make a profit with the technology. Each player
spends exactly the value of the own goods, and each better bundle costs more.

Reference: Kurz, *Game Theory and Public Economics* (1994), §2.1. There, the technology is a cone,
so the largest profit is zero. -/
structure IsLindahl (p : A →ₗ[ℝ] ℝ) (q : N → B →ₗ[ℝ] ℝ) (x : N → A) (y : B) : Prop where
  /-- The program is possible. -/
  isProgram : E.IsProgram univ x y
  /-- No production gives a profit. -/
  profit_le : ∀ z ∈ E.technology, p z.1 + ∑ i, q i z.2 ≤ 0
  /-- Each player spends the value of the own goods. -/
  budget : ∀ i, p (x i) + q i y = p (E.endowment i)
  /-- Each better bundle costs more. -/
  lt_of_better : ∀ i, ∀ z ∈ E.consumption i, E.utility i (x i) y < E.utility i z.1 z.2 →
    p (E.endowment i) < p z.1 + q i z.2

variable {E} {p : A →ₗ[ℝ] ℝ} {q : N → B →ₗ[ℝ] ℝ} {x : N → A} {y : B}

/-- The production in a Lindahl equilibrium gives no profit and no loss. -/
theorem IsLindahl.profit_eq (h : E.IsLindahl p q x y) :
    p (∑ i, x i - ∑ i, E.endowment i) + ∑ i, q i y = 0 := by
  have h₁ := sum_congr (rfl : univ = univ) fun i _ => h.budget i
  rw [sum_add_distrib] at h₁
  rw [map_sub, map_sum, map_sum]
  linarith

/-- If a player always wants more of a public good that can be produced, then its personal price is
not negative. -/
theorem IsLindahl.price_nonneg (h : E.IsLindahl p q x y) {i : N} {b : B}
    (hb : (x i, y + b) ∈ E.consumption i) (hb' : E.utility i (x i) y < E.utility i (x i) (y + b)) :
    0 ≤ q i b := by
  have h₁ := h.lt_of_better i _ hb hb'
  simp only [map_add] at h₁
  linarith [h.budget i]

/-- **Lindahl equilibria are stable.** Assume that no player has a negative personal price for
public goods that can be produced. Then no coalition can do better for all of its members.

Reference: Kurz, *Game Theory and Public Economics* (1994), Theorem 2.1D, after Foley (1970). -/
theorem IsLindahl.isStable (h : E.IsLindahl p q x y)
    (hq : ∀ i, ∀ z ∈ E.technology, 0 ≤ q i z.2) : E.IsStable x y := by
  refine ⟨h.isProgram, fun S hS x' y' h' => ?_⟩
  by_contra! hbetter
  have h₁ := sum_lt_sum_of_nonempty hS fun i hi =>
    h.lt_of_better i _ (h'.1 i hi) (hbetter i hi)
  have h₂ := h.profit_le _ h'.2
  have h₃ : ∑ i ∈ S, q i y' ≤ ∑ i, q i y' :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => hq i _ h'.2
  simp only [sum_add_distrib, map_sub, map_sum] at h₁ h₂
  linarith

/-- No other program is better for all players. Here the personal prices can be negative.

Reference: Kurz, *Game Theory and Public Economics* (1994), §2.1. -/
theorem IsLindahl.exists_utility_le [Nonempty N] (h : E.IsLindahl p q x y) {x' : N → A} {y' : B}
    (h' : E.IsProgram univ x' y') : ∃ i, E.utility i (x' i) y' ≤ E.utility i (x i) y := by
  by_contra! hbetter
  have h₁ := sum_lt_sum_of_nonempty univ_nonempty fun i hi =>
    h.lt_of_better i _ (h'.1 i hi) (hbetter i)
  have h₂ := h.profit_le _ h'.2
  simp only [sum_add_distrib, map_sub, map_sum] at h₁ h₂
  linarith

end PublicEconomy

end

end GameTheoryLib
