module

public import GameTheoryLib.Coalitional.LindahlPrices
public import GameTheoryLib.NormalForm.VoluntaryGifts
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lamps for a dark street

There are `n` houses in a dark street. Lamps for the amount `y` have the benefit `2 √y` for each
house.

* It is best to spend `n ^ 2` (`isMaxOn_square`).
* If each house pays the personal price `1 / n` for each unit, then all houses want this amount.
  Each house pays `n`. This is a Lindahl equilibrium, and no group of houses can do better
  (`isLindahl_lamps`, `isStable_lamps`).
* If each house gives what it likes, then the equilibria are exactly the gifts with the total `1`
  (`isNashEquilibrium_gifts_iff`). In a long street, this is much too little.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory* 2 (1994), ch. 33,
§2, for the model. The numbers are our own.
-/

namespace GameTheoryLib.Examples.StreetLamps

public section

open Finset
open scoped NNReal

private theorem two_mul_sqrt_sub_le {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    2 * √y - y / a ≤ a := by
  have h := Real.sq_sqrt hy
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ha]
  nlinarith [sq_nonneg (√y - a)]

variable {n : ℕ}

/-- The houses have the money `m`, and lamps cost their price. -/
@[expose] noncomputable def street (m : Fin n → ℝ) : PublicEconomy (Fin n) ℝ ℝ :=
  PublicEconomy.withMoney m (Set.Ici 0) (fun _ y => 2 * √y) (ContinuousLinearMap.id ℝ ℝ)

/-- It is best for the whole street to spend `n ^ 2`. -/
theorem isMaxOn_square (n : ℕ) :
    IsMaxOn (fun y => ∑ _i : Fin n, 2 * √y - y) (Set.Ici 0) ((n : ℝ) ^ 2) := by
  refine isMaxOn_iff.2 fun y hy => ?_
  have h := Real.sq_sqrt (Set.mem_Ici.1 hy)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_sq (Nat.cast_nonneg n)]
  nlinarith [sq_nonneg (√y - n)]

/-- The personal price `1 / n` for each unit. -/
@[expose] noncomputable def price (n : ℕ) : ℝ →L[ℝ] ℝ := (n : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ

private theorem isLindahl_aux (hn : 0 < n) (m : Fin n → ℝ) :
    (street m).IsLindahl LinearMap.id (fun _ => (price n : ℝ →ₗ[ℝ] ℝ)) (fun i => m i - n)
      ((n : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp (y : ℝ) : price n y = y / n := by simp [price, div_eq_inv_mul]
  have hpay : price n ((n : ℝ) ^ 2) = n := by
    rw [hp]
    field_simp
  have h := PublicEconomy.isLindahl_withMoney (m := m) (C := Set.Ici (0 : ℝ))
    (b := fun _ y => 2 * √y) (c := ContinuousLinearMap.id ℝ ℝ) (q := fun _ => price n)
    (y := (n : ℝ) ^ 2) (sq_nonneg _) (by
      ext
      simp [price, hn'.ne']) fun i => isMaxOn_iff.2 fun y hy => by
        rw [hpay, hp, Real.sqrt_sq hn'.le]
        linarith [two_mul_sqrt_sub_le hn' (Set.mem_Ici.1 hy)]
  rwa [hpay] at h

/-- With the personal price `1 / n`, all houses want the best amount, and each house pays `n`. -/
theorem isLindahl_lamps (hn : 0 < n) (m : Fin n → ℝ) :
    (street m).IsLindahl LinearMap.id (fun _ => (price n : ℝ →ₗ[ℝ] ℝ)) (fun i => m i - n)
      ((n : ℝ) ^ 2) :=
  isLindahl_aux hn m

/-- No group of houses can do better with its own money. -/
theorem isStable_lamps (hn : 0 < n) (m : Fin n → ℝ) :
    (street m).IsStable (fun i => m i - n) ((n : ℝ) ^ 2) := by
  refine (isLindahl_lamps hn m).isStable fun i z hz => ?_
  have h : 0 ≤ z.2 := hz.1
  simp only [price, ContinuousLinearMap.coe_coe, _root_.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  positivity

/-- Without personal prices, the gifts of all houses together are an equilibrium if and only if
their total is `1`. -/
theorem isNashEquilibrium_gifts_iff (hn : 0 < n) {z : Fin n → ℝ≥0} :
    (giftGame fun (_ : Fin n) y => 2 * √y).IsNashEquilibrium z ↔ ∑ i, (z i : ℝ) = 1 := by
  have hdev (i : Fin n) (g : ℝ≥0) :
      ∑ j, ((Function.update z i g : Fin n → ℝ≥0) j : ℝ) = ∑ j, (z j : ℝ) - z i + g := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => (z j : ℝ)) (mem_univ i),
      Function.update_self, sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj)]]
    ring
  have hiff : (giftGame fun (_ : Fin n) y => 2 * √y).IsNashEquilibrium z ↔ ∀ i, ∀ g : ℝ≥0,
      2 * √(∑ j, (z j : ℝ) - z i + g) - g ≤ 2 * √(∑ j, (z j : ℝ)) - z i := by
    have key (i : Fin n) (g : ℝ≥0) :
        2 * √(∑ j, ((Function.update z i g : Fin n → ℝ≥0) j : ℝ)) -
          ((Function.update z i g : Fin n → ℝ≥0) i : ℝ) ≤ 2 * √(∑ j, (z j : ℝ)) - z i ↔
        2 * √(∑ j, (z j : ℝ) - z i + g) - g ≤ 2 * √(∑ j, (z j : ℝ)) - z i := by
      rw [hdev, Function.update_self]
    exact ⟨fun h i g => (key i g).1 (h i g), fun h i g => (key i g).2 (h i g)⟩
  rw [hiff]
  set T := ∑ j, (z j : ℝ) with hT
  have hT₀ : 0 ≤ T := sum_nonneg fun j _ => (z j).2
  have hle (i : Fin n) : (z i : ℝ) ≤ T :=
    single_le_sum (f := fun j => (z j : ℝ)) (fun j _ => (z j).2) (mem_univ i)
  constructor
  · intro h
    have hs := Real.sq_sqrt hT₀
    have hs₀ := Real.sqrt_nonneg T
    rcases lt_trichotomy T 1 with hlt | heq | hgt
    · -- Any house wants to give the rest.
      let i : Fin n := ⟨0, hn⟩
      obtain ⟨g, hg⟩ : ∃ g : ℝ≥0, (g : ℝ) = z i + (1 - T) :=
        ⟨⟨z i + (1 - T), add_nonneg (z i).2 (sub_nonneg.2 hlt.le)⟩, rfl⟩
      have h₁ := h i g
      rw [hg, show T - z i + (z i + (1 - T)) = 1 by ring, Real.sqrt_one] at h₁
      have h₂ : (√T - 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have h₃ : √T = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)
      rw [← hs, h₃, one_pow]
    · exact heq
    · -- A house that gives something wants to give less.
      obtain ⟨i, hi⟩ : ∃ i, 0 < z i := by
        by_contra! h₀
        have : T = 0 := sum_eq_zero fun i _ => by simp [le_antisymm (h₀ i) zero_le]
        linarith
      have hi' : (0 : ℝ) < z i := hi
      set δ : ℝ := min (z i) (T - 1)
      have hδ₀ : 0 < δ := lt_min hi' (sub_pos.2 hgt)
      have hδi : δ ≤ z i := min_le_left _ _
      have hδT : δ ≤ T - 1 := min_le_right _ _
      obtain ⟨g, hg⟩ : ∃ g : ℝ≥0, (g : ℝ) = z i - δ := ⟨⟨z i - δ, sub_nonneg.2 hδi⟩, rfl⟩
      have h₁ := h i g
      rw [hg, show T - z i + (z i - δ) = T - δ by ring] at h₁
      have h₂ := Real.sq_sqrt (show 0 ≤ T - δ by linarith)
      have h₃ : 1 ≤ √(T - δ) := Real.one_le_sqrt.2 (by linarith)
      have h₄ : √(T - δ) < √T := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      have h₅ : (√T - √(T - δ)) * 2 < (√T - √(T - δ)) * (√T + √(T - δ)) :=
        mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 h₄)
      linarith
  · intro h i g
    rw [h, Real.sqrt_one]
    have h₁ : 0 ≤ 1 - (z i : ℝ) + g := by linarith [hle i, g.2, NNReal.val_eq_coe g]
    have h₂ := two_mul_sqrt_sub_le one_pos h₁
    linarith

end

end GameTheoryLib.Examples.StreetLamps
