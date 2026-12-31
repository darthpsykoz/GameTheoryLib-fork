module

public import GameTheoryLib.Coalitional.PriceGap
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three traders without market prices

Three traders each own one unit of each of two goods. A trader can use only one of the goods, but
it does not matter which one. So the utility of a bundle is the larger one of the two amounts, and
mixtures are bad.

There are no market prices (`not_isCompetitive`). For any prices, two units of the cheaper good are
not more expensive than the own goods. So each trader wants at least two units of one good. But two
of the traders then want the same good, and there are only three units of it.

But there is a stable allocation: two traders swap their goods, and the third trader keeps the own
goods (`isStable_swap`). With equal prices, the first two traders have no price gap, and the third
one has a gap of at most `1/2` (`sum_priceGap_le`). Anderson's theorem gives the bound `8`, for some
prices.

The example is our own.
-/

namespace GameTheoryLib.Examples.ThreeTraders

public section

open Finset PreferenceEconomy

/-- Each of the three traders owns one unit of each good, and can use only one good. -/
@[expose] def economy : PreferenceEconomy (Fin 3) (Fin 2) where
  endowment _ := 1
  endowment_nonneg _ := zero_le_one
  Prefers _ x y := max (y 0) (y 1) < max (x 0) (x 1)

/-- The first two traders swap their goods, and the third one does not trade. -/
@[expose] def swap : Fin 3 → Fin 2 → ℝ := ![![2, 0], ![0, 2], ![1, 1]]

/-- More of each good is better. -/
theorem isMonotone : economy.IsMonotone := fun _ =>
  ⟨fun _ _ _ h => max_lt_max (h 0) (h 1), fun _ _ _ _ _ h hyz =>
    lt_trans hyz (max_lt_max (h 0) (h 1))⟩

/-- **No market prices.** This economy has no competitive equilibrium. -/
theorem not_isCompetitive (p : Fin 2 → ℝ) (z : Fin 3 → Fin 2 → ℝ) :
    ¬economy.IsCompetitive p z := by
  intro h
  -- Each trader gets at least two units of one good.
  have htwo (i : Fin 3) : 2 ≤ z i 0 ∨ 2 ≤ z i 1 := by
    rw [← le_max_iff]
    by_contra! hlt
    rcases le_total (p 0) (p 1) with hp | hp
    · have h₁ := (h.2 i).2 ![2, 0] (by intro l; fin_cases l <;> simp) (by
        change max (z i 0) (z i 1) < max 2 0
        simpa using hlt)
      simp only [economy, dotProduct, Fin.sum_univ_two, Pi.one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h₁
      linarith
    · have h₁ := (h.2 i).2 ![0, 2] (by intro l; fin_cases l <;> simp) (by
        change max (z i 0) (z i 1) < max 0 2
        simpa using hlt)
      simp only [economy, dotProduct, Fin.sum_univ_two, Pi.one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h₁
      linarith
  have hsum (l : Fin 2) : z 0 l + z 1 l + z 2 l = 3 := by
    have := congrFun h.1.2.2 l
    simpa [economy, Fin.sum_univ_three] using this
  have hz (i : Fin 3) (l : Fin 2) : 0 ≤ z i l := h.1.1 i l
  have h₀ := hsum 0
  have h₁ := hsum 1
  rcases htwo 0 with a | a <;> rcases htwo 1 with b | b <;> rcases htwo 2 with c | c <;>
    linarith [hz 0 0, hz 0 1, hz 1 0, hz 1 1, hz 2 0, hz 2 1]

/-- If two traders swap their goods, then no coalition can do better. -/
theorem isStable_swap : economy.IsStable swap := by
  refine ⟨⟨fun i l => ?_, by simp, ?_⟩, fun S hS z' hz' => ?_⟩
  · fin_cases i <;> fin_cases l <;> simp [swap]
  · ext l
    fin_cases l <;> norm_num [swap, economy, Fin.sum_univ_three]
  · by_contra! hall
    have hsum (l : Fin 2) : ∑ i, (if i ∈ S then z' i l else 0) = ∑ i, if i ∈ S then 1 else 0 := by
      have := congrFun hz'.2.2 l
      simpa [economy] using this
    have h₀ := hsum 0
    have h₁ := hsum 1
    have hz (i : Fin 3) (l : Fin 2) : 0 ≤ z' i l := hz'.1 i l
    have a (h : (0 : Fin 3) ∈ S) : 2 < z' 0 0 ∨ 2 < z' 0 1 := by
      have : max 2 0 < max (z' 0 0) (z' 0 1) := hall 0 h
      simpa using this
    have b (h : (1 : Fin 3) ∈ S) : 2 < z' 1 0 ∨ 2 < z' 1 1 := by
      have : max 0 2 < max (z' 1 0) (z' 1 1) := hall 1 h
      simpa using this
    have c (h : (2 : Fin 3) ∈ S) : 1 < z' 2 0 ∨ 1 < z' 2 1 := by
      have : max 1 1 < max (z' 2 0) (z' 2 1) := hall 2 h
      simpa using this
    simp only [Fin.sum_univ_three] at h₀ h₁
    by_cases ha : (0 : Fin 3) ∈ S <;> by_cases hb : (1 : Fin 3) ∈ S <;>
      by_cases hc : (2 : Fin 3) ∈ S <;>
      simp only [ha, hb, hc, ite_true, ite_false, true_imp_iff, false_imp_iff] at a b c h₀ h₁
    · rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
        linarith [hz 0 0, hz 0 1, hz 1 0, hz 1 1, hz 2 0, hz 2 1]
    · rcases a with a | a <;> linarith [hz 1 0, hz 1 1]
    · rcases a with a | a <;> linarith [hz 2 0, hz 2 1]
    · rcases a with a | a <;> linarith
    · rcases b with b | b <;> linarith [hz 2 0, hz 2 1]
    · rcases b with b | b <;> linarith
    · rcases c with c | c <;> linarith
    · obtain ⟨i, hi⟩ := hS
      fin_cases i <;> contradiction

/-- With equal prices, the price gaps of the three traders are together at most `1/2`. -/
theorem sum_priceGap_le : ∑ i, economy.priceGap ![1 / 2, 1 / 2] swap i ≤ 1 / 2 := by
  have hp : (0 : Fin 2 → ℝ) ≤ ![1 / 2, 1 / 2] := by
    intro l
    fin_cases l <;> simp
  have hbudget (i : Fin 3) :
      ![1 / 2, 1 / 2] ⬝ᵥ swap i - ![1 / 2, 1 / 2] ⬝ᵥ economy.endowment i = 0 := by
    fin_cases i <;> norm_num [swap, economy, dotProduct, Fin.sum_univ_two]
  have hup (i : Fin 3) : economy.betterCost ![1 / 2, 1 / 2] swap i ≤ 0 :=
    (isMonotone.betterCost_le hp (isStable_swap.1.1 i)).trans (hbudget i).le
  have hlow (i : Fin 3) : max (swap i 0) (swap i 1) / 2 - 1 ≤
      economy.betterCost ![1 / 2, 1 / 2] swap i := by
    refine isMonotone.le_betterCost (isStable_swap.1.1 i) fun x hx hxz => ?_
    have h₁ : max (swap i 0) (swap i 1) < max (x 0) (x 1) := hxz
    have h₂ : max (x 0) (x 1) ≤ x 0 + x 1 :=
      max_le (le_add_of_nonneg_right (hx 1)) (le_add_of_nonneg_left (hx 0))
    simp only [economy, dotProduct, Fin.sum_univ_two, Pi.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hgap (i : Fin 3) : economy.priceGap ![1 / 2, 1 / 2] swap i ≤
      1 - max (swap i 0) (swap i 1) / 2 := by
    rw [priceGap, hbudget, abs_zero, zero_add, abs_of_nonpos (hup i)]
    linarith [hlow i]
  refine (sum_le_sum fun i _ => hgap i).trans ?_
  norm_num [swap, Fin.sum_univ_three]

end

end GameTheoryLib.Examples.ThreeTraders
