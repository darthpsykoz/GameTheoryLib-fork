module

public import GameTheoryLib.Coalitional.MarketCopies
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A core with only one competitive payoff

Two players make money from one good. From the amount `y`, each player makes `y * (4 - y)`. The
first player owns two units, and the second player owns nothing. Alone, the first player makes `4`.
Together they make `6`, when each of them uses one unit.

So the core has many elements: the first player gets between `4` and `6`. But the market only
clears for the price `2`, and then the payoffs are `5` and `1`. The other elements of the core do
not come from prices in this market. By `CoalitionalGame.competitivePayoffs_directMarket`, they come
from prices in another market with the same game.

The other elements also disappear if there are enough copies of the two players
(`forall_mem_core_replicate_iff`).
-/

namespace GameTheoryLib.Examples.OnePrice

open Set

public section

/-- The first player owns two units of the only good. -/
@[expose]
def market : Market (Fin 2) Unit where
  endowment i _ := ![2, 0] i
  endowment_nonneg i _ := by fin_cases i <;> simp
  production _ y := y () * (4 - y ())
  continuousOn_production _ := by fun_prop
  concaveOn_production _ := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x () - y ()))]

theorem worth_zero : market.game.worth {0} = 4 := by
  refine (market.isGreatest_worth_game _).unique ⟨⟨_, Market.endowment_mem_allocations, ?_⟩, ?_⟩
  · norm_num [market]
  · rintro _ ⟨x, hx, rfl⟩
    have h := congrFun hx.2.2 ()
    simp only [Finset.sum_singleton, market, Matrix.cons_val_zero] at h ⊢
    norm_num [h]

theorem worth_one : market.game.worth {1} = 0 := by
  refine (market.isGreatest_worth_game _).unique ⟨⟨_, Market.endowment_mem_allocations, ?_⟩, ?_⟩
  · norm_num [market]
  · rintro _ ⟨x, hx, rfl⟩
    have h := congrFun hx.2.2 ()
    simp only [Finset.sum_singleton, market, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    norm_num [h]

/-- Together, the players make the most money if each of them uses one unit. -/
theorem worth_univ : market.game.worth Finset.univ = 6 := by
  refine (market.isGreatest_worth_game _).unique ⟨⟨fun _ _ => 1, ⟨fun _ _ => zero_le_one,
    fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩, ?_⟩, ?_⟩
  · ext
    norm_num [market, Fin.sum_univ_two]
  · norm_num [market, Fin.sum_univ_two]
  · rintro _ ⟨x, hx, rfl⟩
    have h := congrFun hx.2.2 ()
    simp only [market, Fin.sum_univ_two, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h ⊢
    nlinarith [sq_nonneg (x 0 () - x 1 ())]

/-- In the core, the first player gets at least `4`, and the second player at least nothing. -/
theorem mem_core_iff {z : Fin 2 → ℝ} :
    z ∈ market.game.core ↔ z 0 + z 1 = 6 ∧ 4 ≤ z 0 ∧ 0 ≤ z 1 := by
  rw [CoalitionalGame.mem_core, worth_univ, Fin.sum_univ_two]
  refine and_congr_right fun h => ⟨fun hS => ⟨?_, ?_⟩, fun ⟨h₀, h₁⟩ S => ?_⟩
  · simpa [worth_zero] using hS {0}
  · simpa [worth_one] using hS {1}
  · obtain rfl | rfl | rfl | rfl : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
      revert S
      decide
    · simp
    · simpa [worth_zero] using h₀
    · simpa [worth_one] using h₁
    · simp [worth_univ, h]

/-- **Only one element of the core comes from a price.** -/
theorem competitivePayoffs_eq : market.competitivePayoffs = {![5, 1]} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨fun _ => 2, fun _ _ => 1, ⟨⟨fun _ _ => zero_le_one,
      fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩, fun i y _ => ?_⟩, ?_⟩)
  · rintro _ ⟨p, x, h, rfl⟩
    have hsum := congrFun h.mem_allocations.2.2 ()
    have h₀ (i : Fin 2) (c : ℝ) (hc : 0 ≤ c) :
        c * (4 - c) - p () * c ≤ x i () * (4 - x i ()) - p () * x i () := by
      simpa [market, dotProduct] using h.production_sub_le i (fun _ => c) fun _ => hc
    simp only [market, Fin.sum_univ_two, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero] at hsum
    -- Compare with one unit for each player.
    have hx₁ : x 1 () = 2 - x 0 () := by linarith
    have hx₀ : x 0 () = 1 := by
      have h₁ := h₀ 0 1 zero_le_one
      have h₂ := h₀ 1 1 zero_le_one
      rw [hx₁] at h₂
      have h₃ : (x 0 () - 1) ^ 2 ≤ 0 := by nlinarith
      have h₄ := pow_eq_zero_iff (two_ne_zero) |>.1 (h₃.antisymm (sq_nonneg _))
      linarith
    have hp : p () = 2 := by
      have h₁ := h₀ 0 0 le_rfl
      rw [hx₀] at h₁
      have h₂ := h₀ 0 (2 - p () / 2) (by linarith)
      rw [hx₀] at h₂
      have h₃ : (p () - 2) ^ 2 ≤ 0 := by nlinarith
      have h₄ := pow_eq_zero_iff (two_ne_zero) |>.1 (h₃.antisymm (sq_nonneg _))
      linarith
    rw [mem_singleton_iff]
    ext i
    fin_cases i <;> norm_num [Market.payoff, market, dotProduct, hx₀, hx₁, hp]
  · ext
    norm_num [market, Fin.sum_univ_two]
  · simp only [market, dotProduct, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
    nlinarith [sq_nonneg (y () - 1)]
  · ext i
    fin_cases i <;> norm_num [Market.payoff, market, dotProduct]

/-- The first player could also get the whole gain from working together. This is in the core, but
no price gives it. -/
theorem core_not_subset_competitivePayoffs :
    ¬ market.game.core ⊆ market.competitivePayoffs := fun h => by
  have h₁ := h ((mem_core_iff (z := ![6, 0])).2 (by norm_num))
  rw [competitivePayoffs_eq, mem_singleton_iff] at h₁
  have h₂ := congrFun h₁ 0
  norm_num at h₂

/-- **Only one payoff vector survives.** With more and more copies of the two players, only the
payoffs `5` and `1` always stay in the core. -/
theorem forall_mem_core_replicate_iff {z : Fin 2 → ℝ} :
    (∀ r, (fun i : Fin 2 × Fin r => z i.1) ∈ (market.replicate r).game.core) ↔ z = ![5, 1] := by
  rw [Market.forall_mem_core_replicate_iff fun l => by norm_num [market, Fin.sum_univ_two],
    competitivePayoffs_eq, mem_singleton_iff]

end

end GameTheoryLib.Examples.OnePrice
