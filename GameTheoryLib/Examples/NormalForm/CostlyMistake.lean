module

public import GameTheoryLib.NormalForm.Proper

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A costly mistake

Two players get one unit each if both agree to a deal, and nothing if one of them refuses. Without
other actions, both agree in every perfect equilibrium. Now let there be a third action, which hurts
both players. Nobody would choose it. But if both players fear this mistake more than they hope that
the other one agrees, then it is best to refuse. So to refuse becomes a perfect equilibrium.

This equilibrium is not proper. The third action is worse than to agree, so it is a much less likely
mistake. Then it is better to agree.
-/

namespace GameTheoryLib.Examples.CostlyMistake

open Convexity Filter MathlibExtras StrategicGame
open scoped Topology

public section

/-- The payoff for both players. The actions are to agree, to refuse, and to do harm. -/
@[expose]
def table : Fin 3 → Fin 3 → ℝ := ![![1, 0, -9], ![0, 0, -7], ![-9, -7, -7]]

/-- Both players receive the payoff in the table.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., 1999), game (3.33), which
is due to Myerson. The costs there are one minus the payoffs here. -/
abbrev game : StrategicGame (Fin 2) ℝ where
  strategy _ := Fin 3
  payoff σ _ := table (σ 0) (σ 1)

private theorem table_comm (a b : Fin 3) : table a b = table b a := by
  fin_cases a <;> fin_cases b <;> simp [table]

/-- The payoff of an action against the mixed action of the other player. -/
private theorem expectedPayoff_eq (μ : game.mixedExtension.Profile) (i : Fin 2) (a : Fin 3) :
    game.expectedPayoff (deviate μ i (.single a)) i =
      (μ (1 - i)).weights 0 * table a 0 + (μ (1 - i)).weights 1 * table a 1 +
        (μ (1 - i)).weights 2 * table a 2 := by
  have h := iConvexComb_independentProduct_mul μ (1 - i) (fun b : Fin 3 => table a b)
    (fun _ => 1) fun σ x => rfl
  simp only [mul_one, iConvexComb_const] at h
  rw [← game.iConvexComb_independentProduct_deviate]
  refine (iConvexComb_congr fun σ _ => ?_).trans (h.trans ?_)
  · fin_cases i
    · rfl
    · exact table_comm _ _
  · rw [iConvexComb_eq_univ_sum, Fin.sum_univ_three]

/-- To refuse is a perfect equilibrium.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., 1999), §3.5.5, on game
(3.33). -/
theorem isPerfectEquilibrium_refuse : game.IsPerfectEquilibrium fun _ => .single 1 := by
  have (i : Fin 2) : Finite (game.strategy i) := inferInstanceAs (Finite (Fin 3))
  let η (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) * (1 / 3)
  have hη (k : ℕ) : 0 < η k := by positivity
  have hη' (k : ℕ) : η k ≤ 1 / 3 := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    simp only [η]
    linarith
  have hlim : Tendsto η atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 / 3)
    rwa [zero_mul] at this
  -- Both mistakes have the same small probability.
  let p (k : ℕ) : MixedStrategy (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm ![η k, 1 - 2 * η k, η k]
      nonneg := fun a => by
        have := hη k
        have := hη' k
        fin_cases a <;> simp <;> linarith
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp [Fin.sum_univ_three]
        ring }
  have hp (k : ℕ) (a : Fin 3) : (p k).weights a = ![η k, 1 - 2 * η k, η k] a := rfl
  refine isPerfectEquilibrium_iff.2 ⟨fun k _ => p k, fun k i a => ?_, fun i a => ?_,
    fun k i => ?_⟩
  · have := hη k
    have := hη' k
    change Fin 3 at a
    rw [hp]
    fin_cases a <;> simp <;> linarith
  · change Fin 3 at a
    simp only [hp]
    fin_cases a
    · simpa using hlim
    · simpa using (hlim.const_mul 2).const_sub 1
    · simpa using hlim
  · refine (game.isBestResponse_mixedExtension_iff _ i _).2 fun a ha b => ?_
    obtain rfl : a = (1 : Fin 3) := by
      rwa [StdSimplex.support_weights_eq_singleton.2 rfl, Finset.mem_singleton] at ha
    rw [expectedPayoff_eq, expectedPayoff_eq]
    simp only [hp]
    have := hη k
    have := hη' k
    change Fin 3 at b
    fin_cases b <;> simp [table] <;> linarith

/-- The only proper equilibrium is that both agree.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., 1999), Remark 3.16. -/
theorem isProperEquilibrium_iff_eq {μ : game.mixedExtension.Profile} :
    game.IsProperEquilibrium μ ↔ μ = fun _ => .single 0 := by
  have (i : Fin 2) : Finite (game.strategy i) := inferInstanceAs (Finite (Fin 3))
  have (i : Fin 2) : Nonempty (game.strategy i) := inferInstanceAs (Nonempty (Fin 3))
  have huniq {μ : game.mixedExtension.Profile} (h : game.IsProperEquilibrium μ) :
      μ = fun _ => .single 0 := by
    obtain ⟨ε, ν, hε, hε₀, hν, hlim⟩ := h
    have key : ∀ᶠ k in atTop, ∀ i, (ν k i).weights (1 : Fin 3) ≤ ε k ∧
        (ν k i).weights (2 : Fin 3) ≤ ε k := by
      filter_upwards [hε₀.eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num)] with k hk i
      have hone (i : Fin 2) : (ν k i).weights (0 : Fin 3) + (ν k i).weights (1 : Fin 3) +
          (ν k i).weights (2 : Fin 3) = 1 := by
        have := (ν k i : MixedStrategy (Fin 3)).total_of_fintype
        rwa [Fin.sum_univ_three] at this
      have hle {i : Fin 2} {a b : Fin 3} (h : (ν k i).weights a ≤ ε k * (ν k i).weights b) :
          (ν k i).weights a ≤ ε k := by
        have h₀ := (hν k).1 i (0 : Fin 3)
        have h₁ := (hν k).1 i (1 : Fin 3)
        have h₂ := (hν k).1 i (2 : Fin 3)
        refine h.trans (mul_le_of_le_one_right (hε k).le ?_)
        have := hone i
        fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
      -- To refuse is always better than to do harm.
      have hharm' (i : Fin 2) :
          (ν k i).weights (2 : Fin 3) ≤ ε k * (ν k i).weights (1 : Fin 3) := by
        refine (hν k).2 i (2 : Fin 3) (1 : Fin 3) ?_
        rw [expectedPayoff_eq, expectedPayoff_eq]
        have h₀ := (hν k).1 (1 - i) (0 : Fin 3)
        have h₁ := (hν k).1 (1 - i) (1 : Fin 3)
        simp [table]
        linarith
      -- Harm is unlikely, so to agree is also better than to do harm.
      have hharm (i : Fin 2) :
          (ν k i).weights (2 : Fin 3) ≤ ε k * (ν k i).weights (0 : Fin 3) := by
        have h₀ := (hν k).1 (1 - i) (0 : Fin 3)
        have h₁ := (hν k).1 (1 - i) (1 : Fin 3)
        have h₂ := hharm' (1 - i)
        have h₃ := mul_lt_mul_of_pos_right hk h₁
        refine (hν k).2 i (2 : Fin 3) (0 : Fin 3) ?_
        rw [expectedPayoff_eq, expectedPayoff_eq]
        simp [table]
        linarith
      refine ⟨hle ((hν k).2 i (1 : Fin 3) (0 : Fin 3) ?_), hle (hharm i)⟩
      rw [expectedPayoff_eq, expectedPayoff_eq]
      have h₀ := (hν k).1 (1 - i) (0 : Fin 3)
      have h₁ := hharm (1 - i)
      have h₂ := mul_lt_mul_of_pos_right hk h₀
      simp [table]
      linarith
    funext i
    have hzero {a : Fin 3} (ha : ∀ᶠ k in atTop, (ν k i).weights a ≤ ε k) :
        (μ i).weights a = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto (hlim i a) hε₀ ha) ((μ i).weights_nonneg a)
    have h₁ := hzero (key.mono fun k h => (h i).1)
    have h₂ := hzero (key.mono fun k h => (h i).2)
    have h₀ := (μ i : MixedStrategy (Fin 3)).total_of_fintype
    rw [Fin.sum_univ_three, h₁, h₂, add_zero, add_zero] at h₀
    refine StdSimplex.ext (Finsupp.ext fun b => ?_)
    change Fin 3 at b
    fin_cases b
    · simpa using h₀
    · simpa using h₁
    · simpa using h₂
  refine ⟨huniq, ?_⟩
  rintro rfl
  obtain ⟨ν, hν⟩ := game.exists_isProperEquilibrium
  exact huniq hν ▸ hν

end

end GameTheoryLib.Examples.CostlyMistake
