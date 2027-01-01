module

public import GameTheoryLib.Coalitional.Bargaining.Multiplication
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bargaining without measuring utility

The Nash solution does not depend on the unit and the zero of the utilities. Can a solution only
depend on how each player orders the outcomes? Then any increasing function can replace a utility
function.

For two players, this is impossible if both players must gain. This is a theorem of Shapley. Two
players share one unit. There are two increasing functions, one for each player, that change all
inner points but not the set of agreements. So the solution is not changed either, and it is not an
inner point.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

public section

variable {N : Type*}

/-- The solution only depends on the order of the outcomes for each player. If continuous and
strictly increasing functions `k i` change the utilities and give another bargaining game, then
they change the solution in the same way.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §4.2. The domain there also contains
games that are not convex. -/
@[expose] def IsOrdinallyInvariant (φ : BargainingGame N → N → ℝ) : Prop :=
  ∀ (G H : BargainingGame N) (k : N → ℝ → ℝ), G.IsComprehensive → H.IsComprehensive →
    (∀ i, Continuous (k i)) → (∀ i, StrictMono (k i)) →
      H.disagreement = (fun i => k i (G.disagreement i)) →
        H.alternatives = (fun x i => k i (x i)) '' G.alternatives → φ H = fun i => k i (φ G i)

/-- The square with the sign. -/
private noncomputable def square (x : ℝ) : ℝ := x * |x|

private theorem square_of_nonneg {x : ℝ} (hx : 0 ≤ x) : square x = x * x := by
  rw [square, abs_of_nonneg hx]

private theorem strictMono_square : StrictMono square := by
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · rw [square_of_nonneg hx, square_of_nonneg (hx.trans hxy.le)]
    exact mul_self_lt_mul_self hx hxy
  · rcases le_or_gt 0 y with hy | hy
    · rw [square_of_nonneg hy, square, abs_of_nonpos hx]
      rcases hx.lt_or_eq with hx | rfl
      · nlinarith [mul_self_nonneg y, mul_pos_of_neg_of_neg hx hx]
      · nlinarith [mul_pos hxy hxy]
    · rw [square, square, abs_of_nonpos hx, abs_of_neg hy]
      nlinarith

private theorem continuous_square : Continuous square := continuous_id.mul continuous_abs

/-- **The theorem of Shapley.** For two players, no solution gives both of them a gain and only
depends on how each player orders the outcomes.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 5. -/
theorem IsOrdinallyInvariant.exists_le_disagreement {φ : BargainingGame (Fin 2) → Fin 2 → ℝ}
    (h : IsOrdinallyInvariant φ) :
    ∃ G : BargainingGame (Fin 2), G.IsComprehensive ∧ ¬ (φ G ∈ G.alternatives ∧
      ∀ i, G.disagreement i < φ G i) := by
  refine ⟨shareOne (Fin 2), isNormalized_shareOne.2, ?_⟩
  rintro ⟨hmem, hpos⟩
  let k : Fin 2 → ℝ → ℝ := ![square, fun y => 1 - square (1 - y)]
  have hc (i : Fin 2) : Continuous (k i) := by
    fin_cases i
    · exact continuous_square
    · exact continuous_const.sub (continuous_square.comp (continuous_const.sub continuous_id))
  have hm (i : Fin 2) : StrictMono (k i) := by
    fin_cases i
    · exact strictMono_square
    · exact fun x y hxy => sub_lt_sub_left (strictMono_square (sub_lt_sub_left hxy 1)) 1
  have hk₀ (i : Fin 2) : k i 0 = 0 := by
    fin_cases i <;> simp [k, square]
  have hsum (x : Fin 2 → ℝ) : x ∈ (shareOne (Fin 2)).alternatives ↔ 0 ≤ x ∧ x 0 + x 1 ≤ 1 := by
    change 0 ≤ x ∧ ∑ i, x i ≤ 1 ↔ _
    rw [Fin.sum_univ_two]
  have himage : (shareOne (Fin 2)).alternatives =
      (fun x i => k i (x i)) '' (shareOne (Fin 2)).alternatives := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨hz₀, hz₁⟩ := (hsum z).1 hz
      have h₀ : 0 ≤ z 0 := hz₀ 0
      have h₁ : 0 ≤ z 1 := hz₀ 1
      have hs : √(z 0) ≤ √(1 - z 1) := Real.sqrt_le_sqrt (by linarith)
      have hs' : √(1 - z 1) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      refine ⟨![√(z 0), 1 - √(1 - z 1)], (hsum _).2 ⟨fun i => ?_, ?_⟩, funext fun i => ?_⟩
      · fin_cases i
        · exact Real.sqrt_nonneg _
        · exact sub_nonneg.2 hs'
      · change √(z 0) + (1 - √(1 - z 1)) ≤ 1
        linarith
      · fin_cases i
        · change square √(z 0) = z 0
          rw [square_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h₀]
        · change 1 - square (1 - (1 - √(1 - z 1))) = z 1
          rw [sub_sub_cancel, square_of_nonneg (Real.sqrt_nonneg _),
            Real.mul_self_sqrt (by linarith), sub_sub_cancel]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hx₀, hx₁⟩ := (hsum x).1 hx
      refine (hsum _).2 ⟨fun i => (hk₀ i).ge.trans ((hm i).monotone (hx₀ i)), ?_⟩
      have := strictMono_square.monotone (show x 0 ≤ 1 - x 1 by linarith)
      change square (x 0) + (1 - square (1 - x 1)) ≤ 1
      linarith
  have hfix := congrFun (h (shareOne (Fin 2)) (shareOne (Fin 2)) k isNormalized_shareOne.2
    isNormalized_shareOne.2 hc hm (funext fun i => (hk₀ i).symm) himage) 0
  have h₀ : 0 < φ (shareOne (Fin 2)) 0 := hpos 0
  have h₁ : 0 < φ (shareOne (Fin 2)) 1 := hpos 1
  have hle := ((hsum _).1 hmem).2
  change φ (shareOne (Fin 2)) 0 = square (φ (shareOne (Fin 2)) 0) at hfix
  rw [square_of_nonneg h₀.le] at hfix
  nlinarith

end

end BargainingGame

end GameTheoryLib
