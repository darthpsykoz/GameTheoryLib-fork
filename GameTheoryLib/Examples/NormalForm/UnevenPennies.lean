module

public import GameTheoryLib.NormalForm.LogitEquilibrium

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Matching pennies with a higher prize

Each of two players shows heads (`true`) or tails (`false`). The row player wins `x` if both show
heads, and `1` if both show tails. The column player wins `1` if they show different sides.

In the Nash equilibrium, the row player shows heads with the probability one half, for each prize
`x > 0`. So a higher prize does not change this player's behavior. This is different at a logit
equilibrium: if `x > 1`, then the row player shows heads more often than tails, for each noise.
-/

namespace GameTheoryLib.Examples.UnevenPennies

@[expose] public section

open Convexity MathlibExtras StrategicGame

/-- The payoffs of the two players. -/
def pennies (x : ℝ) : TwoPlayerGame Bool Bool ℝ where
  payoff₁ a b := if a = b then (if a then x else 1) else 0
  payoff₂ a b := if a = b then 0 else 1

/-- The game in strategic form. -/
abbrev game (x : ℝ) : StrategicGame TwoPlayer ℝ := (pennies x).toStrategicGame

instance (x : ℝ) : ∀ i, Fintype ((game x).strategy i)
  | .row => inferInstanceAs (Fintype Bool)
  | .col => inferInstanceAs (Fintype Bool)

instance (x : ℝ) : ∀ i, Nonempty ((game x).strategy i)
  | .row => inferInstanceAs (Nonempty Bool)
  | .col => inferInstanceAs (Nonempty Bool)

variable {x : ℝ} {μ : (game x).mixedExtension.Profile}

/-- The probability that the row player shows the side `a`. -/
noncomputable def rowWeight (μ : (game x).mixedExtension.Profile) (a : Bool) : ℝ :=
  (μ .row : MixedStrategy Bool).weights a

/-- The probability that the column player shows the side `b`. -/
noncomputable def colWeight (μ : (game x).mixedExtension.Profile) (b : Bool) : ℝ :=
  (μ .col : MixedStrategy Bool).weights b

private theorem iConvexComb_bool (p : MixedStrategy Bool) (f : Bool → ℝ) :
    p.iConvexComb f = p.weights true * f true + p.weights false * f false := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]

private theorem weights_add (p : MixedStrategy Bool) : p.weights true + p.weights false = 1 := by
  rw [← p.total_of_fintype, Fintype.sum_bool]

private theorem payoff_row (μ : (game x).mixedExtension.Profile) (a : Bool) :
    (game x).expectedPayoff (deviate μ .row (.single a)) .row =
      colWeight μ a * if a then x else 1 := by
  refine ((pennies x).expectedPayoff_eq_iConvexComb _ .row).trans ?_
  change (StdSimplex.single a : MixedStrategy Bool).iConvexComb (fun a =>
    (μ .col : MixedStrategy Bool).iConvexComb fun b => (pennies x).payoff₁ a b) = _
  rw [iConvexComb_single]
  refine (iConvexComb_bool (μ .col) fun b => (pennies x).payoff₁ a b).trans ?_
  change colWeight μ true * _ + colWeight μ false * _ = _
  cases a <;> simp [pennies]

private theorem payoff_col (μ : (game x).mixedExtension.Profile) (b : Bool) :
    (game x).expectedPayoff (deviate μ .col (.single b)) .col = rowWeight μ (!b) := by
  refine ((pennies x).expectedPayoff_eq_iConvexComb _ .col).trans ?_
  change (μ .row : MixedStrategy Bool).iConvexComb (fun a =>
    (StdSimplex.single b : MixedStrategy Bool).iConvexComb fun b => (pennies x).payoff₂ a b) = _
  simp only [iConvexComb_single]
  refine (iConvexComb_bool (μ .row) fun a => (pennies x).payoff₂ a b).trans ?_
  change rowWeight μ true * _ + rowWeight μ false * _ = _
  cases b <;> simp [pennies]

private theorem row_add (μ : (game x).mixedExtension.Profile) :
    rowWeight μ true + rowWeight μ false = 1 :=
  weights_add (μ .row)

private theorem col_add (μ : (game x).mixedExtension.Profile) :
    colWeight μ true + colWeight μ false = 1 :=
  weights_add (μ .col)

/-- **The Nash equilibrium does not react to the prize.** The row player shows heads with the
probability one half. -/
theorem rowWeight_eq_half (hx : 0 < x) (h : (game x).mixedExtension.IsNashEquilibrium μ) :
    rowWeight μ true = 1 / 2 := by
  rw [isNashEquilibrium_mixedExtension_iff] at h
  have hrow (a b : Bool) (ha : rowWeight μ a ≠ 0) :
      colWeight μ b * (if b then x else 1) ≤ colWeight μ a * if a then x else 1 := by
    rw [← payoff_row, ← payoff_row]
    exact h .row a (Finsupp.mem_support_iff.2 ha) b
  have hcol (a b : Bool) (ha : colWeight μ a ≠ 0) : rowWeight μ (!b) ≤ rowWeight μ (!a) := by
    rw [← payoff_col, ← payoff_col]
    exact h .col a (Finsupp.mem_support_iff.2 ha) b
  have h₁ := row_add μ
  have h₂ := col_add μ
  rcases lt_trichotomy (rowWeight μ true) (1 / 2) with hlt | heq | hgt
  · -- The column player shows heads, so the row player does not show tails.
    have h₃ : colWeight μ false = 0 := by
      by_contra hne
      have := hcol false true hne
      simp only [Bool.not_true, Bool.not_false] at this
      linarith
    have h₄ : rowWeight μ false = 0 := by
      by_contra hne
      have := hrow false true hne
      rw [h₃, show colWeight μ true = 1 by linarith] at this
      norm_num at this
      linarith
    linarith
  · exact heq
  · have h₃ : colWeight μ true = 0 := by
      by_contra hne
      have := hcol true false hne
      simp only [Bool.not_true, Bool.not_false] at this
      linarith
    have h₄ : rowWeight μ true = 0 := by
      by_contra hne
      have := hrow true false hne
      rw [h₃, show colWeight μ false = 1 by linarith] at this
      norm_num at this
    linarith

/-- **The logit equilibrium reacts to the prize.** If heads has a higher prize than tails, then the
row player shows heads more often than tails. The column player shows heads less often. -/
theorem half_lt_rowWeight (hx : 1 < x) {η : TwoPlayer → ℝ} (hη : ∀ i, 0 < η i)
    (h : (game x).IsLogitEquilibrium η μ) :
    1 / 2 < rowWeight μ true ∧ colWeight μ true < 1 / 2 := by
  have hrow (a b : Bool) : rowWeight μ a < rowWeight μ b ↔
      colWeight μ a * (if a then x else 1) < colWeight μ b * if b then x else 1 :=
    (h.weights_lt_iff (hη .row)).trans
      (iff_of_eq (congrArg₂ (· < ·) (payoff_row μ a) (payoff_row μ b)))
  have hcol (a b : Bool) : colWeight μ a < colWeight μ b ↔ rowWeight μ (!a) < rowWeight μ (!b) :=
    (h.weights_lt_iff (hη .col)).trans
      (iff_of_eq (congrArg₂ (· < ·) (payoff_col μ a) (payoff_col μ b)))
  have h₁ := row_add μ
  have h₂ := col_add μ
  have h₃ : rowWeight μ false < rowWeight μ true := by
    by_contra! hle
    have h₄ : colWeight μ false ≤ colWeight μ true := by
      rw [← not_lt, hcol]
      simpa using hle
    refine hle.not_gt ((hrow false true).2 ?_)
    norm_num
    nlinarith
  have h₅ := (hcol true false).2 (by simpa using h₃)
  constructor <;> linarith

end

end GameTheoryLib.Examples.UnevenPennies
