module

public import GameTheoryLib.Repeated.Learning.FictitiousPlay.LimitPoints
public import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Switching

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shapley's game: fictitious play without a limit

Each player has three actions. In six of the nine pairs of actions, one player gets two and the
other one gets one. In the other three pairs, both get nothing. The only equilibrium uses all
actions with the same probability, and each player gets one on average.

Suppose that the first pair of a fictitious play is not one of the three bad pairs. Then the players
never use a bad pair (`not_isBad`). So both together get three in each round. The best payoffs
against the beliefs are at least three in total (`three_le_payoff_add_payoff`), but at the
equilibrium they are only two. So the beliefs do not converge (`not_tendsto_beliefs`).

But the start matters. There is a fictitious play that uses only the bad pairs, and its beliefs
converge to the equilibrium (`tendsto_beliefs_badPlay`).

Reference: Raghavan, *Non-zero-sum two-person games*, Handbook of Game Theory with Economic
Applications, Volume 3 (2002), Section 12, for the game of Shapley (1964) and the first claim. The
argument there uses the lengths of the runs. The proof here is different.
-/

namespace GameTheoryLib.Examples.ShapleyCycle

@[expose] public section

open Convexity Filter Finset MathlibExtras StrategicGame TwoPlayer
open scoped Topology

/-- The payoffs of the row player. -/
def rowPayoff : Fin 3 → Fin 3 → ℝ := ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]

/-- The payoffs of the column player. -/
def colPayoff : Fin 3 → Fin 3 → ℝ := ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1]]

/-- The game of Shapley.

Reference: Raghavan, *Non-zero-sum two-person games*, Handbook of Game Theory with Economic
Applications, Volume 3 (2002), Section 12. -/
def game : TwoPlayerGame (Fin 3) (Fin 3) ℝ := ⟨rowPayoff, colPayoff⟩

/-- A pair is *bad* if both players get nothing. Then the column is the one after the row. -/
def IsBad (a b : Fin 3) : Prop := b = a + 1

/-- In a bad pair, the players get nothing. In all other pairs, they get three together. -/
theorem rowPayoff_add_colPayoff (a b : Fin 3) :
    IsBad a b ∧ rowPayoff a b = 0 ∧ colPayoff a b = 0 ∨
      ¬ IsBad a b ∧ rowPayoff a b + colPayoff a b = 3 := by
  fin_cases a <;> fin_cases b <;> simp [IsBad, rowPayoff, colPayoff] <;> norm_num

/-! ### The equilibrium -/

private theorem average_eq (p : StdSimplex ℝ (Fin 3)) (f : Fin 3 → ℝ) :
    p.iConvexComb f = p.weights 0 * f 0 + p.weights 1 * f 1 + p.weights 2 * f 2 :=
  (iConvexComb_eq_univ_sum _ _).trans (Fin.sum_univ_three _)

/-- Both players use all actions with the same probability. -/
noncomputable def center : game.toStrategicGame.mixedExtension.Profile :=
  fun i => TwoPlayer.rec (motive := fun i => StdSimplex ℝ (game.toStrategicGame.strategy i))
    (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)) (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)) i

private theorem barycenter_weights (c : Fin 3) :
    (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights c = 1 / 3 := by
  rw [StdSimplex.weights_barycenter_apply]
  norm_num

private theorem row_center (a : Fin 3) : game.toStrategicGame.expectedPayoff
    (deviate (G := game.toStrategicGame.mixedExtension) center .row (.single a)) .row = 1 := by
  refine (game.expectedPayoff_deviate_row center a).trans ((average_eq _ _).trans ?_)
  change (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights 0 * rowPayoff a 0 +
    (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights 1 * rowPayoff a 1 +
      (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights 2 * rowPayoff a 2 = 1
  simp only [barycenter_weights]
  fin_cases a <;> simp [rowPayoff] <;> norm_num

private theorem col_center (b : Fin 3) : game.toStrategicGame.expectedPayoff
    (deviate (G := game.toStrategicGame.mixedExtension) center .col (.single b)) .col = 1 := by
  refine (game.expectedPayoff_deviate_col center b).trans ((average_eq _ _).trans ?_)
  change (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights 0 * colPayoff 0 b +
    (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights 1 * colPayoff 1 b +
      (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights 2 * colPayoff 2 b = 1
  simp only [barycenter_weights]
  fin_cases b <;> simp [colPayoff] <;> norm_num

/-- The center is an equilibrium. -/
theorem isNashEquilibrium_center :
    game.toStrategicGame.mixedExtension.IsNashEquilibrium center :=
  isNashEquilibrium_mixedExtension_of_const_pure fun i a b => by
    cases i
    · exact (row_center a).trans (row_center b).symm
    · exact (col_center a).trans (col_center b).symm

/-- The center is the only equilibrium. -/
theorem eq_center {z : game.toStrategicGame.mixedExtension.Profile}
    (hz : game.toStrategicGame.mixedExtension.IsNashEquilibrium z) : z = center := by
  rw [isNashEquilibrium_mixedExtension_iff] at hz
  let x : StdSimplex ℝ (Fin 3) := z .row
  let y : StdSimplex ℝ (Fin 3) := z .col
  have hrow (a b : Fin 3) (ha : x.weights a ≠ 0) :
      y.iConvexComb (rowPayoff b) ≤ y.iConvexComb (rowPayoff a) :=
    (game.expectedPayoff_deviate_row z b).symm.trans_le
      ((hz .row a (Finsupp.mem_support_iff.2 ha) b).trans_eq (game.expectedPayoff_deviate_row z a))
  have hcol (a b : Fin 3) (ha : y.weights a ≠ 0) :
      x.iConvexComb (fun c => colPayoff c b) ≤ x.iConvexComb fun c => colPayoff c a :=
    (game.expectedPayoff_deviate_col z b).symm.trans_le
      ((hz .col a (Finsupp.mem_support_iff.2 ha) b).trans_eq (game.expectedPayoff_deviate_col z a))
  simp only [average_eq] at hrow hcol
  have hx := (Fin.sum_univ_three _).symm.trans (StdSimplex.total_of_fintype (X := Fin 3) x)
  have hy := (Fin.sum_univ_three _).symm.trans (StdSimplex.total_of_fintype (X := Fin 3) y)
  have hx₀ := fun a => x.weights_nonneg a
  have hy₀ := fun a => y.weights_nonneg a
  have key : (x.weights 0 = 1 / 3 ∧ x.weights 1 = 1 / 3 ∧ x.weights 2 = 1 / 3) ∧
      y.weights 0 = 1 / 3 ∧ y.weights 1 = 1 / 3 ∧ y.weights 2 = 1 / 3 := by
    have r₀₁ := hrow 0 1
    have r₀₂ := hrow 0 2
    have r₁₀ := hrow 1 0
    have r₁₂ := hrow 1 2
    have r₂₀ := hrow 2 0
    have r₂₁ := hrow 2 1
    have c₀₁ := hcol 0 1
    have c₀₂ := hcol 0 2
    have c₁₀ := hcol 1 0
    have c₁₂ := hcol 1 2
    have c₂₀ := hcol 2 0
    have c₂₁ := hcol 2 1
    clear hrow hcol
    have x₀ := hx₀ 0
    have x₁ := hx₀ 1
    have x₂ := hx₀ 2
    have y₀ := hy₀ 0
    have y₁ := hy₀ 1
    have y₂ := hy₀ 2
    clear hx₀ hy₀
    generalize x.weights 0 = p₀ at *
    generalize x.weights 1 = p₁ at *
    generalize x.weights 2 = p₂ at *
    generalize y.weights 0 = q₀ at *
    generalize y.weights 1 = q₁ at *
    generalize y.weights 2 = q₂ at *
    simp only [rowPayoff, colPayoff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at *
    by_cases h₀ : p₀ = 0 <;> by_cases h₁ : p₁ = 0 <;> by_cases h₂ : p₂ = 0 <;>
      by_cases k₀ : q₀ = 0 <;> by_cases k₁ : q₁ = 0 <;> by_cases k₂ : q₂ = 0 <;>
      simp only [h₀, h₁, h₂, k₀, k₁, k₂, ne_eq, not_true_eq_false, not_false_eq_true,
        IsEmpty.forall_iff, forall_true_left] at * <;>
      first
        | (exfalso; linarith)
        | (refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith)
  have hweights (p : StdSimplex ℝ (Fin 3)) (h₀ : p.weights 0 = 1 / 3) (h₁ : p.weights 1 = 1 / 3)
      (h₂ : p.weights 2 = 1 / 3) : p = StdSimplex.barycenter := by
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun c => ?_)
    rw [barycenter_weights]
    fin_cases c <;> assumption
  funext i
  cases i
  · exact hweights x key.1.1 key.1.2.1 key.1.2.2
  · exact hweights y key.2.1 key.2.2.1 key.2.2.2

/-! ### Plays that start well -/

/-- The bad pairs are those where the column follows the row. If the last pair is good, then the
next one is also good. The numbers `V` and `U` are the total payoffs before the last round. -/
private theorem step {V U : Fin 3 → ℝ} {a b a' b' : Fin 3} (hV : ∀ i, V i ≤ V a)
    (hU : ∀ j, U j ≤ U b) (hV' : ∀ i, V i + rowPayoff i b ≤ V a' + rowPayoff a' b)
    (hU' : ∀ j, U j + colPayoff a j ≤ U b' + colPayoff a b') (h : ¬ IsBad a b) : ¬ IsBad a' b' := by
  intro hb
  obtain rfl : b' = a' + 1 := hb
  have v₀ := hV 0
  have v₁ := hV 1
  have v₂ := hV 2
  have u₀ := hU 0
  have u₁ := hU 1
  have u₂ := hU 2
  have v₃ := hV' a
  have u₃ := hU' b
  fin_cases a <;> fin_cases b <;> try exact h rfl
  all_goals
    fin_cases a' <;> simp [rowPayoff, colPayoff] at * <;> linarith

variable {s : ℕ → game.toStrategicGame.Profile}

private theorem best (hs : game.toStrategicGame.IsFictitiousPlay s) (t : ℕ) :
    (∀ a : Fin 3, ∑ k ∈ range t, rowPayoff a (s k .col) ≤
        ∑ k ∈ range t, rowPayoff (s t .row) (s k .col)) ∧
      ∀ b : Fin 3, ∑ k ∈ range t, colPayoff (s k .row) b ≤
        ∑ k ∈ range t, colPayoff (s k .row) (s t .col) := by
  cases t with
  | zero => simp
  | succ t => exact game.isFictitiousPlay_iff_sum_le.1 hs t

/-- **No bad pairs.** If the first pair of a fictitious play gives a positive payoff, then so do all
pairs. -/
theorem not_isBad (hs : game.toStrategicGame.IsFictitiousPlay s)
    (h₀ : ¬ IsBad (s 0 .row) (s 0 .col)) (t : ℕ) :
    ¬ IsBad (s t .row) (s t .col) := by
  induction t with
  | zero => exact h₀
  | succ t ih =>
    have h := best hs (t + 1)
    simp only [sum_range_succ] at h
    exact step (best hs t).1 (best hs t).2 h.1 h.2 ih

private theorem three_mul_le (hs : game.toStrategicGame.IsFictitiousPlay s)
    (h₀ : ¬ IsBad (s 0 .row) (s 0 .col)) (t : ℕ) :
    3 * (t : ℝ) ≤ ∑ k ∈ range t, rowPayoff (s t .row) (s k .col) +
      ∑ k ∈ range t, colPayoff (s k .row) (s t .col) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₁ := (best hs (t + 1)).1 (s t .row)
    have h₂ := (best hs (t + 1)).2 (s t .col)
    have h₃ := ((rowPayoff_add_colPayoff _ _).resolve_left fun h => not_isBad hs h₀ t h.1).2
    rw [sum_range_succ] at h₁ h₂
    push_cast
    linarith

/-- If the first pair is good, then the best payoffs against the beliefs are always at least three
in total. At the equilibrium, they are only two. -/
theorem three_le_payoff_add_payoff (hs : game.toStrategicGame.IsFictitiousPlay s)
    (h₀ : ¬ IsBad (s 0 .row) (s 0 .col)) (t : ℕ) : ∃ a b : Fin 3,
    3 ≤ game.toStrategicGame.expectedPayoff (deviate (G := game.toStrategicGame.mixedExtension)
        (game.toStrategicGame.beliefs s t) .row (.single a)) .row +
      game.toStrategicGame.expectedPayoff (deviate (G := game.toStrategicGame.mixedExtension)
        (game.toStrategicGame.beliefs s t) .col (.single b)) .col := by
  refine ⟨s (t + 1) .row, s (t + 1) .col, ?_⟩
  have h := three_mul_le hs h₀ (t + 1)
  have h₁ := game.expectedPayoff_beliefs_row s t (s (t + 1) .row)
  have h₂ := game.expectedPayoff_beliefs_col s t (s (t + 1) .col)
  refine le_of_le_of_eq ?_ (congrArg₂ (· + ·) h₁ h₂).symm
  have ht : (0 : ℝ) < t + 1 := by positivity
  rw [← add_div, le_div_iff₀ ht]
  push_cast at h
  exact h

private theorem continuous_average (f : Fin 3 → ℝ) :
    Continuous fun p : StdSimplex ℝ (Fin 3) => p.iConvexComb f := by
  simp only [average_eq]
  have h (c : Fin 3) := (StdSimplex.continuous_weights_apply ℝ c).mul_const (f c)
  exact ((h 0).add (h 1)).add (h 2)

private instance (i : TwoPlayer) : Finite (game.toStrategicGame.strategy i) := by
  cases i <;> exact inferInstanceAs (Finite (Fin 3))

/-- **Fictitious play without a limit.** If the first pair is good, then the beliefs do not
converge, neither to the equilibrium nor to another point. -/
theorem not_tendsto_beliefs (hs : game.toStrategicGame.IsFictitiousPlay s)
    (h₀ : ¬ IsBad (s 0 .row) (s 0 .col)) (z : game.toStrategicGame.mixedExtension.Profile) :
    ¬ Tendsto (game.toStrategicGame.beliefs s) atTop (𝓝 z) := by
  intro hz
  obtain rfl := eq_center (hs.isNashEquilibrium_of_tendsto hz)
  -- Close to the center, no action gives more than `3 / 2`.
  have hrow (a : Fin 3) : ∀ᶠ t in atTop, game.toStrategicGame.expectedPayoff
      (deviate (G := game.toStrategicGame.mixedExtension) (game.toStrategicGame.beliefs s t) .row
        (.single a)) .row < 3 / 2 := by
    have h := ((continuous_average (rowPayoff a)).tendsto _).comp
      (((continuous_apply TwoPlayer.col).tendsto center).comp hz)
    have h₁ := (game.expectedPayoff_deviate_row center a).symm.trans (row_center a)
    refine (h.eventually_lt_const (h₁.trans_lt (by norm_num : (1 : ℝ) < 3 / 2))).mono fun t ht => ?_
    exact (game.expectedPayoff_deviate_row _ a).trans_lt ht
  have hcol (b : Fin 3) : ∀ᶠ t in atTop, game.toStrategicGame.expectedPayoff
      (deviate (G := game.toStrategicGame.mixedExtension) (game.toStrategicGame.beliefs s t) .col
        (.single b)) .col < 3 / 2 := by
    have h := ((continuous_average fun a => colPayoff a b).tendsto _).comp
      (((continuous_apply TwoPlayer.row).tendsto center).comp hz)
    have h₁ := (game.expectedPayoff_deviate_col center b).symm.trans (col_center b)
    refine (h.eventually_lt_const (h₁.trans_lt (by norm_num : (1 : ℝ) < 3 / 2))).mono fun t ht => ?_
    exact (game.expectedPayoff_deviate_col _ b).trans_lt ht
  obtain ⟨t, h₁, h₂⟩ := ((eventually_all.2 hrow).and (eventually_all.2 hcol)).exists
  obtain ⟨a, b, h⟩ := three_le_payoff_add_payoff hs h₀ t
  linarith [h₁ a, h₂ b]

/-- The game does not have the fictitious play property. -/
theorem not_hasFictitiousPlayProperty : ¬ game.toStrategicGame.HasFictitiousPlayProperty := by
  intro h
  obtain ⟨s, h₀, hs⟩ := exists_isFictitiousPlay (G := game.toStrategicGame)
    (game.profile (0 : Fin 3) (0 : Fin 3))
  refine not_tendsto_beliefs hs ?_ center ((h s hs).tendsto_of_unique fun _ => eq_center)
  rw [h₀]
  exact fun h => absurd h (by decide : (0 : Fin 3) ≠ 0 + 1)

/-! ### A play that starts badly -/

/-- The row goes around in the order `0, 1, 2`, and the column is always the one after the row. -/
def badPlay (t : ℕ) : game.toStrategicGame.Profile :=
  game.profile (Fin.ofNat 3 t) (Fin.ofNat 3 (t + 1))

private theorem ofNat_add_three (t : ℕ) : Fin.ofNat 3 (t + 3) = Fin.ofNat 3 t :=
  Fin.ext (by simp [Fin.ofNat])

/-- In three rounds in a row, each action is used once. -/
private theorem sum_add_three (f : Fin 3 → ℝ) (t : ℕ) :
    ∑ k ∈ range (t + 3), f (Fin.ofNat 3 k) =
      ∑ k ∈ range t, f (Fin.ofNat 3 k) + (f 0 + f 1 + f 2) := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ, add_assoc, add_assoc, add_right_inj]
  obtain h | h | h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  · rw [show Fin.ofNat 3 t = 0 from Fin.ext (by simp [Fin.ofNat, h]),
      show Fin.ofNat 3 (t + 1) = 1 from Fin.ext (by simp [Fin.ofNat, Nat.add_mod, h]),
      show Fin.ofNat 3 (t + 2) = 2 from Fin.ext (by simp [Fin.ofNat, Nat.add_mod, h])]
    ring
  · rw [show Fin.ofNat 3 t = 1 from Fin.ext (by simp [Fin.ofNat, h]),
      show Fin.ofNat 3 (t + 1) = 2 from Fin.ext (by simp [Fin.ofNat, Nat.add_mod, h]),
      show Fin.ofNat 3 (t + 2) = 0 from Fin.ext (by simp [Fin.ofNat, Nat.add_mod, h])]
    ring
  · rw [show Fin.ofNat 3 t = 2 from Fin.ext (by simp [Fin.ofNat, h]),
      show Fin.ofNat 3 (t + 1) = 0 from Fin.ext (by simp [Fin.ofNat, Nat.add_mod, h]),
      show Fin.ofNat 3 (t + 2) = 1 from Fin.ext (by simp [Fin.ofNat, Nat.add_mod, h])]
    ring

private theorem ofNat_succ (t : ℕ) : Fin.ofNat 3 (t + 1) = Fin.ofNat 3 t + 1 :=
  Fin.ext (by simp [Fin.ofNat, Fin.val_add])

/-- With the right way to break ties, only bad pairs can come up. -/
theorem isFictitiousPlay_badPlay : game.toStrategicGame.IsFictitiousPlay badPlay := by
  have h (t : ℕ) : (∀ a : Fin 3, ∑ k ∈ range t, rowPayoff a (Fin.ofNat 3 k + 1) ≤
        ∑ k ∈ range t, rowPayoff (Fin.ofNat 3 t) (Fin.ofNat 3 k + 1)) ∧
      ∀ b : Fin 3, ∑ k ∈ range t, colPayoff (Fin.ofNat 3 k) b ≤
        ∑ k ∈ range t, colPayoff (Fin.ofNat 3 k) (Fin.ofNat 3 t + 1) := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      obtain rfl | rfl | rfl | ⟨n, rfl⟩ : t = 0 ∨ t = 1 ∨ t = 2 ∨ ∃ n, t = n + 3 := by
        by_cases h : t < 3
        · omega
        · exact .inr (.inr (.inr ⟨t - 3, by omega⟩))
      · simp
      · constructor <;> intro c <;> fin_cases c <;>
          simp [rowPayoff, colPayoff, Fin.ofNat]
      · constructor <;> intro c <;> fin_cases c <;>
          simp [sum_range_succ, rowPayoff, colPayoff, Fin.ofNat]
      · obtain ⟨h₁, h₂⟩ := ih n (by omega)
        have hr (a : Fin 3) := sum_add_three (fun c => rowPayoff a (c + 1)) n
        have hc (b : Fin 3) := sum_add_three (fun c => colPayoff c b) n
        have hr' (a : Fin 3) : rowPayoff a (0 + 1) + rowPayoff a (1 + 1) + rowPayoff a (2 + 1) =
            3 := by
          fin_cases a <;> simp [rowPayoff] <;> norm_num
        have hc' (b : Fin 3) : colPayoff 0 b + colPayoff 1 b + colPayoff 2 b = 3 := by
          fin_cases b <;> simp [colPayoff] <;> norm_num
        simp only [hr, hc, hr', hc', ofNat_add_three]
        exact ⟨fun a => add_le_add_left (h₁ a) 3, fun b => add_le_add_left (h₂ b) 3⟩
  rw [TwoPlayerGame.isFictitiousPlay_iff_sum_le]
  intro t
  have h' := h (t + 1)
  simp only [← ofNat_succ] at h'
  exact h'

private theorem abs_count_sub_le (c : Fin 3) (t : ℕ) :
    |3 * ∑ k ∈ range t, (if Fin.ofNat 3 k = c then (1 : ℝ) else 0) - t| ≤ 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    obtain rfl | rfl | rfl | ⟨n, rfl⟩ : t = 0 ∨ t = 1 ∨ t = 2 ∨ ∃ n, t = n + 3 := by
      by_cases h : t < 3
      · omega
      · exact .inr (.inr (.inr ⟨t - 3, by omega⟩))
    · simp
    · rw [sum_range_one]
      fin_cases c <;> norm_num [Fin.ofNat]
    · rw [sum_range_succ, sum_range_one]
      fin_cases c <;> simp [Fin.ofNat] <;> norm_num
    · have h := ih n (by omega)
      have h₁ := sum_add_three (fun d => if d = c then 1 else 0) n
      have h₂ : (if (0 : Fin 3) = c then (1 : ℝ) else 0) + (if (1 : Fin 3) = c then 1 else 0) +
          (if (2 : Fin 3) = c then 1 else 0) = 1 := by
        fin_cases c <;> simp
      rw [h₁, h₂]
      push_cast
      convert h using 2
      ring

private theorem tendsto_frequency (c : Fin 3) : Tendsto (fun t : ℕ =>
    (∑ k ∈ range (t + 1), (if Fin.ofNat 3 k = c then (1 : ℝ) else 0)) / ((t + 1 : ℕ) : ℝ)) atTop
      (𝓝 (1 / 3)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 / 3 : ℝ)
  rw [mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h)
  have ht : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.2 t.succ_pos
  have h₁ := abs_le.1 (abs_count_sub_le c (t + 1))
  rw [Real.norm_eq_abs, ← Nat.cast_add_one, mul_one_div, div_sub_div _ _ ht.ne' three_ne_zero,
    abs_div, abs_of_pos (mul_pos ht three_pos), div_le_div_iff₀ (mul_pos ht three_pos) ht,
    show 2 / 3 * (((t + 1 : ℕ) : ℝ) * 3) = 2 * ((t + 1 : ℕ) : ℝ) by ring]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) ht.le <;> linarith

/-- **The start matters.** If only bad pairs come up in the order of `badPlay`, then the beliefs
converge to the equilibrium. But the players get nothing in each round. -/
theorem tendsto_beliefs_badPlay :
    Tendsto (game.toStrategicGame.beliefs badPlay) atTop (𝓝 center) := by
  have key (r : ℕ → Fin 3) (hr : ∀ c, Tendsto (fun t : ℕ =>
      (∑ k ∈ range (t + 1), (if r k = c then (1 : ℝ) else 0)) / ((t + 1 : ℕ) : ℝ)) atTop
        (𝓝 (1 / 3))) : Tendsto (fun t : ℕ => NoRegret.empirical t.succ_pos fun k =>
          StdSimplex.single (R := ℝ) (r k)) atTop (𝓝 StdSimplex.barycenter) := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).tendsto_nhds_iff, tendsto_pi_nhds]
    intro c
    change Tendsto _ _ (𝓝 ((StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights c))
    rw [barycenter_weights]
    refine (hr c).congr fun t => ?_
    change _ = (NoRegret.empirical t.succ_pos fun k => StdSimplex.single (R := ℝ) (r k)).weights c
    rw [← iConvexComb_weights_single (NoRegret.empirical _ _), NoRegret.iConvexComb_empirical]
    simp only [iConvexComb_single, StdSimplex.weights_single, Finsupp.single_apply]
  rw [tendsto_pi_nhds]
  intro i
  cases i
  · exact key (fun k => Fin.ofNat 3 k) tendsto_frequency
  · refine key (fun k => Fin.ofNat 3 (k + 1)) fun c => (tendsto_frequency (c - 1)).congr fun t => ?_
    simp only [ofNat_succ, eq_sub_iff_add_eq]

end

end GameTheoryLib.Examples.ShapleyCycle
