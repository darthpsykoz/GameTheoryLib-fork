module

public import GameTheoryLib.NormalForm.Rationalizable

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A best reply that needs correlated opponents

Two players choose one of two sides and get nothing in any case. A third player can bet that both
are on the first side, that both are on the second side, or that they are on the same side, or can
take a sure payoff.

The bet on the same side is a best reply if the third player believes that a common coin decides for
both opponents. It is not a best reply to any independent belief. So it survives the iterated
elimination of strictly dominated strategies, but it is not rationalizable.
-/

namespace GameTheoryLib.Examples.CorrelatedOpponents

open Convexity MathlibExtras StrategicGame

public section

/-- The possible bets of the third player. -/
inductive Bet
  /-- Both opponents are on the side `b`. -/
  | side (b : Bool)
  /-- Both opponents are on the same side. -/
  | same
  /-- The sure payoff. -/
  | sure

instance : Finite Bet :=
  Finite.of_surjective (fun o : Option (Option Bool) => match o with
    | none => Bet.sure
    | some none => .same
    | some (some b) => .side b) fun
    | .side b => ⟨some (some b), rfl⟩
    | .same => ⟨some none, rfl⟩
    | .sure => ⟨none, rfl⟩

/-- The strategies of the three players. -/
abbrev Strategy : Fin 3 → Type
  | 0 | 1 => Bool
  | 2 => Bet

/-- What a bet pays if the opponents are on the sides `x` and `y`. -/
@[expose]
def pay (x y : Bool) : Bet → ℝ
  | .side b => 8 * if x = b ∧ y = b then 1 else 0
  | .same => 4 * (if x = true ∧ y = true then 1 else 0) +
      4 * if x = false ∧ y = false then 1 else 0
  | .sure => 3

/-- The game, in which only the third player cares about the outcome.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 5.78, asks for a game
with this property. -/
abbrev game : StrategicGame (Fin 3) ℝ where
  strategy := Strategy
  payoff σ i := if i = 2 then pay (σ 0) (σ 1) (σ 2) else 0

private theorem payoff_deviate (σ : game.Profile) (m : Bet) :
    game.payoff (deviate σ 2 m) 2 = pay (σ 0) (σ 1) m := by
  have h₀ : deviate σ 2 m 0 = σ 0 := deviate_of_ne σ _ (by decide)
  have h₁ : deviate σ 2 m 1 = σ 1 := deviate_of_ne σ _ (by decide)
  change (if (2 : Fin 3) = 2 then
    pay (deviate σ 2 m 0) (deviate σ 2 m 1) (deviate σ 2 m 2) else 0) = _
  rw [h₀, h₁, deviate_self]
  rfl

/-- A fair coin that both opponents see. -/
private noncomputable def coin : StdSimplex ℝ Bool :=
  .duple true false (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private theorem iConvexComb_coin (f : Bool → ℝ) :
    coin.iConvexComb f = 1 / 2 * f true + 1 / 2 * f false := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  simp [coin, StdSimplex.duple]

private theorem iConvexComb_ite_eq (p : MixedStrategy Bool) (b : Bool) :
    (p.iConvexComb fun x => if x = b then (1 : ℝ) else 0) = p.weights b := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  cases b <;> simp

/-- To bet on the same side is a best reply to a common coin, so it survives all rounds of
elimination. -/
theorem same_mem_correlatedRationalizable : (.same : Bet) ∈ game.correlatedRationalizable 2 := by
  let σ (b : Bool) : game.Profile := fun
    | 0 | 1 => b
    | 2 => (.same : Bet)
  refine ⟨fun i => {a | ∃ b, σ b i = a}, ?_, true, rfl⟩
  rintro i a ⟨b, rfl⟩
  refine ⟨coin.map σ, fun τ hτ => ?_, fun c => ?_⟩
  · rw [coin, StdSimplex.map_duple] at hτ
    have : τ = σ true ∨ τ = σ false := by
      by_contra! h
      simp [StdSimplex.duple, h.1.symm, h.2.symm] at hτ
    rcases this with rfl | rfl
    exacts [fun i => ⟨true, rfl⟩, fun i => ⟨false, rfl⟩]
  · by_cases hi : i = 2
    · subst hi
      have hpay (m : Bet) : ((coin.map σ).iConvexComb fun τ => game.payoff (deviate τ 2 m) 2) =
          1 / 2 * pay true true m + 1 / 2 * pay false false m := by
        rw [iConvexComb_map, iConvexComb_coin, payoff_deviate, payoff_deviate]
      refine (hpay c).trans_le (le_trans ?_ (hpay .same).ge)
      match c with
      | .side true => norm_num [pay]
      | .side false => norm_num [pay]
      | .same => exact le_rfl
      | .sure => norm_num [pay]
    · have (a : game.strategy i) (τ : game.Profile) : game.payoff (deviate τ i a) i = 0 := by
        simp [hi]
      exact (iConvexComb_congr fun τ _ => (this c τ).trans (this _ τ).symm).le

/-- To bet on the same side is not rationalizable. -/
theorem same_notMem_rationalizable : (.same : Bet) ∉ game.rationalizable 2 := by
  rw [← independentBestReplies_rationalizable]
  rintro ⟨μ, -, h⟩
  let p : MixedStrategy Bool := μ 0
  let q : MixedStrategy Bool := μ 1
  -- With independent sides, the probabilities are products.
  have hprob (b : Bool) : ((independentProduct μ).iConvexComb fun σ : game.Profile =>
      if (σ 0 : Bool) = b ∧ (σ 1 : Bool) = b then (1 : ℝ) else 0) =
        p.weights b * q.weights b := by
    have h₁ := iConvexComb_independentProduct_mul μ 0
      (fun x : Bool => if x = b then (1 : ℝ) else 0)
      (fun σ => if (σ 1 : Bool) = b then (1 : ℝ) else 0) fun σ x => by simp
    have h₂ := iConvexComb_independentProduct_mul μ 1
      (fun x : Bool => if x = b then (1 : ℝ) else 0) (fun _ => 1) fun σ x => rfl
    simp only [mul_one, iConvexComb_const] at h₂
    rw [h₂] at h₁
    refine Eq.trans (iConvexComb_congr fun σ _ => ?_) (h₁.trans ?_)
    · by_cases hx : (σ 0 : Bool) = b <;> simp [hx]
    · rw [← iConvexComb_ite_eq p b, ← iConvexComb_ite_eq q b]
  have hpay (m : Bet) : game.expectedPayoff (deviate μ 2 (.single m)) 2 =
      (independentProduct μ).iConvexComb fun σ => pay (σ 0) (σ 1) m := by
    rw [← game.iConvexComb_independentProduct_deviate]
    exact iConvexComb_congr fun σ _ => payoff_deviate σ m
  have hside (b : Bool) : game.expectedPayoff (deviate μ 2 (.single (Bet.side b))) 2 =
      8 * (p.weights b * q.weights b) := by
    rw [hpay, ← hprob, ← iConvexComb_const_mul]
    rfl
  have hsame : game.expectedPayoff (deviate μ 2 (.single Bet.same)) 2 =
      4 * (p.weights true * q.weights true) + 4 * (p.weights false * q.weights false) := by
    rw [hpay, ← hprob, ← hprob, ← iConvexComb_const_mul, ← iConvexComb_const_mul,
      ← iConvexComb_add]
    rfl
  have hsure : game.expectedPayoff (deviate μ 2 (.single Bet.sure)) 2 = 3 := by
    rw [hpay]
    exact iConvexComb_const _ _
  have h₁ := (hside true).symm.trans_le ((h (Bet.side true)).trans_eq hsame)
  have h₂ := (hside false).symm.trans_le ((h (Bet.side false)).trans_eq hsame)
  have h₃ := hsure.symm.trans_le ((h Bet.sure).trans_eq hsame)
  have hp : p.weights true + p.weights false = 1 := by simpa using p.total_of_fintype
  have hq : q.weights true + q.weights false = 1 := by simpa using q.total_of_fintype
  have hp' : p.weights false = 1 - p.weights true := by linarith
  have hq' : q.weights false = 1 - q.weights true := by linarith
  rw [hp', hq'] at h₁ h₂ h₃
  have hsum : q.weights true = 1 - p.weights true := by linarith
  rw [hsum] at h₃
  linarith [sq_nonneg (2 * p.weights true - 1)]

end

end GameTheoryLib.Examples.CorrelatedOpponents
