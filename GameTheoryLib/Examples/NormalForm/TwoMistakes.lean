module

public import GameTheoryLib.NormalForm.Undominated

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An undominated equilibrium that is not perfect

In this game with three players, the second and the third player have a strictly dominant action. If
they use it, then the first player is indifferent. The second action of the first player is not
weakly dominated, because it is better if both opponents make a mistake. But it is worse if only one
of them makes a mistake. If mistakes are rare and independent, then two mistakes at the same time
are much less likely than one. So the equilibrium with this action is not perfect.
-/

namespace GameTheoryLib.Examples.TwoMistakes

open Convexity Filter MathlibExtras StrategicGame

public section

/-- The payoff of the first player. The first action `true` pays one unit unless both opponents make
a mistake. The second action pays one unit if none or both of them do. -/
@[expose]
def pay : Bool → Bool → Bool → ℝ
  | true, y, z => if y = false ∧ z = false then 0 else 1
  | false, y, z => if y = z then 1 else 0

/-- The action `true` is dominant for the second and the third player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 7.27, where `true` is
`T`, `L` and `W`. -/
abbrev game : StrategicGame (Fin 3) ℝ where
  strategy _ := Bool
  payoff σ i := if i = 0 then pay (σ 0) (σ 1) (σ 2) else if σ i = true then 1 else 0

/-- The first player uses the second action, and nobody makes a mistake. -/
@[expose]
def profile : game.Profile := fun i => if i = 0 then false else true

private theorem payoff_zero (σ : game.Profile) (a : Bool) :
    game.payoff (deviate σ 0 a) 0 = pay a (σ 1) (σ 2) := by
  have h₁ : deviate σ 0 a 1 = σ 1 := deviate_of_ne σ _ (by decide)
  have h₂ : deviate σ 0 a 2 = σ 2 := deviate_of_ne σ _ (by decide)
  change (if (0 : Fin 3) = 0 then pay (deviate σ 0 a 0) (deviate σ 0 a 1) (deviate σ 0 a 2) else
    if deviate σ 0 a 0 = true then 1 else 0) = _
  rw [h₁, h₂, deviate_self]
  rfl

private theorem payoff_of_ne (σ : game.Profile) {i : Fin 3} (hi : i ≠ 0) (a : Bool) :
    game.payoff (deviate σ i a) i = if a = true then 1 else 0 := by
  change (if i = 0 then _ else if deviate σ i a i = true then (1 : ℝ) else 0) = _
  simp only [hi, ↓reduceIte, deviate_self]

/-- The profile is a Nash equilibrium. -/
theorem isNashEquilibrium :
    game.mixedExtension.IsNashEquilibrium fun i => .single (profile i) := by
  refine (game.isNashEquilibrium_mixedExtension_iff _).2 fun i a ha b => ?_
  have (c : Bool) : deviate (G := game.mixedExtension) (fun j => .single (profile j)) i
      (.single c) = fun j => .single (deviate (G := game) profile i c j) :=
    funext fun j => (Function.apply_update (fun _ (c : Bool) => StdSimplex.single c) _ i c j).symm
  have ha : a = profile i := by
    rwa [StdSimplex.support_weights_eq_singleton.2 rfl, Finset.mem_singleton] at ha
  rw [this, this, expectedPayoff_single, expectedPayoff_single, ha]
  by_cases hi : i = 0
  · subst hi
    rw [payoff_zero, payoff_zero]
    cases b <;> simp [pay, profile]
  · rw [payoff_of_ne _ hi, payoff_of_ne _ hi]
    cases b <;> simp [profile, hi]

private theorem average_zero (σ : game.Profile) (p : MixedStrategy Bool) :
    (p.iConvexComb fun a => game.payoff (deviate σ 0 a) 0) =
      p.weights true * pay true (σ 1) (σ 2) + p.weights false * pay false (σ 1) (σ 2) :=
  (iConvexComb_congr fun a _ => payoff_zero σ a).trans (by
    rw [iConvexComb_eq_univ_sum, Fintype.sum_bool])

private theorem average_of_ne (σ : game.Profile) {i : Fin 3} (hi : i ≠ 0)
    (p : MixedStrategy Bool) :
    (p.iConvexComb fun a => game.payoff (deviate σ i a) i) =
      p.weights true :=
  (iConvexComb_congr fun a _ => payoff_of_ne σ hi a).trans (by
    rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
    simp)

/-- No strategy in the profile is weakly dominated by a mixed strategy. -/
theorem not_weaklyDominates (i : Fin 3) (p : MixedStrategy (game.strategy i)) :
    ¬ game.mixedExtension.WeaklyDominates (fun _ => Set.univ) i p (.single (profile i)) := by
  rw [weaklyDominates_mixedExtension_iff]
  rintro ⟨hle, σ, hlt⟩
  let q : MixedStrategy Bool := p
  have hq : q.weights true + q.weights false = 1 := by simpa using q.total_of_fintype
  have h₀ := q.weights_nonneg (i := true)
  have h₁ := q.weights_nonneg (i := false)
  by_cases hi : i = 0
  · subst hi
    -- If both opponents make a mistake, only the second action pays, so `p` has to use it.
    have h := (average_zero (fun _ => false) (.single false)).symm.trans_le
      ((hle fun _ => false).trans_eq (average_zero _ q))
    replace hlt := (average_zero σ (.single false)).symm.trans_lt
      (hlt.trans_eq (average_zero σ q))
    have hone : 1 ≤ q.weights false := by simpa [pay] using h
    have h₂ : q.weights false = 1 := by linarith
    have h₃ : q.weights true = 0 := by linarith
    simp [h₂, h₃] at hlt
  · replace hlt := (average_of_ne σ hi (.single (profile i))).symm.trans_lt
      (hlt.trans_eq (average_of_ne σ hi q))
    simp only [profile, hi, ↓reduceIte, StdSimplex.weights_single, Finsupp.single_eq_same] at hlt
    linarith

/-- The profile is not a perfect equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 7.27. -/
theorem not_isPerfectEquilibrium :
    ¬ game.IsPerfectEquilibrium fun i => .single (profile i) := by
  have (i : Fin 3) : Finite (game.strategy i) := inferInstanceAs (Finite Bool)
  rw [isPerfectEquilibrium_iff]
  rintro ⟨ν, hpos, hν, hbest⟩
  have hlim (i : Fin 3) (hi : i ≠ 0) : ∀ᶠ k in atTop, (ν k i).weights false < 1 / 3 := by
    have := hν i false
    rw [show (StdSimplex.single (R := ℝ) (profile i)).weights false = 0 by
      simp [profile, hi]] at this
    exact this.eventually_lt_const (by norm_num)
  obtain ⟨k, h₁, h₂⟩ := ((hlim 1 (by decide)).and (hlim 2 (by decide))).exists
  have hbest := (game.isBestResponse_mixedExtension_iff _ 0 _).1 (hbest k 0) false
    (by simp [profile]) true
  have hpay (a : Bool) : game.expectedPayoff (deviate (ν k) 0 (.single a)) 0 =
      (independentProduct (ν k)).iConvexComb fun σ => pay a (σ 1) (σ 2) := by
    rw [← game.iConvexComb_independentProduct_deviate]
    exact iConvexComb_congr fun σ _ => payoff_zero σ a
  replace hbest := (hpay true).symm.trans_le (hbest.trans_eq (hpay false))
  -- The first action is better with the probability of one mistake minus that of two mistakes.
  let e (x : Bool) : ℝ := if x = false then 1 else 0
  have he (i : Fin 3) : ((ν k i : MixedStrategy Bool).iConvexComb e) =
      (ν k i : MixedStrategy Bool).weights false := by
    rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
    simp [e]
  have hdiff (y z : Bool) : pay true y z = pay false y z + (e y + e z - 3 * (e y * e z)) := by
    cases y <;> cases z <;> norm_num [pay, e]
  have hone (i : Fin 3) : ((independentProduct (ν k)).iConvexComb fun σ : game.Profile =>
      e (σ i)) = (ν k i : MixedStrategy Bool).weights false := by
    have := iConvexComb_independentProduct_mul (ν k) i e (fun _ => 1) fun σ x => rfl
    simpa only [mul_one, iConvexComb_const, he] using this
  have htwo : ((independentProduct (ν k)).iConvexComb fun σ : game.Profile =>
      e (σ 1) * e (σ 2)) = (ν k 1 : MixedStrategy Bool).weights false *
        (ν k 2 : MixedStrategy Bool).weights false := by
    have := iConvexComb_independentProduct_mul (ν k) 1 e (fun σ => e (σ 2)) fun σ x => by simp
    rw [this, he, hone]
  simp only [hdiff] at hbest
  rw [iConvexComb_add, iConvexComb_sub, iConvexComb_add, iConvexComb_const_mul, hone, hone,
    htwo] at hbest
  have hp₁ : 0 < (ν k 1 : MixedStrategy Bool).weights false := hpos k 1 false
  have hp₂ : 0 < (ν k 2 : MixedStrategy Bool).weights false := hpos k 2 false
  have := mul_lt_mul_of_pos_right h₁ hp₂
  linarith

end

end GameTheoryLib.Examples.TwoMistakes
