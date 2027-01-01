module

public import GameTheoryLib.Information.Knowledge.CommonActions
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two brothers and two envelopes

A father puts `10 ^ n` dollars into one envelope and `10 ^ (n + 1)` dollars into the other one. Each
`n` from `1` to `6` has the same probability, and each son gets each envelope with probability one
half. Each son only looks into the own envelope. Then he can pay one dollar for a bet: if both sons
bet, they change their envelopes.

Except for a son with ten million dollars, each son expects more money in the other envelope. So a
bet looks good. But in the only equilibrium, no son ever bets.
-/

namespace GameTheoryLib.Examples.TwoEnvelopes

open Convexity Function

@[expose] public section

/-- The number `n`, which starts at zero here, and the son with less money. -/
abbrev State := Fin 6 × Bool

/-- The money in the envelope of a son. -/
def money (i : Bool) (ω : State) : ℕ := if i = ω.2 then 10 ^ (ω.1.val + 1) else 10 ^ (ω.1.val + 2)

/-- All states have the same probability. -/
noncomputable def prior : StdSimplex ℝ State := .barycenter

/-- A son only knows the money in the own envelope. -/
def info (i : Bool) (ω : State) : Set State := {ω' | money i ω = money i ω'}

/-- The payoffs of the sons. The action `true` is to bet.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 9. -/
def payoff (i : Bool) (a : Bool → Bool) (ω : State) : ℝ :=
  (if a i && a (!i) then money (!i) ω else money i ω) - if a i then 1 else 0

private theorem iConvexComb_prior (f : State → ℝ) :
    prior.iConvexComb f = (∑ ω, f ω) / 12 := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp), Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [prior, StdSimplex.weights_barycenter_apply]
  simp
  ring

/-- **The bet looks good.** If the other son always bets, then each son with less than ten million
dollars expects to win more than one dollar.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 2. -/
theorem bet_looks_good (i : Bool) (ω : State) (h : money i ω < 10 ^ 7) :
    0 < prior.iConvexComb ((info i ω).indicator fun ω' =>
      payoff i (fun _ => true) ω' - payoff i (update (fun _ => true) i false) ω') := by
  have key : ∀ (i : Bool) (ω : State), money i ω < 10 ^ 7 →
      0 < ∑ ω', if money i ω = money i ω' then (money (!i) ω' : ℤ) - money i ω' - 1 else 0 := by
    decide +kernel
  rw [iConvexComb_prior]
  refine div_pos ?_ (by norm_num)
  have h' : (0 : ℝ) < ((∑ ω', if money i ω = money i ω' then
      (money (!i) ω' : ℤ) - money i ω' - 1 else 0 : ℤ) : ℝ) := Int.cast_pos.2 (key i ω h)
  refine h'.trans_eq ?_
  push_cast
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases hω : money i ω = money i ω'
  · simp [info, payoff, hω]
    ring
  · simp [info, hω]

/-- **No son ever bets.** This is an equilibrium, and there is no other one.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 10. -/
theorem isInformationEquilibrium_iff (s : State → Bool → Bool) :
    IsInformationEquilibrium info (fun _ => prior) payoff s ↔ s = fun _ _ => false := by
  refine isInformationEquilibrium_iff_eq_safe (z := fun _ => false)
    (v := fun i => prior.iConvexComb fun ω => (money i ω : ℝ))
    (fun i => isNondeluded_setoid (Setoid.ker (money i)))
    (fun i => knowsThatKnows_setoid (Setoid.ker (money i)))
    (fun i => isNested_setoid (Setoid.ker (money i))) (fun i g => ?_) fun g hg => ?_
  · exact congrArg prior.iConvexComb (funext fun ω => by simp [payoff])
  · -- Together the sons cannot win, and each bet costs one dollar.
    have h₁ := hg true
    have h₂ := hg false
    rw [iConvexComb_prior, iConvexComb_prior] at h₁ h₂
    have hsum : ∑ ω, ((if g ω true then (1 : ℝ) else 0) + if g ω false then 1 else 0) ≤ 0 := by
      have : ∑ ω, ((if g ω true then (1 : ℝ) else 0) + if g ω false then 1 else 0) =
          ∑ ω, (money true ω : ℝ) + ∑ ω, (money false ω : ℝ) -
            ∑ ω, payoff true (g ω) ω - ∑ ω, payoff false (g ω) ω := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        cases h : g ω true <;> cases h' : g ω false <;> simp [payoff, h, h']
        ring
      rw [this]
      linarith
    have hnonneg (ω : State) :
        0 ≤ (if g ω true then (1 : ℝ) else 0) + if g ω false then 1 else 0 := by
      split_ifs <;> norm_num
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hnonneg ω).1
      (hsum.antisymm (Finset.sum_nonneg fun ω _ => hnonneg ω))
    funext ω i
    have := hzero ω (Finset.mem_univ ω)
    cases h : g ω true <;> cases h' : g ω false <;> simp [h, h'] at this
    · cases i
      · exact h'
      · exact h

end

end GameTheoryLib.Examples.TwoEnvelopes
