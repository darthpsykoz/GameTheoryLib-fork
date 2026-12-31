module

public import GameTheoryLib.Population.Stability
public import GameTheoryLib.Population.Permanence

import GameTheoryLib.Population.Existence
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Fin.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Help in a circle

There are `n` types of agents in a circle. Each type helps only the next type: an agent receives `1`
if it meets the previous type, and `0` otherwise. If one type disappears, then the next type gets no
more help. So one could think that types die out one after the other.

This does not happen. The replicator dynamics are permanent for each `n` (`isPermanent`). We show
this with Jansen's test. The averages over time converge to the state in which all types have the
same share (`tendsto_timeAverage`).

For four or more types, stability cannot show this, because no state is evolutionarily stable
(`not_isEvolutionarilyStable`).

These dynamics are known as the hypercycle.
-/

namespace GameTheoryLib.Examples.HelpInACircle

public section

open Convexity Filter MathlibExtras PopulationGame
open scoped Topology

variable {n : ℕ} [NeZero n] {p : StdSimplex ℝ (Fin n)}

/-- An agent of the type `a` receives `1` if it meets the type before it. -/
@[expose]
def payoffs (n : ℕ) [NeZero n] (a b : Fin n) : ℝ := if b = a - 1 then 1 else 0

/-- A type earns the share of the type before it. -/
theorem payoff_eq (x : StdSimplex ℝ (Fin n)) (a : Fin n) :
    (matching (payoffs n)).payoff x a = x.weights (a - 1) := by
  simp only [matching, iConvexComb_eq_univ_sum, payoffs]
  simp

/-- In each state, the equal shares earn `1 / n`. -/
theorem groupPayoff_barycenter (x : StdSimplex ℝ (Fin n)) :
    (matching (payoffs n)).groupPayoff .barycenter x = 1 / n := by
  simp only [groupPayoff_eq_sum, payoff_eq, StdSimplex.weights_barycenter_apply, ← Finset.mul_sum]
  have h := Equiv.sum_comp (Equiv.subRight (1 : Fin n)) fun a => x.weights a
  simp only [Equiv.subRight_apply] at h
  rw [h, x.total_of_fintype]
  simp

/-- If all types are in use and earn the same, then all shares are equal. -/
private theorem weights_eq (hp : (matching (payoffs n)).IsNashEquilibrium p)
    (hp₀ : ∀ a, 0 < p.weights a) (a : Fin n) : p.weights a = 1 / n := by
  have key (b : Fin n) : p.weights b = (matching (payoffs n)).groupPayoff p p := by
    have h := hp.payoff_eq (Finsupp.mem_support_iff.2 (hp₀ (b + 1)).ne')
    rwa [payoff_eq, add_sub_cancel_right] at h
  have h := p.total_of_fintype
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [key a, eq_div_iff hn, mul_comm]
  exact h

open Fin.CommRing Fin.NatCast in
/-- The equal shares earn more against each rest point at the border than it earns itself. -/
private theorem groupPayoff_lt (z : StdSimplex ℝ (Fin n)) (hz : ∃ a, z.weights a = 0)
    (h : ∀ a ∈ z.weights.support, (matching (payoffs n)).payoff z a =
      (matching (payoffs n)).groupPayoff z z) :
    (matching (payoffs n)).groupPayoff z z < (matching (payoffs n)).groupPayoff .barycenter z := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [groupPayoff_barycenter]
  refine lt_of_le_of_lt (not_lt.1 fun hpos => ?_) (one_div_pos.2 hn)
  obtain ⟨a, ha⟩ := hz
  -- If a type is not in use, then the next type is not in use.
  have hstep (b : Fin n) (hb : z.weights b = 0) : z.weights (b + 1) = 0 := by
    by_contra hne
    have h₁ := h (b + 1) (Finsupp.mem_support_iff.2 hne)
    rw [payoff_eq, add_sub_cancel_right, hb] at h₁
    exact hpos.ne h₁
  have hall (k : ℕ) : z.weights (a + (k : Fin n)) = 0 := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hstep _ ih
  have h₁ := z.total_of_fintype
  rw [Finset.sum_eq_zero fun b _ => ?_] at h₁
  · exact zero_ne_one h₁
  · simpa using hall (b - a).val

/-- **No type dies out.** The replicator dynamics are permanent, for each number of types. -/
theorem isPermanent (n : ℕ) [NeZero n] : (matching (payoffs n)).IsPermanent :=
  isPermanent_of_forall_groupPayoff_lt (p := .barycenter)
    (fun a => by
      rw [StdSimplex.weights_barycenter_apply]
      have := NeZero.pos n
      simpa using this) groupPayoff_lt

/-- An equilibrium uses all types, because the equal shares earn more against each rest point at the
border. -/
private theorem weights_pos (hp : (matching (payoffs n)).IsNashEquilibrium p) (a : Fin n) :
    0 < p.weights a := by
  refine (p.weights_nonneg a).lt_of_ne fun ha => ?_
  exact absurd (hp .barycenter) (not_le.2 (groupPayoff_lt p ⟨a, ha.symm⟩ fun _ => hp.payoff_eq))

/-- **No state is evolutionarily stable** if there are four or more types. The mutants are half of
one type and half of the next type. -/
theorem not_isEvolutionarilyStable (hn : 4 ≤ n) (p : StdSimplex ℝ (Fin n)) :
    ¬ (matching (payoffs n)).IsEvolutionarilyStable p := by
  intro h
  have hp := h.isNashEquilibrium (continuous_payoff_matching _)
  have hp₀ := weights_pos hp
  have h₁ := (isEvolutionarilyStable_iff_hasInvasionBarrier.1 h).resistsMutants
    |>.isGloballyEvolutionarilyStable hp₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h₀₁ : (0 : Fin (m + 4)) ≠ 1 := by simp
  have h₀₂ : (0 : Fin (m + 4)) ≠ 1 + 1 := by
    simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 4 by lia)]
  let y : StdSimplex ℝ (Fin (m + 4)) :=
    { weights := Finsupp.equivFunOnFinite.symm fun a => if a = 0 ∨ a = 1 then 1 / 2 else 0
      nonneg := fun a => by
        change (0 : ℝ) ≤ if a = 0 ∨ a = 1 then 1 / 2 else 0
        positivity
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ a : Fin (m + 4), (if a = 0 ∨ a = 1 then (1 / 2 : ℝ) else 0) = 1
        rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_or, Finset.filter_eq',
          Finset.filter_eq']
        simp [Finset.card_pair h₀₁] }
  have hy (a : Fin (m + 4)) : y.weights a = if a = 0 ∨ a = 1 then 1 / 2 else 0 := rfl
  have hgy : 1 / 4 ≤ (matching (payoffs (m + 4))).groupPayoff y y := by
    rw [groupPayoff_eq_sum]
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => ?_) (Finset.mem_univ 1))
    · rw [payoff_eq, hy, hy]
      norm_num
    · rw [payoff_eq]
      exact mul_nonneg (y.weights_nonneg _) (y.weights_nonneg _)
  have hgp : (matching (payoffs (m + 4))).groupPayoff p y = 1 / ↑(m + 4) := by
    rw [← groupPayoff_barycenter y, groupPayoff_eq_sum, groupPayoff_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weights_eq hp hp₀, StdSimplex.weights_barycenter_apply, Fintype.card_fin, one_div]
  have hne : y ≠ p := by
    rintro rfl
    have := hp₀ (1 + 1)
    rw [hy, ite_eq_right (by simp [h₀₂.symm])] at this
    exact this.false
  have h₂ := h₁ y hne
  rw [hgp] at h₂
  have h₃ : (1 : ℝ) / ↑(m + 4) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_add_left 4 m)
  linarith

/-- **The averages over time** of all shares converge to `1 / n`, for each path that uses all
types. -/
theorem tendsto_timeAverage {x : ℝ → StdSimplex ℝ (Fin n)}
    (hx : (matching (payoffs n)).IsReplicatorSolution x) (h₀ : ∀ a, 0 < (x 0).weights a)
    (a : Fin n) :
    Tendsto (fun T => T⁻¹ * ∫ t in 0..T, (x t).weights a) atTop (𝓝 (1 / n)) := by
  obtain ⟨p, ⟨hp, hp₀⟩, -⟩ := (isPermanent n).existsUnique_isNashEquilibrium
  rw [← weights_eq hp hp₀ a]
  exact (isPermanent n).tendsto_timeAverage hp hp₀ hx h₀ a

end

end GameTheoryLib.Examples.HelpInACircle
