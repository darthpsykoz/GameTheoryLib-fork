module

public import GameTheoryLib.NormalForm.Partnership

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Relays that share a reward

Several relays help to deliver a message. Each of them chooses an effort between zero and one. The
probability of a delivery is the average effort, and a delivery is worth one unit. The effort `x`
costs `x ^ 2 / n` for each of the `n` relays.

The efficient effort is `1 / 2`. If the relays share the reward equally, then they only choose the
effort `1 / (2 n)`. For at least two relays, no other way to share the reward gives efficient
efforts.
-/

namespace GameTheoryLib.Examples.SharedRelays

public section

variable (N : Type*) [Fintype N]

/-- The label `true` is a delivery, and `false` is a loss. -/
@[expose]
noncomputable def relays : Partnership N Bool where
  efforts _ := Set.Icc 0 1
  output s := if s then 1 else 0
  law a s := if s then (∑ i, a i) / Fintype.card N else 1 - (∑ i, a i) / Fintype.card N
  cost _ x := x ^ 2 / Fintype.card N

/-- All relays choose the same effort. -/
@[expose]
def same {x : ℝ} (hx : x ∈ Set.Icc 0 1) : (i : N) → (relays N).efforts i := fun _ => ⟨x, hx⟩

/-- The effort `1 / 2` of each relay is efficient. -/
theorem isEfficient_half : (relays N).IsEfficient (same N (x := 1 / 2) (by norm_num)) := by
  intro b
  have hw (a : N → ℝ) : (relays N).welfare a = ∑ i, (a i - a i ^ 2) / Fintype.card N := by
    simp only [Partnership.welfare, relays, Fintype.sum_bool, ite_true, Bool.false_eq_true,
      ite_false, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [hw, hw]
  refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [same]
  nlinarith [sq_nonneg ((b i : ℝ) - 1 / 2)]

variable [DecidableEq N]

private theorem sum_update (a : N → ℝ) (i : N) (x : ℝ) :
    ∑ j, Function.update a i x j = ∑ j, a j + (x - a i) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ a (Finset.mem_univ i)]
  ring

/-- If the relays share the reward equally, then the effort `1 / (2 n)` of each relay is an
equilibrium. -/
theorem isNashEquilibrium_equal_shares [Nonempty N] {y : ℝ} (hy : y ∈ Set.Icc 0 1)
    (h : y = 1 / (2 * Fintype.card N)) :
    ((relays N).game fun _ s =>
      (relays N).output s / Fintype.card N).toStrategicGame.IsNashEquilibrium (same N hy) := by
  intro i ⟨x, hx₀⟩
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  refine (Partnership.payoff_deviate _ (same N hy) i ⟨x, hx₀⟩).trans_le ?_
  change _ ≤ ∑ s, (relays N).law (fun _ => y) s * _ - (relays N).cost i y
  simp only [relays, same, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sum_update,
    zero_div, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hx := div_nonneg (sq_nonneg (x - y)) hn.le
  have hy' : 2 * y / Fintype.card N = 1 / Fintype.card N * (1 / Fintype.card N) := by
    rw [h]
    field_simp
  have : (Fintype.card N * y + (x - y)) / Fintype.card N * (1 / Fintype.card N) -
      x ^ 2 / Fintype.card N = Fintype.card N * y / Fintype.card N * (1 / Fintype.card N) -
        y ^ 2 / Fintype.card N - (x - y) ^ 2 / Fintype.card N := by
    linear_combination (-(x - y)) * hy'
  linarith

/-- For at least two relays, no way to share the reward gives efficient efforts. -/
theorem not_isNashEquilibrium_half [Nontrivial N] {share : N → Bool → ℝ}
    (hb : (relays N).IsBalanced share) :
    ¬ ((relays N).game share).toStrategicGame.IsNashEquilibrium
      (same N (x := 1 / 2) (by norm_num)) := by
  intro h
  have hn : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨i, -⟩ := exists_pair_ne N
  have := (isEfficient_half N).marginal_cost_eq_zero h hb
    (fun i => Icc_mem_nhds (by norm_num [same]) (by norm_num [same]))
    (θ := fun a => (∑ i, a i) / Fintype.card N) (ψ := fun s y => if s then y else 1 - y)
    (fun b s => rfl) (ψ' := fun s => if s then 1 else -1)
    (fun s => by
      cases s
      · simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' _)
      · simpa using hasDerivAt_id' _)
    (t := fun _ => 1 / Fintype.card N) (fun _ => one_div_ne_zero hn)
    (fun i => by
      simp only [sum_update]
      exact HasDerivAt.div_const
        (HasDerivAt.const_add _ (HasDerivAt.sub_const _ (hasDerivAt_id' _))) _)
    (c := fun i => 1 / Fintype.card N)
    (fun i => by
      have := HasDerivAt.div_const (hasDerivAt_pow 2 (1 / 2 : ℝ)) (Fintype.card N : ℝ)
      norm_num at this
      simpa [relays, same] using this) i
  exact one_div_ne_zero hn this

end

end GameTheoryLib.Examples.SharedRelays
