module

public import GameTheoryLib.NormalForm.Potential.LogitTime

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nothing is at stake

Each of `K` players has two actions, and all payoffs are zero. In each step, one player is drawn and
throws a fair coin. At the start, all players use the same action. After a long time, all profiles
have the same probability.

By `HasInfluence.abs_sum_logitLaw_sub_le`, `K * log (K / ε)` steps are enough. Here we show that
this order is right: after `(K - 1) / 2 * log (δ * K / 8)` steps, there still is a set of profiles
whose probability is wrong by at least `1 - δ`. So no bound of the order `K * log (log K)` can hold.

The proof uses the number of players with the first action minus the number of the other players.
-/

namespace GameTheoryLib.Examples.CoinsOneByOne

@[expose] public section

open Convexity MathlibExtras StrategicGame

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The game: two actions, and all payoffs are zero. -/
abbrev game (N : Type*) : StrategicGame N ℝ where
  strategy _ := Bool
  payoff _ _ := 0

/-- At the start, all players use the first action. -/
def start (N : Type*) : (game N).Profile := fun _ => true

omit [Fintype N] in
/-- The potential is zero. -/
theorem isExactPotential : (game N).IsExactPotential fun _ => 0 := by
  intro σ i a
  simp

/-- The sign of an action. -/
private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> simp [sign]

/-- The number of players with the first action minus the number of the others. -/
private def excess (σ : (game N).Profile) : ℝ := ∑ i, sign (σ i)

private theorem excess_deviate (σ : (game N).Profile) (i : N) (b : (game N).strategy i) :
    excess (deviate σ i b) = excess σ - sign (σ i) + sign b := by
  unfold excess
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun i => sign (σ i)) (Finset.mem_univ i), deviate_self,
    add_sub_cancel_right]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [deviate_of_ne _ _ (Finset.ne_of_mem_erase hj)]

private theorem gibbs_avg (η : ℝ) (f : Bool → ℝ) :
    (gibbs η fun _ : Bool => (0 : ℝ)).iConvexComb f = (f true + f false) / 2 := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  simp only [gibbs_weights_eq, Fintype.sum_bool, zero_div, Real.exp_zero]
  ring

variable {m : StdSimplex ℝ N} {η : ℝ}

/-- One step on average: the player `i` with a fair coin. -/
private theorem step_avg (hm : ∀ i, m.weights i = 1 / Fintype.card N) (σ : (game N).Profile)
    (f : (game N).Profile → ℝ) : ((game N).logitStep η m σ).iConvexComb f =
      (∑ i, (f (deviate σ i true) + f (deviate σ i false)) / 2) / Fintype.card N := by
  rw [iConvexComb_logitStep, iConvexComb_eq_univ_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm, show (gibbs η fun a => (game N).payoff (deviate σ i a) i).iConvexComb
    (fun a => f (deviate σ i a)) = (f (deviate σ i true) + f (deviate σ i false)) / 2 from
      gibbs_avg η fun a => f (deviate σ i a)]
  ring

private theorem step_excess [Nonempty N] (hm : ∀ i, m.weights i = 1 / Fintype.card N)
    (σ : (game N).Profile) : ((game N).logitStep η m σ).iConvexComb excess =
      (1 - 1 / Fintype.card N) * excess σ := by
  have hK : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [step_avg hm]
  have h (i : N) : (excess (deviate σ i true) + excess (deviate σ i false)) / 2 =
      excess σ - sign (σ i) := by
    rw [excess_deviate, excess_deviate]
    simp only [sign]
    norm_num
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show ∑ i, sign (σ i) = excess σ from rfl]
  field_simp

private theorem step_excess_sq [Nonempty N] (hm : ∀ i, m.weights i = 1 / Fintype.card N)
    (σ : (game N).Profile) : ((game N).logitStep η m σ).iConvexComb (fun σ => excess σ ^ 2) =
      (1 - 2 / Fintype.card N) * excess σ ^ 2 + 2 := by
  have hK : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [step_avg hm]
  have h (i : N) : (excess (deviate σ i true) ^ 2 + excess (deviate σ i false) ^ 2) / 2 =
      excess σ ^ 2 + 2 - 2 * excess σ * sign (σ i) := by
    rw [excess_deviate, excess_deviate]
    have h₁ := sign_sq (σ i)
    rw [show sign true = 1 from rfl, show sign false = -1 from rfl]
    linear_combination h₁
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [show ∑ i, sign (σ i) = excess σ from rfl]
  field_simp
  ring

omit [Fintype N] [DecidableEq N] in
private theorem avg_affine (p : StdSimplex ℝ (game N).Profile) (f : (game N).Profile → ℝ)
    (a b : ℝ) : p.iConvexComb (fun σ => a * f σ + b) = a * p.iConvexComb f + b := by
  rw [iConvexComb_add_const, iConvexComb_const_mul]

private theorem avg_excess [Nonempty N] (hm : ∀ i, m.weights i = 1 / Fintype.card N) (n : ℕ) :
    ((game N).logitLaw η m (StdSimplex.single (start N)) n).iConvexComb excess =
      Fintype.card N * (1 - 1 / Fintype.card N) ^ n := by
  induction n with
  | zero => simp [excess, start, sign]
  | succ n ih =>
    rw [logitLaw_succ, ← iConvexComb_assoc]
    simp only [step_excess hm]
    rw [iConvexComb_const_mul, ih, pow_succ]
    ring

private theorem avg_excess_sq_le [Nontrivial N] (hm : ∀ i, m.weights i = 1 / Fintype.card N)
    (n : ℕ) : ((game N).logitLaw η m (StdSimplex.single (start N)) n).iConvexComb
      (fun σ => excess σ ^ 2) ≤
        Fintype.card N + (Fintype.card N * (1 - 1 / Fintype.card N) ^ n) ^ 2 := by
  have hK : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast Fintype.one_lt_card (α := N)
  have hK₀ : (0 : ℝ) < Fintype.card N := by linarith
  induction n with
  | zero => simp [excess, start, sign]
  | succ n ih =>
    rw [logitLaw_succ, ← iConvexComb_assoc]
    simp only [step_excess_sq hm]
    rw [avg_affine]
    have h₁ : (0 : ℝ) ≤ 1 - 2 / Fintype.card N := by
      rw [sub_nonneg, div_le_one hK₀]
      exact hK
    have h₂ := mul_le_mul_of_nonneg_left ih h₁
    set M := (Fintype.card N : ℝ) * (1 - 1 / Fintype.card N) ^ n
    have h₃ : (Fintype.card N * (1 - 1 / Fintype.card N) ^ (n + 1) : ℝ) ^ 2 =
        (1 - 2 / Fintype.card N) * M ^ 2 + (M / Fintype.card N) ^ 2 := by
      rw [show (Fintype.card N * (1 - 1 / Fintype.card N) ^ (n + 1) : ℝ) =
        (1 - 1 / Fintype.card N) * M by rw [pow_succ]; ring]
      field_simp
      ring
    have h₄ : (1 - 2 / Fintype.card N : ℝ) * Fintype.card N = Fintype.card N - 2 := by
      field_simp
    rw [h₃]
    linarith [sq_nonneg (M / Fintype.card N)]

/-- In the stationary law, the average of the square is `K`. -/
private theorem gibbs_excess_sq [Nonempty N] :
    (gibbs η fun _ : (game N).Profile => (0 : ℝ)).iConvexComb (fun σ => excess σ ^ 2) =
      Fintype.card N := by
  have hK : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let m : StdSimplex ℝ N := gibbs 1 fun _ => 0
  have hm (i : N) : m.weights i = 1 / Fintype.card N := by simp [m, partitionFunction]
  have h := congrArg (fun p => p.iConvexComb fun σ : (game N).Profile => excess σ ^ 2)
    (isExactPotential (N := N).gibbs_iConvexComb_logitStep η m)
  rw [← iConvexComb_assoc] at h
  simp only [step_excess_sq hm] at h
  rw [avg_affine] at h
  field_simp at h
  linarith

omit [Fintype N] [DecidableEq N] in
/-- Chebyshev's bound for the set where `f` is far away from `c`. -/
private theorem sum_le_of_sq [Finite N] (p : StdSimplex ℝ (game N).Profile)
    {f : (game N).Profile → ℝ} {t V : ℝ} (ht : 0 < t) (hV : p.iConvexComb f ≤ V) (hf : ∀ σ, 0 ≤ f σ)
    {s : Finset (game N).Profile} (hs : ∀ σ ∈ s, t ≤ f σ) : ∑ σ ∈ s, p.weights σ ≤ V / t := by
  classical
  let := Fintype.ofFinite N
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans ?_ hV
  rw [iConvexComb_eq_univ_sum]
  exact (Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hs σ hσ)
    (p.weights_nonneg σ)).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun σ _ _ => mul_nonneg (p.weights_nonneg σ) (hf σ))

/-- **The start is still visible.** There are `K ≥ 2` players. After at most
`(K - 1) / 2 * log (δ * K / 8)` steps, there is a set of profiles whose probability is larger than
in the stationary law by at least `1 - δ`. -/
theorem exists_le_sum_logitLaw_sub [Nontrivial N] (hm : ∀ i, m.weights i = 1 / Fintype.card N)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : n ≤ ((Fintype.card N : ℝ) - 1) / 2 * Real.log (δ * Fintype.card N / 8)) :
    ∃ s : Finset (game N).Profile, 1 - δ ≤
      ∑ σ ∈ s, ((game N).logitLaw η m (StdSimplex.single (start N)) n).weights σ -
        ∑ σ ∈ s, (gibbs η fun _ : (game N).Profile => (0 : ℝ)).weights σ := by
  classical
  have hK : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast Fintype.one_lt_card (α := N)
  set K : ℝ := (Fintype.card N : ℝ)
  have hK₀ : 0 < K := by linarith
  set M := K * (1 - 1 / K) ^ n with hM
  have hr : 0 < 1 - 1 / K := by
    rw [sub_pos, div_lt_one hK₀]
    linarith
  have hM₀ : 0 < M := by positivity
  set p := (game N).logitLaw η m (StdSimplex.single (start N)) n
  set q := gibbs η fun _ : (game N).Profile => (0 : ℝ)
  let s : Finset (game N).Profile := {σ | M / 2 < excess σ}
  have hq : ∑ σ ∈ s, q.weights σ ≤ K / (M / 2) ^ 2 :=
    sum_le_of_sq q (by positivity) gibbs_excess_sq.le (fun _ => sq_nonneg _) fun σ hσ => by
      have : M / 2 < excess σ := (Finset.mem_filter.1 hσ).2
      exact pow_le_pow_left₀ (by positivity) this.le 2
  have hvar : p.iConvexComb (fun σ => (excess σ - M) ^ 2) ≤ K := by
    have h₁ : p.iConvexComb (fun σ => (excess σ - M) ^ 2) =
        p.iConvexComb (fun σ => excess σ ^ 2) + (-(2 * M) * p.iConvexComb excess + M ^ 2) := by
      rw [← avg_affine, ← iConvexComb_add]
      congr 1
      funext σ
      ring
    rw [h₁, avg_excess hm n]
    linarith [avg_excess_sq_le (η := η) hm n]
  have hp : ∑ σ ∈ sᶜ, p.weights σ ≤ K / (M / 2) ^ 2 :=
    sum_le_of_sq p (by positivity) hvar (fun _ => sq_nonneg _) fun σ hσ => by
      have : excess σ ≤ M / 2 := by simpa [s] using hσ
      rw [← neg_sq (excess σ - M)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have htot := Finset.sum_add_sum_compl s p.weights
  rw [p.total_of_fintype] at htot
  -- The bound for the second moment is small enough.
  have hexp : Real.exp (-(1 / (K - 1))) ≤ 1 - 1 / K := by
    have h₁ : 1 - 1 / K = (1 / (K - 1) + 1)⁻¹ := by
      have h₂ : K - 1 ≠ 0 := by linarith
      have h₃ : K ≠ 0 := hK₀.ne'
      rw [show 1 / (K - 1) + 1 = K / (K - 1) by field_simp; ring, inv_div, sub_div, div_self h₃]
    rw [h₁, Real.exp_neg]
    exact inv_anti₀ (by have : 0 < K - 1 := by linarith
                        positivity) (Real.add_one_le_exp _)
  have hpow : 8 / (δ * K) ≤ ((1 - 1 / K) ^ n) ^ 2 := by
    have h₁ : Real.exp (-(1 / (K - 1))) ^ n ≤ (1 - 1 / K) ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp n
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 2)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← inv_div,
      ← Real.exp_log (show 0 < δ * K / 8 by positivity), ← Real.exp_neg, Real.exp_le_exp]
    have h₂ : (0 : ℝ) < K - 1 := by linarith
    have h₃ : 2 * (n : ℝ) / (K - 1) ≤ Real.log (δ * K / 8) := by
      rw [div_le_iff₀ h₂]
      linarith
    have h₄ : ((2 : ℕ) : ℝ) * ((n : ℝ) * -(1 / (K - 1))) = -(2 * (n : ℝ) / (K - 1)) := by
      push_cast
      ring
    rw [h₄]
    linarith
  have hfin : K / (M / 2) ^ 2 ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hpow (show 0 ≤ δ * K ^ 2 / 8 by positivity)
    have h₂ : δ * K ^ 2 / 8 * (8 / (δ * K)) = K := by field_simp
    rw [h₂] at h₁
    calc K ≤ _ := h₁
      _ = δ / 2 * (M / 2) ^ 2 := by rw [hM]; ring
  exact ⟨s, by linarith⟩

end

end GameTheoryLib.Examples.CoinsOneByOne
