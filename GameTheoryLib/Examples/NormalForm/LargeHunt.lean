module

public import GameTheoryLib.NormalForm.Potential.LogitTime

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A large hunt

There are `2 * r` players. Each player hunts the stag or a hare. A hare gives the payoff `1`. The
stag gives the payoff `4` to each of its hunters, but only if more than half of all players hunt it.
All payoffs are between `0` and `4`, for each number of players.

The players sometimes make mistakes, with the noise `η ≤ 1 / 4`. After a long time, more than half
of them hunt the stag with a probability of at least `3 / 4`. But let all players start with hares.
Then even after `exp (2 * r) / 4` steps, this probability is at most `1 / 4`. So the time is
exponential in the number of players: the play must pass a profile where exactly half of the players
hunt the stag, and there the potential is low.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Proposition 152
and Example 153. For little noise, they state a time of the order `K * log (log K)` for `K` players.
-/

namespace GameTheoryLib.Examples.LargeHunt

@[expose] public section

open Convexity MathlibExtras StrategicGame

variable {N : Type*} [Fintype N] {r : ℕ}

/-- The number of players who hunt the stag. -/
def hunters (σ : N → Bool) : ℕ := ∑ i, if σ i then 1 else 0

/-- The game: `true` stands for the stag. It needs more than `r` hunters. -/
abbrev game (N : Type*) [Fintype N] (r : ℕ) : StrategicGame N ℝ where
  strategy _ := Bool
  payoff σ i := if σ i then (if r < hunters σ then 4 else 0) else 1

/-- The potential. Each hunter after the first `r` adds `4`, and each hare adds `1`. -/
def potential (r : ℕ) (σ : N → Bool) : ℝ :=
  4 * (hunters σ - r : ℕ) + (Fintype.card N - hunters σ)

/-- All players hunt a hare. -/
def hares (N : Type*) [Fintype N] (r : ℕ) : (game N r).Profile := fun _ => false

/-- The profiles where the hunt is successful. -/
def success (N : Type*) [Fintype N] [DecidableEq N] (r : ℕ) : Finset (N → Bool) :=
  {σ | r < hunters σ}

private theorem hunters_le (σ : N → Bool) : hunters σ ≤ Fintype.card N := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  split_ifs <;> norm_num

variable [DecidableEq N]

private theorem hunters_deviate (σ : (game N r).Profile) (i : N) (a : Bool) :
    hunters (deviate σ i a) =
      ∑ j ∈ Finset.univ.erase i, (if σ j then 1 else 0) + if a then 1 else 0 := by
  unfold hunters
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), deviate_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [deviate_of_ne _ _ (Finset.ne_of_mem_erase hj)]

/-- The game has an exact potential. -/
theorem isExactPotential : (game N r).IsExactPotential (potential r) := by
  intro σ i a
  -- Compare both profiles with the profile where `i` hunts a hare.
  have key (b : Bool) : potential r (deviate (G := game N r) σ i b) -
      (game N r).payoff (deviate σ i b) i =
        4 * ((∑ j ∈ Finset.univ.erase i, (if σ j then 1 else 0) : ℕ) - r : ℕ) +
          (Fintype.card N - (∑ j ∈ Finset.univ.erase i, (if σ j then 1 else 0) : ℕ)) - 1 := by
    simp only [potential, hunters_deviate, deviate_self]
    set k := ∑ j ∈ Finset.univ.erase i, (if σ j then 1 else 0)
    cases b
    · simp
    · by_cases h : r < k + 1
      · have h' : k + 1 - r = (k - r) + 1 := by omega
        simp only [ite_true, h, h']
        push_cast
        ring
      · have h₁ : k + 1 - r = 0 := by omega
        have h₂ : k - r = 0 := by omega
        simp only [ite_true, h, ite_false, h₁, h₂]
        push_cast
        ring
  have h₁ := key a
  have h₂ := key (σ i)
  rw [deviate_eq_self] at h₂
  linarith

private theorem card_profiles (hN : Fintype.card N = 2 * r) :
    (Fintype.card (N → Bool) : ℝ) = 4 ^ r := by
  rw [Fintype.card_fun, Fintype.card_bool, hN, pow_mul]
  norm_num

/-- `4 * exp (-4) ≤ exp (-2)`. -/
private theorem four_mul_exp_le : 4 * Real.exp (-4) ≤ Real.exp (-2) := by
  have h₁ : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 4 * Real.exp (-4) ≤ Real.exp 2 * Real.exp (-4) :=
        mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = Real.exp (-2) := by rw [← Real.exp_add]; norm_num

/-- With little noise, a low potential makes up for the number of profiles. -/
private theorem card_mul_exp_le {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 4) :
    (4 : ℝ) ^ r * Real.exp (-r / η) ≤ Real.exp (-(2 * r)) := by
  have h₁ : -(r : ℝ) / η ≤ r * -4 := by
    rw [div_le_iff₀ hη]
    have := mul_le_mul_of_nonneg_left hη₁ (Nat.cast_nonneg (α := ℝ) r)
    linarith
  calc (4 : ℝ) ^ r * Real.exp (-r / η) ≤ 4 ^ r * Real.exp (r * -4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h₁) (by positivity)
    _ = (4 * Real.exp (-4)) ^ r := by rw [Real.exp_nat_mul, mul_pow]
    _ ≤ Real.exp (-2) ^ r := pow_le_pow_left₀ (by positivity) four_mul_exp_le r
    _ = Real.exp (-(2 * r)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **The way to the stag takes a long time.** All `2 * r` players start with hares. After `n`
steps, the hunt is successful with a probability of at most `n * exp (-(2 * r))`. -/
theorem sum_logitLaw_success_le (hN : Fintype.card N = 2 * r) {η : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1 / 4) (m : StdSimplex ℝ N) (n : ℕ) :
    ∑ σ ∈ success N r, ((game N r).logitLaw η m (StdSimplex.single (hares N r)) n).weights σ ≤
      n * Real.exp (-(2 * r)) := by
  have h₀ : hunters (hares N r) = 0 := by simp [hunters, hares]
  have h := (isExactPotential (N := N) (r := r)).sum_logitLaw_single_le η m
    (σ := hares N r) (B := success N r) (D := {σ | hunters σ = r}) (by simp [success, h₀])
    (fun τ h₁ h₂ i a => by
      simp only [success, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂ ⊢
      have h₃ := hunters_deviate τ i a
      have h₄ := hunters_deviate τ i (τ i)
      rw [deviate_eq_self] at h₄
      have h₅ : (if a then 1 else 0) ≤ 1 := by split_ifs <;> norm_num
      omega) n
  refine h.trans (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg)
  refine le_trans ?_ (card_mul_exp_le hη hη₁)
  rw [← card_profiles hN, ← nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-r / η)) fun τ hτ => ?_).trans
    (nsmul_le_nsmul_left (Real.exp_pos _).le (Finset.card_le_univ _))
  have hτ' : hunters τ = r := (Finset.mem_filter.1 hτ).2
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  rw [potential, potential, hτ', h₀, hN]
  push_cast
  simp only [Nat.sub_self, Nat.zero_sub, Nat.cast_zero]
  ring

/-- **In the long run, the hunt is successful** with a probability of at least
`1 - exp (-(4 * r))`. -/
theorem le_sum_gibbs_success (hN : Fintype.card N = 2 * r) {η : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1 / 4) : 1 - Real.exp (-(4 * r)) ≤
      ∑ σ ∈ success N r, (gibbs η (potential r)).weights σ := by
  have htot := Finset.sum_add_sum_compl (success N r) (gibbs η (potential r)).weights
  rw [(gibbs η (potential r)).total_of_fintype] at htot
  let stag : N → Bool := fun _ => true
  have hstag : potential r stag = 4 * r := by
    have : hunters stag = 2 * r := by simp [hunters, stag, hN]
    rw [potential, this, hN, show 2 * r - r = r by omega]
    ring
  have hle (σ : N → Bool) (hσ : σ ∈ (success N r)ᶜ) :
      (gibbs η (potential r)).weights σ ≤ Real.exp (-r / η) * Real.exp (-r / η) := by
    have hσ' : hunters σ ≤ r := by simpa [success] using hσ
    have hpot : potential r σ ≤ 2 * r := by
      rw [potential, Nat.sub_eq_zero_of_le hσ', hN]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (hunters σ)]
    rw [gibbs_weights_eq, div_le_iff₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _)
      Finset.univ_nonempty)]
    calc Real.exp (potential r σ / η) ≤ Real.exp (2 * r / η) :=
          Real.exp_le_exp.2 (div_le_div_of_nonneg_right hpot hη.le)
      _ = Real.exp (-r / η) * Real.exp (-r / η) * Real.exp (potential r stag / η) := by
          rw [hstag, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun σ => Real.exp (potential r σ / η))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ stag)) (by positivity)
  have hsum : ∑ σ ∈ (success N r)ᶜ, (gibbs η (potential r)).weights σ ≤ Real.exp (-(4 * r)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ((nsmul_le_nsmul_left (by positivity)
      (Finset.card_le_univ _)).trans ?_)
    rw [nsmul_eq_mul, card_profiles hN]
    have h₁ := card_mul_exp_le (r := r) hη hη₁
    have h₂ : (1 : ℝ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
    have h₃ : Real.exp (-r / η) ≤ Real.exp (-(2 * r)) :=
      (le_mul_of_one_le_left (Real.exp_pos _).le h₂).trans h₁
    calc (4 : ℝ) ^ r * (Real.exp (-r / η) * Real.exp (-r / η))
        = 4 ^ r * Real.exp (-r / η) * Real.exp (-r / η) := by ring
      _ ≤ Real.exp (-(2 * r)) * Real.exp (-(2 * r)) :=
          mul_le_mul h₁ h₃ (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(4 * r)) := by rw [← Real.exp_add]; congr 1; ring
  linarith

/-- **The time is exponential in the number of players.** There are `2 * r ≥ 2` players, and the
noise is at most `1 / 4`. In the Gibbs law, the hunt is successful with a probability of at least
`3 / 4`. But if all start with hares, then the probability is at most `1 / 4` during the first
`exp (2 * r) / 4` steps. -/
theorem exponential_time (hN : Fintype.card N = 2 * r) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1 / 4) (m : StdSimplex ℝ N) :
    3 / 4 ≤ ∑ σ ∈ success N r, (gibbs η (potential r)).weights σ ∧
      ∀ n : ℕ, n ≤ Real.exp (2 * r) / 4 → ∑ σ ∈ success N r,
        ((game N r).logitLaw η m (StdSimplex.single (hares N r)) n).weights σ ≤ 1 / 4 := by
  constructor
  · refine le_trans ?_ (le_sum_gibbs_success hN hη hη₁)
    have h₁ : Real.exp (-(4 * r)) ≤ Real.exp (-4) := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      exact Real.exp_le_exp.2 (by linarith)
    have h₂ : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith [four_mul_exp_le]
  · intro n hn
    refine (sum_logitLaw_success_le hN hη hη₁ m n).trans ?_
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

end

end GameTheoryLib.Examples.LargeHunt
