module

public import GameTheoryLib.NormalForm.Potential.Congestion
public import GameTheoryLib.NormalForm.Potential.LogitTime

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Users who share some channels

Each of `K` users chooses one channel. The channel `c` has the cost `q c` plus `w` for each of its
users. This is a congestion game. In each step, one user is drawn and chooses a channel again, but
sometimes makes a mistake.

Another user changes the difference of the costs of two channels by at most `2 * w`. So if the noise
is at least `4 * w * K`, then `2 * K * log (K / ε)` steps are enough: the law of the play is
`ε`-close to the Gibbs law of the potential, from every start. The number of channels and the
numbers `q c` do not matter.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Example 153,
which treats congestion games with little noise.
-/

namespace GameTheoryLib.Examples.SharedChannels

@[expose] public section

open Convexity MathlibExtras StrategicGame

variable {N C : Type*} {q : C → ℝ} {w : ℝ}

/-- Each user chooses one channel. With `k` users, the channel `c` costs `q c + w * k`. -/
abbrev congestion (N : Type*) {C : Type*} (q : C → ℝ) (w : ℝ) : CongestionGame N C ℝ where
  strategy _ := C
  resources _ c := {c}
  cost c k := q c + w * k

variable [Fintype N] [DecidableEq N] [DecidableEq C]

/-- The game of the users. The payoff is minus the cost. -/
abbrev game (N : Type*) {C : Type*} [Fintype N] [DecidableEq C] (q : C → ℝ) (w : ℝ) :
    StrategicGame N ℝ where
  strategy _ := C
  payoff σ i := -(congestion N q w).playerCost σ i

omit [DecidableEq N] in
/-- A user pays `q c` for the channel `c`, and `w` for each user of it. -/
theorem playerCost_eq (σ : N → C) (i : N) : (congestion N q w).playerCost σ i =
    q (σ i) + w * ∑ l, if σ l = σ i then 1 else 0 := by
  simp [CongestionGame.playerCost, CongestionGame.load, eq_comm]

/-- Rosenthal's potential. -/
theorem isExactPotential :
    (game N q w).IsExactPotential (congestion N q w).rosenthalPotential := by
  exact (congestion N q w).isExactPotential_rosenthalPotential

/-- The payoff of the channel `a` in terms of the channels of the others. -/
private theorem payoff_deviate (ρ : (game N q w).Profile) (i : N) (a : C) :
    (game N q w).payoff (deviate ρ i a) i =
      -(q a + w * (∑ l ∈ Finset.univ.erase i, (if ρ l = a then 1 else 0) + 1)) := by
  change -(congestion N q w).playerCost (deviate ρ i a) i = _
  rw [playerCost_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), deviate_self,
    ite_eq_left rfl]
  congr 4
  exact Finset.sum_congr rfl fun l hl => by rw [deviate_of_ne ρ a (Finset.ne_of_mem_erase hl)]

/-- Each user has an influence of at most `2 * w` on each other user. -/
theorem hasInfluence (hw : 0 ≤ w) : (game N q w).HasInfluence fun _ _ => 2 * w := by
  intro i j hij σ b a a'
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩
  have h (a : C) : (game N q w).payoff (deviate (deviate σ j b) i a) i -
      (game N q w).payoff (deviate σ i a) i =
        w * ((if σ j = a then 1 else 0) - if b = a then 1 else 0) := by
    rw [payoff_deviate, payoff_deviate, ← Finset.sum_erase_add _ _ hj,
      ← Finset.sum_erase_add _ (fun l => if σ l = a then (1 : ℝ) else 0) hj,
      deviate_self]
    rw [Finset.sum_congr rfl fun l hl => by
      rw [deviate_of_ne σ b (Finset.ne_of_mem_erase hl)]]
    ring
  rw [h, h]
  split_ifs <;> linarith

variable [Fintype C] [Nonempty C]

/-- **Much noise makes the play fast.** There are `K` users. After at least `2 * K * log (K / ε)`
steps, the probability of each set of profiles is at most `ε` away from its probability in the Gibbs
law of the potential. -/
theorem abs_sum_logitLaw_sub_gibbs_le (hw : 0 ≤ w) {η : ℝ} (hη : 0 < η)
    (hwη : 4 * w * Fintype.card N ≤ η) {m : StdSimplex ℝ N}
    (hm : ∀ i, m.weights i = 1 / Fintype.card N) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 2 * Fintype.card N * Real.log (Fintype.card N / ε) ≤ n)
    (p : StdSimplex ℝ (game N q w).Profile) (s : Finset (game N q w).Profile) :
    |∑ σ ∈ s, ((game N q w).logitLaw η m p n).weights σ -
      ∑ σ ∈ s, (gibbs η (congestion N q w).rosenthalPotential).weights σ| ≤ ε := by
  refine isExactPotential.abs_sum_logitLaw_sub_gibbs_le (hasInfluence hw) hη (c := 1 / 2)
    (fun i => ?_) (by norm_num) hm hε ?_ p s
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card N := by
      exact_mod_cast Finset.card_le_univ _
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * w by linarith)
    linarith
  · convert hn using 2
    ring

end

end GameTheoryLib.Examples.SharedChannels
