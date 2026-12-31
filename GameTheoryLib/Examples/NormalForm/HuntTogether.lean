module

public import GameTheoryLib.NormalForm.Potential.LogitPlay

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hunting together

Each player hunts the stag or a hare. A hare gives the payoff `h`. The stag gives the payoff `v` to
each player, but only if all players hunt it. With `0 < h < v`, there are two pure equilibria: all
hunt the stag, or all hunt a hare. The first one is better for everybody.

But if the players sometimes make mistakes, then after a long time they mostly hunt hares if
`v < n * h`, where `n` is the number of players. They mostly hunt the stag if `v > n * h`.
-/

namespace GameTheoryLib.Examples.HuntTogether

@[expose] public section

open Convexity Filter StrategicGame

variable {N : Type*} [Fintype N] {v h : ℝ}

/-- The game: `true` stands for the stag. -/
abbrev game (N : Type*) [Fintype N] (v h : ℝ) : StrategicGame N ℝ where
  strategy _ := Bool
  payoff σ i := if σ i then (if ∀ j, σ j = true then v else 0) else h

/-- All players choose the same action. -/
def all (N : Type*) [Fintype N] (v h : ℝ) (b : Bool) : (game N v h).Profile := fun _ => b

/-- The potential: the value of the stag, if all players hunt it, plus the values of all hares. -/
def potential (v h : ℝ) (σ : N → Bool) : ℝ :=
  (if ∀ j, σ j = true then v else 0) + ∑ i, if σ i then 0 else h

/-- The potential is at most the larger one of `v` and `n * h`. Only two profiles reach it. -/
private theorem potential_lt (hh : 0 < h) {σ : (game N v h).Profile} (h₁ : σ ≠ all N v h true)
    (h₀ : σ ≠ all N v h false) : potential v h σ < Fintype.card N * h := by
  have hs : ¬∀ j, σ j = true := fun hall => h₁ (funext hall)
  obtain ⟨i, hi⟩ : ∃ i, σ i = true := by
    by_contra! hall
    exact h₀ (funext fun i => Bool.eq_false_iff.2 (hall i))
  rw [potential, ite_eq_right hs, zero_add, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa [hi] using hh⟩
  split_ifs
  exacts [hh.le, le_rfl]

private theorem potential_stag : potential v h (all N v h true) = v := by
  simp [potential, all]

private theorem potential_hare [Nonempty N] :
    potential v h (all N v h false) = Fintype.card N * h := by
  simp [potential, all]

variable [DecidableEq N]

/-- The game has an exact potential. -/
theorem isExactPotential : (game N v h).IsExactPotential (potential v h) := by
  intro σ i a
  have hsum : ∑ j, (if deviate σ i a j then 0 else h) - ∑ j, (if σ j then 0 else h) =
      (if a then 0 else h) - if σ i then 0 else h := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [deviate_self]
    · intro j _ hj
      rw [deviate_of_ne _ _ hj, sub_self]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have hpay (τ : N → Bool) : (game N v h).payoff τ i =
      (if ∀ j, τ j = true then v else 0) + if τ i then 0 else h := by
    by_cases hi : τ i = true
    · simp [hi]
    · have : ¬∀ j, τ j = true := fun hall => hi (hall i)
      simp [hi, this]
  rw [hpay, hpay, potential, potential, deviate_self]
  linarith

/-- If all hunt the stag, then this is an equilibrium. -/
theorem isNashEquilibrium_stag (hhv : h ≤ v) :
    (game N v h).IsNashEquilibrium (all N v h true) := by
  rintro i (_ | _)
  · simpa [game, all] using hhv
  · exact le_of_eq (congrArg (fun τ => (game N v h).payoff τ i)
      (deviate_eq_self (all N v h true) i))

/-- If all hunt a hare, then this is an equilibrium. There are at least two players. -/
theorem isNashEquilibrium_hare [Nontrivial N] (hh : 0 ≤ h) :
    (game N v h).IsNashEquilibrium (all N v h false) := by
  rintro i (_ | _)
  · exact le_of_eq (congrArg (fun τ => (game N v h).payoff τ i)
      (deviate_eq_self (all N v h false) i))
  · obtain ⟨j, hj⟩ := exists_ne i
    have : ¬∀ k, deviate (all N v h false) i true k = true := fun hall => by
      have := hall j
      rw [deviate_of_ne _ _ hj] at this
      exact Bool.false_ne_true this
    simp only [game, this, deviate_self]
    simpa [all] using hh

private theorem exists_eventually {b : Bool} (hb : ∀ σ, σ ≠ all N v h b →
    potential v h σ < potential v h (all N v h b)) {m : StdSimplex ℝ N}
    (hm : ∀ i, 0 < m.weights i) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ p, ∀ᶠ n in atTop,
      1 - ε < ((game N v h).logitLaw η m p n).weights (all N v h b) := by
  classical
  obtain ⟨η₀, hη₀, H⟩ :=
    (isExactPotential (N := N) (v := v) (h := h)).exists_forall_eventually_lt hm hε
  refine ⟨η₀, hη₀, fun η h₀ h₁ p => (H η h₀ h₁ p).mono fun n hn => ?_⟩
  have hset : ({σ | ∀ τ : N → Bool, potential v h τ ≤ potential v h σ} : Finset (N → Bool)) =
      {all N v h b} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hσ => ?_, ?_⟩
    · by_contra hne
      exact (hb σ hne).not_ge (hσ _)
    · rintro rfl τ
      by_cases hτ : τ = all N v h b
      · rw [hτ]
      · exact (hb τ hτ).le
  rwa [hset, Finset.sum_singleton] at hn

/-- **Few mistakes lead to hares** if `v < n * h`. After a long time, all players hunt a hare with a
probability close to one, from every start. This is true although all players prefer the stag if
`h < v`. -/
theorem exists_eventually_hare (hh : 0 < h) (hv : v < Fintype.card N * h) {m : StdSimplex ℝ N}
    (hm : ∀ i, 0 < m.weights i) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ p, ∀ᶠ n in atTop,
      1 - ε < ((game N v h).logitLaw η m p n).weights (all N v h false) := by
  have hN : Nonempty N := by
    by_contra hN
    rw [not_nonempty_iff] at hN
    simpa using m.total_of_fintype
  refine exists_eventually (fun σ hσ => ?_) hm hε
  rw [potential_hare]
  by_cases h₁ : σ = all N v h true
  · rwa [h₁, potential_stag]
  · exact potential_lt hh h₁ hσ

/-- **Few mistakes lead to the stag** if `v > n * h`. After a long time, all players hunt the stag
with a probability close to one, from every start. -/
theorem exists_eventually_stag (hh : 0 < h) (hv : Fintype.card N * h < v) {m : StdSimplex ℝ N}
    (hm : ∀ i, 0 < m.weights i) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ p, ∀ᶠ n in atTop,
      1 - ε < ((game N v h).logitLaw η m p n).weights (all N v h true) := by
  have hN : Nonempty N := by
    by_contra hN
    rw [not_nonempty_iff] at hN
    simpa using m.total_of_fintype
  refine exists_eventually (fun σ hσ => ?_) hm hε
  rw [potential_stag]
  by_cases h₀ : σ = all N v h false
  · rwa [h₀, potential_hare]
  · exact (potential_lt hh hσ h₀).trans hv

end

end GameTheoryLib.Examples.HuntTogether
