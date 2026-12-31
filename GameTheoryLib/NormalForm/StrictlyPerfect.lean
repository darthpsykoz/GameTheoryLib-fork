module

public import GameTheoryLib.NormalForm.Perfect

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strictly perfect equilibria

A perfect equilibrium is a limit of equilibria for *some* small mistakes. A strictly perfect
equilibrium is close to equilibria for *all* small mistakes. So we do not have to know which
mistakes are likely.

* Every strictly perfect equilibrium is perfect.
* If a finite game has only one Nash equilibrium, then it is strictly perfect.

There are games without a strictly perfect equilibrium, see
`GameTheoryLib.Examples.NormalForm.MistakesDecide`.

The concept is due to Okada, *On stability of perfect equilibrium points*, International Journal of
Game Theory 10 (1981). The proofs here are our own.
-/

namespace GameTheoryLib.StrategicGame

open Convexity Filter MathlibExtras
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N]

public section

/-- A **strictly perfect equilibrium** is arbitrarily close to an equilibrium of each perturbed
game in which the smallest allowed probabilities are small enough. -/
@[expose] def IsStrictlyPerfectEquilibrium (G : StrategicGame N ℝ) (μ : G.mixedExtension.Profile) :
    Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ ε : ∀ i, G.strategy i → ℝ, (∀ i a, 0 < ε i a) → (∀ i a, ε i a < δ) →
    ∃ ν, G.IsPerturbedEquilibrium ε ν ∧ ∀ i a, |(ν i).weights a - (μ i).weights a| < η

variable {G : StrategicGame N ℝ} {μ : G.mixedExtension.Profile}

/-- **Every strictly perfect equilibrium is perfect.** -/
theorem IsStrictlyPerfectEquilibrium.isPerfectEquilibrium (h : G.IsStrictlyPerfectEquilibrium μ) :
    G.IsPerfectEquilibrium μ := by
  let η (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hη (k : ℕ) : 0 < η k := by positivity
  have hlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose δ hδ h using fun k => h (η k) (hη k)
  have hmin (k : ℕ) : 0 < min (η k) (δ k) := lt_min (hη k) (hδ k)
  choose ν hν hclose using fun k => h k (fun _ _ => min (η k) (δ k) / 2)
    (fun _ _ => half_pos (hmin k)) fun _ _ => (half_lt_self (hmin k)).trans_le (min_le_right _ _)
  refine ⟨fun k _ _ => min (η k) (δ k) / 2, ν, fun k _ _ => half_pos (hmin k), fun i a => ?_, hν,
    fun i a => ?_⟩
  · exact squeeze_zero (fun k => (half_pos (hmin k)).le)
      (fun k => (half_le_self (hmin k).le).trans (min_le_left _ _)) hlim
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hlim)
    rw [Real.dist_eq]
    exact (hclose k i a).le

variable [∀ i, Finite (G.strategy i)]

/-- Strictly perfect equilibria are Nash equilibria. -/
theorem IsStrictlyPerfectEquilibrium.isNashEquilibrium (h : G.IsStrictlyPerfectEquilibrium μ) :
    G.mixedExtension.IsNashEquilibrium μ :=
  h.isPerfectEquilibrium.isNashEquilibrium

/-- **The only Nash equilibrium of a finite game is strictly perfect.** -/
theorem isStrictlyPerfectEquilibrium_of_forall_eq [∀ i, Nonempty (G.strategy i)]
    (h : ∀ ν, G.mixedExtension.IsNashEquilibrium ν → ν = μ) :
    G.IsStrictlyPerfectEquilibrium μ := by
  let (i : N) := Fintype.ofFinite (G.strategy i)
  intro η hη
  by_contra! hcon
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ε hε hεδ hfar using fun k => hcon (δ k) (hδ k)
  have hε₀ (i : N) (a : G.strategy i) : Tendsto (fun k => ε k i a) atTop (𝓝 0) :=
    squeeze_zero (fun k => (hε k i a).le) (fun k => (hεδ k i a).le) hlim
  -- For small mistakes, the perturbed games have equilibria.
  have hsum : ∀ᶠ k in atTop, ∀ i, ∑ a, ε k i a ≤ 1 := eventually_all.2 fun i => by
    have h₁ := tendsto_finsetSum Finset.univ fun a _ => hε₀ i a
    rw [Finset.sum_const_zero] at h₁
    exact (h₁.eventually_lt_const zero_lt_one).mono fun _ => le_of_lt
  obtain ⟨K, hK⟩ := eventually_atTop.1 hsum
  choose ν hν using fun k => G.exists_isPerturbedEquilibrium (fun i a => (hε (k + K) i a).le)
    (hK (k + K) (Nat.le_add_left K k))
  -- A limit of these equilibria is a Nash equilibrium.
  obtain ⟨μ', φ, hφ, hμ'⟩ := exists_tendsto_subseq ν
  have hN : G.mixedExtension.IsNashEquilibrium μ' := IsPerfectEquilibrium.isNashEquilibrium
    ⟨fun k => ε (φ k + K), fun k => ν (φ k), fun k => hε _, fun i a =>
      (hε₀ i a).comp ((tendsto_add_atTop_nat K).comp hφ.tendsto_atTop), fun k => hν _, hμ'⟩
  obtain rfl := h μ' hN
  have hclose : ∀ᶠ k in atTop, ∀ i a, |(ν (φ k) i).weights a - (μ' i).weights a| < η :=
    eventually_all.2 fun i => eventually_all.2 fun a =>
      ((hμ' i a).eventually (Metric.ball_mem_nhds _ hη)).mono fun k hk => by
        rwa [← Real.dist_eq]
  obtain ⟨k, hk⟩ := hclose.exists
  obtain ⟨i, a, hia⟩ := hfar _ _ (hν (φ k))
  exact (hk i a).not_ge hia

end

end GameTheoryLib.StrategicGame
