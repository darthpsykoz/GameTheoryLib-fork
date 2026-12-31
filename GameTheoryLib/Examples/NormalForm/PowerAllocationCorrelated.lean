module

public import GameTheoryLib.Examples.NormalForm.PowerAllocationUnique
public import GameTheoryLib.NormalForm.CorrelatedConcave

/-!
# Power allocation with a mediator

All users send to the same receiver and split their power budgets over the channels. The sum rate is
a concave potential of this game. So a mediator cannot help the users: a correlated equilibrium only
recommends allocations that maximize the sum rate, and these are the pure equilibria. For almost all
gains there is only one of them.
-/

namespace GameTheoryLib.Examples.PowerAllocation

public section

open Convexity MeasureTheory

variable {N Q : Type*} [Fintype N] [DecidableEq N] [Fintype Q] {h : N → Q → ℝ}
  {s : Q → ℝ} {P : N → ℝ}

/-- **The correlated equilibria are the laws on the pure equilibria.** -/
theorem isCorrelatedEquilibrium_iff (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    (μ : StdSimplex ℝ (game h s P).toStrategicGame.Profile) :
    (game h s P).toStrategicGame.IsCorrelatedEquilibrium μ ↔
      ∀ σ ∈ μ.weights.support, (game h s P).toStrategicGame.IsNashEquilibrium σ := by
  rw [ConstrainedGame.isCorrelatedEquilibrium_iff_isMaxOn_potential (isExactPotential hh hs)
    (concaveOn_potential hh hs) fun _ hp =>
      (differentiableAt_potential hh hs hp).differentiableWithinAt]
  exact forall₂_congr fun σ _ => (isNashEquilibrium_iff_isMaxOn hh hs σ).symm

/-- **For almost all gains there is exactly one correlated equilibrium**, for all noise levels and
all positive budgets. It recommends the pure equilibrium with probability one. -/
theorem ae_isCorrelatedEquilibrium_iff [Nonempty Q] :
    ∀ᵐ h : N → Q → ℝ, (∀ i q, 0 < h i q) → ∀ s : Q → ℝ, (∀ q, 0 < s q) →
      ∀ P : N → ℝ, (∀ i, 0 < P i) → ∃ τ, (game h s P).toStrategicGame.IsNashEquilibrium τ ∧
        ∀ μ, (game h s P).toStrategicGame.IsCorrelatedEquilibrium μ ↔ μ = .single τ := by
  filter_upwards [ae_existsUnique_isNashEquilibrium] with h hu hh s hs P hP
  obtain ⟨τ, hτ, hτu⟩ := hu hh s hs P hP
  exact ⟨τ, hτ, (hτ.isCorrelatedEquilibrium_iff_of_forall_mem_support fun μ hμ σ hσ =>
    hτu σ ((isCorrelatedEquilibrium_iff hh hs μ).1 hμ σ hσ)).1⟩

end

end GameTheoryLib.Examples.PowerAllocation
