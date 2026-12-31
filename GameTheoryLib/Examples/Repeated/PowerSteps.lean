module

public import GameTheoryLib.NormalForm.ReplicatorRationalizable
public import GameTheoryLib.Repeated.Learning.FictitiousPlayRationalizable
public import GameTheoryLib.Repeated.NoRegret.RationalizablePlay
public import Mathlib.Data.Fintype.Order

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two links with eight power levels

Two links send at the same time, and each one disturbs the other. A link with the power `a` has the
quality `a / (8 + b)` if the other link has the power `b`, and `8` is the noise. Each link wants the
quality `1 / 3`. More power is a waste, and less power is not enough. The power levels are
`0, 1, …, 7`.

A link needs more power if the other link uses more power. So the game is supermodular. The only
pure equilibrium has the power `4` for both links. So each fictitious play uses these powers from
some round on (`exists_forall_eq`), and this round does not depend on the first choices.

There is also no other correlated equilibrium (`isCorrelatedEquilibrium_iff`). So the links find
these powers in almost all rounds if they use regret matching with inertia
(`ae_tendsto_empiricalPlay`). The replicator dynamics also lead to these powers
(`tendsto_replicator`).

This is a version of power control with finitely many levels, compare Lasaulce & Tembine, *Game
Theory and Learning for Wireless Networks* (2011), Section 7.3. The numbers are our own.
-/

namespace GameTheoryLib.Examples.PowerSteps

@[expose] public section

open Convexity Filter MeasureTheory StrategicGame
open scoped Topology

/-- The square of the distance to the wanted quality, `3 * a = 8 + b`, with a minus sign. -/
def cost (a b : Fin 8) : ℤ := (3 * a.val - (8 + b.val)) ^ 2

/-- Each link wants the quality `1 / 3`. -/
def game : StrategicGame (Fin 2) ℝ where
  strategy _ := Fin 8
  payoff p i := -(cost (p i) (p (1 - i)) : ℝ)

instance (i : Fin 2) : Finite (game.strategy i) := inferInstanceAs (Finite (Fin 8))

noncomputable instance (i : Fin 2) : CompleteLattice (game.strategy i) :=
  inferInstanceAs (CompleteLattice (Fin 8))

theorem payoff_deviate (σ : game.Profile) (i : Fin 2) (a : Fin 8) :
    game.payoff (deviate σ i a) i = -(cost a (σ (1 - i)) : ℝ) := by
  have h : 1 - i ≠ i := by fin_cases i <;> decide
  have h₁ : deviate (G := game) σ i a i = a := deviate_self σ i a
  have h₂ : deviate (G := game) σ i a (1 - i) = σ (1 - i) := deviate_of_ne σ a h
  exact congrArg₂ (fun a b => -(cost a b : ℝ)) h₁ h₂

/-- More power of one link makes more power more attractive for the other link. -/
theorem isSupermodular : game.IsSupermodular := by
  refine .of_total (fun i a b => le_total (α := Fin 8) a b) fun σ τ h i a b hab => ?_
  refine (congrArg₂ (· - ·) (payoff_deviate σ i b) (payoff_deviate σ i a)).trans_le
    (le_of_le_of_eq ?_ (congrArg₂ (· - ·) (payoff_deviate τ i b) (payoff_deviate τ i a)).symm)
  have h₁ : (σ (1 - i) : Fin 8).val ≤ (τ (1 - i) : Fin 8).val := h (1 - i)
  have h₂ : (a : Fin 8).val ≤ (b : Fin 8).val := hab
  have h₃ : (0 : ℤ) ≤ ((b : Fin 8).val - (a : Fin 8).val : ℤ) *
      ((τ (1 - i) : Fin 8).val - (σ (1 - i) : Fin 8).val : ℤ) :=
    mul_nonneg (by omega) (by omega)
  norm_cast
  simp only [cost]
  nlinarith

/-- Both links use the power `4`. -/
def middle : game.Profile := fun _ => (4 : Fin 8)

/-- The power `4` for both links is the only pure equilibrium. -/
theorem eq_middle {σ : game.Profile} (hσ : game.IsNashEquilibrium σ) : σ = middle := by
  have key : ∀ a b : Fin 8, (∀ c, cost a b ≤ cost c b) → (∀ c, cost b a ≤ cost c a) →
      a = 4 ∧ b = 4 := by decide
  have h (i : Fin 2) (c : Fin 8) : cost (σ i) (σ (1 - i)) ≤ cost c (σ (1 - i)) := by
    have := hσ i c
    rw [payoff_deviate] at this
    change _ ≤ -(cost (σ i) (σ (1 - i)) : ℝ) at this
    exact_mod_cast neg_le_neg_iff.1 this
  have h₁ := key (σ 0) (σ 1) (h 0) (h 1)
  funext i
  fin_cases i
  · exact h₁.1
  · exact h₁.2

/-- **The links learn the right powers.** There is a round after which each fictitious play uses the
power `4` for both links. This holds for all first choices and for all ways to break ties. -/
theorem exists_forall_eq :
    ∃ T, ∀ s, game.IsFictitiousPlay s → ∀ t ≥ T, s t = middle :=
  isSupermodular.exists_forall_eq_fictitiousPlay fun _ => eq_middle

/-- No other power is rationalizable, also if the beliefs are correlated. -/
theorem correlatedRationalizable_subset (i : Fin 2) :
    game.correlatedRationalizable i ⊆ {middle i} :=
  isSupermodular.correlatedRationalizable_subset_of_finite (fun _ => eq_middle) i

/-- The only correlated equilibrium always recommends the power `4`. -/
theorem isCorrelatedEquilibrium_iff {μ : StdSimplex ℝ game.Profile} :
    game.IsCorrelatedEquilibrium μ ↔ μ = .single middle :=
  isCorrelatedEquilibrium_iff_eq_single correlatedRationalizable_subset

/-- **The replicator dynamics find the powers.** Each path that starts with all power levels
converges to the power `4` for both links. -/
theorem tendsto_replicator {y : ℝ → game.mixedExtension.Profile} (h : IsReplicatorPath game y)
    (h₀ : ∀ i b, 0 < (y 0 i).weights b) :
    Tendsto y atTop (𝓝 (fun i => .single (middle i) : game.mixedExtension.Profile)) :=
  h.tendsto_of_correlatedRationalizable_subset h₀ correlatedRationalizable_subset

/-! ### Regret matching -/

instance (i : Fin 2) : Fintype (game.strategy i) := inferInstanceAs (Fintype (Fin 8))

instance : Fintype game.Profile := inferInstanceAs (Fintype (Fin 2 → Fin 8))

instance (i : Fin 2) : MeasurableSpace (game.strategy i) := ⊤

instance (i : Fin 2) : MeasurableSingletonClass (game.strategy i) := ⟨fun _ => trivial⟩

/-- A change of the power never gains more than `225`. -/
theorem abs_gain_le (i : Fin 2) (s : game.Profile) (b : game.strategy i) :
    |game.gain i s b| ≤ 225 := by
  have key : ∀ a b : Fin 8, 0 ≤ cost a b ∧ cost a b ≤ 225 := by decide
  have h₁ : game.payoff (deviate s i b) i = -(cost b (s (1 - i)) : ℝ) := payoff_deviate s i b
  have h₂ : game.payoff s i = -(cost (s i) (s (1 - i)) : ℝ) := rfl
  have h₃ : (0 : ℝ) ≤ cost b (s (1 - i)) ∧ (cost b (s (1 - i)) : ℝ) ≤ 225 := by
    exact_mod_cast key b (s (1 - i))
  have h₄ : (0 : ℝ) ≤ cost (s i) (s (1 - i)) ∧ (cost (s i) (s (1 - i)) : ℝ) ≤ 225 := by
    exact_mod_cast key (s i) (s (1 - i))
  rw [gain, h₁, h₂, abs_le]
  constructor <;> linarith [h₃.1, h₃.2, h₄.1, h₄.2]

/-- **Regret matching finds the right powers.** If both links use regret matching with inertia,
then, almost surely, both use the power `4` in almost all rounds. -/
theorem ae_tendsto_empiricalPlay {σ : ∀ i, game.PlayStrategy i}
    (h : ∀ i, game.IsInertialMatching i 1600 (σ i)) : ∀ᵐ x ∂game.playLaw σ,
      Tendsto (fun n => (game.empiricalPlay x n).weights middle) atTop (𝓝 1) :=
  ae_tendsto_empiricalPlay_of_isInertialMatching correlatedRationalizable_subset
    (B := fun _ => 225) abs_gain_le (fun i => by
      change ((Fintype.card (Fin 8) : ℝ) - 1) * 225 < 1600
      norm_num) h

end

end GameTheoryLib.Examples.PowerSteps
