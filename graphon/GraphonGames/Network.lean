module

public import GraphonGames.Defs
public import GameTheoryLib.NormalForm.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite network games are graphon games

In a network game, finitely many players have the local aggregates `z i = (1 / N) ∑ j, P i j s j`.
With the uniform probability measure on the players, this is a graphon game with the kernel `P`.
If nobody is linked to themselves, then its equilibria are the Nash equilibria of the strategic
game, in which a deviation changes the own action only.
-/

namespace GraphonGames

public section

open MeasureTheory GameTheoryLib
open scoped ENNReal

variable {ι E : Type*} [Fintype ι] [MeasurableSpace ι] [NormedAddCommGroup E]

/-- The uniform probability measure on finitely many players. -/
@[expose]
noncomputable def uniformPlayers (ι : Type*) [Fintype ι] [MeasurableSpace ι] : Measure ι :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count

instance [Nonempty ι] [MeasurableSingletonClass ι] : IsProbabilityMeasure (uniformPlayers ι) :=
  ⟨by simp [uniformPlayers, ENNReal.inv_mul_cancel]⟩

/-- The network game with adjacency matrix `P` as a strategic game. -/
@[expose]
noncomputable def networkGame [NormedSpace ℝ E] (P : ι → ι → ℝ) (S : ι → Set E)
    (u : ι → E → E → ℝ) : StrategicGame ι ℝ where
  strategy := fun i => S i
  payoff := fun σ i => u i (σ i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j, P i j • (σ j : E))

theorem ae_uniformPlayers_iff {p : ι → Prop} : (∀ᵐ i ∂uniformPlayers ι, p i) ↔ ∀ i, p i := by
  rw [uniformPlayers, Measure.ae_ennreal_smul_measure_iff (by simp), Measure.ae_count_iff]

variable [MeasurableSingletonClass ι]

theorem integral_uniformPlayers [NormedSpace ℝ E] [CompleteSpace E] (f : ι → E) :
    ∫ i, f i ∂uniformPlayers ι = (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i := by
  rw [uniformPlayers, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

variable [Nonempty ι]

/-- The network game with adjacency matrix `P` as a graphon game. -/
@[expose]
noncomputable def networkGraphonGame (P : ι → ι → ℝ) (S : ι → Set E) (u : ι → E → E → ℝ) :
    GraphonGame ι E (uniformPlayers ι) where
  kernel := MemLp.toLp (fun p : ι × ι => P p.1 p.2) .of_discrete
  actions := S
  payoff := u

variable [NormedSpace ℝ E] [CompleteSpace E] {P : ι → ι → ℝ} {S : ι → Set E} {u : ι → E → E → ℝ}

/-- The aggregate in the graphon game of a network is the weighted average over the network. -/
theorem aggregate_networkGraphonGame (s : Lp E 2 (uniformPlayers ι)) (i : ι) :
    (networkGraphonGame P S u).aggregate s i = (Fintype.card ι : ℝ)⁻¹ • ∑ j, P i j • s j := by
  have h₁ := ae_uniformPlayers_iff.mp (coeFn_kernelOp (networkGraphonGame P S u).kernel s) i
  have h₂ := ae_uniformPlayers_iff.mp (ae_uniformPlayers_iff.mp (Measure.ae_ae_of_ae_prod
    (MemLp.coeFn_toLp (.of_discrete : MemLp (fun p : ι × ι => P p.1 p.2) 2
      ((uniformPlayers ι).prod (uniformPlayers ι))))) i)
  rw [GraphonGame.aggregate, h₁]
  refine (integral_uniformPlayers _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrArg (· • s j) (h₂ j)

/-- **The Nash equilibria of a network game without loops are the equilibria of its graphon
game.** -/
theorem isNashEquilibrium_networkGame_iff [DecidableEq ι] (hP : ∀ i, P i i = 0) (σ : ∀ i, S i) :
    (networkGame P S u).IsNashEquilibrium σ ↔
      (networkGraphonGame P S u).IsNashEquilibrium
        (MemLp.toLp (fun i => (σ i : E)) .of_discrete) := by
  set s : Lp E 2 (uniformPlayers ι) := MemLp.toLp (fun i => (σ i : E)) .of_discrete
  have hs (i : ι) : s i = σ i := ae_uniformPlayers_iff.mp (MemLp.coeFn_toLp _) i
  rw [GraphonGame.IsNashEquilibrium, ae_uniformPlayers_iff]
  refine forall_congr' fun i => ?_
  have hsum (a : S i) : ∑ j, P i j • ((Function.update σ i a j : S j) : E) =
      ∑ j, P i j • (σ j : E) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [hP, zero_smul, zero_smul]
    · rw [Function.update_of_ne hj]
  rw [aggregate_networkGraphonGame, hs]
  simp only [hs]
  constructor
  · refine fun h => ⟨(σ i).2, fun b hb => ?_⟩
    have h' := h ⟨b, hb⟩
    simp only [networkGame, StrategicGame.deviate, hsum, Function.update_self] at h'
    exact h'
  · intro h (a : S i)
    have h' := h.2 a.2
    change u i (Function.update σ i a i : S i) ((Fintype.card ι : ℝ)⁻¹ •
      ∑ j, P i j • ((Function.update σ i a j : S j) : E)) ≤ _
    rw [hsum, Function.update_self]
    exact h'

end

end GraphonGames
