module

public import GraphonGames.Response

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Graphon games on blocks of identical players

Let `q : β → α` preserve the measures. It splits the players `β` into blocks, one for each player
of a game on `α`. If all players in a block have the same data, then the equilibria of the game
on `α` give the equilibria of the game on `β` in which a block acts together. With a finite set
`α` and the unit interval `β`, this is the passage from a network game to the graphon game of its
step graphon.
-/

namespace GraphonGames.GraphonGame

public section

open MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E]

private theorem integral_comp_of_measurePreserving {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {q : β → α} (hq : MeasurePreserving q ν μ) {f : α → F}
    (hf : AEStronglyMeasurable f μ) : ∫ y, f (q y) ∂ν = ∫ y, f y ∂μ := by
  have h := hq.map_eq
  subst h
  exact (integral_map hq.measurable.aemeasurable hf).symm

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The game in which player `x` has the data of the block `q x`. -/
@[expose]
noncomputable def pullback (G : GraphonGame α E μ) (q : β → α) (hq : MeasurePreserving q ν μ) :
    GraphonGame β E ν where
  kernel := Lp.compMeasurePreserving (Prod.map q q) (hq.prod hq) G.kernel
  actions := fun x => G.actions (q x)
  payoff := fun x => G.payoff (q x)

variable [NormedSpace ℝ E] {G : GraphonGame α E μ} {q : β → α}

/-- The aggregate of a profile that is constant on blocks is the aggregate of the block. -/
theorem aggregate_pullback (hq : MeasurePreserving q ν μ) (s : Lp E 2 μ) :
    (G.pullback q hq).aggregate (Lp.compMeasurePreserving q hq s) =
      Lp.compMeasurePreserving q hq (G.aggregate s) := by
  ext1
  filter_upwards [coeFn_kernelOp (G.pullback q hq).kernel (Lp.compMeasurePreserving q hq s),
    Lp.coeFn_compMeasurePreserving (G.aggregate s) hq,
    hq.quasiMeasurePreserving.ae (coeFn_kernelOp G.kernel s),
    hq.quasiMeasurePreserving.ae (ae_integrable_kernel_smul G.kernel s),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving G.kernel (hq.prod hq))]
    with x h₁ h₂ h₃ h₄ h₅
  have h := integral_comp_of_measurePreserving hq h₄.1
  rw [aggregate, h₁, h₂, Function.comp_apply, aggregate, h₃, ← h]
  refine integral_congr_ae ?_
  filter_upwards [h₅, Lp.coeFn_compMeasurePreserving s hq] with y h₆ h₇
  rw [show (G.pullback q hq).kernel = Lp.compMeasurePreserving _ (hq.prod hq) G.kernel from rfl,
    h₆, h₇]
  rfl

/-- An equilibrium gives an equilibrium of the game on the blocks. -/
theorem IsNashEquilibrium.pullback {s : Lp E 2 μ} (h : G.IsNashEquilibrium s)
    (hq : MeasurePreserving q ν μ) :
    (G.pullback q hq).IsNashEquilibrium (Lp.compMeasurePreserving q hq s) := by
  rw [IsNashEquilibrium, aggregate_pullback]
  filter_upwards [hq.quasiMeasurePreserving.ae h, Lp.coeFn_compMeasurePreserving s hq,
    Lp.coeFn_compMeasurePreserving (G.aggregate s) hq] with x h₁ h₂ h₃
  rw [h₂, h₃]
  exact h₁

/-- **In a regular game, a profile is an equilibrium if and only if its blockwise copy is an
equilibrium.**

Reference: Parise & Ozdaglar, *Graphon Games: A Statistical Framework for Network Games and
Interventions* (arXiv:1802.00080v5), Theorem 4, for network games and their step graphons. -/
theorem IsRegular.isNashEquilibrium_pullback_iff [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {m ℓ : ℝ} (hG : G.IsRegular m ℓ) {z₀ : E}
    (h₀ : MemLp (fun x => hG.response x z₀) 2 μ) (hq : MeasurePreserving q ν μ) {s : Lp E 2 μ} :
    (G.pullback q hq).IsNashEquilibrium (Lp.compMeasurePreserving q hq s) ↔
      G.IsNashEquilibrium s := by
  refine ⟨fun h => ?_, fun h => h.pullback hq⟩
  rw [hG.isNashEquilibrium_iff h₀]
  refine (Lp.compMeasurePreservingₗᵢ ℝ q hq).injective ?_
  change Lp.compMeasurePreserving q hq _ = Lp.compMeasurePreserving q hq _
  rw [IsNashEquilibrium, aggregate_pullback] at h
  ext1
  filter_upwards [h, Lp.coeFn_compMeasurePreserving s hq,
    Lp.coeFn_compMeasurePreserving (G.aggregate s) hq,
    Lp.coeFn_compMeasurePreserving (hG.responseLp h₀ (G.aggregate s)) hq,
    hq.quasiMeasurePreserving.ae (hG.coeFn_responseLp h₀ (G.aggregate s))] with x h₁ h₂ h₃ h₄ h₅
  rw [h₂, h₃] at h₁
  rw [h₄, h₂, Function.comp_apply, h₅]
  exact (hG.isBestResponse_iff.mp h₁).symm

end

end GraphonGames.GraphonGame
