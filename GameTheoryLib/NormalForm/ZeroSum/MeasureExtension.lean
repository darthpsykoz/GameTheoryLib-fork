module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random actions in infinite zero-sum games

The players draw their actions independently from probability measures. If the first player never
expects to pay more than `v`, and the second player never expects to get less than `v`, then these
measures form a saddle point with the value `v`. It is enough to compare with fixed actions of the
other player.
-/

namespace GameTheoryLib.ZeroSumGame

@[expose] public section

open MeasureTheory

universe u v

variable {U : Type u} {W : Type v} [MeasurableSpace U] [MeasurableSpace W] {G : ZeroSumGame U W ℝ}

/-- The zero-sum game in which both players choose probability measures. The cost is the expected
cost. -/
noncomputable def measureExtension (G : ZeroSumGame U W ℝ) :
    ZeroSumGame (ProbabilityMeasure U) (ProbabilityMeasure W) ℝ where
  cost μ ν := ∫ z, G.cost z.1 z.2 ∂((μ : Measure U).prod (ν : Measure W))

variable {μ : ProbabilityMeasure U} {ν : ProbabilityMeasure W} {v C : ℝ}

private theorem integrable_cost (hG : Measurable (Function.uncurry G.cost))
    (hC : ∀ u w, |G.cost u w| ≤ C) (μ : ProbabilityMeasure U) (ν : ProbabilityMeasure W) :
    Integrable (fun z : U × W => G.cost z.1 z.2) ((μ : Measure U).prod (ν : Measure W)) :=
  .of_bound hG.aestronglyMeasurable C (.of_forall fun z => hC z.1 z.2)

/-- First average over the actions of the second player. -/
theorem measureExtension_cost_eq (hG : Measurable (Function.uncurry G.cost))
    (hC : ∀ u w, |G.cost u w| ≤ C) (μ : ProbabilityMeasure U) (ν : ProbabilityMeasure W) :
    G.measureExtension.cost μ ν = ∫ u, ∫ w, G.cost u w ∂(ν : Measure W) ∂(μ : Measure U) :=
  integral_prod _ (integrable_cost hG hC μ ν)

/-- First average over the actions of the first player. -/
theorem measureExtension_cost_eq_symm (hG : Measurable (Function.uncurry G.cost))
    (hC : ∀ u w, |G.cost u w| ≤ C) (μ : ProbabilityMeasure U) (ν : ProbabilityMeasure W) :
    G.measureExtension.cost μ ν = ∫ w, ∫ u, G.cost u w ∂(μ : Measure U) ∂(ν : Measure W) :=
  integral_prod_symm _ (integrable_cost hG hC μ ν)

/-- **Saddle points in random actions.** For a bounded measurable cost, two measures are a saddle
point with the value `v` if and only if the first one costs at most `v` against each fixed action,
and the second one brings at least `v` against each fixed action. -/
theorem isSaddlePoint_measureExtension_iff (hG : Measurable (Function.uncurry G.cost))
    (hC : ∀ u w, |G.cost u w| ≤ C) :
    G.measureExtension.IsSaddlePoint μ ν ∧ G.measureExtension.cost μ ν = v ↔
      (∀ w, ∫ u, G.cost u w ∂(μ : Measure U) ≤ v) ∧
        ∀ u, v ≤ ∫ w, G.cost u w ∂(ν : Measure W) := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun w => ?_, fun u => ?_⟩
    · have := h μ ⟨.dirac w, inferInstance⟩
      rw [measureExtension_cost_eq_symm hG hC μ ⟨.dirac w, _⟩] at this
      refine le_of_eq_of_le (Eq.symm ?_) this
      exact integral_dirac' _ _ (hG.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    · have := h ⟨.dirac u, inferInstance⟩ ν
      rw [measureExtension_cost_eq hG hC ⟨.dirac u, _⟩] at this
      refine this.trans_eq ?_
      exact integral_dirac' _ _ hG.stronglyMeasurable.integral_prod_right'
  · rintro ⟨h₁, h₂⟩
    have hle (ν' : ProbabilityMeasure W) : G.measureExtension.cost μ ν' ≤ v := by
      rw [measureExtension_cost_eq_symm hG hC]
      refine (integral_mono (integrable_cost hG hC μ ν').integral_prod_right
        (integrable_const v) h₁).trans_eq ?_
      simp
    have hge (μ' : ProbabilityMeasure U) : v ≤ G.measureExtension.cost μ' ν := by
      rw [measureExtension_cost_eq hG hC]
      refine Eq.trans_le ?_ (integral_mono (integrable_const v)
        (integrable_cost hG hC μ' ν).integral_prod_left h₂)
      simp
    exact ⟨fun μ' ν' => (hle ν').trans (hge μ'), (hle ν).antisymm (hge μ)⟩

end

end GameTheoryLib.ZeroSumGame
