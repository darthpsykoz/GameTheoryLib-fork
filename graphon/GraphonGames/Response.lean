module

public import GraphonGames.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import GraphonGames.BestResponse
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The best-response map of a graphon game

In a regular graphon game, every player has exactly one best response to each aggregate. Together
they form a Lipschitz map on square-integrable profiles, and the Nash equilibria are the fixed
points of this map after the graphon operator.
-/

namespace GraphonGames.GraphonGame

public section

open MeasureTheory Set

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  {G : GraphonGame α E μ} {m ℓ : ℝ}

namespace IsRegular

theorem exists_isBestResponse (hG : G.IsRegular m ℓ) (x : α) (z : E) :
    ∃ a, G.IsBestResponse x z a :=
  exists_isMaxOn_of_strongConcaveOn hG.pos (hG.isClosed x) (hG.nonempty x)
    (hG.strongConcaveOn x z) (hG.continuousOn x z)

/-- The best response of player `x` to the aggregate `z`. -/
noncomputable def response (hG : G.IsRegular m ℓ) (x : α) (z : E) : E :=
  (hG.exists_isBestResponse x z).choose

theorem isBestResponse_response (hG : G.IsRegular m ℓ) (x : α) (z : E) :
    G.IsBestResponse x z (hG.response x z) :=
  (hG.exists_isBestResponse x z).choose_spec

/-- Each player has only one best response to an aggregate. -/
theorem isBestResponse_iff (hG : G.IsRegular m ℓ) {x : α} {z a : E} :
    G.IsBestResponse x z a ↔ a = hG.response x z := by
  refine ⟨fun h => ?_, fun h => h ▸ hG.isBestResponse_response x z⟩
  have h' := hG.isBestResponse_response x z
  exact eq_of_isMaxOn hG.pos (hG.strongConcaveOn x z) h.1 h'.1 h.2 h'.2

/-- The best response is Lipschitz in the aggregate, with constant `ℓ / m`. -/
theorem norm_response_sub_le (hG : G.IsRegular m ℓ) (x : α) (z w : E) :
    ‖hG.response x z - hG.response x w‖ ≤ ℓ / m * ‖z - w‖ := by
  have h₁ := hG.isBestResponse_response x z
  have h₂ := hG.isBestResponse_response x w
  rw [div_mul_eq_mul_div]
  exact norm_sub_le_of_isMaxOn hG.pos (mul_nonneg hG.nonneg (norm_nonneg _))
    (hG.strongConcaveOn x z) (hG.strongConcaveOn x w) h₁.1 h₂.1 h₁.2 h₂.2
    (hG.cross_le x _ h₁.1 _ h₂.1 z w)

theorem continuous_response (hG : G.IsRegular m ℓ) (x : α) : Continuous (hG.response x) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨ℓ / m, div_nonneg hG.nonneg hG.pos.le⟩) fun z w => by
    rw [dist_eq_norm, dist_eq_norm]
    exact hG.norm_response_sub_le x z w).continuous

variable [BorelSpace E]

theorem measurable_response (hG : G.IsRegular m ℓ) (z : E) :
    Measurable fun x => hG.response x z := by
  obtain ⟨c, hc, hcS, hd⟩ := hG.exists_selections
  exact measurable_of_isMaxOn hG.pos (fun x => hG.strongConcaveOn x z)
    (fun x => hG.continuousOn x z)
    (fun n => (hG.measurable_payoff z).comp (measurable_id.prodMk (hc n))) hc hcS hd
    (fun x => (hG.isBestResponse_response x z).1) fun x => (hG.isBestResponse_response x z).2

theorem aestronglyMeasurable_response (hG : G.IsRegular m ℓ) {z : α → E}
    (hz : AEStronglyMeasurable z μ) : AEStronglyMeasurable (fun x => hG.response x (z x)) μ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h : StronglyMeasurable (Function.uncurry fun (w : E) (x : α) => hG.response x w) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun x => hG.continuous_response x) fun w => (hG.measurable_response w).stronglyMeasurable
  exact (h.comp_measurable
    (hz.stronglyMeasurable_mk.measurable.prodMk measurable_id)).aestronglyMeasurable.congr
      (hz.ae_eq_mk.mono fun x hx => by simp [Function.uncurry, hx])

variable [IsFiniteMeasure μ]

/-- If the best responses to one constant aggregate are square integrable, then so are the best
responses to every square-integrable aggregate. -/
theorem memLp_response (hG : G.IsRegular m ℓ) {z₀ : E}
    (h₀ : MemLp (fun x => hG.response x z₀) 2 μ) {z : α → E} (hz : MemLp z 2 μ) :
    MemLp (fun x => hG.response x (z x)) 2 μ := by
  have h : MemLp (fun x => hG.response x (z x) - hG.response x z₀) 2 μ :=
    (hz.sub (memLp_const z₀)).of_le_mul
      ((hG.aestronglyMeasurable_response hz.aestronglyMeasurable).sub h₀.aestronglyMeasurable)
      (.of_forall fun x => hG.norm_response_sub_le x _ _)
  exact (memLp_congr_ae (.of_forall fun x => by simp)).mp (h.add h₀)

/-- With uniformly bounded actions, all best responses are square integrable. -/
theorem memLp_response_of_bounded (hG : G.IsRegular m ℓ) {r : ℝ}
    (hr : ∀ x, ∀ a ∈ G.actions x, ‖a‖ ≤ r) (z₀ : E) :
    MemLp (fun x => hG.response x z₀) 2 μ :=
  .of_bound (hG.measurable_response z₀).aestronglyMeasurable r
    (.of_forall fun x => hr x _ (hG.isBestResponse_response x z₀).1)

/-- The best-response map on square-integrable aggregates. -/
noncomputable def responseLp (hG : G.IsRegular m ℓ) {z₀ : E}
    (h₀ : MemLp (fun x => hG.response x z₀) 2 μ) (z : Lp E 2 μ) : Lp E 2 μ :=
  (hG.memLp_response h₀ (Lp.memLp z)).toLp _

variable {z₀ : E}

theorem coeFn_responseLp (hG : G.IsRegular m ℓ) (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (z : Lp E 2 μ) : hG.responseLp h₀ z =ᵐ[μ] fun x => hG.response x (z x) :=
  MemLp.coeFn_toLp _

/-- The Nash equilibria are the fixed points of the best-response map after the graphon
operator. -/
theorem isNashEquilibrium_iff (hG : G.IsRegular m ℓ)
    (h₀ : MemLp (fun x => hG.response x z₀) 2 μ) {s : Lp E 2 μ} :
    G.IsNashEquilibrium s ↔ hG.responseLp h₀ (G.aggregate s) = s := by
  rw [Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [h, hG.coeFn_responseLp h₀ (G.aggregate s)] with x h₁ h₂
    rw [h₂, ← hG.isBestResponse_iff.mp h₁]
  · intro h
    filter_upwards [h, hG.coeFn_responseLp h₀ (G.aggregate s)] with x h₁ h₂
    rw [← h₁, h₂]
    exact hG.isBestResponse_response x _

theorem norm_responseLp_sub_le (hG : G.IsRegular m ℓ)
    (h₀ : MemLp (fun x => hG.response x z₀) 2 μ) (z w : Lp E 2 μ) :
    ‖hG.responseLp h₀ z - hG.responseLp h₀ w‖ ≤ ℓ / m * ‖z - w‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (hG.responseLp h₀ z) (hG.responseLp h₀ w), Lp.coeFn_sub z w,
    hG.coeFn_responseLp h₀ z, hG.coeFn_responseLp h₀ w] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄]
  exact hG.norm_response_sub_le x _ _

end IsRegular

end

end GraphonGames.GraphonGame
