module

public import GraphonGames.Response
public import Mathlib.Topology.MetricSpace.Contracting

import GameTheoryLib.MathlibExtras.KakutaniFan
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Tactic.Linarith

/-!
# Existence and uniqueness of equilibria in graphon games

Let `m` be the concavity constant of the payoffs, `ℓ` the interaction constant and `T` the graphon
operator.

* If `ℓ ‖T‖ < m`, then there is exactly one Nash equilibrium, and best-response play converges to
  it from every start.
* If the actions are uniformly bounded, then a Nash equilibrium exists without this condition.
-/

namespace GraphonGames.GraphonGame.IsRegular

public section

open Filter MeasureTheory Set Topology

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {G : GraphonGame α E μ} {m ℓ : ℝ} {z₀ : E}

/-- One round of best-response play, in which all players respond to the current profile. -/
noncomputable def play (hG : G.IsRegular m ℓ) (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (s : Lp E 2 μ) : Lp E 2 μ :=
  hG.responseLp h₀ (G.aggregate s)

theorem norm_play_sub_le (hG : G.IsRegular m ℓ) (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (s t : Lp E 2 μ) : ‖hG.play h₀ s - hG.play h₀ t‖ ≤
      ℓ / m * ‖(kernelOp G.kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ * ‖s - t‖ := by
  refine (hG.norm_responseLp_sub_le h₀ _ _).trans ?_
  rw [aggregate, aggregate, ← map_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
    (div_nonneg hG.nonneg hG.pos.le)

/-- If the interaction is weak compared with the concavity, best-response play is a contraction. -/
theorem contractingWith_play (hG : G.IsRegular m ℓ)
    (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (h : ℓ * ‖(kernelOp G.kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ < m) :
    ContractingWith (⟨ℓ / m * ‖(kernelOp G.kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖,
      mul_nonneg (div_nonneg hG.nonneg hG.pos.le) (norm_nonneg _)⟩ : NNReal) (hG.play h₀) := by
  refine ⟨?_, .of_dist_le_mul fun s t => ?_⟩
  · refine NNReal.coe_lt_coe.mp ?_
    change ℓ / m * _ < (1 : ℝ)
    rwa [div_mul_eq_mul_div, div_lt_one hG.pos]
  · rw [dist_eq_norm, dist_eq_norm]
    exact hG.norm_play_sub_le h₀ s t

/-- **A graphon game with weak interaction has exactly one Nash equilibrium.** Best-response play
converges to it from every start. The assumption compares the interaction constant times the norm
of the graphon operator with the concavity constant. For actions in `ℝ`, the norm is the largest
eigenvalue by `exists_nonneg_kernelOp_eq_norm_smul`.

Reference: Parise & Ozdaglar, *Graphon Games: A Statistical Framework for Network Games and
Interventions* (arXiv:1802.00080v5), Theorem 2. -/
theorem existsUnique_isNashEquilibrium (hG : G.IsRegular m ℓ)
    (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (h : ℓ * ‖(kernelOp G.kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ < m) :
    ∃ s, (∀ t, G.IsNashEquilibrium t ↔ t = s) ∧
      ∀ t, Tendsto (fun n => (hG.play h₀)^[n] t) atTop (𝓝 s) := by
  have hc := hG.contractingWith_play h₀ h
  have : Nonempty (Lp E 2 μ) := ⟨0⟩
  refine ⟨hc.fixedPoint, fun t => ?_, hc.tendsto_iterate_fixedPoint⟩
  rw [hG.isNashEquilibrium_iff h₀]
  exact ⟨fun ht => hc.fixedPoint_unique ht, fun ht => ht ▸ hc.fixedPoint_isFixedPt⟩

/-- **A graphon game with uniformly bounded actions has a Nash equilibrium.** The proof uses
Schauder's theorem, because the graphon operator is compact.

Reference: Parise & Ozdaglar, *Graphon Games: A Statistical Framework for Network Games and
Interventions* (arXiv:1802.00080v5), Theorem 1. -/
theorem exists_isNashEquilibrium (hG : G.IsRegular m ℓ) {r : ℝ}
    (hr : ∀ x, ∀ a ∈ G.actions x, ‖a‖ ≤ r) : ∃ s, G.IsNashEquilibrium s := by
  have h₀ := hG.memLp_response_of_bounded (μ := μ) hr 0
  set R := hG.responseLp h₀
  have hbound : ∃ C, ∀ z, ‖R z‖ ≤ C := by
    refine ⟨_, fun z => Lp.norm_le_of_ae_bound (C := max r 0) (le_max_right _ _) ?_⟩
    filter_upwards [hG.coeFn_responseLp h₀ z] with x hx
    rw [hx]
    exact (hr x _ (hG.isBestResponse_response x _).1).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨K, hK, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (kernelOp G.kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ).toLinearMap)
    (isCompactOperator_kernelOp G.kernel) C
  have hcomp : IsCompact (closure (convexHull ℝ K)) :=
    hK.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hmem (z : Lp E 2 μ) : G.aggregate (R z) ∈ closure (convexHull ℝ K) :=
    subset_closure (subset_convexHull ℝ K
      (hsub ⟨R z, by simpa [Metric.mem_closedBall] using hC z, rfl⟩))
  have hcont : Continuous fun z => G.aggregate (R z) := by
    refine (kernelOp G.kernel).continuous.comp ?_
    refine (LipschitzWith.of_dist_le_mul (K := ⟨ℓ / m, div_nonneg hG.nonneg hG.pos.le⟩)
      fun z w => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact hG.norm_responseLp_sub_le h₀ z w
  obtain ⟨z, -, hz⟩ :=
    GameTheoryLib.MathlibExtras.exists_fixedPoint_of_isCompact_of_locallyConvexSpace
      ⟨_, hmem 0⟩ hcomp (convex_convexHull ℝ K).closure hcont.continuousOn fun z _ => hmem z
  exact ⟨R z, (hG.isNashEquilibrium_iff h₀).mpr (congrArg R hz)⟩

end

end GraphonGames.GraphonGame.IsRegular
