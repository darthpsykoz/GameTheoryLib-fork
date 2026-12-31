module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.MathlibExtras.MetricProjection
import GameTheoryLib.MathlibExtras.NegEntropy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Projection onto the laws on a finite set

The law whose weights are nearest to a given vector in the Euclidean norm. It is the metric
projection onto the probability simplex, stated for laws and finite sums.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity
open scoped RealInnerProductSpace

variable {A : Type*} [Fintype A] [Nonempty A]

private theorem nonempty_probabilitySimplex : (probabilitySimplex A).Nonempty := by
  let p : StdSimplex ℝ A := .single (Classical.arbitrary A)
  exact ⟨WithLp.toLp 2 fun a => p.weights a, p.weights_nonneg, p.total_of_fintype⟩

omit [Nonempty A] in
private theorem isComplete_probabilitySimplex : IsComplete (probabilitySimplex A) := by
  refine IsClosed.isComplete ?_
  have : probabilitySimplex A =
      (⋂ a, {x : EuclideanSpace ℝ A | 0 ≤ x a}) ∩ {x | ∑ a, x a = 1} := by
    ext x
    simp [probabilitySimplex]
  rw [this]
  exact (isClosed_iInter fun a => isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- The law whose weights are nearest to the vector `x` in the Euclidean norm. -/
noncomputable def simplexProjection (x : A → ℝ) : StdSimplex ℝ A :=
  let p := metricProjection nonempty_probabilitySimplex isComplete_probabilitySimplex
    convex_probabilitySimplex (WithLp.toLp 2 x)
  { weights := Finsupp.equivFunOnFinite.symm p.val.ofLp
    nonneg := fun a => p.property.1 a
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact p.property.2 }

/-- A law is the projection of `x` if and only if the residual makes a nonpositive inner
product with the displacement to every other law. -/
theorem simplexProjection_eq_iff (x : A → ℝ) (p : StdSimplex ℝ A) :
    simplexProjection x = p ↔ ∀ q : StdSimplex ℝ A,
      ∑ a, (x a - p.weights a) * (q.weights a - p.weights a) ≤ 0 := by
  let v (p : StdSimplex ℝ A) : probabilitySimplex A :=
    ⟨WithLp.toLp 2 fun a => p.weights a, p.weights_nonneg, p.total_of_fintype⟩
  have hv (y : probabilitySimplex A) : ∃ q, v q = y :=
    ⟨{  weights := Finsupp.equivFunOnFinite.symm y.val.ofLp
        nonneg := fun a => y.property.1 a
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          exact y.property.2 }, rfl⟩
  have hp : simplexProjection x = p ↔ metricProjection nonempty_probabilitySimplex
      isComplete_probabilitySimplex convex_probabilitySimplex (WithLp.toLp 2 x) = v p := by
    constructor
    · rintro rfl
      rfl
    · intro h
      refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
      exact congrFun (congrArg (fun y : probabilitySimplex A => y.val.ofLp) h) a
  rw [hp, metricProjection_eq_iff]
  have hinner (q : StdSimplex ℝ A) :
      ⟪WithLp.toLp 2 x - (v p : EuclideanSpace ℝ A), (v q : EuclideanSpace ℝ A) - v p⟫ =
        ∑ a, (x a - p.weights a) * (q.weights a - p.weights a) := by
    simp [v, PiLp.inner_apply, mul_comm]
  constructor
  · intro h q
    rw [← hinner]
    exact h _ (v q).property
  · intro h y hy
    obtain ⟨q, hq⟩ := hv ⟨y, hy⟩
    have := h q
    rwa [← hinner, hq] at this

/-- The residual of the projection makes a nonpositive inner product with the displacement to
every law. -/
theorem sum_sub_simplexProjection_mul_le_zero (x : A → ℝ) (q : StdSimplex ℝ A) :
    ∑ a, (x a - (simplexProjection x).weights a) *
      (q.weights a - (simplexProjection x).weights a) ≤ 0 :=
  (simplexProjection_eq_iff x _).mp rfl q

/-- The projection onto the laws is continuous. -/
@[fun_prop]
theorem continuous_simplexProjection :
    Continuous (simplexProjection : (A → ℝ) → StdSimplex ℝ A) := by
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous_iff.mpr
    (continuous_pi fun a => ?_)
  have h : Continuous fun x : A → ℝ => (metricProjection nonempty_probabilitySimplex
      isComplete_probabilitySimplex convex_probabilitySimplex (WithLp.toLp 2 x) :
        EuclideanSpace ℝ A) :=
    continuous_subtype_val.comp
      ((lipschitzWith_metricProjection _ _ _).continuous.comp (PiLp.continuous_toLp 2 _))
  exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp h

/-- Each weight of the projection changes by at most the `ℓ¹` distance of the vectors. -/
theorem abs_weights_simplexProjection_sub_le (x y : A → ℝ) (a : A) :
    |(simplexProjection x).weights a - (simplexProjection y).weights a| ≤ ∑ b, |x b - y b| := by
  have h₁ := (lipschitzWith_metricProjection (nonempty_probabilitySimplex (A := A))
    isComplete_probabilitySimplex convex_probabilitySimplex).dist_le_mul (WithLp.toLp 2 x)
      (WithLp.toLp 2 y)
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h₁
  refine ((PiLp.norm_apply_le _ a).trans h₁).trans ?_
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => abs_nonneg _

end

end GameTheoryLib.MathlibExtras
