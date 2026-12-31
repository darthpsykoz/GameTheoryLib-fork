module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.FieldSimp

/-!
# Averages of distributions over time

Let `q t` be a distribution on a finite set for each time `t`, and let its weights be continuous.
Then `timeMean q T` is the average distribution until the time `T`. An average under this
distribution is the average over the time of the averages under `q t`.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Set

variable {ι : Type*} [Finite ι] {q : ℝ → StdSimplex ℝ ι} {T : ℝ}

open Classical in
/-- The average of the distributions `q t` from the time `0` to the time `T`. This has its meaning
only if `T` is positive and the weights are continuous. Otherwise, it is `q 0`. -/
noncomputable def timeMean (q : ℝ → StdSimplex ℝ ι) (T : ℝ) : StdSimplex ℝ ι :=
  if h : 0 < T ∧ ∀ i, ContinuousOn (fun t => (q t).weights i) (Icc 0 T) then
    { weights := Finsupp.equivFunOnFinite.symm fun i => T⁻¹ * ∫ t in 0..T, (q t).weights i
      nonneg := fun i => mul_nonneg (inv_nonneg.2 h.1.le)
        (intervalIntegral.integral_nonneg h.1.le fun t _ => (q t).weights_nonneg i)
      total := by
        have := Fintype.ofFinite ι
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ i, T⁻¹ * ∫ t in 0..T, (q t).weights i = 1
        rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun i _ =>
          (h.2 i).intervalIntegrable_of_Icc h.1.le]
        simp only [StdSimplex.total_of_fintype]
        simp [h.1.ne'] }
  else q 0

/-- The weights of the average are the averages of the weights. -/
theorem timeMean_weights (hT : 0 < T)
    (hq : ∀ i, ContinuousOn (fun t => (q t).weights i) (Icc 0 T)) (i : ι) :
    (timeMean q T).weights i = T⁻¹ * ∫ t in 0..T, (q t).weights i := by
  rw [timeMean, dite_eq_left ⟨hT, hq⟩]
  rfl

/-- An average under `q t` is continuous in the time. -/
theorem continuousOn_iConvexComb {s : Set ℝ} (hq : ∀ i, ContinuousOn (fun t => (q t).weights i) s)
    (f : ι → ℝ) : ContinuousOn (fun t => (q t).iConvexComb f) s := by
  have := Fintype.ofFinite ι
  simp only [iConvexComb_eq_univ_sum]
  exact continuousOn_finsetSum _ fun i _ => (hq i).mul continuousOn_const

/-- An average under the average distribution is an average over time. -/
theorem iConvexComb_timeMean (hT : 0 < T)
    (hq : ∀ i, ContinuousOn (fun t => (q t).weights i) (Icc 0 T)) (f : ι → ℝ) :
    (timeMean q T).iConvexComb f = T⁻¹ * ∫ t in 0..T, (q t).iConvexComb f := by
  have := Fintype.ofFinite ι
  simp only [iConvexComb_eq_univ_sum, timeMean_weights hT hq]
  rw [intervalIntegral.integral_finsetSum (f := fun i t => (q t).weights i * f i) fun i _ =>
    ((hq i).mul continuousOn_const).intervalIntegrable_of_Icc hT.le, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_mul_const, mul_assoc]

end

end GameTheoryLib.MathlibExtras
