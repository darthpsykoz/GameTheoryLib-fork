module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential weights

Take a point `p` of a simplex and a score for each coordinate. The *tilted* point has weights that
are proportional to the weights of `p` times the exponentials of the scores. It is a Lipschitz
function of the scores. If the scores move with the speed `v`, then the logarithm of each weight
moves with the speed of its score minus the average speed. This gives solutions of the replicator
dynamics.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Set
open scoped Topology

variable {A : Type*} [Fintype A]

/-- The normalization of the exponential weights. -/
private noncomputable def mass (p : StdSimplex ℝ A) (S : A → ℝ) : ℝ :=
  ∑ a, p.weights a * Real.exp (S a)

private theorem mass_pos (p : StdSimplex ℝ A) (S : A → ℝ) : 0 < mass p S := by
  refine (Finset.sum_nonneg fun a _ => mul_nonneg (p.weights_nonneg a)
    (Real.exp_pos _).le).lt_of_ne fun h => ?_
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (p.weights_nonneg a)
    (Real.exp_pos _).le).mp h.symm
  have h₂ : ∑ a, p.weights a = 0 := Finset.sum_eq_zero fun a ha =>
    (mul_eq_zero.mp (h₁ a ha)).resolve_right (Real.exp_pos _).ne'
  rw [StdSimplex.total_of_fintype] at h₂
  exact one_ne_zero h₂

/-- The initial shares `p`, reweighted by the exponentials of the scores. -/
noncomputable def tilt (p : StdSimplex ℝ A) (S : A → ℝ) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a => p.weights a * Real.exp (S a) / mass p S
  nonneg a := div_nonneg (mul_nonneg (p.weights_nonneg a) (Real.exp_pos _).le) (mass_pos p S).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, p.weights a * Real.exp (S a) / mass p S = 1
    rw [← Finset.sum_div]
    exact div_self (mass_pos p S).ne'

private theorem tilt_weights (p : StdSimplex ℝ A) (S : A → ℝ) (a : A) :
    (tilt p S).weights a = p.weights a * Real.exp (S a) / mass p S := rfl

/-- Scores that are zero change nothing. -/
theorem tilt_zero (p : StdSimplex ℝ A) : tilt p 0 = p := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  simp [tilt_weights, mass, StdSimplex.total_of_fintype]

private theorem exp_mul_tilt_le (p : StdSimplex ℝ A) (S T : A → ℝ) (a : A) :
    Real.exp (-(2 * ‖S - T‖)) * (tilt p T).weights a ≤ (tilt p S).weights a := by
  have hd (b : A) : |S b - T b| ≤ ‖S - T‖ := norm_le_pi_norm (S - T) b
  have hmass : mass p S ≤ Real.exp ‖S - T‖ * mass p T := by
    rw [mass, mass, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hd b)).2]))
      (p.weights_nonneg b)
  rw [tilt_weights, tilt_weights, le_div_iff₀ (mass_pos p S)]
  have hexp : Real.exp (-(2 * ‖S - T‖)) * Real.exp (T a) * Real.exp ‖S - T‖ ≤ Real.exp (S a) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hd a)).1])
  have hT := mass_pos p T
  calc Real.exp (-(2 * ‖S - T‖)) * (p.weights a * Real.exp (T a) / mass p T) * mass p S
      ≤ Real.exp (-(2 * ‖S - T‖)) * (p.weights a * Real.exp (T a) / mass p T) *
          (Real.exp ‖S - T‖ * mass p T) :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (mul_nonneg (p.weights_nonneg a) (Real.exp_pos _).le) hT.le))
    _ = p.weights a * (Real.exp (-(2 * ‖S - T‖)) * Real.exp (T a) * Real.exp ‖S - T‖) := by
        field_simp
    _ ≤ p.weights a * Real.exp (S a) := mul_le_mul_of_nonneg_left hexp (p.weights_nonneg a)

/-- The shares are a Lipschitz function of the scores. -/
theorem l1Dist_tilt_le (p : StdSimplex ℝ A) (S T : A → ℝ) :
    l1Dist (tilt p S) (tilt p T) ≤ 4 * ‖S - T‖ := by
  have hexp : 1 - 2 * ‖S - T‖ ≤ Real.exp (-(2 * ‖S - T‖)) := by
    linarith [Real.add_one_le_exp (-(2 * ‖S - T‖))]
  have key (a : A) : |(tilt p S).weights a - (tilt p T).weights a| ≤
      2 * ‖S - T‖ * ((tilt p S).weights a + (tilt p T).weights a) := by
    have h₁ := exp_mul_tilt_le p S T a
    have h₂ := exp_mul_tilt_le p T S a
    rw [norm_sub_rev] at h₂
    have hs := (tilt p S).weights_nonneg a
    have ht := (tilt p T).weights_nonneg a
    have h₃ := mul_le_mul_of_nonneg_right hexp hs
    have h₄ := mul_le_mul_of_nonneg_right hexp ht
    have h₅ := mul_nonneg (norm_nonneg (S - T)) hs
    have h₆ := mul_nonneg (norm_nonneg (S - T)) ht
    rw [abs_le]
    constructor <;> linarith
  refine (Finset.sum_le_sum fun a _ => key a).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, StdSimplex.total_of_fintype,
    StdSimplex.total_of_fintype]
  ring

/-- The tilted point is continuous in the scores. -/
theorem continuous_tilt (p : StdSimplex ℝ A) : Continuous (tilt p) := by
  refine continuous_iff_continuousAt.2 fun S => (nhds_basis_weights _).tendsto_right_iff.2
    fun δ hδ => ?_
  filter_upwards [Metric.ball_mem_nhds S (show 0 < δ / 4 by linarith)] with T hT a
  rw [Metric.mem_ball, dist_eq_norm] at hT
  exact ((Finset.single_le_sum (f := fun a => |(tilt p T).weights a - (tilt p S).weights a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans (l1Dist_tilt_le p T S)).trans_lt
      (by linarith)

/-- An action has a positive weight after the tilt if and only if it has one before. -/
theorem weights_tilt_pos_iff (p : StdSimplex ℝ A) (S : A → ℝ) (a : A) :
    0 < (tilt p S).weights a ↔ 0 < p.weights a := by
  rw [tilt_weights, div_pos_iff_of_pos_right (mass_pos p S),
    mul_pos_iff_of_pos_right (Real.exp_pos _)]

/-- The scores can be read off from the tilted point, up to a common number: the difference of two
scores is the difference of the logarithms of the growth factors. -/
theorem log_weights_tilt_sub (p : StdSimplex ℝ A) (S : A → ℝ) {a b : A} (ha : 0 < p.weights a)
    (hb : 0 < p.weights b) :
    Real.log ((tilt p S).weights a / p.weights a) - Real.log ((tilt p S).weights b / p.weights b) =
      S a - S b := by
  have h (c : A) (hc : 0 < p.weights c) : Real.log ((tilt p S).weights c / p.weights c) =
      S c - Real.log (mass p S) := by
    rw [tilt_weights, ← Real.log_exp (S c), ← Real.log_div (Real.exp_pos _).ne' (mass_pos p S).ne']
    congr 1
    rw [Real.log_exp]
    field_simp
  rw [h a ha, h b hb]
  ring

/-- If the weights of `q` are proportional to the weights of `p` times the exponentials of the
scores, then `q` is the tilted point. -/
theorem eq_tilt_of_forall {p q : StdSimplex ℝ A} {S : A → ℝ} {k : ℝ}
    (h : ∀ a, q.weights a = p.weights a * Real.exp (S a) * k) : q = tilt p S := by
  have h₁ : mass p S * k = 1 := by
    rw [mass, Finset.sum_mul, ← q.total_of_fintype]
    exact Finset.sum_congr rfl fun a _ => (h a).symm
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
  rw [h, tilt_weights, eq_div_iff (mass_pos p S).ne', mul_assoc, mul_comm k, h₁, mul_one]

/-- If the scores have the derivative `v`, then the weight of `a` grows with the rate `v a` minus
the average of `v`. -/
theorem hasDerivWithinAt_tilt (p : StdSimplex ℝ A) {S : ℝ → A → ℝ} {v : A → ℝ} {s : Set ℝ} {t : ℝ}
    (hS : ∀ a, HasDerivWithinAt (fun u => S u a) (v a) s t) (a : A) :
    HasDerivWithinAt (fun u => (tilt p (S u)).weights a)
      ((tilt p (S t)).weights a * (v a - (tilt p (S t)).iConvexComb v)) s t := by
  have hd (b : A) : HasDerivWithinAt (fun s => p.weights b * Real.exp (S s b))
      (p.weights b * Real.exp (S t b) * v b) s t :=
    (((hS b).exp).const_mul (p.weights b)).congr_deriv (by ring)
  have hmass : HasDerivWithinAt (fun s => mass p (S s))
      (∑ b, p.weights b * Real.exp (S t b) * v b) s t :=
    HasDerivWithinAt.fun_sum fun b _ => hd b
  have hZ := (mass_pos p (S t)).ne'
  have havg : ∑ b, p.weights b * Real.exp (S t b) * v b =
      mass p (S t) * (tilt p (S t)).iConvexComb v := by
    rw [iConvexComb_eq_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tilt_weights]
    field_simp
  rw [havg] at hmass
  refine ((hd a).fun_div hmass hZ).congr_deriv ?_
  rw [tilt_weights]
  field_simp

end

end GameTheoryLib.MathlibExtras
