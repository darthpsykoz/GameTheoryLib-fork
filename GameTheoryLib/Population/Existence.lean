module

public import GameTheoryLib.Population.Replicator

import GameTheoryLib.MathlibExtras.GlobalSolution
import GameTheoryLib.MathlibExtras.Tilt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and uniqueness for the replicator dynamics

If payoffs are Lipschitz, then exactly one path of the replicator dynamics starts at every state,
and it exists for all nonnegative times. The path depends continuously on its start.

The proof of existence works with scores. The score of an action is its accumulated payoff, and its
share is proportional to its initial share times the exponential of its score. The scores solve a
differential equation with a bounded Lipschitz vector field on the whole space, so the state never
has to be kept inside the simplex.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity MathlibExtras Set
open scoped NNReal

variable {A : Type*} [Fintype A] {G : PopulationGame A} {K : ℝ}

/-- Lipschitz payoffs are bounded, and the constant can be taken nonnegative. -/
private theorem IsLipschitz.exists_bound (hK : G.IsLipschitz K) (p : StdSimplex ℝ A) :
    ∃ L M : ℝ≥0, G.IsLipschitz L ∧ ∀ x a, |G.payoff x a| ≤ M := by
  have hL : G.IsLipschitz K.toNNReal := fun x y a => (hK x y a).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (l1Dist_nonneg x y))
  refine ⟨K.toNNReal, ⟨∑ a, |G.payoff p a| + K.toNNReal * 2, by positivity⟩, hL, fun x a => ?_⟩
  have h₁ := (hL x p a).trans (mul_le_mul_of_nonneg_left (l1Dist_le_two x p)
    K.toNNReal.coe_nonneg)
  have h₂ : |G.payoff p a| ≤ ∑ a, |G.payoff p a| :=
    Finset.single_le_sum (f := fun a => |G.payoff p a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
  have h₃ := abs_sub_abs_le_abs_sub (G.payoff x a) (G.payoff p a)
  change |G.payoff x a| ≤ ∑ a, |G.payoff p a| + K.toNNReal * 2
  linarith

/-- If payoffs are Lipschitz, then a path of the replicator dynamics starts at every state and
exists for all nonnegative times.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.3. There, for every mean dynamic with a Lipschitz vector field. -/
theorem IsLipschitz.exists_isReplicatorSolution (hK : G.IsLipschitz K) (p : StdSimplex ℝ A) :
    ∃ x, G.IsReplicatorSolution x ∧ x 0 = p := by
  obtain ⟨L, M, hL, hM⟩ := hK.exists_bound p
  have hlip : LipschitzWith (L * 4) fun S : A → ℝ => G.payoff (tilt p S) := by
    refine LipschitzWith.of_dist_le_mul fun S T => ?_
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    refine (hL (tilt p S) (tilt p T) a).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (l1Dist_tilt_le p S T) L.coe_nonneg
  obtain ⟨S, hS₀, hS⟩ := exists_forall_hasDerivWithinAt_Ici hlip (L := M)
    (fun S => (pi_norm_le_iff_of_nonneg M.coe_nonneg).mpr fun a => hM _ a) 0
  exact ⟨fun t => tilt p (S t), fun t ht a =>
    hasDerivWithinAt_tilt p (fun b => hasDerivWithinAt_pi.mp (hS t ht) b) a,
    (congrArg (tilt p) hS₀).trans (tilt_zero p)⟩

/-- **Paths depend continuously on the start.** If payoffs are Lipschitz, then the distance between
two paths of the replicator dynamics grows at most exponentially. The rate `C` is the same for all
paths. -/
theorem IsLipschitz.exists_abs_sub_le (hK : G.IsLipschitz K) :
    ∃ C, ∀ x y, G.IsReplicatorSolution x → G.IsReplicatorSolution y → ∀ t, 0 ≤ t → ∀ a,
      |(x t).weights a - (y t).weights a| ≤ l1Dist (x 0) (y 0) * Real.exp (C * t) := by
  rcases isEmpty_or_nonempty (StdSimplex ℝ A) with _ | ⟨⟨p⟩⟩
  · exact ⟨0, fun x => isEmptyElim (x 0)⟩
  have : Nonempty (StdSimplex ℝ A) := ⟨p⟩
  obtain ⟨L, M, hL, hM⟩ := hK.exists_bound p
  let e (z : StdSimplex ℝ A) : A → ℝ := fun a => z.weights a
  have he : Function.Injective e := fun z w h =>
    StdSimplex.weights_inj.mp (Finsupp.ext fun a => congrFun h a)
  let g (z : StdSimplex ℝ A) (a : A) : ℝ :=
    z.weights a * (G.payoff z a - G.groupPayoff z z)
  let v (w : A → ℝ) : A → ℝ := g (Function.invFun e w)
  have hv (z : StdSimplex ℝ A) : v (e z) = g z :=
    congrArg g (Function.leftInverse_invFun he z)
  have hgp (z : StdSimplex ℝ A) : |G.groupPayoff z z| ≤ M := by
    rw [abs_le]
    constructor
    · rw [← iConvexComb_const z (-(M : ℝ))]
      exact iConvexComb_mono fun a _ => (abs_le.mp (hM z a)).1
    · rw [← iConvexComb_const z (M : ℝ)]
      exact iConvexComb_mono fun a _ => (abs_le.mp (hM z a)).2
  let n : ℝ≥0 := Fintype.card A
  have hsum (z w : StdSimplex ℝ A) : l1Dist z w ≤ n * ‖e z - e w‖ := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => norm_le_pi_norm (e z - e w) a).trans_eq ?_
    simp [n]
  have hdiff (z w : StdSimplex ℝ A) : |G.groupPayoff z z - G.groupPayoff w w| ≤
      (L + M) * (n * ‖e z - e w‖) := by
    have h₁ : G.groupPayoff z z - G.groupPayoff w w =
        ∑ a, (z.weights a * (G.payoff z a - G.payoff w a) +
          (z.weights a - w.weights a) * G.payoff w a) := by
      rw [groupPayoff_eq_sum, groupPayoff_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h₂ (a : A) : |z.weights a * (G.payoff z a - G.payoff w a) +
        (z.weights a - w.weights a) * G.payoff w a| ≤
          z.weights a * (L * l1Dist z w) +
            |z.weights a - w.weights a| * M := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (z.weights_nonneg a)]
        exact mul_le_mul_of_nonneg_left (hL z w a) (z.weights_nonneg a)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM w a) (abs_nonneg _)
    rw [h₁]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h₂ a)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, StdSimplex.total_of_fintype]
    change 1 * (L * l1Dist z w) + l1Dist z w * M ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (hsum z w) (add_nonneg L.coe_nonneg M.coe_nonneg)]
  have hlip : LipschitzOnWith (2 * M + (2 * L + M) * n) v (range e) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
    rw [hv, hv, dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    have h₁ : g z a - g w a = (z.weights a - w.weights a) * (G.payoff z a - G.groupPayoff z z) +
        w.weights a * ((G.payoff z a - G.payoff w a) -
          (G.groupPayoff z z - G.groupPayoff w w)) := by
      simp only [g]
      ring
    have h₂ : |z.weights a - w.weights a| ≤ ‖e z - e w‖ := norm_le_pi_norm (e z - e w) a
    have h₃ : |G.payoff z a - G.groupPayoff z z| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hM z a, hgp z])
    have h₄ : |(G.payoff z a - G.payoff w a) - (G.groupPayoff z z - G.groupPayoff w w)| ≤
        (2 * L + M) * n * ‖e z - e w‖ := by
      refine (abs_sub _ _).trans ?_
      have := (hL z w a).trans (mul_le_mul_of_nonneg_left (hsum z w) L.coe_nonneg)
      linarith [hdiff z w]
    change |g z a - g w a| ≤ (2 * M + (2 * L + M) * n) * ‖e z - e w‖
    rw [h₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (w.weights_nonneg a), add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (w.weights_apply_le_one a)).trans h₄
  have hd {z : ℝ → StdSimplex ℝ A} (hz : G.IsReplicatorSolution z) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => e (z s)) (v (e (z t))) (Ici 0) t := by
    rw [hv]
    exact hasDerivWithinAt_pi.mpr fun a => hz t ht a
  refine ⟨(2 * M + (2 * L + M) * n : ℝ≥0), fun x y hx hy t ht a => ?_⟩
  have h₁ : dist (e (x 0)) (e (y 0)) ≤ l1Dist (x 0) (y 0) := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (l1Dist_nonneg _ _)]
    exact fun b => Finset.single_le_sum (f := fun b => |(x 0).weights b - (y 0).weights b|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ b)
  have h₂ := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := t) (v := fun _ => v)
    (s := fun _ => range e) (f := fun s => e (x s)) (g := fun s => e (y s))
    (fun _ _ => hlip) (fun s hs => (hd hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd hx s hs.1).mono (Ici_subset_Ici.mpr hs.1)) (fun s _ => ⟨x s, rfl⟩)
    (fun s hs => (hd hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd hy s hs.1).mono (Ici_subset_Ici.mpr hs.1)) (fun s _ => ⟨y s, rfl⟩)
    h₁ t ⟨ht, le_rfl⟩
  rw [sub_zero, dist_eq_norm] at h₂
  exact (norm_le_pi_norm (e (x t) - e (y t)) a).trans h₂

/-- If payoffs are Lipschitz, then two paths of the replicator dynamics that start at the same state
agree at all nonnegative times.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.3. There, for every mean dynamic with a Lipschitz vector field. -/
theorem IsReplicatorSolution.eqOn (hK : G.IsLipschitz K) {x y : ℝ → StdSimplex ℝ A}
    (hx : G.IsReplicatorSolution x) (hy : G.IsReplicatorSolution y) (h₀ : x 0 = y 0) :
    EqOn x y (Ici 0) := by
  obtain ⟨C, hC⟩ := hK.exists_abs_sub_le
  intro t ht
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  have h₁ := hC x y hx hy t ht a
  rw [h₀, show l1Dist (y 0) (y 0) = 0 by simp [l1Dist], zero_mul] at h₁
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h₁)

end

end GameTheoryLib.PopulationGame
