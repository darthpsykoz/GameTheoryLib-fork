module

public import GameTheoryLib.Population.LogitRule
public import GameTheoryLib.Population.Potential

import GameTheoryLib.Population.Contractive
import GameTheoryLib.Population.LongRun
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The logit rule in the long run

If agents use the logit rule, then the state moves to its logit choice. We prove that a path only
comes close again and again to rest points of the rule, for two kinds of games.

* In a potential game, take the potential plus `η` times the entropy of the state. This sum
  increases along each path (`IsRevisionPath.logit_eq_of_isPotential`).
* In random matching with a contractive game, compare the best sum of the payoff and `η` times the
  entropy with the present one. The difference falls along each path
  (`IsContractive.logit_eq_of_mapClusterPt`). There is only one rest point, and all paths converge
  to it (`IsContractive.exists_forall_tendsto_logitRule`).

The entropy has no derivative at the boundary of the simplex. But after the start, all actions are
in use (`IsRevisionPath.weights_pos_of_logitRule`).

## References

* `[LT11]`, §6.7
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} [Fintype A] [Nonempty A] {G : PopulationGame A} {u : A → A → ℝ} {η : ℝ}
  {P : StdSimplex ℝ A → ℝ} {x : ℝ → StdSimplex ℝ A} {z : StdSimplex ℝ A}

/-- Along a path of the logit rule, all actions are in use after the start. -/
theorem IsRevisionPath.weights_pos_of_logitRule (hx : IsRevisionPath (G.logitRule η) x) {t : ℝ}
    (ht : 0 < t) (a : A) : 0 < (x t).weights a := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun s => (x s).weights a * Real.exp s)
      ((logit η (G.payoff (x s))).weights a * Real.exp s) (Ici 0) s := by
    have h := (hx s hs a).fun_mul (Real.hasDerivAt_exp s).hasDerivWithinAt
    rw [drift_logitRule] at h
    convert h using 1
    ring
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    fun s _ => mul_pos (logit_weights_pos _ _ a) (Real.exp_pos s)
  have h₁ := hmono self_mem_Ici ht.le ht
  simp only [Real.exp_zero, mul_one] at h₁
  exact pos_of_mul_pos_left (((x 0).weights_nonneg a).trans_lt h₁) (Real.exp_pos t).le

/-- The gains along the drift, with the entropy. -/
private theorem le_sum_drift_mul (hη : 0 < η) {y : StdSimplex ℝ A} (hy : ∀ a, 0 < y.weights a) :
    η * ∑ a, ((logit η (G.payoff y)).weights a - y.weights a) ^ 2 ≤
      ∑ a, drift (G.logitRule η) y a * (G.payoff y a - η * Real.log (y.weights a)) := by
  let L := logit η (G.payoff y)
  let c := η * Real.log (∑ b, Real.exp (G.payoff y b / η))
  have h₁ : ∑ a, drift (G.logitRule η) y a * (G.payoff y a - η * Real.log (y.weights a)) =
      ∑ a, drift (G.logitRule η) y a * (G.payoff y a - c - η * Real.log (y.weights a)) := by
    have h : ∑ a, drift (G.logitRule η) y a * c = 0 := by
      rw [← Finset.sum_mul, sum_drift, zero_mul]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h₁, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h₂ : G.payoff y a - c - η * Real.log (y.weights a) =
      η * (Real.log (L.weights a) - Real.log (y.weights a)) := by
    simp only [c]
    linear_combination logit_payoff_eq hη.ne' (G.payoff y) a
  have hL : 0 < L.weights a := logit_weights_pos _ _ a
  -- The logarithm has a slope of at least one between zero and one.
  have hlog {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1) :
      s - r ≤ Real.log s - Real.log r := by
    have hs₀ := hr.trans_le hrs
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hs₀ hr)
    rw [Real.log_div hs₀.ne' hr.ne', inv_div] at h
    have h₃ : r / s ≤ 1 - (s - r) := by
      rw [div_le_iff₀ hs₀]
      nlinarith [mul_nonneg (sub_nonneg.2 hrs) (sub_nonneg.2 hs)]
    linarith
  rw [h₂, drift_logitRule]
  change η * (L.weights a - y.weights a) ^ 2 ≤
    (L.weights a - y.weights a) * (η * (Real.log (L.weights a) - Real.log (y.weights a)))
  have h₃ : (L.weights a - y.weights a) ^ 2 ≤
      (L.weights a - y.weights a) * (Real.log (L.weights a) - Real.log (y.weights a)) := by
    rcases le_total (y.weights a) (L.weights a) with h | h
    · rw [sq]
      exact mul_le_mul_of_nonneg_left (hlog (hy a) h (L.weights_apply_le_one a))
        (sub_nonneg.2 h)
    · have h₄ := hlog hL h (y.weights_apply_le_one a)
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h₄)]
  have := mul_le_mul_of_nonneg_left h₃ hη.le
  linarith

/-- If a continuous function of the state increases fast enough along all paths inside the simplex,
then a path only comes close again and again to rest points. -/
private theorem logit_eq_of_mapClusterPt (hη : 0 < η) (hG : ∀ a, Continuous fun x => G.payoff x a)
    (hPc : Continuous P)
    (hP : ∀ y, IsRevisionPath (G.logitRule η) y → (∀ t, 0 ≤ t → ∀ a, 0 < (y t).weights a) →
      ∀ t, 0 ≤ t → ∃ r, HasDerivWithinAt (fun s => P (y s)) r (Ici 0) t ∧
        ∑ a, drift (G.logitRule η) (y t) a *
          (G.payoff (y t) a - η * Real.log ((y t).weights a)) ≤ r)
    (hx : IsRevisionPath (G.logitRule η) x) (hz : MapClusterPt z atTop x) :
    logit η (G.payoff z) = z := by
  -- Start one unit of time later. Then all actions are in use.
  let y (t : ℝ) : StdSimplex ℝ A := x (t + 1)
  have hy : IsRevisionPath (G.logitRule η) y := fun t ht a => by
    have h := (hx (t + 1) (by linarith) a).comp t
      ((hasDerivAt_id t).add_const 1).hasDerivWithinAt (s := Ici 0)
      fun s (hs : 0 ≤ s) => (by simp only [id, mem_Ici]; linarith)
    rwa [mul_one] at h
  have hy₀ (t : ℝ) (ht : 0 ≤ t) (a : A) : 0 < (y t).weights a :=
    hx.weights_pos_of_logitRule (by linarith) a
  have hyz : MapClusterPt z atTop y := by
    have h : map (fun t : ℝ => t + 1) atTop = atTop :=
      (OrderIso.addRight (1 : ℝ)).map_atTop
    rw [MapClusterPt, ← h, map_map] at hz
    exact hz
  have hd := continuous_drift (continuous_logitRule (η := η) hG)
  have h := hy.eq_zero_of_mapClusterPt (P := P)
    (g := fun y => η * ∑ a, drift (G.logitRule η) y a ^ 2) hPc
    (continuous_const.mul (continuous_finsetSum _ fun a _ => (hd a).pow 2)) hd
    (fun y => mul_nonneg hη.le (Finset.sum_nonneg fun a _ => sq_nonneg _)) (fun t ht => ?_) hyz
  · refine drift_logitRule_eq_zero_iff.1 fun a => ?_
    exact (pow_eq_zero_iff two_ne_zero).1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => sq_nonneg _).1 ((mul_eq_zero.1 h).resolve_left hη.ne') a (Finset.mem_univ a))
  · obtain ⟨r, hr, hle⟩ := hP y hy hy₀ t ht
    refine ⟨r, hr, le_trans ?_ hle⟩
    simp only [drift_logitRule (η := η) (G := G) (y t)] at *
    simpa only [drift_logitRule] using le_sum_drift_mul (G := G) hη (hy₀ t ht)

omit [Nonempty A] in
private theorem continuous_entropy :
    Continuous fun y : StdSimplex ℝ A => ∑ a, y.weights a * Real.log (y.weights a) :=
  continuous_finsetSum _ fun a _ =>
    Real.continuous_mul_log.comp (StdSimplex.continuous_weights_apply ℝ a)

private theorem hasDerivWithinAt_entropy (hx : IsRevisionPath (G.logitRule η) x)
    (hx₀ : ∀ t, 0 ≤ t → ∀ a, 0 < (x t).weights a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∑ a, (x s).weights a * Real.log ((x s).weights a))
      (∑ a, drift (G.logitRule η) (x t) a * Real.log ((x t).weights a)) (Ici 0) t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ =>
    (Real.hasDerivAt_mul_log (hx₀ t ht a).ne').comp_hasDerivWithinAt t (hx t ht a)
  have h₀ : ∑ a, (Real.log ((x t).weights a) + 1) * drift (G.logitRule η) (x t) a =
      ∑ a, drift (G.logitRule η) (x t) a * Real.log ((x t).weights a) := by
    rw [← add_zero (∑ a, drift (G.logitRule η) (x t) a * _), ← sum_drift (G.logitRule η) (x t),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h₀] at h
  exact h

/-! ### Potential games -/

/-- **The logit rule in potential games.** Let a path of the logit rule come close to a state again
and again. Then this state is a rest point of the rule. -/
theorem IsRevisionPath.logit_eq_of_isPotential (hη : 0 < η) (hP : G.IsPotential P)
    (hPc : Continuous P) (hG : ∀ a, Continuous fun x => G.payoff x a)
    (hx : IsRevisionPath (G.logitRule η) x) (hz : MapClusterPt z atTop x) :
    logit η (G.payoff z) = z := by
  refine logit_eq_of_mapClusterPt (P := fun y =>
    P y - η * ∑ a, y.weights a * Real.log (y.weights a)) hη hG
    (hPc.sub (continuous_const.mul continuous_entropy)) (fun y hy hy₀ t ht => ?_) hx hz
  refine ⟨_, (hP y _ t (hy t ht)).fun_sub ((hasDerivWithinAt_entropy hy hy₀ ht).const_mul η), ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a _ => by linarith

/-- **Loads.** Let the payoff of each action fall with its own share. For each noise `η > 0`, the
logit rule has exactly one rest point, and all paths converge to it. -/
theorem exists_forall_tendsto_logitRule_loadGame {c : A → ℝ → ℝ} (hc : ∀ a, Continuous (c a))
    (hc' : ∀ a, StrictAnti (c a)) (hη : 0 < η) :
    ∃ z, (∀ y, logit η ((loadGame c).payoff y) = y ↔ y = z) ∧
      ∀ x, IsRevisionPath ((loadGame c).logitRule η) x → Tendsto x atTop (𝓝 z) := by
  have hG := continuous_payoff_loadGame hc
  obtain ⟨z, hz⟩ := exists_logit_eq hG η
  have h (y : StdSimplex ℝ A) (hy : logit η ((loadGame c).payoff y) = y) : y = z :=
    (isStrictlyContractive_loadGame hc').isContractive.eq_of_logit_eq hη hy hz
  refine ⟨z, fun y => ⟨h y, fun hy => hy ▸ hz⟩, fun x hx => ?_⟩
  have hPc : Continuous fun x : StdSimplex ℝ A => ∑ a, ∫ s in 0..x.weights a, c a s :=
    continuous_finsetSum _ fun a _ => (intervalIntegral.continuous_primitive
      (fun _ _ => (hc a).intervalIntegrable _ _) 0).comp (StdSimplex.continuous_weights_apply ℝ a)
  exact isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun y _ hy =>
    h y (hx.logit_eq_of_isPotential hη (isPotential_loadGame hc) hPc hG hy)

/-! ### Contractive games -/

/-- **The logit rule in contractive games.** In random matching with a contractive game, let a path
of the logit rule come close to a state again and again. Then this state is a rest point of the
rule. -/
theorem IsContractive.logit_eq_of_mapClusterPt (h : (matching u).IsContractive) (hη : 0 < η)
    (hx : IsRevisionPath ((matching u).logitRule η) x) (hz : MapClusterPt z atTop x) :
    logit η ((matching u).payoff z) = z := by
  have hG := continuous_payoff_matching u
  have hpay (y : StdSimplex ℝ A) (a : A) :
      (matching u).payoff y a = ∑ b, y.weights b * u a b := iConvexComb_eq_univ_sum _ _
  let S (y : StdSimplex ℝ A) : ℝ := ∑ a, Real.exp ((matching u).payoff y a / η)
  have hS (y : StdSimplex ℝ A) : 0 < S y :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hSc : Continuous S := continuous_finsetSum _ fun a _ =>
    Real.continuous_exp.comp ((hG a).div_const η)
  refine PopulationGame.logit_eq_of_mapClusterPt (P := fun y =>
    ∑ a, y.weights a * (matching u).payoff y a -
      η * ∑ a, y.weights a * Real.log (y.weights a) - η * Real.log (S y)) hη hG
    (((continuous_finsetSum _ fun a _ => (StdSimplex.continuous_weights_apply ℝ a).mul
      (hG a)).sub (continuous_const.mul continuous_entropy)).sub
        (continuous_const.mul (hSc.log fun y => (hS y).ne'))) (fun y hy hy₀ t ht => ?_) hx hz
  let V := drift ((matching u).logitRule η) (y t)
  let w (a : A) : ℝ := ∑ b, V b * u a b
  let L := logit η ((matching u).payoff (y t))
  have hw (a : A) : HasDerivWithinAt (fun s => (matching u).payoff (y s) a) (w a) (Ici 0) t := by
    simp only [hpay]
    exact HasDerivWithinAt.fun_sum fun b _ => (hy t ht b).mul_const (u a b)
  have hlog : HasDerivWithinAt (fun s => η * Real.log (S (y s))) (∑ a, L.weights a * w a)
      (Ici 0) t := by
    have h₁ := ((HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ =>
      ((hw a).div_const η).exp).log (hS (y t)).ne').const_mul η
    convert h₁ using 1
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [L, logit_weights]
    field_simp
  refine ⟨_, ((HasDerivWithinAt.fun_sum fun a _ => (hy t ht a).fun_mul (hw a)).fun_sub
    ((hasDerivWithinAt_entropy hy hy₀ ht).const_mul η)).fun_sub hlog, ?_⟩
  -- Moving to the logit choice does not make this move more attractive.
  have h₁ : ∑ a, V a * w a ≤ 0 := by
    have h₂ := h (y t) L
    have h₃ : (matching u).groupPayoff L L - (matching u).groupPayoff (y t) L -
        ((matching u).groupPayoff L (y t) - (matching u).groupPayoff (y t) (y t)) =
          ∑ a, V a * w a := by
      simp only [groupPayoff_eq_sum, hpay, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h₄ : w a = ∑ b, L.weights b * u a b - ∑ b, (y t).weights b * u a b := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by simp only [V, L, drift_logitRule]; ring
      rw [h₄]
      simp only [V, drift_logitRule]
      ring
    linarith
  have h₂ : ∑ a, V a * w a = ∑ a, L.weights a * w a - ∑ a, (y t).weights a * w a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [V, L, drift_logitRule]; ring
  have h₃ : ∑ a, V a * ((matching u).payoff (y t) a - η * Real.log ((y t).weights a)) =
      ∑ a, V a * (matching u).payoff (y t) a -
        η * ∑ a, V a * Real.log ((y t).weights a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  change ∑ a, V a * ((matching u).payoff (y t) a - η * Real.log ((y t).weights a)) ≤
    ∑ a, (V a * (matching u).payoff (y t) a + (y t).weights a * w a) -
      η * ∑ a, V a * Real.log ((y t).weights a) - ∑ a, L.weights a * w a
  rw [h₃, Finset.sum_add_distrib]
  linarith

/-- **Convergence.** In random matching with a contractive game, the logit rule has exactly one rest
point for each noise `η > 0`, and all paths converge to it. -/
theorem IsContractive.exists_forall_tendsto_logitRule (h : (matching u).IsContractive)
    (hη : 0 < η) : ∃ z, (∀ y, logit η ((matching u).payoff y) = y ↔ y = z) ∧
      ∀ x, IsRevisionPath ((matching u).logitRule η) x → Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz⟩ := exists_logit_eq (continuous_payoff_matching u) η
  have h₁ (y : StdSimplex ℝ A) (hy : logit η ((matching u).payoff y) = y) : y = z :=
    h.eq_of_logit_eq hη hy hz
  exact ⟨z, fun y => ⟨h₁ y, fun hy => hy ▸ hz⟩, fun x hx =>
    isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun y _ hy =>
      h₁ y (h.logit_eq_of_mapClusterPt hη hx hy)⟩

end

end GameTheoryLib.PopulationGame
