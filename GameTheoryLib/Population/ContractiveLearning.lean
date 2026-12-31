module

public import GameTheoryLib.Population.LongRun

import GameTheoryLib.Population.Potential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning rules in contractive games

In a contractive game, moving does not become more attractive after others have moved. The
replicator dynamics do not always converge in such games. For example, in rock, paper, scissors the
shares can go around in circles. But the excess payoff rule and the comparison rule lead to
equilibria. We prove this for random matching.

The excess payoff rule has a function that falls along each path: the sum of the squares of the
positive excess payoffs. For the comparison rule, take the squares of all gains that agents can make
if they switch, and add them up. If this sum does not fall any more, then nobody can gain.

If a path comes close to a state again and again, then this state is a Nash equilibrium
(`IsContractive.isNashEquilibrium_of_excessPayoffRule`,
`IsContractive.isNashEquilibrium_of_comparisonRule`). If there is only one equilibrium, then all
paths converge to it, for each start.

## References

* `[LT11]`, §6.7
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} [Fintype A] {u : A → A → ℝ} {ρ : StdSimplex ℝ A → A → A → ℝ}
  {x : ℝ → StdSimplex ℝ A} {z : StdSimplex ℝ A}

/-! ### The drift is a direction in the simplex -/

/-- In a contractive game, the payoffs of the drift do not increase in the direction of the
drift. -/
private theorem sum_drift_mul_sum_nonpos (h : (matching u).IsContractive)
    (hρ : ∀ x b a, 0 ≤ ρ x b a) (y : StdSimplex ℝ A) :
    ∑ a, drift ρ y a * ∑ b, drift ρ y b * u a b ≤ 0 := by
  let c : ℝ := 1 + ∑ a, ∑ b, ρ y a b
  have hrow (a : A) : ∑ b, ρ y a b ≤ c := by
    have := Finset.single_le_sum (f := fun a => ∑ b, ρ y a b)
      (fun a _ => Finset.sum_nonneg fun b _ => hρ y a b) (Finset.mem_univ a)
    simp only [c]
    linarith
  have hc : 0 < c := by
    have : 0 ≤ ∑ a, ∑ b, ρ y a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hρ y a b
    simp only [c]
    linarith
  -- A small step in the direction of the drift stays in the simplex.
  let q : StdSimplex ℝ A :=
    { weights := Finsupp.equivFunOnFinite.symm fun a => y.weights a + drift ρ y a / c
      nonneg := fun a => by
        change 0 ≤ y.weights a + drift ρ y a / c
        have h₁ : 0 ≤ ∑ b, y.weights b * ρ y b a :=
          Finset.sum_nonneg fun b _ => mul_nonneg (y.weights_nonneg b) (hρ y b a)
        have h₂ : y.weights a * ∑ b, ρ y a b ≤ y.weights a * c :=
          mul_le_mul_of_nonneg_left (hrow a) (y.weights_nonneg a)
        have h₃ : y.weights a + drift ρ y a / c =
            (y.weights a * c + drift ρ y a) / c := by field_simp
        rw [h₃]
        refine div_nonneg ?_ hc.le
        rw [drift]
        linarith
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ a, (y.weights a + drift ρ y a / c) = 1
        rw [Finset.sum_add_distrib, y.total_of_fintype]
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, sum_drift, zero_mul, add_zero] }
  have hq (a : A) : q.weights a = y.weights a + drift ρ y a / c := rfl
  have h₁ := h y q
  have hpay (y : StdSimplex ℝ A) (a : A) :
      (matching u).payoff y a = ∑ b, y.weights b * u a b := iConvexComb_eq_univ_sum _ _
  have h₂ : (matching u).groupPayoff q q - (matching u).groupPayoff y q -
      ((matching u).groupPayoff q y - (matching u).groupPayoff y y) =
        (∑ a, drift ρ y a * ∑ b, drift ρ y b * u a b) / c ^ 2 := by
    simp only [groupPayoff_eq_sum, hpay, hq]
    simp only [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h₃ : ∑ b, (y.weights b + drift ρ y b / c) * u a b =
        ∑ b, y.weights b * u a b + (∑ b, drift ρ y b * u a b) / c := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h₃]
    field_simp
    ring
  have h₃ : (∑ a, drift ρ y a * ∑ b, drift ρ y b * u a b) / c ^ 2 ≤ 0 := by
    rw [← h₂]
    linarith
  by_contra! hpos
  exact h₃.not_gt (div_pos hpos (pow_pos hc 2))

/-! ### The square of the positive part -/

private theorem hasDerivAt_sq_max (r : ℝ) :
    HasDerivAt (fun r : ℝ => max 0 r ^ 2) (2 * max 0 r) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_left hr.le, mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr] with s hs
    rw [max_eq_left (le_of_lt hs)]
    norm_num
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have h₁ : Tendsto (fun s : ℝ => max 0 s) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => max 0 s := continuous_const.max continuous_id
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h₁.congr' (eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) => ?_)
    rw [slope_def_field]
    rcases le_total s 0 with h | h
    · simp [max_eq_left h]
    · rw [max_eq_right h, max_self]
      field_simp
      ring
  · rw [max_eq_right hr.le]
    have h₁ : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [max_eq_right (le_of_lt hs)]

private theorem max_mul_self (r : ℝ) : max 0 r * r = max 0 r ^ 2 := by
  rcases le_total r 0 with h | h
  · simp [max_eq_left h]
  · rw [max_eq_right h, sq]

/-- How the payoffs change along a path. -/
private theorem hasDerivWithinAt_payoff (hx : IsRevisionPath ρ x) {t : ℝ} (ht : 0 ≤ t) (a : A) :
    HasDerivWithinAt (fun s => (matching u).payoff (x s) a)
      (∑ b, drift ρ (x t) b * u a b) (Ici 0) t := by
  have hpay (y : StdSimplex ℝ A) :
      (matching u).payoff y a = ∑ b, y.weights b * u a b := iConvexComb_eq_univ_sum _ _
  simp only [hpay]
  exact HasDerivWithinAt.fun_sum fun b _ => (hx t ht b).mul_const (u a b)

/-! ### The excess payoff rule -/

/-- **The excess payoff rule in contractive games.** In random matching with a contractive game, let
a path of the excess payoff rule come close to a state again and again. Then this state is a Nash
equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section 6.7,
states convergence in stable games for pairwise comparison rules, without a proof. -/
theorem IsContractive.isNashEquilibrium_of_excessPayoffRule (h : (matching u).IsContractive)
    (hx : IsRevisionPath (matching u).excessPayoffRule x) (hz : MapClusterPt z atTop x) :
    (matching u).IsNashEquilibrium z := by
  have hG := continuous_payoff_matching u
  let e (y : StdSimplex ℝ A) (a : A) : ℝ :=
    max 0 ((matching u).payoff y a - (matching u).groupPayoff y y)
  have he (a : A) : Continuous fun y => e y a :=
    continuous_const.max (continuous_payoff_sub_groupPayoff hG a)
  have he₀ (y : StdSimplex ℝ A) (a : A) : 0 ≤ e y a := le_max_left _ _
  let σ (y : StdSimplex ℝ A) : ℝ := ∑ a, e y a
  let S (y : StdSimplex ℝ A) : ℝ := ∑ a, e y a ^ 2
  have hσ : Continuous σ := continuous_finsetSum _ fun a _ => he a
  have hS : Continuous S := continuous_finsetSum _ fun a _ => (he a).pow 2
  have hdrift (y : StdSimplex ℝ A) (a : A) :
      drift (matching u).excessPayoffRule y a = e y a - y.weights a * σ y := by
    simp only [drift, excessPayoffRule, ← Finset.sum_mul, y.total_of_fintype, one_mul, σ, e]
  -- The payoffs along the drift.
  have hVF (y : StdSimplex ℝ A) :
      ∑ a, drift (matching u).excessPayoffRule y a * (matching u).payoff y a = S y := by
    have h₁ : ∑ a, y.weights a * ((matching u).payoff y a - (matching u).groupPayoff y y) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, y.total_of_fintype, one_mul]
      rw [← groupPayoff_eq_sum, sub_self]
    calc ∑ a, drift (matching u).excessPayoffRule y a * (matching u).payoff y a
        = ∑ a, drift (matching u).excessPayoffRule y a *
            ((matching u).payoff y a - (matching u).groupPayoff y y) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_drift, zero_mul,
            sub_zero]
      _ = S y - σ y * ∑ a, y.weights a *
            ((matching u).payoff y a - (matching u).groupPayoff y y) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hdrift, sub_mul, max_mul_self]
          ring
      _ = S y := by rw [h₁, mul_zero, sub_zero]
  have hzero := hx.eq_zero_of_mapClusterPt (P := fun y => -(S y / 2)) (g := fun y => σ y * S y)
    (hS.div_const 2).neg (hσ.mul hS)
    (continuous_drift (continuous_excessPayoffRule hG))
    (fun y => mul_nonneg (Finset.sum_nonneg fun a _ => he₀ y a)
      (Finset.sum_nonneg fun a _ => sq_nonneg _)) (fun t ht => ?_) hz
  · have hSz : S z = 0 := by
      rcases mul_eq_zero.1 hzero with h₁ | h₁
      · refine Finset.sum_eq_zero fun a _ => ?_
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun a _ => he₀ z a).1 h₁ a (Finset.mem_univ a)]
        norm_num
      · exact h₁
    rw [isNashEquilibrium_iff_forall_payoff_le]
    intro a
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 hSz a
      (Finset.mem_univ a)
    exact sub_nonpos.1 (max_eq_left_iff.1 ((pow_eq_zero_iff two_ne_zero).1 h₁))
  · -- The derivative.
    let V := drift (matching u).excessPayoffRule (x t)
    let w (a : A) : ℝ := ∑ b, V b * u a b
    have hw (a : A) := hasDerivWithinAt_payoff (u := u) hx ht a
    have havg : HasDerivWithinAt (fun s => (matching u).groupPayoff (x s) (x s))
        (∑ a, (V a * (matching u).payoff (x t) a + (x t).weights a * w a)) (Ici 0) t := by
      simp only [groupPayoff_eq_sum]
      exact HasDerivWithinAt.fun_sum fun a _ => (hx t ht a).fun_mul (hw a)
    have hd := ((HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ =>
      (hasDerivAt_sq_max _).comp_hasDerivWithinAt t ((hw a).fun_sub havg)).div_const 2).fun_neg
    refine ⟨_, hd, ?_⟩
    have h₁ := sum_drift_mul_sum_nonpos h (ρ := (matching u).excessPayoffRule)
      (fun _ _ _ => le_max_left _ _) (x t)
    have h₂ : ∑ a, V a * w a = ∑ a, e (x t) a * w a - σ (x t) * ∑ a, (x t).weights a * w a := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [V, hdrift]
      ring
    have h₃ : (∑ a, 2 * e (x t) a * (w a - (S (x t) + ∑ a, (x t).weights a * w a))) / 2 =
        ∑ a, e (x t) a * w a - σ (x t) * (S (x t) + ∑ a, (x t).weights a * w a) := by
      rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_add_distrib, hVF]
    change σ (x t) * S (x t) ≤
      -((∑ a, 2 * e (x t) a * (w a - (S (x t) + ∑ a, (x t).weights a * w a))) / 2)
    rw [h₃]
    change ∑ a, V a * w a ≤ 0 at h₁
    linarith

/-! ### The comparison rule -/

/-- **The comparison rule in contractive games.** In random matching with a contractive game, let a
path of the comparison rule with the exponent `1` (the Smith dynamics) come close to a state again
and again. Then this state is a Nash equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section 6.7,
after Sandholm (2011). There, for stable games and without a proof. -/
theorem IsContractive.isNashEquilibrium_of_comparisonRule (h : (matching u).IsContractive)
    (hx : IsRevisionPath ((matching u).comparisonRule 1) x) (hz : MapClusterPt z atTop x) :
    (matching u).IsNashEquilibrium z := by
  have hG := continuous_payoff_matching u
  let d (y : StdSimplex ℝ A) (b a : A) : ℝ :=
    max 0 ((matching u).payoff y a - (matching u).payoff y b)
  have hdc (b a : A) : Continuous fun y => d y b a := continuous_const.max ((hG a).sub (hG b))
  have hd₀ (y : StdSimplex ℝ A) (b a : A) : 0 ≤ d y b a := le_max_left _ _
  have hrule : (matching u).comparisonRule 1 = d := by
    funext y b a
    exact Real.rpow_one _
  rw [hrule] at hx
  have hw' := StdSimplex.continuous_weights_apply ℝ (M := A)
  -- The gains that an agent with the action `b` can make.
  let Ψ (y : StdSimplex ℝ A) (b : A) : ℝ := ∑ a, d y b a ^ 2
  have hΨ (y : StdSimplex ℝ A) (b a : A) : d y b a * (Ψ y a - Ψ y b) ≤ -d y b a ^ 3 := by
    rcases (hd₀ y b a).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      norm_num
    · have hlt : (matching u).payoff y b < (matching u).payoff y a := by
        by_contra! hle
        exact h₀.ne' (max_eq_left (sub_nonpos.2 hle))
      have h₁ : Ψ y a + d y b a ^ 2 ≤ Ψ y b := by
        classical
        simp only [Ψ]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ (fun c => d y b c ^ 2) (Finset.mem_univ a)]
        have h₂ : d y a a = 0 := by simp [d]
        have h₃ : ∑ c ∈ Finset.univ.erase a, d y a c ^ 2 ≤
            ∑ c ∈ Finset.univ.erase a, d y b c ^ 2 :=
          Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (hd₀ y a c)
            (max_le_max_left 0 (by linarith)) 2
        rw [h₂]
        linarith
      nlinarith
  let P (y : StdSimplex ℝ A) : ℝ := ∑ b, y.weights b * Ψ y b
  let g (y : StdSimplex ℝ A) : ℝ := (∑ b, ∑ a, y.weights b * d y b a ^ 3) / 2
  have hterm (y : StdSimplex ℝ A) (b a : A) : 0 ≤ y.weights b * d y b a ^ 3 :=
    mul_nonneg (y.weights_nonneg b) (pow_nonneg (hd₀ y b a) 3)
  have hzero := hx.eq_zero_of_mapClusterPt (P := fun y => -(P y / 2)) (g := g)
    ((continuous_finsetSum _ fun b _ => (hw' b).mul (continuous_finsetSum _ fun a _ =>
      (hdc b a).pow 2)).div_const 2).neg
    ((continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
      (hw' b).mul ((hdc b a).pow 3)).div_const 2) (continuous_drift hdc)
    (fun y => div_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hterm y b a)
      zero_le_two) (fun t ht => ?_) hz
  · rw [isNashEquilibrium_iff_forall_mem_support]
    intro b hb a
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm z b a).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => Finset.sum_nonneg fun a _ => hterm z b a).1
        ((div_eq_zero_iff.1 hzero).resolve_right two_ne_zero) b (Finset.mem_univ b)) a
      (Finset.mem_univ a)
    have h₂ := (mul_eq_zero.1 h₁).resolve_left (Finsupp.mem_support_iff.1 hb)
    exact sub_nonpos.1 (max_eq_left_iff.1 ((pow_eq_zero_iff three_ne_zero).1 h₂))
  · -- The derivative.
    let V := drift d (x t)
    let w (a : A) : ℝ := ∑ b, V b * u a b
    have hw (a : A) := hasDerivWithinAt_payoff (u := u) hx ht a
    have hdP : HasDerivWithinAt (fun s => P (x s)) (∑ b, (V b * Ψ (x t) b +
        (x t).weights b * ∑ a, 2 * d (x t) b a * (w a - w b))) (Ici 0) t :=
      HasDerivWithinAt.fun_sum fun b _ => (hx t ht b).fun_mul (HasDerivWithinAt.fun_sum fun a _ =>
        (hasDerivAt_sq_max _).comp_hasDerivWithinAt t ((hw a).fun_sub (hw b)))
    refine ⟨_, (hdP.div_const 2).fun_neg, ?_⟩
    have h₁ := sum_drift_mul_sum_nonpos h hd₀ (x t)
    change ∑ a, V a * w a ≤ 0 at h₁
    have h₂ : ∑ b, (x t).weights b * ∑ a, 2 * d (x t) b a * (w a - w b) =
        2 * ∑ a, V a * w a := by
      rw [sum_drift_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h₃ : ∑ b, V b * Ψ (x t) b ≤ -∑ b, ∑ a, (x t).weights b * d (x t) b a ^ 3 := by
      rw [sum_drift_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have := mul_le_mul_of_nonneg_left (hΨ (x t) b a) ((x t).weights_nonneg b)
      linarith
    rw [Finset.sum_add_distrib, h₂]
    simp only [g]
    linarith

/-- In a contractive game with only one Nash equilibrium, all paths of the excess payoff rule
converge to it, for each start. -/
theorem IsContractive.tendsto_excessPayoffRule (h : (matching u).IsContractive)
    (hx : IsRevisionPath (matching u).excessPayoffRule x)
    (hz : ∀ y, (matching u).IsNashEquilibrium y → y = z) : Tendsto x atTop (𝓝 z) :=
  isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun y _ hy =>
    hz y (h.isNashEquilibrium_of_excessPayoffRule hx hy)

/-- In a contractive game with only one Nash equilibrium, all paths of the comparison rule with the
exponent `1` converge to it, for each start. -/
theorem IsContractive.tendsto_comparisonRule (h : (matching u).IsContractive)
    (hx : IsRevisionPath ((matching u).comparisonRule 1) x)
    (hz : ∀ y, (matching u).IsNashEquilibrium y → y = z) : Tendsto x atTop (𝓝 z) :=
  isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun y _ hy =>
    hz y (h.isNashEquilibrium_of_comparisonRule hx hy)

end

end GameTheoryLib.PopulationGame
