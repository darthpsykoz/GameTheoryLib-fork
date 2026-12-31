module

public import GameTheoryLib.Population.Revision
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import GameTheoryLib.MathlibExtras.Brouwer
import GameTheoryLib.MathlibExtras.SimplexTopology
import GameTheoryLib.Population.RevisionExistence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logit rule

In the logit rule, agents do not always switch to a best action. They choose the action `a` with a
probability proportional to `exp (u a / η)`, where `u a` is its payoff. The number `η > 0` is the
noise. If it is small, then agents mostly choose the best actions.

The rule rests at a state exactly if the state is equal to its own logit choice
(`drift_logitRule_eq_zero_iff`). Such a state exists if the payoffs are continuous
(`exists_logit_eq`). All actions are in use there, so it is an equilibrium only if all actions earn
the same. But it is almost an equilibrium: nobody can gain more than `η * log n`, where `n` is the
number of actions (`groupPayoff_le_of_logit_eq`). If the noise goes to zero, then the limits of
these states are Nash equilibria (`isNashEquilibrium_of_tendsto_logit`).

In a contractive game, there is only one such state (`IsContractive.eq_of_logit_eq`).

## References

* `[LT11]`, §6.7
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} [Fintype A] {G : PopulationGame A} {η : ℝ} {x y : StdSimplex ℝ A}

/-- The sum of all exponential weights. -/
private noncomputable def total (η : ℝ) (u : A → ℝ) : ℝ := ∑ a, Real.exp (u a / η)

private theorem total_pos [Nonempty A] (η : ℝ) (u : A → ℝ) : 0 < total η u :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The logit choice for the payoffs `u` and the noise `η`. -/
noncomputable def logit [Nonempty A] (η : ℝ) (u : A → ℝ) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a => Real.exp (u a / η) / total η u
  nonneg a := div_nonneg (Real.exp_pos _).le (total_pos η u).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, Real.exp (u a / η) / total η u = 1
    rw [← Finset.sum_div]
    exact div_self (total_pos η u).ne'

/-- The probabilities of the logit choice.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.30). -/
theorem logit_weights [Nonempty A] (η : ℝ) (u : A → ℝ) (a : A) :
    (logit η u).weights a = Real.exp (u a / η) / ∑ b, Real.exp (u b / η) := by
  rfl

/-- All actions have a positive probability in the logit choice. -/
theorem logit_weights_pos [Nonempty A] (η : ℝ) (u : A → ℝ) (a : A) :
    0 < (logit η u).weights a := by
  exact div_pos (Real.exp_pos _) (total_pos η u)

/-- The payoffs are, up to a constant, `η` times the logarithms of the probabilities. -/
theorem logit_payoff_eq [Nonempty A] (hη : η ≠ 0) (u : A → ℝ) (a : A) :
    u a = η * Real.log ((logit η u).weights a) + η * Real.log (∑ b, Real.exp (u b / η)) := by
  have h : ∑ b, Real.exp (u b / η) ≠ 0 := (total_pos η u).ne'
  rw [logit_weights, Real.log_div (Real.exp_pos _).ne' h, Real.log_exp]
  field_simp
  ring

/-- Agents switch to the action `a` at a rate equal to its probability in the logit choice. This
does not depend on their own action.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.30). -/
@[expose]
noncomputable def logitRule [Nonempty A] (G : PopulationGame A) (η : ℝ) (x : StdSimplex ℝ A)
    (_b a : A) : ℝ :=
  (logit η (G.payoff x)).weights a

/-- The state moves in the direction of the logit choice. -/
theorem drift_logitRule [Nonempty A] (x : StdSimplex ℝ A) (a : A) :
    drift (G.logitRule η) x a = (logit η (G.payoff x)).weights a - x.weights a := by
  simp only [drift, logitRule, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul, mul_one]

/-- The logit rule rests at a state if and only if the state is equal to its logit choice. -/
theorem drift_logitRule_eq_zero_iff [Nonempty A] :
    (∀ a, drift (G.logitRule η) x a = 0) ↔ logit η (G.payoff x) = x := by
  simp only [drift_logitRule, sub_eq_zero]
  exact ⟨fun h => StdSimplex.weights_inj.mp (Finsupp.ext h), fun h a => by rw [h]⟩

/-! ### Almost an equilibrium -/

/-- **The logit choice is almost a best reply.** Compared with the logit choice, no action earns
more than `η * log n` more, where `n` is the number of actions. -/
theorem le_iConvexComb_logit_add [Nonempty A] (hη : 0 < η) (u : A → ℝ) (a : A) :
    u a ≤ ∑ b, (logit η u).weights b * u b + η * Real.log (Fintype.card A) := by
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  let L := logit η u
  let Z := ∑ b, Real.exp (u b / η)
  have h₁ : ∑ b, L.weights b * u b =
      η * ∑ b, L.weights b * Real.log (L.weights b) + η * Real.log Z := by
    rw [Finset.mul_sum, ← one_mul (η * Real.log Z), ← L.total_of_fintype, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [logit_payoff_eq hη.ne' u b]
    ring
  have h₂ : -Real.log (Fintype.card A) ≤ ∑ b, L.weights b * Real.log (L.weights b) := by
    have h (b : A) : L.weights b - (Fintype.card A : ℝ)⁻¹ ≤
        L.weights b * Real.log (L.weights b) + L.weights b * Real.log (Fintype.card A) := by
      have hb : 0 < L.weights b := logit_weights_pos η u b
      have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (mul_pos hb hn)) hb.le
      rw [Real.log_mul hb.ne' hn.ne', mul_inv, mul_sub, ← mul_assoc, mul_inv_cancel₀ hb.ne'] at this
      linarith
    have := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h b
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      L.total_of_fintype] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'] at this
    linarith
  have h₃ : u a ≤ η * Real.log Z := by
    have : u a / η ≤ Real.log Z := by
      rw [Real.le_log_iff_exp_le (show 0 < Z from total_pos η u)]
      exact Finset.single_le_sum (f := fun b => Real.exp (u b / η))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a)
    rwa [div_le_iff₀' hη] at this
  have h₄ := mul_le_mul_of_nonneg_left h₂ hη.le
  change u a ≤ ∑ b, L.weights b * u b + _
  linarith

/-- **The rest points are almost equilibria.** If the logit rule rests at `x`, then no group earns
more than `η * log n` more than the population, where `n` is the number of actions.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section 6.7,
after equation (6.30), without a bound and without a proof. -/
theorem groupPayoff_le_of_logit_eq [Nonempty A] (hη : 0 < η) (hx : logit η (G.payoff x) = x)
    (y : StdSimplex ℝ A) :
    G.groupPayoff y x ≤ G.groupPayoff x x + η * Real.log (Fintype.card A) := by
  have h (a : A) := le_iConvexComb_logit_add hη (G.payoff x) a
  rw [hx, ← groupPayoff_eq_sum] at h
  rw [groupPayoff_eq_sum G y]
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a)
    (y.weights_nonneg a)).trans_eq ?_
  rw [← Finset.sum_mul, y.total_of_fintype, one_mul]

/-- A rest point of the logit rule is a Nash equilibrium only if all actions earn the same. -/
theorem payoff_eq_of_logit_eq [Nonempty A] (hx : logit η (G.payoff x) = x)
    (h : G.IsNashEquilibrium x) (a b : A) : G.payoff x a = G.payoff x b := by
  have hs (a : A) : a ∈ x.weights.support := by
    rw [Finsupp.mem_support_iff, ← hx]
    exact (logit_weights_pos η _ a).ne'
  rw [h.payoff_eq (hs a), h.payoff_eq (hs b)]

/-- **Little noise.** If the noise goes to zero, then the limits of rest points of the logit rule
are Nash equilibria. -/
theorem isNashEquilibrium_of_tendsto_logit [Nonempty A]
    (hG : ∀ a, Continuous fun x => G.payoff x a) {ι : Type*} {l : Filter ι} [l.NeBot]
    {η : ι → ℝ} {x : ι → StdSimplex ℝ A} {z : StdSimplex ℝ A} (hη : ∀ i, 0 < η i)
    (hη' : Tendsto η l (𝓝 0)) (hx : ∀ i, logit (η i) (G.payoff (x i)) = x i)
    (hz : Tendsto x l (𝓝 z)) : G.IsNashEquilibrium z := by
  intro y
  have hc := continuous_groupPayoff (G := G) hG
  have h₁ : Tendsto (fun i => G.groupPayoff y (x i)) l (𝓝 (G.groupPayoff y z)) :=
    (hc.tendsto (y, z)).comp (f := fun i => (y, x i)) (tendsto_const_nhds.prodMk_nhds hz)
  have h₂ : Tendsto (fun i => G.groupPayoff (x i) (x i) + η i * Real.log (Fintype.card A)) l
      (𝓝 (G.groupPayoff z z + 0 * Real.log (Fintype.card A))) :=
    ((hc.tendsto (z, z)).comp (f := fun i => (x i, x i)) (hz.prodMk_nhds hz)).add
      (hη'.mul_const _)
  rw [zero_mul, add_zero] at h₂
  exact le_of_tendsto_of_tendsto' h₁ h₂ fun i => groupPayoff_le_of_logit_eq (hη i) (hx i) y

/-! ### Existence and uniqueness -/

/-- The rates of the logit rule are continuous if the payoffs are continuous. -/
theorem continuous_logitRule [Nonempty A] (hG : ∀ a, Continuous fun x => G.payoff x a) (b a : A) :
    Continuous fun x => G.logitRule η x b a := by
  have h (a : A) : Continuous fun x => Real.exp (G.payoff x a / η) :=
    Real.continuous_exp.comp ((hG a).div_const η)
  exact (h a).div (continuous_finsetSum _ fun b _ => h b) fun x => (total_pos η (G.payoff x)).ne'

/-- **Existence.** If the payoffs are continuous, then the logit rule has a rest point. -/
theorem exists_logit_eq [Nonempty A] (hG : ∀ a, Continuous fun x => G.payoff x a) (η : ℝ) :
    ∃ x, logit η (G.payoff x) = x := by
  classical
  let e : StdSimplex ℝ A → A → ℝ := fun p => p.weights
  have he : Topology.IsEmbedding e := StdSimplex.isEmbedding_toFun_comp_weights ℝ A
  let f (v : A → ℝ) : A → ℝ := fun a =>
    if h : v ∈ range e then (logit η (G.payoff h.choose)).weights a else 0
  have hf (p : StdSimplex ℝ A) : f (e p) = e (logit η (G.payoff p)) := by
    have h : e p ∈ range e := ⟨p, rfl⟩
    have h₁ : h.choose = p := he.injective h.choose_spec
    funext a
    simp only [f]
    rw [dite_eq_left h, h₁]
  obtain ⟨_, ⟨p, rfl⟩, h⟩ := exists_fixedPoint_of_isCompact_convex (f := f)
    (range_nonempty e) (isCompact_range he.continuous) (convex_range_weights A) (by
      rw [continuousOn_iff_continuous_domRestrict, ← he.toHomeomorph.comp_continuous_iff']
      have h : (range e).domRestrict f ∘ he.toHomeomorph = fun p a =>
          G.logitRule η p a a := funext hf
      rw [h]
      exact continuous_pi fun a => continuous_logitRule hG a a) (by
      rintro _ ⟨p, rfl⟩
      exact ⟨_, (hf p).symm⟩)
  exact ⟨p, he.injective ((hf p).symm.trans h)⟩

/-- **Uniqueness in contractive games.** In a contractive game, the logit rule has at most one rest
point. -/
theorem IsContractive.eq_of_logit_eq [Nonempty A] (h : G.IsContractive) (hη : 0 < η)
    (hx : logit η (G.payoff x) = x) (hy : logit η (G.payoff y) = y) : x = y := by
  have hpos {z : StdSimplex ℝ A} (hz : logit η (G.payoff z) = z) (a : A) : 0 < z.weights a := by
    rw [← hz]
    exact logit_weights_pos _ _ a
  have h₁ := h x y
  have h₂ : G.groupPayoff y y - G.groupPayoff x y - (G.groupPayoff y x - G.groupPayoff x x) =
      η * ∑ a, (y.weights a - x.weights a) *
        (Real.log (y.weights a) - Real.log (x.weights a)) := by
    let c := η * Real.log (∑ b, Real.exp (G.payoff y b / η)) -
      η * Real.log (∑ b, Real.exp (G.payoff x b / η))
    have hc : ∑ a, (y.weights a - x.weights a) * c = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, x.total_of_fintype, y.total_of_fintype,
        sub_self, zero_mul]
    rw [← add_zero (η * _), ← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [groupPayoff_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e₁ := logit_payoff_eq hη.ne' (G.payoff x) a
    have e₂ := logit_payoff_eq hη.ne' (G.payoff y) a
    rw [hx] at e₁
    rw [hy] at e₂
    simp only [c]
    linear_combination (y.weights a - x.weights a) * (e₂ - e₁)
  have hterm (a : A) : 0 ≤ (y.weights a - x.weights a) *
      (Real.log (y.weights a) - Real.log (x.weights a)) := by
    rcases le_total (x.weights a) (y.weights a) with hle | hle
    · exact mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (Real.log_le_log (hpos hx a) hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
        (sub_nonpos.2 (Real.log_le_log (hpos hy a) hle))
  have h₃ : ∑ a, (y.weights a - x.weights a) *
      (Real.log (y.weights a) - Real.log (x.weights a)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun a _ => hterm a)
    exact nonpos_of_mul_nonpos_right (by linarith) hη
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm a).1 h₃ a
    (Finset.mem_univ a)) with h₄ | h₄
  · exact (sub_eq_zero.1 h₄).symm
  · exact Real.log_injOn_pos (hpos hx a) (hpos hy a) (sub_eq_zero.1 h₄).symm

/-! ### Paths -/

private theorem exp_mul_logit_le [Nonempty A] {u v : A → ℝ} {d : ℝ}
    (h : ∀ a, |u a / η - v a / η| ≤ d) (a : A) :
    (logit η u).weights a ≤ Real.exp (2 * d) * (logit η v).weights a := by
  have h₁ : Real.exp (u a / η) ≤ Real.exp d * Real.exp (v a / η) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h a)).2])
  have h₂ : total η v ≤ Real.exp d * total η u := by
    rw [total, total, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h b)).1])
  change Real.exp (u a / η) / total η u ≤ Real.exp (2 * d) * (Real.exp (v a / η) / total η v)
  have hu := total_pos η u
  have hv := total_pos η v
  rw [← mul_div_assoc, div_le_div_iff₀ hu hv]
  calc Real.exp (u a / η) * total η v
      ≤ (Real.exp d * Real.exp (v a / η)) * (Real.exp d * total η u) :=
        mul_le_mul h₁ h₂ hv.le (by positivity)
    _ = Real.exp (2 * d) * Real.exp (v a / η) * total η u := by
        rw [two_mul, Real.exp_add]
        ring

private theorem abs_logit_sub_le [Nonempty A] {u v : A → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ a, |u a / η - v a / η| ≤ d) (a : A) :
    |(logit η u).weights a - (logit η v).weights a| ≤ 4 * d := by
  have h₁ := exp_mul_logit_le h a
  have h₂ := exp_mul_logit_le (fun a => (abs_sub_comm _ _).trans_le (h a)) a
  have hu := (logit η u).weights_apply_le_one a
  have hv := (logit η v).weights_apply_le_one a
  have hu₀ := (logit η u).weights_nonneg a
  have hv₀ := (logit η v).weights_nonneg a
  rcases le_or_gt (4 * d) 1 with h₃ | h₃
  · have h₄ : Real.exp (2 * d) ≤ 1 + 4 * d := by
      have h₅ := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 4 * d by linarith)
      have h₆ : 2 * d ≤ 1 - (1 + 4 * d)⁻¹ := by
        have : (1 + 4 * d)⁻¹ ≤ 1 - 2 * d := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        linarith
      exact (Real.le_log_iff_exp_le (by linarith)).1 (h₆.trans h₅)
    rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    constructor <;> linarith

/-- If the payoffs are Lipschitz, then a path of the logit rule starts at each state. -/
theorem IsLipschitz.exists_isRevisionPath_logitRule [Nonempty A] {K : ℝ} (hK : G.IsLipschitz K)
    (hη : 0 < η) (p : StdSimplex ℝ A) : ∃ x, IsRevisionPath (G.logitRule η) x ∧ x 0 = p := by
  refine IsLipschitzRule.exists_isRevisionPath (K := 4 * (K / η)) (fun x y b a => ?_)
    (fun x b a => (logit_weights_pos _ _ a).le) p
  have h (a : A) : |G.payoff x a / η - G.payoff y a / η| ≤ K / η * l1Dist x y := by
    rw [← sub_div, abs_div, abs_of_pos hη, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hK x y a) hη.le
  rw [mul_assoc]
  exact abs_logit_sub_le ((abs_nonneg _).trans (h a)) h a

end

end GameTheoryLib.PopulationGame
