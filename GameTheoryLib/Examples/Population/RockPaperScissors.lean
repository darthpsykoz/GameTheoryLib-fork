module

public import GameTheoryLib.Population.ContractiveLearning
public import GameTheoryLib.Population.Convergence
public import GameTheoryLib.Population.LogitLearning
public import GameTheoryLib.Population.TimeAverage

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rock, paper, scissors in a population

A win yields `w` and a loss costs `l`. The state in which all three actions are equally frequent is
always a Nash equilibrium. If `w > l`, the replicator dynamics converge to it from every state that
uses all actions. If `w ≤ l`, no path converges to it, except the constant one. Along paths that use
all actions, the relative entropy of the equilibrium is constant if `w = l`, and it never decreases
if `w < l`. For `w = l`, the averages of the shares over time still converge to the equilibrium.

Other learning rules do not go in circles. If agents compare the payoffs of the actions instead of
imitating each other, then the shares converge to the equilibrium, also for `w = l`. The same is
true for the logit rule with each noise (`tendsto_logitRule`).

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Example
13.20 for the game, Section 13.7.5.1 for `w > l`, Section 13.5.1.4 for `w = l`, and Example 13.26
for `w < l`. The source also says that this state is always the only Nash equilibrium. Here, this is
proved only for `l ≤ w` and `0 < w`. For `w < l`, the source says that the paths approach a cycle
along the edges. This is not proved here.
-/

namespace GameTheoryLib.Examples.RockPaperScissors

@[expose] public section

open Convexity Filter MathlibExtras PopulationGame Set
open scoped Topology

/-- Every action loses against the next one. -/
def payoffs (w l : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, -l, w], ![w, 0, -l], ![-l, w, 0]]

/-- All three actions are equally frequent. -/
noncomputable def center : StdSimplex ℝ (Fin 3) := .barycenter

/-- The shares of the center. -/
theorem weights_center (a : Fin 3) : center.weights a = 1 / 3 := by
  simp [center, StdSimplex.weights_barycenter_apply]

private theorem total (x : StdSimplex ℝ (Fin 3)) :
    x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
  simp [← Fin.sum_univ_three]

variable {w l : ℝ}

private theorem groupPayoff_eq (y x : StdSimplex ℝ (Fin 3)) :
    (matching (payoffs w l)).groupPayoff y x =
      y.weights 0 * (x.weights 1 * -l + x.weights 2 * w) +
        y.weights 1 * (x.weights 0 * w + x.weights 2 * -l) +
          y.weights 2 * (x.weights 0 * -l + x.weights 1 * w) := by
  simp only [groupPayoff, matching, iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [payoffs]

/-- The payoff of the center minus the average payoff has the sign of `w - l`. It is proportional to
the squared distance between the center and the state. -/
theorem groupPayoff_center_sub (y : StdSimplex ℝ (Fin 3)) :
    (matching (payoffs w l)).groupPayoff center y - (matching (payoffs w l)).groupPayoff y y =
      (w - l) / 2 * ((y.weights 0 - 1 / 3) ^ 2 + (y.weights 1 - 1 / 3) ^ 2 +
        (y.weights 2 - 1 / 3) ^ 2) := by
  have h : y.weights 2 = 1 - y.weights 0 - y.weights 1 := by linarith [total y]
  rw [groupPayoff_eq, groupPayoff_eq]
  simp only [weights_center, h]
  ring

/-- The center is a Nash equilibrium for all payoffs of a win and a loss. -/
theorem isNashEquilibrium_center : (matching (payoffs w l)).IsNashEquilibrium center := by
  intro y
  rw [groupPayoff_eq, groupPayoff_eq]
  simp only [weights_center]
  exact le_of_eq (by linear_combination (w - l) / 3 * total y)

private theorem sq_dist_pos {y : StdSimplex ℝ (Fin 3)} (hy : y ≠ center) :
    0 < (y.weights 0 - 1 / 3) ^ 2 + (y.weights 1 - 1 / 3) ^ 2 + (y.weights 2 - 1 / 3) ^ 2 := by
  by_contra h
  refine hy (StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_))
  have h₀ := sq_nonneg (y.weights 0 - 1 / 3)
  have h₁ := sq_nonneg (y.weights 1 - 1 / 3)
  have h₂ := sq_nonneg (y.weights 2 - 1 / 3)
  rw [weights_center, ← sub_eq_zero, ← sq_eq_zero_iff]
  fin_cases a
  · change (y.weights 0 - 1 / 3) ^ 2 = 0
    linarith
  · change (y.weights 1 - 1 / 3) ^ 2 = 0
    linarith
  · change (y.weights 2 - 1 / 3) ^ 2 = 0
    linarith

/-- If a win is worth more than a loss costs, then the center is globally evolutionarily stable. -/
theorem isGloballyEvolutionarilyStable_center (h : l < w) :
    (matching (payoffs w l)).IsGloballyEvolutionarilyStable center := by
  intro y hy
  refine sub_pos.mp ?_
  rw [groupPayoff_center_sub]
  exact mul_pos (by linarith) (sq_dist_pos hy)

variable {x : ℝ → StdSimplex ℝ (Fin 3)}

/-- If a win is worth more than a loss costs, then the replicator dynamics converge to the center
from every state that uses all actions. -/
theorem tendsto_center (h : l < w) (hx : (matching (payoffs w l)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) : Tendsto x atTop (𝓝 center) :=
  (isGloballyEvolutionarilyStable_center h).tendsto (continuous_payoff_matching _) hx
    fun a _ => h₀ a

private theorem hasDerivWithinAt_relEntropy
    (hx : (matching (payoffs w l)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => relEntropy center (x t))
      ((l - w) / 2 * (((x t).weights 0 - 1 / 3) ^ 2 + ((x t).weights 1 - 1 / 3) ^ 2 +
        ((x t).weights 2 - 1 / 3) ^ 2)) (Ici 0) t := by
  refine (hx.hasDerivWithinAt_relEntropy ht fun a _ =>
    hx.weights_pos (continuous_payoff_matching _) (h₀ a) ht).congr_deriv ?_
  linarith [groupPayoff_center_sub (w := w) (l := l) (x t)]

/-- If a win is worth at most as much as a loss costs, then the relative entropy of the center never
decreases along a path that uses all actions. -/
theorem monotoneOn_relEntropy (h : w ≤ l) (hx : (matching (payoffs w l)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) :
    MonotoneOn (fun t => relEntropy center (x t)) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hasDerivWithinAt_relEntropy hx h₀ ht).continuousWithinAt)
    (f' := fun t => (l - w) / 2 * (((x t).weights 0 - 1 / 3) ^ 2 +
      ((x t).weights 1 - 1 / 3) ^ 2 + ((x t).weights 2 - 1 / 3) ^ 2)) (fun t ht => ?_) fun t _ => ?_
  · rw [interior_Ici] at ht ⊢
    exact (hasDerivWithinAt_relEntropy hx h₀ ht.le).mono Ioi_subset_Ici_self
  · exact mul_nonneg (by linarith) (by positivity)

/-- If a win is worth as much as a loss costs, then the relative entropy of the center is constant
along a path that uses all actions. -/
theorem relEntropy_eq (hx : (matching (payoffs w w)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) {t : ℝ} (ht : 0 ≤ t) :
    relEntropy center (x t) = relEntropy center (x 0) := by
  refine le_antisymm ?_ (monotoneOn_relEntropy le_rfl hx h₀ self_mem_Ici ht ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := fun _ => 0)
    (f := fun t => relEntropy center (x t))
    (fun t ht => (hasDerivWithinAt_relEntropy hx h₀ ht).continuousWithinAt) (fun t ht => ?_)
    (fun _ _ => le_rfl) self_mem_Ici ht ht
  rw [interior_Ici] at ht ⊢
  exact ((hasDerivWithinAt_relEntropy hx h₀ ht.le).mono Ioi_subset_Ici_self).congr_deriv (by simp)

/-- If a win is worth at most as much as a loss costs, then no path of the replicator dynamics
converges to the center, except the constant one. -/
theorem not_tendsto_center (h : w ≤ l) (hx : (matching (payoffs w l)).IsReplicatorSolution x)
    (h₀ : x 0 ≠ center) : ¬ Tendsto x atTop (𝓝 center) := by
  intro hlim
  by_cases hpos : ∀ a, 0 < (x 0).weights a
  · -- The relative entropy cannot converge to zero.
    have hent : Tendsto (fun t => relEntropy center (x t)) atTop (𝓝 0) := by
      rw [← relEntropy_self center]
      exact ((continuousAt_relEntropy (p := center) fun _ => id).tendsto).comp hlim
    have hle : relEntropy center (x 0) ≤ 0 := ge_of_tendsto hent
      ((eventually_ge_atTop 0).mono fun t ht =>
        monotoneOn_relEntropy h hx hpos self_mem_Ici ht ht)
    refine h₀ (StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_))
    have h₁ := sq_weights_sub_le_relEntropy (p := center) (fun a _ => hpos a) a
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (h₁.trans (by linarith)) (sq_nonneg _)))).symm
  · -- An action that is not in use never appears.
    push Not at hpos
    obtain ⟨a, ha⟩ := hpos
    have h₁ : Tendsto (fun t => (x t).weights a) atTop (𝓝 (center.weights a)) :=
      ((StdSimplex.continuous_weights_apply ℝ a).tendsto center).comp hlim
    have h₂ : Tendsto (fun t => (x t).weights a) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
        (hx.weights_eq_zero (continuous_payoff_matching _)
          (le_antisymm ha ((x 0).weights_nonneg a)) ht).symm)
    have h₃ := tendsto_nhds_unique h₁ h₂
    rw [weights_center] at h₃
    norm_num at h₃

/-- If a win is worth as much as a loss costs, then no share comes close to zero along a path that
uses all actions. -/
theorem exists_forall_le_weights (hx : (matching (payoffs w w)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) : ∃ ε > (0 : ℝ), ∀ t, 0 ≤ t → ∀ a, ε ≤ (x t).weights a := by
  refine ⟨Real.exp (-3 * relEntropy center (x 0) - 3 * Real.log 3), Real.exp_pos _,
    fun t ht a => ?_⟩
  have hpos (b : Fin 3) := hx.weights_pos (continuous_payoff_matching _) (h₀ b) ht
  have hlog (b : Fin 3) : Real.log ((x t).weights b) ≤ 0 :=
    Real.log_nonpos (hpos b).le ((x t).weights_apply_le_one b)
  have hdiv (b : Fin 3) :
      Real.log (1 / 3 / (x t).weights b) = -Real.log 3 - Real.log ((x t).weights b) := by
    rw [Real.log_div (by norm_num) (hpos b).ne', one_div, Real.log_inv]
  have h₁ : relEntropy center (x 0) = 1 / 3 * (-3 * Real.log 3 - Real.log ((x t).weights 0) -
      Real.log ((x t).weights 1) - Real.log ((x t).weights 2)) := by
    rw [← relEntropy_eq hx h₀ ht, relEntropy, Fin.sum_univ_three]
    simp only [weights_center, hdiv]
    ring
  rw [← Real.le_log_iff_exp_le (hpos a), h₁]
  have h₂ := hlog 0
  have h₃ := hlog 1
  have h₄ := hlog 2
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- **The averages converge although the shares do not.** If a win is worth as much as a loss costs,
then the average of each share over time converges to `1 / 3`, for each path that uses all
actions. -/
theorem tendsto_timeAverage (hw : 0 < w) (hx : (matching (payoffs w w)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (a : Fin 3) :
    Tendsto (fun T => T⁻¹ * ∫ t in 0..T, (x t).weights a) atTop (𝓝 (1 / 3)) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_le_weights hx h₀
  rw [← weights_center a]
  refine hx.tendsto_timeAverage h₀ hε ((eventually_ge_atTop 0).mono h) (fun q hq hq₀ => ?_) a
  -- All actions have the same payoff at such an equilibrium.
  have key (b : Fin 3) := hq.payoff_eq (Finsupp.mem_support_iff.2 (hq₀ b).ne')
  have h₁ := (key 0).trans (key 1).symm
  have h₂ := (key 1).trans (key 2).symm
  simp only [matching, iConvexComb_eq_univ_sum, Fin.sum_univ_three] at h₁ h₂
  simp only [payoffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h₁ h₂
  have h₃ := total q
  have h₄ : q.weights 0 + q.weights 1 = 2 * q.weights 2 :=
    mul_left_cancel₀ hw.ne' (by linarith)
  have h₅ : q.weights 1 + q.weights 2 = 2 * q.weights 0 :=
    mul_left_cancel₀ hw.ne' (by linarith)
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun b => ?_)
  rw [weights_center]
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- If a win is worth at least as much as a loss costs, then the game is contractive. -/
theorem isContractive (h : l ≤ w) : (matching (payoffs w l)).IsContractive := by
  intro x y
  have hx : x.weights 2 = 1 - x.weights 0 - x.weights 1 := by linarith [total x]
  have hy : y.weights 2 = 1 - y.weights 0 - y.weights 1 := by linarith [total y]
  simp only [groupPayoff_eq, hx, hy]
  have h₁ : 0 ≤ (y.weights 0 - x.weights 0) ^ 2 + (y.weights 1 - x.weights 1) ^ 2 +
      (y.weights 0 - x.weights 0 + (y.weights 1 - x.weights 1)) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h) h₁]

/-- If a win is worth something and at least as much as a loss costs, then the center is the only
Nash equilibrium. -/
theorem isNashEquilibrium_iff (hw : 0 < w) (h : l ≤ w) {x : StdSimplex ℝ (Fin 3)} :
    (matching (payoffs w l)).IsNashEquilibrium x ↔ x = center := by
  refine ⟨fun hx => ?_, fun hx => hx ▸ isNashEquilibrium_center⟩
  rcases h.eq_or_lt with rfl | hlt
  · have h₀ := hx (.single 0)
    have h₁ := hx (.single 1)
    have h₂ := hx (.single 2)
    simp only [groupPayoff_eq] at h₀ h₁ h₂
    norm_num at h₀ h₁ h₂
    have h₃ : x.weights 2 ≤ x.weights 1 := le_of_mul_le_mul_right (by linarith) hw
    have h₄ : x.weights 0 ≤ x.weights 2 := le_of_mul_le_mul_right (by linarith) hw
    have h₅ : x.weights 1 ≤ x.weights 0 := le_of_mul_le_mul_right (by linarith) hw
    have h₆ := total x
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun b => ?_)
    rw [weights_center]
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · exact (isGloballyEvolutionarilyStable_center hlt).eq_of_isNashEquilibrium hx

/-- **Comparing payoffs ends the circles.** If a win is worth something and at least as much as a
loss costs, then all paths of the comparison rule with the exponent `1` converge to the center. This
also holds if a win is worth as much as a loss costs. Then the replicator dynamics do not
converge. -/
theorem tendsto_comparisonRule (hw : 0 < w) (h : l ≤ w) {x : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : IsRevisionPath ((matching (payoffs w l)).comparisonRule 1) x) :
    Tendsto x atTop (𝓝 center) :=
  (isContractive h).tendsto_comparisonRule hx fun _ => (isNashEquilibrium_iff hw h).1

/-- All paths of the excess payoff rule also converge to the center. -/
theorem tendsto_excessPayoffRule (hw : 0 < w) (h : l ≤ w) {x : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : IsRevisionPath (matching (payoffs w l)).excessPayoffRule x) :
    Tendsto x atTop (𝓝 center) :=
  (isContractive h).tendsto_excessPayoffRule hx fun _ => (isNashEquilibrium_iff hw h).1

/-- At the center, all actions earn the same. So the logit rule rests there, for each noise. -/
theorem logit_center (η : ℝ) : logit η ((matching (payoffs w l)).payoff center) = center := by
  have h (a : Fin 3) : (matching (payoffs w l)).payoff center a = (w - l) / 3 := by
    simp only [matching, iConvexComb_eq_univ_sum, Fin.sum_univ_three, weights_center]
    fin_cases a <;> simp [payoffs] <;> ring
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  rw [logit_weights, weights_center]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := Real.exp_pos ((w - l) / 3 / η)
  field_simp
  norm_num

/-- **Mistakes do not matter here.** If a loss costs at most as much as a win is worth, then all
paths of the logit rule converge to the center, for each noise. -/
theorem tendsto_logitRule (h : l ≤ w) {η : ℝ} (hη : 0 < η) {x : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : IsRevisionPath ((matching (payoffs w l)).logitRule η) x) :
    Tendsto x atTop (𝓝 center) := by
  obtain ⟨z, hz, h'⟩ := (isContractive h).exists_forall_tendsto_logitRule hη
  rw [(hz center).1 (logit_center η)]
  exact h' x hx

end

end GameTheoryLib.Examples.RockPaperScissors
