module

public import GameTheoryLib.Population.Replicator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rules for changing the action

The members of a large population change their actions from time to time. A rule says at which rate
they switch from one action to another one. The state then follows the *drift*: the inflow minus the
outflow of each action.

We study three rules. In the *excess payoff rule*, agents switch to actions that earn more than the
average. In the *comparison rule*, they switch to actions that earn more than their own action. In
the *imitation rule*, they compare their action with the action of a random other agent. This gives
the replicator dynamics (`drift_imitationRule`).

Two properties matter. *Nash stationarity* says that the drift is zero exactly at the Nash
equilibria. The first two rules have it, but the imitation rule does not. *Positive correlation*
says that agents move to better actions on average. All three rules have it.

A population can also mix several rules. If all rules have positive correlation, then one part of
the population with Nash stationarity is enough for the whole population
(`hasNashStationarity_mixture`).

## References

* `[LT11]`, §6.7
* `[San15]`
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Set

variable {A : Type*} [Fintype A] {G : PopulationGame A} {x : StdSimplex ℝ A}
  {ρ : StdSimplex ℝ A → A → A → ℝ}

/-- The inflow minus the outflow of the action `a` in the state `x`. The agents switch from `b` to
`a` at the rate `ρ x b a`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.27). -/
@[expose]
def drift (ρ : StdSimplex ℝ A → A → A → ℝ) (x : StdSimplex ℝ A) (a : A) : ℝ :=
  ∑ b, x.weights b * ρ x b a - x.weights a * ∑ b, ρ x a b

/-- The path `x` follows the drift of the rule `ρ` for all times `t ≥ 0`. -/
@[expose]
def IsRevisionPath (ρ : StdSimplex ℝ A → A → A → ℝ) (x : ℝ → StdSimplex ℝ A) : Prop :=
  ∀ t, 0 ≤ t → ∀ a, HasDerivWithinAt (fun s => (x s).weights a) (drift ρ (x t) a) (Ici 0) t

/-- The drift is zero exactly at the Nash equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section 6.7,
for one class of players. There, the name is weighted equilibrium stationarity. -/
@[expose]
def HasNashStationarity (G : PopulationGame A) (ρ : StdSimplex ℝ A → A → A → ℝ) : Prop :=
  ∀ x, (∀ a, drift ρ x a = 0) ↔ G.IsNashEquilibrium x

/-- If the drift is not zero, then the payoffs of the present state increase along the drift. -/
@[expose]
def HasPositiveCorrelation (G : PopulationGame A) (ρ : StdSimplex ℝ A → A → A → ℝ) : Prop :=
  ∀ x, (∃ a, drift ρ x a ≠ 0) → 0 < ∑ a, drift ρ x a * G.payoff x a

/-- Agents switch to an action at the rate at which it earns more than the average. The drift is
the Brown–von Neumann–Nash dynamics.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.28). -/
@[expose]
noncomputable def excessPayoffRule (G : PopulationGame A) (x : StdSimplex ℝ A) (_b a : A) : ℝ :=
  max 0 (G.payoff x a - G.groupPayoff x x)

/-- Agents switch to an action that earns more than their own action. The rate is a power of the
difference. For the exponent `1`, the drift is the Smith dynamics.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section 6.7,
pairwise comparison dynamics. -/
@[expose]
noncomputable def comparisonRule (G : PopulationGame A) (γ : ℝ) (x : StdSimplex ℝ A) (b a : A) :
    ℝ :=
  max 0 (G.payoff x a - G.payoff x b) ^ γ

/-- Agents meet a random agent. If its action earns more than their own action, then they switch to
it at a rate equal to the difference.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.29). -/
@[expose]
def imitationRule (G : PopulationGame A) (x : StdSimplex ℝ A) (b a : A) : ℝ :=
  x.weights a * max 0 (G.payoff x a - G.payoff x b)

/-- A population that mixes rules: the share `w i` of the population uses the rule `ρ i`. -/
@[expose]
def mixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (ρ : ι → StdSimplex ℝ A → A → A → ℝ)
    (x : StdSimplex ℝ A) (b a : A) : ℝ :=
  ∑ i, w i * ρ i x b a

/-! ### The drift -/

/-- The shares always add up to one, so the drift adds up to zero. -/
theorem sum_drift (ρ : StdSimplex ℝ A → A → A → ℝ) (x : StdSimplex ℝ A) :
    ∑ a, drift ρ x a = 0 := by
  simp only [drift, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, sub_self]

/-- The payoffs along the drift are the gains of the agents that switch. -/
theorem sum_drift_mul (ρ : StdSimplex ℝ A → A → A → ℝ) (x : StdSimplex ℝ A) (f : A → ℝ) :
    ∑ a, drift ρ x a * f a = ∑ b, ∑ a, x.weights b * ρ x b a * (f a - f b) := by
  simp only [drift, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The drift of a mixture is the mixture of the drifts. -/
theorem drift_mixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (ρ : ι → StdSimplex ℝ A → A → A → ℝ)
    (x : StdSimplex ℝ A) (a : A) : drift (mixture w ρ) x a = ∑ i, w i * drift (ρ i) x a := by
  simp only [drift, mixture, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

/-! ### Rules that only switch to better actions -/

/-- If agents only switch to better actions, then the rule has positive correlation. -/
theorem hasPositiveCorrelation_of_forall_lt (h₀ : ∀ x b a, 0 ≤ ρ x b a)
    (h : ∀ x b a, 0 < ρ x b a → G.payoff x b < G.payoff x a) : G.HasPositiveCorrelation ρ := by
  rintro x ⟨a, ha⟩
  have hterm (b a : A) : 0 ≤ x.weights b * ρ x b a * (G.payoff x a - G.payoff x b) := by
    rcases (h₀ x b a).eq_or_lt with hρ | hρ
    · simp [← hρ]
    · exact mul_nonneg (mul_nonneg (x.weights_nonneg b) hρ.le) (sub_nonneg.2 (h x b a hρ).le)
  rw [sum_drift_mul]
  refine (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hterm b a).lt_of_ne fun hz => ?_
  have hzero (b a : A) : x.weights b * ρ x b a = 0 := by
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm b a).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => Finset.sum_nonneg fun a _ => hterm b a).1
        hz.symm b (Finset.mem_univ b)) a (Finset.mem_univ a)
    rcases (h₀ x b a).eq_or_lt with hρ | hρ
    · simp [← hρ]
    · exact (mul_eq_zero.1 h₁).resolve_right (sub_pos.2 (h x b a hρ)).ne'
  exact ha (by simp [drift, Finset.mul_sum, hzero])

/-- If agents switch exactly to the better actions, then the rule has Nash stationarity. -/
theorem hasNashStationarity_of_forall_iff (h₀ : ∀ x b a, 0 ≤ ρ x b a)
    (h : ∀ x b a, 0 < ρ x b a ↔ G.payoff x b < G.payoff x a) : G.HasNashStationarity ρ := by
  intro x
  rw [isNashEquilibrium_iff_forall_mem_support]
  constructor
  · intro hd b hb a
    by_contra! hlt
    have hterm (b a : A) : 0 ≤ x.weights b * ρ x b a * (G.payoff x a - G.payoff x b) := by
      rcases (h₀ x b a).eq_or_lt with hρ | hρ
      · simp [← hρ]
      · exact mul_nonneg (mul_nonneg (x.weights_nonneg b) hρ.le)
          (sub_nonneg.2 ((h x b a).1 hρ).le)
    have h₁ : ∑ b, ∑ a, x.weights b * ρ x b a * (G.payoff x a - G.payoff x b) = 0 := by
      rw [← sum_drift_mul]
      simp [hd]
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm b a).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => Finset.sum_nonneg fun a _ => hterm b a).1
        h₁ b (Finset.mem_univ b)) a (Finset.mem_univ a)
    have hb' : 0 < x.weights b :=
      (x.weights_nonneg b).lt_of_ne (Finsupp.mem_support_iff.1 hb).symm
    exact (mul_pos (mul_pos hb' ((h x b a).2 hlt)) (sub_pos.2 hlt)).ne' h₂
  · intro hx a
    have hzero (b a : A) : x.weights b * ρ x b a = 0 := by
      by_cases hb : x.weights b = 0
      · rw [hb, zero_mul]
      · rw [((h₀ x b a).eq_of_not_lt fun hρ => (hx b (Finsupp.mem_support_iff.2 hb) a).not_gt
          ((h x b a).1 hρ)).symm, mul_zero]
    simp [drift, Finset.mul_sum, hzero]

omit [Fintype A] in
private theorem comparisonRule_nonneg {γ : ℝ} (x : StdSimplex ℝ A) (b a : A) :
    0 ≤ G.comparisonRule γ x b a :=
  Real.rpow_nonneg (le_max_left _ _) _

omit [Fintype A] in
private theorem comparisonRule_pos_iff {γ : ℝ} (hγ : 0 < γ) (x : StdSimplex ℝ A) (b a : A) :
    0 < G.comparisonRule γ x b a ↔ G.payoff x b < G.payoff x a := by
  constructor
  · intro h
    by_contra! hle
    rw [comparisonRule, max_eq_left (sub_nonpos.2 hle), Real.zero_rpow hγ.ne'] at h
    exact h.false
  · exact fun h => Real.rpow_pos_of_pos (lt_max_of_lt_right (sub_pos.2 h)) _

/-- **The comparison rule** rests exactly at the Nash equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section 6.7,
for exponents `γ ≥ 1`. -/
theorem hasNashStationarity_comparisonRule {γ : ℝ} (hγ : 0 < γ) :
    G.HasNashStationarity (G.comparisonRule γ) :=
  hasNashStationarity_of_forall_iff comparisonRule_nonneg (comparisonRule_pos_iff hγ)

/-- The comparison rule has positive correlation. -/
theorem hasPositiveCorrelation_comparisonRule {γ : ℝ} (hγ : 0 < γ) :
    G.HasPositiveCorrelation (G.comparisonRule γ) :=
  hasPositiveCorrelation_of_forall_lt comparisonRule_nonneg fun x b a =>
    (comparisonRule_pos_iff hγ x b a).1

/-! ### Imitation -/

/-- **The imitation rule gives the replicator dynamics.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section
6.7. -/
theorem drift_imitationRule (x : StdSimplex ℝ A) (a : A) :
    drift G.imitationRule x a = x.weights a * (G.payoff x a - G.groupPayoff x x) := by
  have h (b : A) : x.weights b * G.imitationRule x b a - x.weights a * G.imitationRule x a b =
      x.weights a * (x.weights b * G.payoff x a - x.weights b * G.payoff x b) := by
    have h₁ : max 0 (G.payoff x a - G.payoff x b) - max 0 (G.payoff x b - G.payoff x a) =
        G.payoff x a - G.payoff x b := by
      rcases le_total (G.payoff x a) (G.payoff x b) with h | h
      · rw [max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]
        ring
      · rw [max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]
        ring
    simp only [imitationRule]
    linear_combination x.weights a * x.weights b * h₁
  rw [drift, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun b _ => h b,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, x.total_of_fintype, one_mul,
    groupPayoff_eq_sum]

/-- The paths of the imitation rule are the paths of the replicator dynamics. -/
theorem isRevisionPath_imitationRule_iff {x : ℝ → StdSimplex ℝ A} :
    IsRevisionPath G.imitationRule x ↔ G.IsReplicatorSolution x := by
  simp only [IsRevisionPath, IsReplicatorSolution, drift_imitationRule]

/-- The imitation rule has positive correlation. -/
theorem hasPositiveCorrelation_imitationRule : G.HasPositiveCorrelation G.imitationRule := by
  refine hasPositiveCorrelation_of_forall_lt
    (fun x b a => mul_nonneg (x.weights_nonneg a) (le_max_left _ _)) fun x b a h => ?_
  by_contra! hle
  rw [imitationRule, max_eq_left (sub_nonpos.2 hle), mul_zero] at h
  exact h.false

/-! ### Excess payoffs -/

/-- The drift of the excess payoff rule. The first part is the inflow from all agents, and the
second part is the outflow. -/
theorem drift_excessPayoffRule (x : StdSimplex ℝ A) (a : A) :
    drift G.excessPayoffRule x a = max 0 (G.payoff x a - G.groupPayoff x x) -
      x.weights a * ∑ b, max 0 (G.payoff x b - G.groupPayoff x x) := by
  simp only [drift, excessPayoffRule, ← Finset.sum_mul, x.total_of_fintype, one_mul]

private theorem sum_drift_excessPayoffRule_mul (x : StdSimplex ℝ A) :
    ∑ a, drift G.excessPayoffRule x a * G.payoff x a =
      ∑ a, max 0 (G.payoff x a - G.groupPayoff x x) ^ 2 := by
  have h₁ : ∑ a, drift G.excessPayoffRule x a * G.payoff x a =
      ∑ a, drift G.excessPayoffRule x a * (G.payoff x a - G.groupPayoff x x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_drift, zero_mul, sub_zero]
  have h₂ : ∑ a, x.weights a * (G.payoff x a - G.groupPayoff x x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.total_of_fintype, one_mul]
    rw [← groupPayoff_eq_sum, sub_self]
  have h₃ (r : ℝ) : max 0 r * r = max 0 r ^ 2 := by
    rcases le_total r 0 with h | h
    · simp [max_eq_left h]
    · rw [max_eq_right h, sq]
  rw [h₁]
  simp only [drift_excessPayoffRule, sub_mul, Finset.sum_sub_distrib, h₃]
  rw [sub_eq_self]
  simp only [mul_right_comm]
  rw [← Finset.sum_mul, h₂, zero_mul]

private theorem isNash_of_sum_eq_zero
    (h : ∑ a, max 0 (G.payoff x a - G.groupPayoff x x) ^ 2 = 0) : G.IsNashEquilibrium x := by
  rw [isNashEquilibrium_iff_forall_payoff_le]
  intro a
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h a (Finset.mem_univ a)
  exact sub_nonpos.1 (max_eq_left_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))

private theorem drift_eq_zero_of_isNash (h : G.IsNashEquilibrium x) (a : A) :
    drift G.excessPayoffRule x a = 0 := by
  have h₁ (b : A) : max 0 (G.payoff x b - G.groupPayoff x x) = 0 :=
    max_eq_left (sub_nonpos.2 (isNashEquilibrium_iff_forall_payoff_le.1 h b))
  simp [drift_excessPayoffRule, h₁]

/-- **The excess payoff rule** rests exactly at the Nash equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section
6.7. -/
theorem hasNashStationarity_excessPayoffRule : G.HasNashStationarity G.excessPayoffRule := by
  refine fun x => ⟨fun h => isNash_of_sum_eq_zero ?_, drift_eq_zero_of_isNash⟩
  rw [← sum_drift_excessPayoffRule_mul]
  simp [h]

/-- The excess payoff rule has positive correlation. -/
theorem hasPositiveCorrelation_excessPayoffRule :
    G.HasPositiveCorrelation G.excessPayoffRule := by
  rintro x ⟨a, ha⟩
  rw [sum_drift_excessPayoffRule_mul]
  refine (Finset.sum_nonneg fun a _ => sq_nonneg _).lt_of_ne fun h => ha ?_
  exact drift_eq_zero_of_isNash (isNash_of_sum_eq_zero h.symm) a

/-! ### Mixtures -/

section Mixture

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {ρ : ι → StdSimplex ℝ A → A → A → ℝ}

private theorem sum_drift_mul_nonneg {ρ : StdSimplex ℝ A → A → A → ℝ}
    (h : G.HasPositiveCorrelation ρ) (x : StdSimplex ℝ A) :
    0 ≤ ∑ a, drift ρ x a * G.payoff x a := by
  by_cases hx : ∃ a, drift ρ x a ≠ 0
  · exact (h x hx).le
  · push Not at hx
    simp [hx]

private theorem sum_drift_mixture_mul (x : StdSimplex ℝ A) :
    ∑ a, drift (mixture w ρ) x a * G.payoff x a =
      ∑ i, w i * ∑ a, drift (ρ i) x a * G.payoff x a := by
  simp only [drift_mixture, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- In a mixture, the drifts of different rules cannot cancel each other, if all rules have positive
correlation. -/
theorem drift_eq_zero_of_mixture (hw : ∀ i, 0 ≤ w i) (hρ : ∀ i, G.HasPositiveCorrelation (ρ i))
    (hx : ∀ a, drift (mixture w ρ) x a = 0) {i : ι} (hi : 0 < w i) (a : A) :
    drift (ρ i) x a = 0 := by
  have h₁ := sum_drift_mixture_mul (G := G) (w := w) (ρ := ρ) x
  simp only [hx, zero_mul, Finset.sum_const_zero] at h₁
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hw i) (sum_drift_mul_nonneg (hρ i) x)).1 h₁.symm i (Finset.mem_univ i)
  by_contra ha
  exact (mul_pos hi (hρ i x ⟨a, ha⟩)).ne' h₂

/-- A mixture of rules with positive correlation has positive correlation. -/
theorem hasPositiveCorrelation_mixture (hw : ∀ i, 0 ≤ w i)
    (hρ : ∀ i, G.HasPositiveCorrelation (ρ i)) : G.HasPositiveCorrelation (mixture w ρ) := by
  rintro x ⟨a, ha⟩
  rw [drift_mixture] at ha
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [sum_drift_mixture_mul]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (sum_drift_mul_nonneg (hρ i) x))
    ⟨i, Finset.mem_univ i, mul_pos ((hw i).lt_of_ne (left_ne_zero_of_mul hi).symm)
      (hρ i x ⟨a, right_ne_zero_of_mul hi⟩)⟩

/-- **A few good learners are enough.** All parts of the population use rules with positive
correlation that rest at the Nash equilibria. If one part has Nash stationarity, then the whole
population has it.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Proposition
174 and the remark after it. The source does not assume positive correlation. Then the statement is
false, see `Examples.CancellingRules`. -/
theorem hasNashStationarity_mixture (hw : ∀ i, 0 ≤ w i)
    (hρ : ∀ i, G.HasPositiveCorrelation (ρ i))
    (hrest : ∀ i x, G.IsNashEquilibrium x → ∀ a, drift (ρ i) x a = 0) {i : ι} (hi : 0 < w i)
    (h : G.HasNashStationarity (ρ i)) : G.HasNashStationarity (mixture w ρ) := by
  refine fun x => ⟨fun hx => (h x).1 (drift_eq_zero_of_mixture hw hρ hx hi), fun hx a => ?_⟩
  rw [drift_mixture]
  exact Finset.sum_eq_zero fun i _ => by rw [hrest i x hx a, mul_zero]

end Mixture

/-- The replicator dynamics rest at each Nash equilibrium, but also at other states. -/
theorem drift_imitationRule_eq_zero (h : G.IsNashEquilibrium x) (a : A) :
    drift G.imitationRule x a = 0 := by
  rw [drift_imitationRule]
  by_cases ha : x.weights a = 0
  · rw [ha, zero_mul]
  · rw [h.payoff_eq (Finsupp.mem_support_iff.2 ha), sub_self, mul_zero]

end

end GameTheoryLib.PopulationGame
