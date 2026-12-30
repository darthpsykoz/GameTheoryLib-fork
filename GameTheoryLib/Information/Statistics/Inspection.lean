module

public import GameTheoryLib.Information.Statistics.HypothesisTest

import GameTheoryLib.MathlibExtras.KyFan
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inspection games

An inspectee either acts legally or picks one of several violations. The inspector sees a signal
whose law depends on this choice, and decides whether to raise an alarm. Both dislike false alarms,
so this is not a zero-sum game.

If some violation cannot be told from legal behavior with certainty, every equilibrium has the same
form. The inspectee mixes between legal and illegal behavior and is indifferent between them. The
test of the inspector is a likelihood ratio test. The probability of a violation is given by the
threshold of the test. The violation maximizes the probability of not being detected, so the test
and the violation are optimal in a zero-sum game with a bounded probability of a false alarm.

An equilibrium always exists. The book proves this only if the least favorable violation is the same
for each probability of a false alarm.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Set

/-- The payoffs of an inspection game. Legal behavior without an alarm is worth zero to both sides.
A false alarm costs `e` to the inspector and `h` to the inspectee. A detected violation costs `a` to
the inspector and `b` to the inspectee. An undetected violation costs one to the inspector and is
worth one to the inspectee.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Chapter 51, equation (3.1), which also asks for `e < 1` and `0 < a`. -/
structure InspectionPayoffs where
  /-- The cost of a detected violation for the inspector. -/
  a : ℝ
  /-- The cost of a detected violation for the inspectee. -/
  b : ℝ
  /-- The cost of a false alarm for the inspector. -/
  e : ℝ
  /-- The cost of a false alarm for the inspectee. -/
  h : ℝ
  /-- An undetected violation is worse for the inspector than a detected one. -/
  a_lt_one : a < 1
  /-- The inspector wants to avoid false alarms. -/
  e_pos : 0 < e
  /-- The inspectee wants to avoid false alarms. -/
  h_pos : 0 < h
  /-- Being caught is the worst event for the inspectee. -/
  h_lt_b : h < b

universe u

variable {X Y : Type u} [Fintype Y]

namespace InspectionPayoffs

variable (c : InspectionPayoffs) (P₀ : StdSimplex ℝ Y) (W : Experiment X Y)

/-- The inspection game. The inspector is the row player and picks a test. The inspectee picks the
probability of a violation and the mixture of violations to use in this case. The signal has the law
`P₀` for legal behavior and the law `W x` for the violation `x`.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Chapter 51, equation (3.2). -/
@[expose]
noncomputable def game : TwoPlayerGame (SignalTest Y) (Icc (0 : ℝ) 1 × StdSimplex ℝ X) ℝ where
  payoff₁ φ s := (1 - s.1) * (-c.e * alarmProbability P₀ φ) +
    s.1 * (-c.a - (1 - c.a) * (1 - alarmProbability (s.2.iConvexComb W) φ))
  payoff₂ φ s := (1 - s.1) * (-c.h * alarmProbability P₀ φ) +
    s.1 * (-c.b + (1 + c.b) * (1 - alarmProbability (s.2.iConvexComb W) φ))

/-- The test and the behavior of the inspectee are mutual best replies. -/
@[expose]
def IsEquilibrium (φ : SignalTest Y) (q : Icc (0 : ℝ) 1) (r : StdSimplex ℝ X) : Prop :=
  (c.game P₀ W).toStrategicGame.IsNashEquilibrium ((c.game P₀ W).profile φ (q, r))

variable {c P₀ W} {φ : SignalTest Y} {q : Icc (0 : ℝ) 1} {r : StdSimplex ℝ X}

/-- **The equilibria of an inspection game**, if some violation only leads to signals that are also
possible for legal behavior. The inspector uses a likelihood ratio test, and its threshold gives the
probability of a violation. The violation is as hard to detect as possible. The inspectee is
indifferent between legal and illegal behavior.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Chapter 51, Theorem 3.1. The threshold is the negative slope of the least probability that
the violation is not detected, as a function of the probability of a false alarm. The theorem in the
book states that such points are equilibria. -/
theorem isEquilibrium_iff (hW : ∃ x, ∀ y, 0 < (W x).weights y → 0 < P₀.weights y) :
    c.IsEquilibrium P₀ W φ q r ↔ (0 < (q : ℝ) ∧ (q : ℝ) < 1) ∧
      IsLikelihoodRatioTest P₀ (r.iConvexComb W) ((1 - q) * c.e / (q * (1 - c.a))) φ ∧
      (∀ r' : StdSimplex ℝ X,
        alarmProbability (r.iConvexComb W) φ ≤ alarmProbability (r'.iConvexComb W) φ) ∧
      -c.h * alarmProbability P₀ φ =
        -c.b + (1 + c.b) * (1 - alarmProbability (r.iConvexComb W) φ) := by
  have ha := sub_pos.mpr c.a_lt_one
  have hb : 0 < 1 + c.b := by linarith [c.h_pos, c.h_lt_b]
  have hLR (h₀ : 0 < (q : ℝ)) :
      IsLikelihoodRatioTest P₀ (r.iConvexComb W) ((1 - q) * c.e / (q * (1 - c.a))) φ ↔
        ∀ ψ, (c.game P₀ W).payoff₁ ψ (q, r) ≤ (c.game P₀ W).payoff₁ φ (q, r) := by
    rw [isLikelihoodRatioTest_iff]
    refine forall_congr' fun ψ => ?_
    rw [← mul_le_mul_iff_of_pos_left (mul_pos h₀ ha)]
    have h (χ : SignalTest Y) : q * (1 - c.a) * (alarmProbability (r.iConvexComb W) χ -
        (1 - q) * c.e / (q * (1 - c.a)) * alarmProbability P₀ χ) =
          (c.game P₀ W).payoff₁ χ (q, r) + q := by
      have := (mul_pos h₀ ha).ne'
      simp only [game]
      rw [mul_sub, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ this]
      ring
    rw [h, h, add_le_add_iff_right]
  rw [IsEquilibrium, TwoPlayerGame.isNashEquilibrium_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hα₀ := alarmProbability_nonneg P₀ φ
    have hα₁ := alarmProbability_le_one P₀ φ
    have h₀ : 0 < (q : ℝ) := by
      refine q.2.1.lt_of_ne fun hq => ?_
      -- Without violations there would be no alarm, and then a violation would pay.
      have h₃ := h₁ fun _ => 0
      simp only [game, ← hq, alarmProbability, Icc.coe_zero, mul_zero, Finset.sum_const_zero,
        sub_zero, one_mul, zero_mul, add_zero] at h₃
      have h₄ : alarmProbability P₀ φ = 0 :=
        le_antisymm (by simp only [alarmProbability]; nlinarith [c.e_pos]) hα₀
      obtain ⟨x, hx⟩ := hW
      have h₅ : alarmProbability (W x) φ = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        rcases ((W x).weights_nonneg y).eq_or_lt with hy | hy
        · rw [← hy, zero_mul]
        · have h₆ := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
            mul_nonneg (P₀.weights_nonneg y) (φ y).2.1).mp h₄ y (Finset.mem_univ y)
          rw [(mul_eq_zero.mp h₆).resolve_left (hx y hy).ne', mul_zero]
      have h₇ := h₂ (1, .single x)
      simp only [game, ← hq, h₄, h₅, iConvexComb_single, Icc.coe_one] at h₇
      norm_num at h₇
    have h₁' : (q : ℝ) < 1 := by
      refine q.2.2.lt_of_ne fun hq => ?_
      -- Otherwise there would always be an alarm, and legal behavior would be better.
      have h₃ := h₁ fun _ => 1
      have h₄ := h₂ (0, r)
      simp only [game, hq, alarmProbability, Icc.coe_one, mul_one, StdSimplex.total_of_fintype,
        sub_self, zero_mul, zero_add, one_mul, mul_zero, sub_zero] at h₃
      simp only [game, hq, Icc.coe_zero, sub_self, sub_zero, zero_mul, zero_add, one_mul,
        add_zero] at h₄
      have h₅ : 1 - alarmProbability (r.iConvexComb W) φ ≤ 0 := by
        simp only [alarmProbability]
        nlinarith
      nlinarith [c.h_pos, c.h_lt_b, mul_nonneg hb.le (sub_nonneg.mpr h₅)]
    have hlegal := h₂ (0, r)
    have hviol := h₂ (1, r)
    simp only [game, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero] at hlegal
    simp only [game, Icc.coe_one, sub_self, one_mul, zero_mul, zero_add] at hviol
    have heq : -c.h * alarmProbability P₀ φ =
        -c.b + (1 + c.b) * (1 - alarmProbability (r.iConvexComb W) φ) := by
      refine le_antisymm (le_of_mul_le_mul_left ?_ h₀)
        (le_of_mul_le_mul_left ?_ (sub_pos.mpr h₁')) <;> linarith
    refine ⟨⟨h₀, h₁'⟩, (hLR h₀).mpr h₁, fun r' => ?_, heq⟩
    have h₃ := h₂ (1, r')
    simp only [game, Icc.coe_one, sub_self, one_mul, zero_mul, zero_add] at h₃
    rw [heq, ← add_mul, sub_add_cancel, one_mul] at h₃
    linarith [le_of_mul_le_mul_left (le_of_add_le_add_left h₃) hb]
  · rintro ⟨⟨h₀, -⟩, h₂, h₃, h₄⟩
    refine ⟨(hLR h₀).mp h₂, fun s => ?_⟩
    simp only [game]
    rw [h₄, ← add_mul _ _ (-c.b + _), sub_add_cancel, one_mul]
    have h₅ := mul_le_mul_of_nonneg_left (h₃ s.2) (mul_nonneg s.1.2.1 hb.le)
    linarith

/-- In an equilibrium the threshold `k` of the test determines the probability of a violation.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Chapter 51, equation (3.9), where `-k` is a subderivative of the function `β`. -/
theorem IsEquilibrium.exists_violationProbability_eq (h : c.IsEquilibrium P₀ W φ q r)
    (hW : ∃ x, ∀ y, 0 < (W x).weights y → 0 < P₀.weights y) :
    ∃ k, 0 < k ∧ IsLikelihoodRatioTest P₀ (r.iConvexComb W) k φ ∧
      (q : ℝ) = c.e / (c.e + (1 - c.a) * k) := by
  obtain ⟨⟨h₀, h₁⟩, h₂, -⟩ := (isEquilibrium_iff hW).mp h
  have ha := sub_pos.mpr c.a_lt_one
  have he := c.e_pos
  refine ⟨_, div_pos (mul_pos (sub_pos.mpr h₁) he) (mul_pos h₀ ha), h₂, ?_⟩
  rw [mul_div_assoc', mul_comm (1 - c.a), mul_div_mul_right _ _ ha.ne', eq_div_iff (by positivity)]
  field_simp
  ring

/-- In an equilibrium the test and the violation are optimal in the zero-sum game about not being
detected, for the probability of a false alarm of this test.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Chapter 51, Theorem 3.1. -/
theorem IsEquilibrium.isSaddlePoint_nondetectionGame (h : c.IsEquilibrium P₀ W φ q r)
    (hW : ∃ x, ∀ y, 0 < (W x).weights y → 0 < P₀.weights y) :
    (nondetectionGame P₀ W (alarmProbability P₀ φ)).IsSaddlePoint ⟨φ, le_rfl⟩ r := by
  obtain ⟨k, hk, hLR, -⟩ := h.exists_violationProbability_eq hW
  have h₁ := ((isEquilibrium_iff hW).mp h).2.2.1
  intro ψ r'
  exact sub_le_sub_left ((hLR.alarmProbability_le hk.le ψ.2).trans (h₁ r')) 1

/-- **Existence of an equilibrium** for finitely many violations.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Chapter 51, Theorem 3.1, which assumes that the least favorable violation does not depend on
the probability of a false alarm. -/
theorem exists_isEquilibrium [Finite X] [Nonempty X] (c : InspectionPayoffs) (P₀ : StdSimplex ℝ Y)
    (W : Experiment X Y) : ∃ φ q r, c.IsEquilibrium P₀ W φ q r := by
  let := Fintype.ofFinite X
  -- Describe the inspectee by the weights of legal behavior and of the violations.
  let A (p : StdSimplex ℝ Y) (f : Y → ℝ) : ℝ := ∑ y, p.weights y * f y
  let I (f : Y → ℝ) (m : Option X → ℝ) : ℝ := m none * (-c.e * A P₀ f) +
    ∑ x, m (some x) * (-c.a - (1 - c.a) * (1 - A (W x) f))
  let U (f : Y → ℝ) (m : Option X → ℝ) : ℝ := m none * (-c.h * A P₀ f) +
    ∑ x, m (some x) * (-c.b + (1 + c.b) * (1 - A (W x) f))
  let T : Set (Y → ℝ) := univ.pi fun _ => Icc 0 1
  let S : Set (Option X → ℝ) := range fun m : StdSimplex ℝ (Option X) => ⇑m.weights
  have hA (p : StdSimplex ℝ Y) (f g : Y → ℝ) (s t : ℝ) :
      A p (s • f + t • g) = s * A p f + t * A p g := by
    simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hI (f g : Y → ℝ) (m : Option X → ℝ) (s t : ℝ) (hst : s + t = 1) :
      I (s • f + t • g) m = s * I f m + t * I g m := by
    have h : ∑ x, m (some x) * (-c.a - (1 - c.a) * (1 - A (W x) (s • f + t • g))) =
        s * ∑ x, m (some x) * (-c.a - (1 - c.a) * (1 - A (W x) f)) +
          t * ∑ x, m (some x) * (-c.a - (1 - c.a) * (1 - A (W x) g)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hA]
      linear_combination m (some x) * hst
    simp only [I]
    rw [h, hA]
    ring
  have hU (f : Y → ℝ) (m n : Option X → ℝ) (s t : ℝ) :
      U f (s • m + t • n) = s * U f m + t * U f n := by
    simp only [U, mul_add, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
    simp only [mul_assoc]
    ring
  have hTS : Convex ℝ (T ×ˢ S) :=
    (convex_pi fun _ _ => convex_Icc _ _).prod (convex_range_weights _)
  obtain ⟨⟨f, -⟩, ⟨hf, m, rfl⟩, h⟩ := exists_forall_nonpos_of_quasiconcaveOn (C := T ×ˢ S)
    (ψ := fun v w => I w.1 v.2 + U v.1 w.2 - (I v.1 v.2 + U v.1 v.2))
    (Nonempty.prod ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩ (range_nonempty _))
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous))
    (fun w _ => Continuous.continuousOn (by dsimp only [I, U, A]; fun_prop))
    (fun v _ => ConcaveOn.quasiconcaveOn ⟨hTS, fun w _ z _ s t _ _ hst => le_of_eq (by
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, hI _ _ _ _ _ hst, hU,
        smul_eq_mul]
      linear_combination -(I v.1 v.2 + U v.1 v.2) * hst)⟩)
    fun v _ => (sub_self _).le
  let φ : SignalTest Y := fun y => ⟨f y, hf y (mem_univ y)⟩
  have hm : m.weights none + ∑ x, m.weights (some x) = 1 := by
    rw [← Fintype.sum_option, StdSimplex.total_of_fintype]
  have hm₀ : 0 ≤ ∑ x, m.weights (some x) := Finset.sum_nonneg fun x _ => m.weights_nonneg _
  let q : Icc (0 : ℝ) 1 := ⟨∑ x, m.weights (some x), hm₀, by linarith [m.weights_nonneg none]⟩
  -- The mixture of violations is arbitrary if there is no violation.
  obtain ⟨r, hr⟩ : ∃ r : StdSimplex ℝ X, ∀ x, q * r.weights x = m.weights (some x) := by
    rcases hm₀.eq_or_lt with h₀ | h₀
    · refine ⟨.single (Classical.arbitrary X), fun x => ?_⟩
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun x _ => m.weights_nonneg _).mp h₀.symm x
        (Finset.mem_univ x)]
      change (∑ x, m.weights (some x)) * _ = 0
      rw [← h₀, zero_mul]
    · refine ⟨⟨Finsupp.equivFunOnFinite.symm fun x => m.weights (some x) / q,
        fun x => div_nonneg (m.weights_nonneg _) hm₀, ?_⟩, fun x => mul_div_cancel₀ _ h₀.ne'⟩
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div]
      exact div_self h₀.ne'
  have havg (r' : StdSimplex ℝ X) (ψ : SignalTest Y) (s t : ℝ) :
      s + t * (1 - alarmProbability (r'.iConvexComb W) ψ) =
        ∑ x, r'.weights x * (s + t * (1 - alarmProbability (W x) ψ)) := by
    rw [alarmProbability_iConvexComb, ← iConvexComb_eq_univ_sum, iConvexComb_add,
      iConvexComb_const, iConvexComb_const_mul, iConvexComb_sub, iConvexComb_const]
  have hI' (ψ : SignalTest Y) (q' : Icc (0 : ℝ) 1) (r' : StdSimplex ℝ X) (n : Option X → ℝ)
      (h₀ : n none = 1 - q') (h₁ : ∀ x, q' * r'.weights x = n (some x)) :
      I (fun y => ψ y) n = (c.game P₀ W).payoff₁ ψ (q', r') ∧
        U (fun y => ψ y) n = (c.game P₀ W).payoff₂ ψ (q', r') := by
    simp only [I, U, game, h₀, ← h₁, sub_eq_add_neg (-c.a), ← neg_mul, havg, Finset.mul_sum,
      mul_assoc]
    exact ⟨rfl, rfl⟩
  have hφ := hI' φ q r m.weights (eq_sub_of_add_eq hm) hr
  refine ⟨φ, q, r, (TwoPlayerGame.isNashEquilibrium_iff _ _ _).mpr ⟨fun ψ => ?_, fun s => ?_⟩⟩
  · have h₁ := h (fun y => ψ y, m.weights) ⟨fun y _ => (ψ y).2, m, rfl⟩
    rw [← hφ.1, ← (hI' ψ q r m.weights (eq_sub_of_add_eq hm) hr).1]
    exact (add_le_add_iff_right _).mp (sub_nonpos.mp h₁)
  · let n : StdSimplex ℝ (Option X) := ⟨Finsupp.equivFunOnFinite.symm fun o =>
      o.elim (1 - (s.1 : ℝ)) fun x => s.1 * s.2.weights x, fun o => by
        cases o with
        | none => exact sub_nonneg.mpr s.1.2.2
        | some x => exact mul_nonneg s.1.2.1 (s.2.weights_nonneg x), by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_option]
        simp [← Finset.mul_sum, StdSimplex.total_of_fintype]⟩
    have h₁ := h (f, n.weights) ⟨hf, n, rfl⟩
    rw [← hφ.2, ← (hI' φ s.1 s.2 n.weights rfl fun _ => rfl).2]
    exact (add_le_add_iff_left _).mp (sub_nonpos.mp h₁)

end InspectionPayoffs

end

end GameTheoryLib
