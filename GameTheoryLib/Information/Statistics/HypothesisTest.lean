module

public import GameTheoryLib.Information.Experiments.Defs
public import GameTheoryLib.NormalForm.ZeroSum.SaddlePoint

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests and the lemma of Neyman and Pearson

An inspector sees a random signal and decides whether to raise an alarm. If all is well, the signal
has the law `P₀`. A test should then rarely raise an alarm. Subject to this, it should detect a
violation as often as possible.

If the law under a violation is known, the best tests compare the likelihood ratio with a threshold.
This is the lemma of Neyman and Pearson. The library LeanInfoTheory proves it for general measures.
Here signals are finite, and the short proof below also gives the converse.

If the violator chooses between several laws, the inspector and the violator play a zero-sum game.
It has a saddle point, and the test of the inspector is again a likelihood ratio test, against the
least favorable mixture of the laws.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Set

variable {X Y : Type*}

/-- A randomized test gives the probability of an alarm for each signal.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 11.7. -/
abbrev SignalTest (Y : Type*) : Type _ := Y → Icc (0 : ℝ) 1

variable [Fintype Y]

/-- The probability of an alarm if the signal has the law `p`. -/
@[expose]
noncomputable def alarmProbability (p : StdSimplex ℝ Y) (φ : SignalTest Y) : ℝ :=
  ∑ y, p.weights y * φ y

theorem alarmProbability_nonneg (p : StdSimplex ℝ Y) (φ : SignalTest Y) :
    0 ≤ alarmProbability p φ :=
  Finset.sum_nonneg fun y _ => mul_nonneg (p.weights_nonneg y) (φ y).2.1

theorem alarmProbability_le_one (p : StdSimplex ℝ Y) (φ : SignalTest Y) :
    alarmProbability p φ ≤ 1 := by
  rw [← StdSimplex.total_of_fintype p]
  exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (p.weights_nonneg y) (φ y).2.2

/-- The alarm probability under a mixture is the average of the alarm probabilities. -/
theorem alarmProbability_iConvexComb (W : Experiment X Y) (r : StdSimplex ℝ X)
    (φ : SignalTest Y) :
    alarmProbability (r.iConvexComb W) φ = r.iConvexComb fun x => alarmProbability (W x) φ := by
  simp only [alarmProbability]
  rw [iConvexComb_finsetSum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [weights_iConvexComb_apply, mul_comm, ← iConvexComb_const_mul]
  simp only [mul_comm]

/-- A test maximizes a linear function iff it raises the alarm where the coefficient is positive and
stays quiet where it is negative. -/
theorem forall_sum_mul_le_iff (c : Y → ℝ) (φ : SignalTest Y) :
    (∀ ψ : SignalTest Y, ∑ y, c y * ψ y ≤ ∑ y, c y * φ y) ↔
      ∀ y, (0 < c y → φ y = 1) ∧ (c y < 0 → φ y = 0) := by
  classical
  constructor
  · intro h y
    have hup (t : Icc (0 : ℝ) 1) : c y * t ≤ c y * φ y := by
      have h₁ := h (Function.update φ y t)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
        ← Finset.add_sum_erase _ (fun z => c z * φ z) (Finset.mem_univ y), Function.update_self,
        Finset.sum_congr rfl fun z hz => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]]
        at h₁
      exact le_of_add_le_add_right h₁
    refine ⟨fun hc => Subtype.ext (le_antisymm (φ y).2.2 ?_), fun hc =>
      Subtype.ext (le_antisymm ?_ (φ y).2.1)⟩
    · exact le_of_mul_le_mul_left (hup 1) hc
    · exact (mul_le_mul_left_of_neg hc).mp (hup 0)
  · intro h ψ
    refine Finset.sum_le_sum fun y _ => ?_
    rcases lt_trichotomy (c y) 0 with hc | hc | hc
    · rw [(h y).2 hc]
      exact mul_le_mul_of_nonpos_left (ψ y).2.1 hc.le
    · rw [hc, zero_mul, zero_mul]
    · rw [(h y).1 hc]
      exact mul_le_mul_of_nonneg_left (ψ y).2.2 hc.le

omit [Fintype Y] in
/-- The test raises the alarm if the likelihood of `P₁` is more than `k` times that of `P₀`, and
stays quiet if it is less. For equality any probability of an alarm is allowed.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 11.7. -/
@[expose]
def IsLikelihoodRatioTest (P₀ P₁ : StdSimplex ℝ Y) (k : ℝ) (φ : SignalTest Y) : Prop :=
  ∀ y, (k * P₀.weights y < P₁.weights y → φ y = 1) ∧ (P₁.weights y < k * P₀.weights y → φ y = 0)

variable {P₀ P₁ : StdSimplex ℝ Y} {k α : ℝ} {φ : SignalTest Y}

private theorem sum_sub_mul (P₀ P₁ : StdSimplex ℝ Y) (k : ℝ) (φ : SignalTest Y) :
    ∑ y, (P₁.weights y - k * P₀.weights y) * φ y =
      alarmProbability P₁ φ - k * alarmProbability P₀ φ := by
  simp only [alarmProbability, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Likelihood ratio tests are the best tests if a false alarm costs `k` times as much as an alarm
in case of a violation is worth. -/
theorem isLikelihoodRatioTest_iff : IsLikelihoodRatioTest P₀ P₁ k φ ↔
    ∀ ψ, alarmProbability P₁ ψ - k * alarmProbability P₀ ψ ≤
      alarmProbability P₁ φ - k * alarmProbability P₀ φ := by
  simp only [← sum_sub_mul]
  rw [forall_sum_mul_le_iff]
  simp only [sub_pos, sub_neg]
  rfl

/-- **The lemma of Neyman and Pearson.** No test with at most as many false alarms detects more
violations than a likelihood ratio test.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 11.7.1. -/
theorem IsLikelihoodRatioTest.alarmProbability_le (h : IsLikelihoodRatioTest P₀ P₁ k φ)
    (hk : 0 ≤ k) {ψ : SignalTest Y} (hψ : alarmProbability P₀ ψ ≤ alarmProbability P₀ φ) :
    alarmProbability P₁ ψ ≤ alarmProbability P₁ φ := by
  have h₁ := isLikelihoodRatioTest_iff.mp h ψ
  have h₂ := mul_le_mul_of_nonneg_left hψ hk
  linarith

/-- Each probability of a false alarm is attained by some likelihood ratio test.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 11.7.1, which
does not randomize. LeanInfoTheory has the version for general measures. -/
theorem exists_isLikelihoodRatioTest (P₀ P₁ : StdSimplex ℝ Y) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ k, 0 ≤ k ∧ ∃ φ, IsLikelihoodRatioTest P₀ P₁ k φ ∧ alarmProbability P₀ φ = α := by
  classical
  let A (k : ℝ) : ℝ := ∑ y with k * P₀.weights y < P₁.weights y, P₀.weights y
  let B (k : ℝ) : ℝ := ∑ y with k * P₀.weights y ≤ P₁.weights y, P₀.weights y
  suffices h : ∃ k, 0 ≤ k ∧ A k ≤ α ∧ α ≤ B k by
    obtain ⟨k, hk, hA, hB⟩ := h
    -- Randomize where the likelihoods agree.
    let g : ℝ := (α - A k) / (B k - A k)
    have hg : g ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr (hA.trans hB)),
        div_le_one_of_le₀ (sub_le_sub_right hB _) (sub_nonneg.mpr (hA.trans hB))⟩
    refine ⟨k, hk, fun y => if k * P₀.weights y < P₁.weights y then 1 else
      if P₁.weights y < k * P₀.weights y then 0 else ⟨g, hg⟩, fun y => ⟨fun h => ite_eq_left h,
        fun h => (ite_eq_right h.not_gt).trans (ite_eq_left h)⟩, ?_⟩
    have hsplit (y : Y) : P₀.weights y * ((if k * P₀.weights y < P₁.weights y then 1 else
        if P₁.weights y < k * P₀.weights y then 0 else ⟨g, hg⟩ : Icc (0 : ℝ) 1) : ℝ) =
        (if k * P₀.weights y < P₁.weights y then P₀.weights y else 0) + g *
          ((if k * P₀.weights y ≤ P₁.weights y then P₀.weights y else 0) -
            if k * P₀.weights y < P₁.weights y then P₀.weights y else 0) := by
      rcases lt_trichotomy (k * P₀.weights y) (P₁.weights y) with h | h | h
      · simp [h, h.le]
      · simp [h, mul_comm]
      · simp [h, h.not_gt, h.not_ge]
    simp only [alarmProbability, hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_filter]
    change A k + g * (B k - A k) = α
    rcases (sub_nonneg.mpr (hA.trans hB)).eq_or_lt with h | h
    · rw [← h, mul_zero, add_zero]
      linarith
    · rw [div_mul_cancel₀ _ h.ne', add_sub_cancel]
  -- Only the likelihood ratios themselves matter as thresholds.
  let C : Finset ℝ := insert 0 (({y | 0 < P₀.weights y} : Finset Y).image
    fun y => P₁.weights y / P₀.weights y)
  have hC₀ (c : ℝ) (hc : c ∈ C) : 0 ≤ c := by
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact le_rfl
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hc
      exact div_nonneg (P₁.weights_nonneg y) (P₀.weights_nonneg y)
  have hC (y : Y) (hy : 0 < P₀.weights y) : P₁.weights y / P₀.weights y ∈ C :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using hy))
  have hne : (C.filter fun c => A c ≤ α).Nonempty := by
    have hCne : C.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    refine ⟨C.max' hCne, Finset.mem_filter.mpr ⟨C.max'_mem hCne, le_of_eq_of_le ?_ hα.1⟩⟩
    refine Finset.sum_eq_zero fun y hy => ?_
    by_contra h
    have hy₀ := (P₀.weights_nonneg y).lt_of_ne' h
    have h₁ := C.le_max' _ (hC y hy₀)
    rw [div_le_iff₀ hy₀] at h₁
    exact h₁.not_gt (Finset.mem_filter.mp hy).2
  set k := (C.filter fun c => A c ≤ α).min' hne
  have hk := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  refine ⟨k, hC₀ k hk.1, hk.2, ?_⟩
  rcases (hC₀ k hk.1).eq_or_lt with h₀ | h₀
  · have : B k = 1 := by
      rw [← StdSimplex.total_of_fintype P₀, ← h₀]
      simp [B]
    exact hα.2.trans_eq this.symm
  · have hne' : (C.filter fun c => c < k).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, h₀⟩⟩
    set k' := (C.filter fun c => c < k).max' hne'
    have hk' := Finset.mem_filter.mp (Finset.max'_mem _ hne')
    have h₁ : α < A k' := by
      by_contra! h
      exact hk'.2.not_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hk'.1, h⟩))
    refine h₁.le.trans ?_
    simp only [A, B, Finset.sum_filter]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases (P₀.weights_nonneg y).eq_or_lt with hy | hy
    · simp [← hy]
    split_ifs with h₂ h₃ h₃
    · exact le_rfl
    · refine absurd ?_ h₃
      rw [← le_div_iff₀ hy]
      by_contra! h₄
      have h₅ : _ ≤ k' := Finset.le_max' (C.filter fun c => c < k) _
        (Finset.mem_filter.mpr ⟨hC y hy, h₄⟩)
      exact h₅.not_gt ((lt_div_iff₀ hy).mpr h₂)
    · exact hy.le
    · exact le_rfl

/-- The converse of the lemma of Neyman and Pearson: each most powerful test is a likelihood ratio
test.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 11.7. -/
theorem exists_isLikelihoodRatioTest_of_forall_le (hα : α ≤ 1) (hφ : alarmProbability P₀ φ ≤ α)
    (h : ∀ ψ, alarmProbability P₀ ψ ≤ α → alarmProbability P₁ ψ ≤ alarmProbability P₁ φ) :
    ∃ k, 0 ≤ k ∧ IsLikelihoodRatioTest P₀ P₁ k φ := by
  obtain ⟨k, hk, ψ, hψ, hψα⟩ :=
    exists_isLikelihoodRatioTest P₀ P₁ ⟨(alarmProbability_nonneg P₀ φ).trans hφ, hα⟩
  refine ⟨k, hk, isLikelihoodRatioTest_iff.mpr fun χ =>
    (isLikelihoodRatioTest_iff.mp hψ χ).trans ?_⟩
  exact sub_le_sub (h ψ hψα.le) (mul_le_mul_of_nonneg_left (hφ.trans_eq hψα.symm) hk)

/-- The zero-sum game in which the inspector picks a test with at most the probability `α` of a
false alarm, and the violator picks a mixture of the possible laws. The cost is the probability that
the violation is not detected.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Chapter 51, Section 3.1. The book fixes the probability of a false alarm. More false alarms
never help the violator, so an upper bound gives the same game. -/
@[expose]
noncomputable def nondetectionGame (P₀ : StdSimplex ℝ Y) (W : Experiment X Y) (α : ℝ) :
    ZeroSumGame {φ : SignalTest Y // alarmProbability P₀ φ ≤ α} (StdSimplex ℝ X) ℝ where
  cost φ r := 1 - alarmProbability (r.iConvexComb W) φ

/-- **Tests against a strategic violator.** For finitely many possible laws the game has a saddle
point. The test of the inspector is a likelihood ratio test against the least favorable mixture.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Chapter 51, Section 3.1. The book assumes that the game has a value. -/
theorem exists_isSaddlePoint_nondetectionGame [Finite X] [Nonempty X] (P₀ : StdSimplex ℝ Y)
    (W : Experiment X Y) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ φ r, (nondetectionGame P₀ W α).IsSaddlePoint φ r ∧
      ∃ k, 0 ≤ k ∧ IsLikelihoodRatioTest P₀ (r.iConvexComb W) k φ := by
  let := Fintype.ofFinite X
  let G : ZeroSumGame (Y → ℝ) (X → ℝ) ℝ :=
    ⟨fun f w => 1 - ∑ x, w x * ∑ y, (W x).weights y * f y⟩
  let T : Set (Y → ℝ) := univ.pi (fun _ => Icc 0 1) ∩ {f | ∑ y, P₀.weights y * f y ≤ α}
  let S : Set (X → ℝ) := range fun r : StdSimplex ℝ X => ⇑r.weights
  have hT : Convex ℝ T := by
    refine (convex_pi fun _ _ => convex_Icc _ _).inter (convex_halfSpace_le ⟨fun f g => ?_,
      fun c f => ?_⟩ _)
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have hcost (φ : SignalTest Y) (r : StdSimplex ℝ X) :
      G.cost (fun y => φ y) r.weights = 1 - alarmProbability (r.iConvexComb W) φ := by
    rw [alarmProbability_iConvexComb, iConvexComb_eq_univ_sum]
    rfl
  obtain ⟨f, hf, -, ⟨r, rfl⟩, h⟩ := G.exists_isSaddlePointOn (X := T) (Y := S)
    ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩, by simpa using hα.1⟩
    ((isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_le (by fun_prop) continuous_const))
    (range_nonempty _)
    (isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous)
    (fun w _ => Continuous.continuousOn (by dsimp only [G]; fun_prop))
    (fun f _ => Continuous.continuousOn (by dsimp only [G]; fun_prop))
    (fun w _ => ⟨hT, fun f _ g _ a b _ _ hab => le_of_eq (by
      simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum]
      linear_combination -hab)⟩)
    fun f _ => ⟨convex_range_weights _, fun v _ w _ a b _ _ hab => le_of_eq (by
      simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      linear_combination hab)⟩
  let φ : SignalTest Y := fun y => ⟨f y, hf.1 y (mem_univ y)⟩
  have hφ : alarmProbability P₀ φ ≤ α := hf.2
  have hs (ψ : SignalTest Y) (hψ : alarmProbability P₀ ψ ≤ α) (r' : StdSimplex ℝ X) :
      1 - alarmProbability (r'.iConvexComb W) φ ≤ 1 - alarmProbability (r.iConvexComb W) ψ := by
    rw [← hcost, ← hcost]
    exact h _ ⟨fun y _ => (ψ y).2, hψ⟩ _ ⟨r', rfl⟩
  exact ⟨⟨φ, hφ⟩, r, fun ψ r' => hs ψ.1 ψ.2 r', exists_isLikelihoodRatioTest_of_forall_le hα.2 hφ
    fun ψ hψ => (sub_le_sub_iff_left _).mp (hs ψ hψ r)⟩

end

end GameTheoryLib
