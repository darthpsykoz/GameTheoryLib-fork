module

public import GameTheoryLib.Information.Trade.Efficient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GameTheoryLib.MathlibExtras.ProductMeasure
import GameTheoryLib.MathlibExtras.SmallIncrements
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Which trades are possible?

A rule says how much of the good each player gets for all values. It does not have to be efficient.
We ask for payments such that nobody wants to lie, everybody wants to take part, and no money comes
from outside.

Let `rent i v` be the integral of the mean amount of player `i` from the lowest value to `v`. If
nobody wants to lie, then the mean amount grows with the value, and the payoff of player `i` is
`rent i v` plus a constant (`TradingMechanism.IsIncentiveCompatible.payoff_eq_add_rent`). So the
rule is possible if and only if the mean amounts grow, and the gain pays for the smallest payoffs of
this form (`exists_money_iff_rent`).

## References

* `[ACD02]`, §2
-/

namespace GameTheoryLib

@[expose] public section

open Function MeasureTheory Set TradingMechanism

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The mean amount for player `i`, who reports `z`. -/
noncomputable def meanShare (μ : N → Measure ℝ) (q : (N → ℝ) → N → ℝ) (i : N) (z : ℝ) : ℝ :=
  ∫ w, q (update w i z) i ∂Measure.pi μ

/-- The integral of the mean amount from the lowest value to `v`. This is the payoff that player `i`
has only because the others do not know the value. -/
noncomputable def rent (μ : N → Measure ℝ) (lo : N → ℝ) (q : (N → ℝ) → N → ℝ) (i : N) (v : ℝ) :
    ℝ :=
  ∫ t in lo i..v, meanShare μ q i t

variable {μ : N → Measure ℝ} {lo hi : N → ℝ} {q : (N → ℝ) → N → ℝ}

/-- If the mean amount grows with the value, then the increments of the rent lie between two simple
bounds. -/
theorem mul_meanShare_le_rent_sub {i : N} (hmono : MonotoneOn (meanShare μ q i) (Icc (lo i) (hi i)))
    {x y : ℝ} (hx : x ∈ Icc (lo i) (hi i)) (hy : y ∈ Icc (lo i) (hi i)) :
    (y - x) * meanShare μ q i x ≤ rent μ lo q i y - rent μ lo q i x := by
  have hint {a b : ℝ} (ha : a ∈ Icc (lo i) (hi i)) (hb : b ∈ Icc (lo i) (hi i)) :
      IntervalIntegrable (meanShare μ q i) volume a b :=
    (hmono.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hlo : lo i ∈ Icc (lo i) (hi i) := ⟨le_rfl, hx.1.trans hx.2⟩
  have hdiff : rent μ lo q i y - rent μ lo q i x = ∫ t in x..y, meanShare μ q i t :=
    intervalIntegral.integral_interval_sub_left (hint hlo hy) (hint hlo hx)
  rw [hdiff]
  rcases le_total x y with hxy | hxy
  · have h₁ := intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hint hx hy)
      fun t ht => hmono hx ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩ ht.1
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h₁
  · have h₁ := intervalIntegral.integral_mono_on hxy (hint hy hx) intervalIntegrable_const
      fun t ht => hmono ⟨hy.1.trans ht.1, ht.2.trans hx.2⟩ hx ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
    rw [intervalIntegral.integral_symm]
    linarith

/-- If nobody wants to lie, then the payoff is the rent plus the payoff of the lowest type.

Reference: Ausubel, Cramton & Deneckere (2002), equation (IC). -/
theorem TradingMechanism.IsIncentiveCompatible.payoff_eq_add_rent {M : TradingMechanism N}
    (h : M.IsIncentiveCompatible μ lo hi) {i : N} {v : ℝ} (hv : v ∈ Icc (lo i) (hi i)) :
    M.payoff μ i v v = M.payoff μ i (lo i) (lo i) + rent μ lo M.amount i v := by
  have hmono : MonotoneOn (meanShare μ M.amount i) (Icc (lo i) (hi i)) :=
    h.monotoneOn_meanAmount i
  have key := MathlibExtras.eq_of_abs_sub_le_sub_mul_sub
    (D := fun x => M.payoff μ i x x - rent μ lo M.amount i x) (F := meanShare μ M.amount i) hv.1
    fun x hx y hy hxy => by
      have hx' : x ∈ Icc (lo i) (hi i) := ⟨hx.1, hx.2.trans hv.2⟩
      have hy' : y ∈ Icc (lo i) (hi i) := ⟨hy.1, hy.2.trans hv.2⟩
      have h₁ : x * meanShare μ M.amount i y + M.meanMoney μ i y ≤
          x * meanShare μ M.amount i x + M.meanMoney μ i x := h i x hx' y hy'
      have h₂ : y * meanShare μ M.amount i x + M.meanMoney μ i x ≤
          y * meanShare μ M.amount i y + M.meanMoney μ i y := h i y hy' x hx'
      have h₃ := mul_meanShare_le_rent_sub hmono hx' hy'
      have h₄ := mul_meanShare_le_rent_sub hmono hy' hx'
      change |(y * meanShare μ M.amount i y + M.meanMoney μ i y - _) -
        (x * meanShare μ M.amount i x + M.meanMoney μ i x - _)| ≤ _
      rw [abs_le]
      constructor <;> linarith
  have h₀ : rent μ lo M.amount i (lo i) = 0 := intervalIntegral.integral_same
  simp only [h₀] at key
  linarith

variable [∀ i, IsProbabilityMeasure (μ i)]

section Bounded

variable (h : AreValuesBetween μ lo hi) (hq : Measurable q) {C : ℝ}
  (hC : ∀ w ∈ Icc lo hi, ∀ i, |q w i| ≤ C)
include h hq hC

omit [DecidableEq N] in
private theorem integrable_mul (i : N) : Integrable (fun w => w i * q w i) (Measure.pi μ) := by
  refine h.integrable ((measurable_pi_apply i).mul ((measurable_pi_apply i).comp hq))
    (C := (|lo i| + |hi i|) * C) fun w hw => ?_
  have h₁ : |w i| ≤ |lo i| + |hi i| := by
    have h₂ := hw.1 i
    have h₃ := hw.2 i
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (lo i), abs_nonneg (hi i)]
    · linarith [le_abs_self (hi i), abs_nonneg (lo i)]
  rw [abs_mul]
  exact mul_le_mul h₁ (hC w hw i) (abs_nonneg _) ((abs_nonneg _).trans h₁)

private theorem integrable_share {i : N} {z : ℝ} (hz : z ∈ Icc (lo i) (hi i)) :
    Integrable (fun w => q (update w i z) i) (Measure.pi μ) :=
  h.integrable_update (f := fun w => q w i) ((measurable_pi_apply i).comp hq)
    (fun w hw => hC w hw i) hz

/-- The value times the mean amount has the same mean as the value times the amount. -/
private theorem integral_mul_meanShare (i : N) :
    Integrable (fun v => v * meanShare μ q i v) (μ i) ∧
      ∫ v, v * meanShare μ q i v ∂μ i = ∫ w, w i * q w i ∂Measure.pi μ := by
  have h₁ : Integrable (fun w => w i * q w i) (Measure.pi (update μ i (μ i))) := by
    rw [update_eq_self]
    exact integrable_mul h hq hC i
  have h₂ := MathlibExtras.integral_pi_update h₁
  have h₃ := MathlibExtras.integrable_integral_update h₁
  rw [update_eq_self] at h₂
  simp only [update_self, integral_const_mul] at h₂ h₃
  exact ⟨h₃, h₂.symm⟩

/-- The mean payoff before a player knows the own value. -/
private theorem integral_payoff {m : (N → ℝ) → N → ℝ} (hm : HasFiniteMoney ⟨q, m⟩ μ lo hi) (i : N) :
    ∫ v, payoff ⟨q, m⟩ μ i v v ∂μ i =
      ∫ w, w i * q w i ∂Measure.pi μ + ∫ w, m w i ∂Measure.pi μ := by
  have h₁ : Integrable (fun w => m w i) (Measure.pi (update μ i (μ i))) := by
    rw [update_eq_self]
    exact hm.integrable i
  have h₂ := MathlibExtras.integral_pi_update h₁
  rw [update_eq_self] at h₂
  obtain ⟨h₃, h₄⟩ := integral_mul_meanShare h hq hC i
  rw [h₂, ← h₄]
  exact integral_add h₃ (MathlibExtras.integrable_integral_update h₁)

omit hq hC in
/-- The rent has a finite mean and a lower bound. -/
private theorem integrable_rent {i : N}
    (hmono : MonotoneOn (meanShare μ q i) (Icc (lo i) (hi i))) :
    Integrable (rent μ lo q i) (μ i) ∧
      BddBelow (range fun v : Icc (lo i) (hi i) => rent μ lo q i v) := by
  have hcont : ContinuousOn (rent μ lo q i) (Icc (lo i) (hi i)) := by
    have h₁ : IntegrableOn (meanShare μ q i) (uIcc (lo i) (hi i)) := by
      rw [uIcc_of_le (h.le i)]
      exact hmono.integrableOn_isCompact isCompact_Icc
    have h₂ := intervalIntegral.continuousOn_primitive_interval h₁
    rwa [uIcc_of_le (h.le i)] at h₂
  have hres : (μ i).restrict (Icc (lo i) (hi i)) = μ i :=
    Measure.restrict_eq_self_of_ae_mem (h.ae_mem i)
  constructor
  · have h₁ : IntegrableOn (rent μ lo q i) (Icc (lo i) (hi i)) (μ i) :=
      hcont.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn, hres] at h₁
  · obtain ⟨c, hc⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddBelow
    refine ⟨c, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hc ⟨v, v.2, rfl⟩

/-- **Which trades are possible?** There are payments such that nobody wants to lie, everybody wants
to take part, and no money comes from outside, if and only if the mean amounts grow with the values,
and the mean gain pays for the rents above the smallest rent of each player.

Reference: Ausubel, Cramton & Deneckere (2002), §2, for one seller and one buyer. -/
theorem exists_money_iff_rent :
    (∃ m, HasFiniteMoney ⟨q, m⟩ μ lo hi ∧ IsIncentiveCompatible ⟨q, m⟩ μ lo hi ∧
      IsIndividuallyRational ⟨q, m⟩ μ lo hi ∧ IsBudgetBalanced ⟨q, m⟩ μ) ↔
    (∀ i, MonotoneOn (meanShare μ q i) (Icc (lo i) (hi i))) ∧
      ∑ i, (∫ v, rent μ lo q i v ∂μ i - ⨅ v : Icc (lo i) (hi i), rent μ lo q i v) ≤
        ∫ w, gain q w ∂Measure.pi μ := by
  have hne (i : N) : Nonempty (Icc (lo i) (hi i)) := ⟨⟨lo i, le_rfl, h.le i⟩⟩
  have hsum : ∑ i, ∫ w, w i * q w i ∂Measure.pi μ = ∫ w, gain q w ∂Measure.pi μ :=
    (integral_finsetSum _ fun i _ => integrable_mul h hq hC i).symm
  constructor
  · rintro ⟨m, hfin, hic, hir, hbb⟩
    have hmono (i : N) : MonotoneOn (meanShare μ q i) (Icc (lo i) (hi i)) :=
      hic.monotoneOn_meanAmount i
    refine ⟨hmono, ?_⟩
    have hbb' : ∑ i, ∫ w, m w i ∂Measure.pi μ ≤ 0 := hbb
    have hone (i : N) : ∫ v, rent μ lo q i v ∂μ i - ⨅ v : Icc (lo i) (hi i), rent μ lo q i v ≤
        ∫ w, w i * q w i ∂Measure.pi μ + ∫ w, m w i ∂Measure.pi μ := by
      rw [← integral_payoff h hq hC hfin i]
      have h₁ : ∫ v, payoff ⟨q, m⟩ μ i v v ∂μ i =
          payoff ⟨q, m⟩ μ i (lo i) (lo i) + ∫ v, rent μ lo q i v ∂μ i := by
        have h₂ : ∀ᵐ v ∂μ i, payoff ⟨q, m⟩ μ i v v =
            payoff ⟨q, m⟩ μ i (lo i) (lo i) + rent μ lo q i v :=
          (h.ae_mem i).mono fun v hv => hic.payoff_eq_add_rent hv
        rw [integral_congr_ae h₂, integral_add (integrable_const _)
          (integrable_rent h (hmono i)).1, integral_const, probReal_univ, one_smul]
      have h₂ : -payoff ⟨q, m⟩ μ i (lo i) (lo i) ≤
          ⨅ v : Icc (lo i) (hi i), rent μ lo q i v := by
        refine le_ciInf fun v => ?_
        have h₃ := hir i v v.2
        rw [hic.payoff_eq_add_rent v.2] at h₃
        change 0 ≤ _ + rent μ lo q i v at h₃
        linarith
      linarith
    have h₁ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hone i
    rw [Finset.sum_add_distrib, hsum] at h₁
    linarith
  · rintro ⟨hmono, hle⟩
    let c (i : N) : ℝ := ⨅ v : Icc (lo i) (hi i), rent μ lo q i v
    let g (i : N) (v : ℝ) : ℝ := rent μ lo q i v - c i - v * meanShare μ q i v
    have hg (i : N) : Integrable (g i) (μ i) :=
      ((integrable_rent h (hmono i)).1.sub (integrable_const _)).sub
        (integral_mul_meanShare h hq hC i).1
    have hmoney (i : N) (z : ℝ) : meanMoney ⟨q, fun w i => g i (w i)⟩ μ i z = g i z := by
      simp [meanMoney]
    have hpay (i : N) (v z : ℝ) : payoff ⟨q, fun w i => g i (w i)⟩ μ i v z =
        v * meanShare μ q i z + g i z := by
      rw [payoff, hmoney]
      rfl
    refine ⟨fun w i => g i (w i), ⟨fun i => ?_, fun i z _ => ?_⟩, fun i v hv z hz => ?_,
      fun i v hv => ?_, ?_⟩
    · exact (measurePreserving_eval μ i).integrable_comp_of_integrable (hg i)
    · simp only [update_self]
      exact integrable_const _
    · rw [hpay, hpay]
      have h₁ := mul_meanShare_le_rent_sub (hmono i) hz hv
      simp only [g]
      linarith
    · rw [hpay]
      have h₁ : c i ≤ rent μ lo q i v := ciInf_le (integrable_rent h (hmono i)).2 ⟨v, hv⟩
      simp only [g]
      linarith
    · have hmap (i : N) : ∫ w : N → ℝ, g i (w i) ∂Measure.pi μ = ∫ v, g i v ∂μ i := by
        have h₇ : (Measure.pi μ).map (fun w : N → ℝ => w i) = μ i :=
          (measurePreserving_eval μ i).map_eq
        have h₈ := integral_map (μ := Measure.pi μ) (φ := fun w : N → ℝ => w i)
          (measurable_pi_apply i).aemeasurable (f := g i) (by
            rw [h₇]
            exact (hg i).aestronglyMeasurable)
        rw [← h₈, h₇]
      have hone (i : N) : ∫ w : N → ℝ, g i (w i) ∂Measure.pi μ =
          (∫ v, rent μ lo q i v ∂μ i - c i) - ∫ w, w i * q w i ∂Measure.pi μ := by
        have h₁ : Integrable (fun v => rent μ lo q i v - c i) (μ i) :=
          (integrable_rent h (hmono i)).1.sub (integrable_const _)
        obtain ⟨h₂, h₃⟩ := integral_mul_meanShare h hq hC i
        rw [hmap, ← h₃]
        simp only [g]
        rw [integral_sub h₁ h₂, integral_sub (integrable_rent h (hmono i)).1
          (integrable_const _), integral_const, probReal_univ, one_smul]
      change ∑ i, ∫ w : N → ℝ, g i (w i) ∂Measure.pi μ ≤ 0
      rw [Finset.sum_congr rfl fun i _ => hone i, Finset.sum_sub_distrib, hsum]
      linarith

end Bounded

end

end GameTheoryLib
