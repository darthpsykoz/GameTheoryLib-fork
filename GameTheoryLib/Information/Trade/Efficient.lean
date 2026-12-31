module

public import GameTheoryLib.Information.Trade.Defs

import GameTheoryLib.MathlibExtras.ProductMeasure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# When is efficient trade possible?

The amounts of the good must lie in a set `K`. A rule is efficient if the sum of the values is as
large as possible. We ask for payments such that nobody wants to lie, everybody wants to take part,
and no money comes from outside.

For the first condition alone, there is a simple answer. Pay each player what all others gain from
the trade, minus a constant. The constant can be as large as the gain of the type that expects the
least. This is the best that one can do, because all other payments give the same payoffs up to a
constant. So efficient trade is possible if and only if these constants pay for the rest
(`IsEfficientRule.exists_money_iff`).

The money can balance exactly for all values, not only on average
(`TradingMechanism.exists_sum_money_eq`).

## References

* `[ACD02]`, §2, Theorem 1
-/

namespace GameTheoryLib

@[expose] public section

open Function MeasureTheory Set TradingMechanism

variable {N : Type*} [Fintype N]

/-- What all players gain together. -/
def gain (q : (N → ℝ) → N → ℝ) (w : N → ℝ) : ℝ :=
  ∑ i, w i * q w i

/-- **Efficient rules.** The rule `q` chooses amounts from `K` with the largest possible gain, for
all values between `lo` and `hi`. -/
structure IsEfficientRule (K : Set (N → ℝ)) (lo hi : N → ℝ) (q : (N → ℝ) → N → ℝ) : Prop where
  /-- The rule is measurable. -/
  measurable : Measurable q
  /-- The amounts are bounded. -/
  exists_bound : ∃ C, ∀ w ∈ Icc lo hi, ∀ i, |q w i| ≤ C
  /-- The amounts are possible. -/
  mem : ∀ w ∈ Icc lo hi, q w ∈ K
  /-- No other amounts give a larger gain. -/
  le_gain : ∀ w ∈ Icc lo hi, ∀ a ∈ K, ∑ i, w i * a i ≤ gain q w

/-- All values lie between `lo` and `hi`. -/
structure AreValuesBetween (μ : N → Measure ℝ) (lo hi : N → ℝ) : Prop where
  /-- The lowest value is at most the highest value. -/
  le : lo ≤ hi
  /-- The values lie between these two, almost surely. -/
  ae_mem : ∀ i, ∀ᵐ v ∂μ i, v ∈ Icc (lo i) (hi i)

variable {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {lo hi : N → ℝ} {K : Set (N → ℝ)}
  {q : (N → ℝ) → N → ℝ}

/-- All values lie in the box, almost surely. -/
theorem AreValuesBetween.ae_pi (h : AreValuesBetween μ lo hi) :
    ∀ᵐ w ∂Measure.pi μ, w ∈ Icc lo hi := by
  have h₁ : ∀ᵐ w ∂Measure.pi μ, ∀ j, w j ∈ Icc (lo j) (hi j) :=
    ae_all_iff.2 fun j => (measurePreserving_eval μ j).quasiMeasurePreserving.ae (h.ae_mem j)
  filter_upwards [h₁] with w hw
  exact ⟨fun j => (hw j).1, fun j => (hw j).2⟩

/-- A bounded measurable function of the values has a finite mean. -/
theorem AreValuesBetween.integrable (h : AreValuesBetween μ lo hi) {f : (N → ℝ) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ w ∈ Icc lo hi, |f w| ≤ C) :
    Integrable f (Measure.pi μ) := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [h.ae_pi] with w hw
  exact hC w hw

omit [Fintype N] in
private theorem abs_le_add {w : N → ℝ} (hw : w ∈ Icc lo hi) (i : N) : |w i| ≤ |lo i| + |hi i| := by
  have h₂ := hw.1 i
  have h₃ := hw.2 i
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (lo i), abs_nonneg (hi i)]
  · linarith [le_abs_self (hi i), abs_nonneg (lo i)]

/-- The value of each player has a finite mean. -/
theorem AreValuesBetween.integrable_eval (h : AreValuesBetween μ lo hi) (i : N) :
    Integrable (fun w => w i) (Measure.pi μ) :=
  h.integrable (measurable_pi_apply i) fun _ hw => abs_le_add hw i

/-- The gain is measurable. -/
theorem IsEfficientRule.measurable_gain (hq : IsEfficientRule K lo hi q) : Measurable (gain q) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hq.measurable)

/-- The value of one player times the own amount is bounded. -/
private theorem IsEfficientRule.exists_bound_mul (hq : IsEfficientRule K lo hi q) :
    ∃ C, ∀ w ∈ Icc lo hi, ∀ i, |w i * q w i| ≤ C := by
  obtain ⟨C, hC⟩ := hq.exists_bound
  refine ⟨(∑ i, (|lo i| + |hi i|)) * C, fun w hw i => ?_⟩
  rw [abs_mul]
  have h₁ : |w i| ≤ ∑ i, (|lo i| + |hi i|) :=
    (abs_le_add hw i).trans (Finset.single_le_sum
      (f := fun i => |lo i| + |hi i|) (fun j _ => by positivity) (Finset.mem_univ i))
  exact mul_le_mul h₁ (hC w hw i) (abs_nonneg _) ((abs_nonneg _).trans h₁)

/-- The gain is bounded. -/
theorem IsEfficientRule.exists_bound_gain (hq : IsEfficientRule K lo hi q) :
    ∃ C, ∀ w ∈ Icc lo hi, |gain q w| ≤ C := by
  obtain ⟨C, hC⟩ := hq.exists_bound_mul
  refine ⟨∑ _i : N, C, fun w hw => (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  exact Finset.sum_le_sum fun i _ => hC w hw i

variable [DecidableEq N]

omit [Fintype N] in
private theorem update_mem {w : N → ℝ} (hw : w ∈ Icc lo hi) {i : N} {z : ℝ}
    (hz : z ∈ Icc (lo i) (hi i)) : update w i z ∈ Icc lo hi := by
  constructor <;> intro j <;> rcases eq_or_ne j i with rfl | hj
  · simpa using hz.1
  · simpa [hj] using hw.1 j
  · simpa using hz.2
  · simpa [hj] using hw.2 j

omit [Fintype N] in
private theorem measurable_update_const (i : N) (z : ℝ) :
    Measurable fun w : N → ℝ => update w i z :=
  measurable_update'.comp (measurable_id.prodMk measurable_const)

/-- A bounded measurable function also has a finite mean if one player knows the own value. -/
theorem AreValuesBetween.integrable_update (h : AreValuesBetween μ lo hi) {f : (N → ℝ) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ w ∈ Icc lo hi, |f w| ≤ C) {i : N} {z : ℝ}
    (hz : z ∈ Icc (lo i) (hi i)) : Integrable (fun w => f (update w i z)) (Measure.pi μ) :=
  h.integrable (hf.comp (measurable_update_const i z)) fun _ hw => hC _ (update_mem hw hz)

/-- What all players gain together on average, if player `i` has the value `v`. -/
noncomputable def meanGain (μ : N → Measure ℝ) (q : (N → ℝ) → N → ℝ) (i : N) (v : ℝ) : ℝ :=
  ∫ w, gain q (update w i v) ∂Measure.pi μ

/-- **The payments of Groves.** Each player gets what the others gain, minus a constant.

Reference: Ausubel, Cramton & Deneckere (2002), §2. -/
def groves (q : (N → ℝ) → N → ℝ) (c : N → ℝ) : TradingMechanism N where
  amount := q
  money w i := gain q w - w i * q w i - c i

namespace IsEfficientRule

/-- If a player has the value `v` and reports `z`, then the player and the others together gain at
most as much as for the report `v`. This is true for all values of the others. -/
theorem mul_add_money_le (hq : IsEfficientRule K lo hi q) (c : N → ℝ) {w : N → ℝ}
    (hw : w ∈ Icc lo hi) {i : N} {v z : ℝ} (hv : v ∈ Icc (lo i) (hi i))
    (hz : z ∈ Icc (lo i) (hi i)) :
    v * (groves q c).amount (update w i z) i + (groves q c).money (update w i z) i ≤
      gain q (update w i v) - c i := by
  have h₁ := hq.le_gain _ (update_mem hw hv) _ (hq.mem _ (update_mem hw hz))
  have h₂ : ∑ j, update w i v j * q (update w i z) j =
      v * q (update w i z) i + (gain q (update w i z) - z * q (update w i z) i) := by
    rw [gain, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, update_self,
      add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [groves, update_self]
  linarith

variable (h : AreValuesBetween μ lo hi) (hq : IsEfficientRule K lo hi q)
include h hq

private theorem integrable_amount {i : N} {z : ℝ} (hz : z ∈ Icc (lo i) (hi i)) :
    Integrable (fun w => q (update w i z) i) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := hq.exists_bound
  exact h.integrable_update (f := fun w => q w i) ((measurable_pi_apply i).comp hq.measurable)
    (fun w hw => hC w hw i) hz

/-- The gain has a finite mean if one player knows the own value. -/
theorem integrable_gain_update {i : N} {v : ℝ} (hv : v ∈ Icc (lo i) (hi i)) :
    Integrable (fun w => gain q (update w i v)) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := hq.exists_bound_gain
  exact h.integrable_update hq.measurable_gain hC hv

omit [DecidableEq N] in
/-- The gain has a finite mean. -/
theorem integrable_gain : Integrable (gain q) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := hq.exists_bound_gain
  exact h.integrable hq.measurable_gain hC

omit [DecidableEq N] in
private theorem integrable_mul (i : N) :
    Integrable (fun w => w i * q w i) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := hq.exists_bound_mul
  exact h.integrable ((measurable_pi_apply i).mul ((measurable_pi_apply i).comp hq.measurable))
    fun w hw => hC w hw i

/-- The payments of Groves have a finite mean. -/
theorem hasFiniteMoney_groves (c : N → ℝ) : (groves q c).HasFiniteMoney μ lo hi where
  integrable i := ((hq.integrable_gain h).sub (hq.integrable_mul h i)).sub (integrable_const _)
  integrable_update i z hz := by
    simp only [groves, update_self]
    exact ((hq.integrable_gain_update h hz).sub
      ((hq.integrable_amount h hz).const_mul z)).sub (integrable_const _)

private theorem payoff_groves (c : N → ℝ) {i : N} {v z : ℝ} (hz : z ∈ Icc (lo i) (hi i)) :
    (groves q c).payoff μ i v z = ∫ w, (v * (groves q c).amount (update w i z) i +
      (groves q c).money (update w i z) i) ∂Measure.pi μ := by
  have h₁ := integral_add ((hq.integrable_amount h hz).const_mul v)
    ((hq.hasFiniteMoney_groves h c).integrable_update i z hz)
  rw [integral_const_mul] at h₁
  exact h₁.symm

/-- With the payments of Groves, each player gets the whole gain, minus the constant. -/
theorem payoff_groves_self (c : N → ℝ) {i : N} {v : ℝ} (hv : v ∈ Icc (lo i) (hi i)) :
    (groves q c).payoff μ i v v = meanGain μ q i v - c i := by
  rw [hq.payoff_groves h c hv, meanGain]
  have h₁ (w : N → ℝ) : v * (groves q c).amount (update w i v) i +
      (groves q c).money (update w i v) i = gain q (update w i v) - c i := by
    simp only [groves, update_self]
    ring
  simp only [h₁]
  rw [integral_sub (hq.integrable_gain_update h hv) (integrable_const _), integral_const,
    probReal_univ, one_smul]

/-- With the payments of Groves, nobody wants to lie.

Reference: Ausubel, Cramton & Deneckere (2002), §2. -/
theorem isIncentiveCompatible_groves (c : N → ℝ) :
    (groves q c).IsIncentiveCompatible μ lo hi := by
  intro i v hv z hz
  rw [hq.payoff_groves_self h c hv, hq.payoff_groves h c hz, meanGain]
  have h₁ : ∫ w, gain q (update w i v) ∂Measure.pi μ - c i =
      ∫ w, (gain q (update w i v) - c i) ∂Measure.pi μ := by
    rw [integral_sub (hq.integrable_gain_update h hv) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [h₁]
  refine integral_mono_ae (((hq.integrable_amount h hz).const_mul v).add
    ((hq.hasFiniteMoney_groves h c).integrable_update i z hz))
    ((hq.integrable_gain_update h hv).sub (integrable_const _)) ?_
  filter_upwards [h.ae_pi] with w hw
  exact hq.mul_add_money_le c hw hv hz

/-- The smallest mean gain of a type is a lower bound. -/
theorem bddBelow_meanGain (i : N) :
    BddBelow (range fun v : Icc (lo i) (hi i) => meanGain μ q i v) := by
  obtain ⟨C, hC⟩ := hq.exists_bound_gain
  refine ⟨-C, ?_⟩
  rintro _ ⟨v, rfl⟩
  have h₁ : ∫ _w, (-C) ∂Measure.pi μ ≤ meanGain μ q i v := by
    refine integral_mono_ae (integrable_const _) (hq.integrable_gain_update h v.2) ?_
    filter_upwards [h.ae_pi] with w hw
    exact (abs_le.1 (hC _ (update_mem hw v.2))).1
  simpa using h₁

private theorem integral_meanGain (i : N) :
    Integrable (meanGain μ q i) (μ i) ∧
      ∫ v, meanGain μ q i v ∂μ i = ∫ w, gain q w ∂Measure.pi μ := by
  have h₁ : Integrable (gain q) (Measure.pi (update μ i (μ i))) := by
    rw [update_eq_self]
    exact hq.integrable_gain h
  refine ⟨MathlibExtras.integrable_integral_update h₁, ?_⟩
  have h₂ := MathlibExtras.integral_pi_update h₁
  rw [update_eq_self] at h₂
  exact h₂.symm

/-- **When is efficient trade possible?** There are payments such that nobody wants to lie,
everybody wants to take part, and no money comes from outside, if and only if the smallest mean
gains of all players together pay for `n - 1` times the mean gain.

Reference: Ausubel, Cramton & Deneckere (2002), Theorem 1, which is due to Williams (1999). -/
theorem exists_money_iff :
    (∃ m, HasFiniteMoney ⟨q, m⟩ μ lo hi ∧ IsIncentiveCompatible ⟨q, m⟩ μ lo hi ∧
      IsIndividuallyRational ⟨q, m⟩ μ lo hi ∧ IsBudgetBalanced ⟨q, m⟩ μ) ↔
    (Fintype.card N - 1) * ∫ w, gain q w ∂Measure.pi μ ≤
      ∑ i, ⨅ v : Icc (lo i) (hi i), meanGain μ q i v := by
  have hne (i : N) : Nonempty (Icc (lo i) (hi i)) := ⟨⟨lo i, le_rfl, h.le i⟩⟩
  constructor
  · rintro ⟨m, hfin, hic, hir, hbb⟩
    choose c hc using fun i =>
      hic.exists_payoff_eq_add (hq.isIncentiveCompatible_groves h 0) rfl i
    have hc₀ (i : N) : -c i ≤ ⨅ v : Icc (lo i) (hi i), meanGain μ q i v := by
      refine le_ciInf fun v => ?_
      have h₁ := hir i v v.2
      rw [hc i v v.2, hq.payoff_groves_self h 0 v.2] at h₁
      simp only [Pi.zero_apply] at h₁
      linarith
    have hmean (i : N) : ∫ w, w i * q w i ∂Measure.pi μ + ∫ w, m w i ∂Measure.pi μ =
        ∫ w, gain q w ∂Measure.pi μ + c i := by
      have h₁ : Integrable (fun w => w i * q w i + m w i)
          (Measure.pi (update μ i (μ i))) := by
        rw [update_eq_self]
        exact (hq.integrable_mul h i).add (hfin.integrable i)
      have h₂ := MathlibExtras.integral_pi_update h₁
      rw [update_eq_self, integral_add (hq.integrable_mul h i) (hfin.integrable i)] at h₂
      rw [h₂, ← (hq.integral_meanGain h i).2]
      have h₃ : ∀ᵐ v ∂μ i, ∫ w, (update w i v i * q (update w i v) i + m (update w i v) i)
          ∂Measure.pi μ = meanGain μ q i v + c i := by
        filter_upwards [h.ae_mem i] with v hv
        have h₄ := hc i v hv
        rw [hq.payoff_groves_self h 0 hv, Pi.zero_apply, sub_zero] at h₄
        rw [← h₄]
        simp only [update_self]
        rw [integral_add ((hq.integrable_amount h hv).const_mul v)
          (hfin.integrable_update i v hv), integral_const_mul]
        rfl
      rw [integral_congr_ae h₃, integral_add (hq.integral_meanGain h i).1 (integrable_const _),
        integral_const, probReal_univ, one_smul]
    have hsum : ∑ i, ∫ w, w i * q w i ∂Measure.pi μ = ∫ w, gain q w ∂Measure.pi μ :=
      (integral_finsetSum _ fun i _ => hq.integrable_mul h i).symm
    have htotal := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hmean i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at htotal
    have hbb' : ∑ i, ∫ w, m w i ∂Measure.pi μ ≤ 0 := hbb
    have hlast := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hc₀ i
    rw [Finset.sum_neg_distrib] at hlast
    linarith
  · intro hle
    refine ⟨(groves q fun i => ⨅ v : Icc (lo i) (hi i), meanGain μ q i v).money,
      hq.hasFiniteMoney_groves h _, hq.isIncentiveCompatible_groves h _, fun i v hv => ?_, ?_⟩
    · refine le_of_le_of_eq ?_ (hq.payoff_groves_self h _ hv).symm
      exact sub_nonneg.2 (ciInf_le (hq.bddBelow_meanGain h i) ⟨v, hv⟩)
    · have h₁ (i : N) : ∫ w, (groves q fun i => ⨅ v : Icc (lo i) (hi i), meanGain μ q i v).money
          w i ∂Measure.pi μ = ∫ w, gain q w ∂Measure.pi μ - ∫ w, w i * q w i ∂Measure.pi μ -
            ⨅ v : Icc (lo i) (hi i), meanGain μ q i v := by
        have h₂ : Integrable (fun w => gain q w - w i * q w i) (Measure.pi μ) :=
          (hq.integrable_gain h).sub (hq.integrable_mul h i)
        simp only [groves]
        rw [integral_sub h₂ (integrable_const _), integral_sub (hq.integrable_gain h)
          (hq.integrable_mul h i), integral_const, probReal_univ, one_smul]
      have hsum : ∑ i, ∫ w, w i * q w i ∂Measure.pi μ = ∫ w, gain q w ∂Measure.pi μ :=
        (integral_finsetSum _ fun i _ => hq.integrable_mul h i).symm
      change ∑ i, _ ≤ _
      rw [Finset.sum_congr rfl fun i _ => h₁ i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith

end IsEfficientRule

/-- **Efficient trade is possible.** There is an efficient rule with payments such that nobody wants
to lie, everybody wants to take part, and no money comes from outside. -/
def IsEfficientTradePossible (K : Set (N → ℝ)) (μ : N → Measure ℝ) (lo hi : N → ℝ) : Prop :=
  ∃ M : TradingMechanism N, IsEfficientRule K lo hi M.amount ∧ M.HasFiniteMoney μ lo hi ∧
    M.IsIncentiveCompatible μ lo hi ∧ M.IsIndividuallyRational μ lo hi ∧ M.IsBudgetBalanced μ

omit [DecidableEq N] in
/-- All efficient rules have the same gain. -/
theorem IsEfficientRule.gain_eq {q' : (N → ℝ) → N → ℝ} (hq : IsEfficientRule K lo hi q)
    (hq' : IsEfficientRule K lo hi q') {w : N → ℝ} (hw : w ∈ Icc lo hi) : gain q w = gain q' w :=
  le_antisymm (hq'.le_gain w hw _ (hq.mem w hw)) (hq.le_gain w hw _ (hq'.mem w hw))

/-- The condition can be checked for any efficient rule.

Reference: Ausubel, Cramton & Deneckere (2002), Theorem 1. -/
theorem IsEfficientRule.isEfficientTradePossible_iff (h : AreValuesBetween μ lo hi)
    (hq : IsEfficientRule K lo hi q) : IsEfficientTradePossible K μ lo hi ↔
      (Fintype.card N - 1) * ∫ w, gain q w ∂Measure.pi μ ≤
        ∑ i, ⨅ v : Icc (lo i) (hi i), meanGain μ q i v := by
  constructor
  · rintro ⟨⟨q', m⟩, hq', hm⟩
    have h₁ := (hq'.exists_money_iff h).1 ⟨m, hm⟩
    have h₂ : ∫ w, gain q' w ∂Measure.pi μ = ∫ w, gain q w ∂Measure.pi μ :=
      integral_congr_ae (h.ae_pi.mono fun w hw => hq'.gain_eq hq hw)
    have h₃ (i : N) (v : Icc (lo i) (hi i)) : meanGain μ q' i v = meanGain μ q i v :=
      integral_congr_ae (h.ae_pi.mono fun w hw => hq'.gain_eq hq (update_mem hw v.2))
    simpa only [h₂, h₃] using h₁
  · intro hle
    obtain ⟨m, hm⟩ := (hq.exists_money_iff h).2 hle
    exact ⟨⟨q, m⟩, hq, hm⟩

/-- **The money can balance for all values.** For each mechanism, there are other payments with the
same mean for each player who knows the own value. The sum of the new payments is the same for all
values.

Reference: Ausubel, Cramton & Deneckere (2002), footnote 3, without a proof. -/
theorem TradingMechanism.exists_sum_money_eq [Nontrivial N] {M : TradingMechanism N}
    (hM : M.HasFiniteMoney μ lo hi) :
    ∃ m, HasFiniteMoney ⟨M.amount, m⟩ μ lo hi ∧
      (∀ i z, meanMoney ⟨M.amount, m⟩ μ i z = M.meanMoney μ i z) ∧
      ∀ w, ∑ i, m w i = ∑ i, ∫ w', M.money w' i ∂Measure.pi μ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm N, ∀ i, σ i ≠ i := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Fintype.one_lt_card (α := N))
    have e : N ≃ Fin (n + 2) := Fintype.equivFinOfCardEq (by omega)
    refine ⟨(e.trans (finRotate (n + 2))).trans e.symm, fun i hi => ?_⟩
    have h₁ : e i ∈ (finRotate (n + 2)).support := by
      rw [support_finRotate]
      exact Finset.mem_univ _
    exact Equiv.Perm.mem_support.1 h₁ (e.symm_apply_eq.1 hi)
  have h₁ (i : N) : Integrable (fun w => M.money w i) (Measure.pi (update μ i (μ i))) := by
    rw [update_eq_self]
    exact hM.integrable i
  have h₂ (i : N) : Integrable (M.meanMoney μ i) (μ i) :=
    MathlibExtras.integrable_integral_update (h₁ i)
  have h₃ (i : N) : ∫ v, M.meanMoney μ i v ∂μ i = ∫ w, M.money w i ∂Measure.pi μ := by
    have := MathlibExtras.integral_pi_update (h₁ i)
    rw [update_eq_self] at this
    exact this.symm
  have h₄ (i : N) : Integrable (fun w : N → ℝ => M.meanMoney μ i (w i)) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable (h₂ i)
  have h₅ (i : N) : ∫ w : N → ℝ, M.meanMoney μ i (w i) ∂Measure.pi μ =
      ∫ w, M.money w i ∂Measure.pi μ := by
    have h₇ : (Measure.pi μ).map (fun w : N → ℝ => w i) = μ i :=
      (measurePreserving_eval μ i).map_eq
    have h₈ := integral_map (μ := Measure.pi μ) (φ := fun w : N → ℝ => w i)
      (measurable_pi_apply i).aemeasurable (f := M.meanMoney μ i) (by
        rw [h₇]
        exact (h₂ i).aestronglyMeasurable)
    rw [← h₃ i, ← h₈, h₇]
  have h₆ (i : N) (z : ℝ) : (fun w : N → ℝ => M.meanMoney μ i (update w i z i) -
      M.meanMoney μ (σ i) (update w i z (σ i)) + ∫ w', M.money w' (σ i) ∂Measure.pi μ) =
      fun w => M.meanMoney μ i z - M.meanMoney μ (σ i) (w (σ i)) +
        ∫ w', M.money w' (σ i) ∂Measure.pi μ := by
    funext w
    rw [update_self, update_of_ne (hσ i)]
  refine ⟨fun w i => M.meanMoney μ i (w i) - M.meanMoney μ (σ i) (w (σ i)) +
    ∫ w', M.money w' (σ i) ∂Measure.pi μ, ⟨fun i => ?_, fun i z _ => ?_⟩, fun i z => ?_,
      fun w => ?_⟩
  · exact ((h₄ i).sub (h₄ (σ i))).add (integrable_const _)
  · rw [h₆]
    exact ((integrable_const _).sub (h₄ (σ i))).add (integrable_const _)
  · change ∫ w, _ ∂_ = _
    have h₇ : Integrable (fun w : N → ℝ => M.meanMoney μ i z - M.meanMoney μ (σ i) (w (σ i)))
        (Measure.pi μ) := (integrable_const _).sub (h₄ (σ i))
    rw [h₆, integral_add h₇ (integrable_const _),
      integral_sub (integrable_const _) (h₄ (σ i)), h₅, integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
    ring
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp σ fun i => M.meanMoney μ i (w i), sub_self, zero_add,
      Equiv.sum_comp σ fun i => ∫ w', M.money w' i ∂Measure.pi μ]

end

end GameTheoryLib
