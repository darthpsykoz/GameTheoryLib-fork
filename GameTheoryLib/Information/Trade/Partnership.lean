module

public import GameTheoryLib.Information.Auctions.Rivals
public import GameTheoryLib.Information.Trade.Efficient
public import Mathlib.Analysis.Convex.Basic

import GameTheoryLib.Information.Auctions.Winning
import GameTheoryLib.MathlibExtras.ProductMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Partners who split up

Several partners own shares of one good. They want to give the whole good to the partner with the
highest value. All partners only know their own values. Is this possible such that everybody wants
to take part and no money comes from outside?

The answer depends on the shares. Let `Y i` be the highest value of the partners other than `i`. For
each partner, find the smallest mean of `max v (Y i) - r i * v`. These numbers together must be at
least `n - 1` times the mean of the highest value (`isEfficientTradePossible_partners_iff`).

- If all partners have equal shares and equal laws, then it is always possible.
- If one partner owns everything, then it is not possible.
- The shares for which it is possible form a convex set.

## References

* `[ACD02]`, §2, Theorem 3 and Corollary 2
-/

namespace GameTheoryLib

@[expose] public section

open Function MeasureTheory Set

variable {N : Type*} [Fintype N]

/-- The changes of the shares `r`. In the end, the partners again own the whole good. -/
def shareChanges (r : N → ℝ) : Set (N → ℝ) :=
  {a | ∃ x : N → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ a = x - r}

/-- The partner with the highest value gets all other shares. If there are several, then the first
one in a fixed order gets them. -/
noncomputable def highestGetsAll (r : N → ℝ) (w : N → ℝ) (i : N) : ℝ :=
  open Classical in
  (if ∀ j, w j < w i ∨ w j = w i ∧ Fintype.equivFin N i ≤ Fintype.equivFin N j then 1 else 0) - r i

/-- One partner gets the good, and this partner has the highest value. -/
private theorem exists_highestGetsAll [Nonempty N] [DecidableEq N] (r w : N → ℝ) :
    ∃ k, w k = ⨆ j, w j ∧ ∀ i, highestGetsAll r w i = (if i = k then 1 else 0) - r i := by
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := w)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => w i = ⨆ j, w j)
    (Fintype.equivFin N) ⟨k₀, by simpa using hk₀⟩
  rw [Finset.mem_filter] at hk
  have hle (j : N) : w j ≤ w k := hk.2 ▸ le_ciSup (finite_range w).bddAbove j
  refine ⟨k, hk.2, fun i => ?_⟩
  unfold highestGetsAll
  congr 1
  refine ite_congr (propext ⟨fun h => ?_, ?_⟩) (fun _ => rfl) fun _ => rfl
  · have h₁ : w i = w k := (hle i).antisymm ((h k).elim le_of_lt fun h => h.1.le)
    have h₂ := (h k).resolve_left h₁.symm.not_lt
    have h₃ := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h₁.trans hk.2⟩)
    exact (Fintype.equivFin N).injective (h₂.2.antisymm h₃)
  · rintro rfl j
    refine (hle j).lt_or_eq.imp_right fun h => ⟨h, ?_⟩
    exact hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h.trans hk.2⟩)

/-- The partners together gain the highest value, minus the value of the old shares. -/
theorem gain_highestGetsAll [Nonempty N] (r w : N → ℝ) :
    gain (highestGetsAll r) w = (⨆ j, w j) - ∑ j, r j * w j := by
  classical
  obtain ⟨k, hk, hq⟩ := exists_highestGetsAll r w
  simp only [gain, hq, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hk]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- This rule is efficient. -/
theorem isEfficientRule_highestGetsAll [Nonempty N] (r lo hi : N → ℝ) :
    IsEfficientRule (shareChanges r) lo hi (highestGetsAll r) where
  measurable := by
    classical
    refine measurable_pi_iff.2 fun i => Measurable.sub_const (Measurable.ite ?_ measurable_const
      measurable_const) _
    simp only [ofPred_forall]
    refine .iInter fun j => ?_
    exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
      ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
        (.const _))
  exists_bound := by
    classical
    refine ⟨1 + ∑ i, |r i|, fun w _ i => ?_⟩
    obtain ⟨k, -, hq⟩ := exists_highestGetsAll r w
    rw [hq]
    refine (abs_sub _ _).trans (add_le_add ?_
      (Finset.single_le_sum (f := fun i => |r i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
    split_ifs <;> simp
  mem w _ := by
    classical
    obtain ⟨k, -, hq⟩ := exists_highestGetsAll r w
    refine ⟨fun i => if i = k then 1 else 0, fun i => ?_, by simp, funext hq⟩
    beta_reduce
    split_ifs
    exacts [zero_le_one, le_rfl]
  le_gain w _ a ha := by
    obtain ⟨x, hx₀, hx₁, rfl⟩ := ha
    rw [gain_highestGetsAll]
    have h₁ : ∑ i, w i * x i ≤ ⨆ j, w j := by
      calc ∑ i, w i * x i ≤ ∑ i, (⨆ j, w j) * x i := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (le_ciSup (finite_range w).bddAbove i) (hx₀ i)
        _ = _ := by rw [← Finset.mul_sum, hx₁, mul_one]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    refine sub_le_sub h₁ (Finset.sum_le_sum fun j _ => (mul_comm _ _).le)

variable [Nontrivial N] {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {lo hi : N → ℝ}
  {r : N → ℝ}

omit [Fintype N] in
/-- The highest value is the own value or the highest value of the others. -/
theorem ciSup_update_eq_max [Finite N] [DecidableEq N] (w : N → ℝ) (i : N) (v : ℝ) :
    ⨆ j, update w i v j = max v (rivalMax i w) := by
  refine le_antisymm (ciSup_le fun j => ?_) (max_le ?_ ?_)
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact le_max_left _ _
    · rw [update_of_ne hj]
      exact (le_rivalMax hj).trans (le_max_right _ _)
  · exact (update_self i v w).symm.trans_le (le_ciSup (finite_range (update w i v)).bddAbove i)
  · obtain ⟨j, hj, he⟩ := exists_rivalMax_eq i w
    rw [← he]
    exact (update_of_ne hj v w).symm.trans_le (le_ciSup (finite_range (update w i v)).bddAbove j)

/-- The mean of the highest value, if partner `i` has the value `v`. -/
noncomputable def meanHighest (μ : N → Measure ℝ) (i : N) (v : ℝ) : ℝ :=
  ∫ w, max v (rivalMax i w) ∂Measure.pi μ

omit [Nontrivial N] in
private theorem integrable_sum (h : AreValuesBetween μ lo hi) (r : N → ℝ) (s : Finset N) :
    Integrable (fun w => ∑ j ∈ s, r j * w j) (Measure.pi μ) :=
  integrable_finsetSum _ fun j _ => (h.integrable_eval j).const_mul (r j)

private theorem integrable_rivalMax (h : AreValuesBetween μ lo hi) (i : N) :
    Integrable (rivalMax i) (Measure.pi μ) := by
  refine h.integrable (measurable_rivalMax i) (C := ∑ j, (|lo j| + |hi j|)) fun w hw => ?_
  obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
  rw [← he]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => |lo i| + |hi i|)
    (fun j _ => by positivity) (Finset.mem_univ j))
  have h₂ := hw.1 j
  have h₃ := hw.2 j
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (lo j), abs_nonneg (hi j)]
  · linarith [le_abs_self (hi j), abs_nonneg (lo j)]

private theorem integrable_max (h : AreValuesBetween μ lo hi) (i : N) (v : ℝ) :
    Integrable (fun w => max v (rivalMax i w)) (Measure.pi μ) :=
  (integrable_const v).sup (integrable_rivalMax h i)

private theorem integrable_ciSup (h : AreValuesBetween μ lo hi) :
    Integrable (fun w : N → ℝ => ⨆ j, w j) (Measure.pi μ) := by
  have i : N := Classical.arbitrary N
  refine ((h.integrable_eval i).sup (integrable_rivalMax h i)).congr (ae_of_all _ fun w => ?_)
  classical
  have h₁ := ciSup_update_eq_max w i (w i)
  rw [update_eq_self] at h₁
  exact h₁.symm

/-- The smallest mean for all types is a lower bound. -/
private theorem bddBelow (h : AreValuesBetween μ lo hi) (r : N → ℝ) (i : N) :
    BddBelow (range fun v : Icc (lo i) (hi i) => meanHighest μ i v - r i * v) := by
  refine ⟨lo i - |r i| * (|lo i| + |hi i|), ?_⟩
  rintro _ ⟨v, rfl⟩
  have h₁ : (v : ℝ) ≤ meanHighest μ i v := by
    have h₂ := integral_mono (integrable_const (v : ℝ)) (integrable_max h i v)
      fun w => le_max_left _ _
    rwa [integral_const, probReal_univ, one_smul] at h₂
  have h₂ : r i * v ≤ |r i| * (|lo i| + |hi i|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · linarith [neg_abs_le (lo i), abs_nonneg (hi i), v.2.1]
    · linarith [le_abs_self (hi i), abs_nonneg (lo i), v.2.2]
  have h₃ := v.2.1
  change _ ≤ meanHighest μ i v - r i * v
  linarith

/-- To find the mean of the highest value, first fix the value of one partner. -/
theorem integral_ciSup_eq (h : AreValuesBetween μ lo hi) (i : N) :
    ∫ w, ⨆ j, w j ∂Measure.pi μ = ∫ v, meanHighest μ i v ∂μ i := by
  classical
  have h₁ : Integrable (fun w : N → ℝ => ⨆ j, w j) (Measure.pi (update μ i (μ i))) := by
    rw [update_eq_self]
    exact integrable_ciSup h
  have h₂ := MathlibExtras.integral_pi_update h₁
  rw [update_eq_self] at h₂
  rw [h₂]
  simp only [ciSup_update_eq_max, meanHighest]

omit [Nontrivial N] in
/-- If all values have the same law, then the mean of the highest value depends only on the law of
the highest value of the others. -/
theorem meanHighest_const (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : N) (v : ℝ) :
    meanHighest (fun _ : N => ν) i v = ∫ y, max v y ∂rivalLaw (fun _ : N => ν) i :=
  (integral_map (measurable_rivalMax i).aemeasurable
    (measurable_const.max measurable_id).aestronglyMeasurable).symm

/-- If all values have the same law, then this mean is the same for all partners. -/
theorem meanHighest_const_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (i j : N) (v : ℝ) :
    meanHighest (fun _ : N => ν) i v = meanHighest (fun _ => ν) j v := by
  rw [meanHighest_const, meanHighest_const, SealedBidAuction.rivalLaw_const_eq ν i j]

/-- **When can partners split up?** The partner with the highest value can get the whole good if and
only if the shares satisfy this inequality.

Reference: Ausubel, Cramton & Deneckere (2002), Theorem 3, which is due to Cramton, Gibbons and
Klemperer (1987). There, all values have the same law with a positive density, and the condition
uses the types for which the minimum is reached. -/
theorem isEfficientTradePossible_partners_iff [DecidableEq N] (h : AreValuesBetween μ lo hi) :
    IsEfficientTradePossible (shareChanges r) μ lo hi ↔
      (Fintype.card N - 1) * ∫ w, ⨆ j, w j ∂Measure.pi μ ≤
        ∑ i, ⨅ v : Icc (lo i) (hi i), (meanHighest μ i v - r i * v) := by
  have hne (i : N) : Nonempty (Icc (lo i) (hi i)) := ⟨⟨lo i, le_rfl, h.le i⟩⟩
  rw [(isEfficientRule_highestGetsAll r lo hi).isEfficientTradePossible_iff h]
  have hgain : ∫ w, gain (highestGetsAll r) w ∂Measure.pi μ =
      ∫ w, ⨆ j, w j ∂Measure.pi μ - ∑ j, r j * ∫ w, w j ∂Measure.pi μ := by
    simp only [gain_highestGetsAll]
    rw [integral_sub (integrable_ciSup h) (integrable_sum h r _),
      integral_finsetSum _ fun j _ => (h.integrable_eval j).const_mul (r j)]
    simp only [integral_const_mul]
  have hmean (i : N) (v : ℝ) : meanGain μ (highestGetsAll r) i v =
      meanHighest μ i v - r i * v + (r i * ∫ w, w i ∂Measure.pi μ -
        ∑ j, r j * ∫ w, w j ∂Measure.pi μ) := by
    have h₁ (w : N → ℝ) : gain (highestGetsAll r) (update w i v) =
        max v (rivalMax i w) - (r i * v + ∑ j ∈ Finset.univ.erase i, r j * w j) := by
      rw [gain_highestGetsAll, ciSup_update_eq_max,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
      congr 2
      exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    have h₂ : Integrable (fun w => r i * v + ∑ j ∈ Finset.univ.erase i, r j * w j)
        (Measure.pi μ) := (integrable_const _).add (integrable_sum h r _)
    simp only [meanGain, h₁]
    rw [integral_sub (integrable_max h i v) h₂, integral_add (integrable_const _)
      (integrable_sum h r _), integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun j _ => (h.integrable_eval j).const_mul (r j),
      ← Finset.add_sum_erase _ (fun j => r j * ∫ w, w j ∂Measure.pi μ) (Finset.mem_univ i)]
    simp only [integral_const_mul, meanHighest]
    ring
  have hinf (i : N) : ⨅ v : Icc (lo i) (hi i), meanGain μ (highestGetsAll r) i v =
      (⨅ v : Icc (lo i) (hi i), (meanHighest μ i v - r i * v)) +
        (r i * ∫ w, w i ∂Measure.pi μ - ∑ j, r j * ∫ w, w j ∂Measure.pi μ) := by
    simp only [hmean]
    exact ((OrderIso.addRight _).map_ciInf (bddBelow h r i)).symm
  rw [hgain, Finset.sum_congr rfl fun i _ => hinf i, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  constructor <;> intro hle <;> linarith

/-- The shares for which the partners can split up form a convex set.

Reference: Ausubel, Cramton & Deneckere (2002), after Theorem 3. -/
theorem convex_setOf_isEfficientTradePossible [DecidableEq N] (h : AreValuesBetween μ lo hi) :
    Convex ℝ {r | IsEfficientTradePossible (shareChanges r) μ lo hi} := by
  have hne (i : N) : Nonempty (Icc (lo i) (hi i)) := ⟨⟨lo i, le_rfl, h.le i⟩⟩
  intro r hr s hs a b ha hb hab
  have hr' := (isEfficientTradePossible_partners_iff h).1 hr
  have hs' := (isEfficientTradePossible_partners_iff h).1 hs
  refine (isEfficientTradePossible_partners_iff h).2 ?_
  have h₁ (i : N) : a * (⨅ v : Icc (lo i) (hi i), (meanHighest μ i v - r i * v)) +
      b * (⨅ v : Icc (lo i) (hi i), (meanHighest μ i v - s i * v)) ≤
        ⨅ v : Icc (lo i) (hi i), (meanHighest μ i v - (a • r + b • s) i * v) := by
    refine le_ciInf fun v => ?_
    have h₂ := mul_le_mul_of_nonneg_left (ciInf_le (bddBelow h r i) v) ha
    have h₃ := mul_le_mul_of_nonneg_left (ciInf_le (bddBelow h s i) v) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h₂ + h₃ + meanHighest μ i v * hab
  have h₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₁ i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h₂
  linear_combination h₂ + mul_le_mul_of_nonneg_left hr' ha + mul_le_mul_of_nonneg_left hs' hb -
    ((Fintype.card N : ℝ) - 1) * (∫ w, ⨆ j, w j ∂Measure.pi μ) * hab

/-- **Only the sizes of the shares matter.** If all values have the same law, then the partners can
exchange their shares.

Reference: Ausubel, Cramton & Deneckere (2002), after Theorem 3. -/
theorem isEfficientTradePossible_comp_perm [DecidableEq N] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {a b : ℝ}
    (h : AreValuesBetween (fun _ : N => ν) (fun _ => a) fun _ => b) (σ : Equiv.Perm N) :
    IsEfficientTradePossible (shareChanges (r ∘ σ)) (fun _ => ν) (fun _ => a) (fun _ => b) ↔
      IsEfficientTradePossible (shareChanges r) (fun _ => ν) (fun _ => a) fun _ => b := by
  have h₁ : ∑ i, ⨅ v : Icc a b, (meanHighest (fun _ : N => ν) i v - r i * v) =
      ∑ i, ⨅ v : Icc a b, (meanHighest (fun _ : N => ν) i v - (r ∘ σ) i * v) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => iInf_congr fun v => ?_
    rw [meanHighest_const_eq ν (σ i) i, comp_apply]
  rw [isEfficientTradePossible_partners_iff h, isEfficientTradePossible_partners_iff h, h₁]

/-- **Equal partners can split up.** All partners have the same share, and their values have the
same law.

Reference: Cramton, Gibbons & Klemperer (1987), see Ausubel, Cramton & Deneckere (2002), §2. -/
theorem isEfficientTradePossible_equalShares [DecidableEq N] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {a b : ℝ}
    (h : AreValuesBetween (fun _ : N => ν) (fun _ => a) fun _ => b) :
    IsEfficientTradePossible (shareChanges fun _ : N => (Fintype.card N : ℝ)⁻¹) (fun _ => ν)
      (fun _ => a) fun _ => b := by
  rw [isEfficientTradePossible_partners_iff h]
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have hne : Nonempty (Icc a b) := ⟨⟨a, le_rfl, h.le (Classical.arbitrary N)⟩⟩
  let k : N := Classical.arbitrary N
  have hsum : ∑ i : N, ⨅ v : Icc a b, (meanHighest (fun _ : N => ν) i v -
      (Fintype.card N : ℝ)⁻¹ * v) = Fintype.card N *
        ⨅ v : Icc a b, (meanHighest (fun _ : N => ν) k v - (Fintype.card N : ℝ)⁻¹ * v) := by
    simp only [meanHighest_const_eq ν _ k]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, ← div_le_iff₀' hn]
  refine le_ciInf fun v => ?_
  rw [div_le_iff₀' hn, mul_sub, mul_inv_cancel_left₀ hn.ne']
  have h₂ : (Fintype.card N : ℝ) * meanHighest (fun _ : N => ν) k v =
      ∫ w, ∑ i, max (v : ℝ) (rivalMax i w) ∂Measure.pi fun _ : N => ν := by
    rw [integral_finsetSum _ fun i _ => integrable_max h i v]
    have h₃ (i : N) : ∫ w, max (v : ℝ) (rivalMax i w) ∂Measure.pi (fun _ : N => ν) =
        meanHighest (fun _ : N => ν) k v := meanHighest_const_eq ν i k v
    simp only [h₃]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- For all values, the partners without the highest value see the highest value.
  have h₃ (w : N → ℝ) : (Fintype.card N - 1) * (⨆ j, w j) + v ≤
      ∑ i, max (v : ℝ) (rivalMax i w) := by
    obtain ⟨m, hm⟩ := exists_eq_ciSup_of_finite (f := w)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_comm]
    refine add_le_add (le_max_left _ _) ?_
    have h₄ : ∑ _i ∈ Finset.univ.erase m, (⨆ j, w j) = (Fintype.card N - 1) * ⨆ j, w j := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_pred Fintype.card_pos]
    rw [← h₄, ← hm]
    exact Finset.sum_le_sum fun i hi =>
      (le_rivalMax (Finset.ne_of_mem_erase hi).symm).trans (le_max_right _ _)
  have h₄ := integral_mono (((integrable_ciSup h).const_mul _).add (integrable_const _))
    (integrable_finsetSum _ fun i _ => integrable_max h i v) h₃
  rw [h₂]
  have h₅ : ∫ w, ((Fintype.card N - 1) * (⨆ j, w j) + (v : ℝ)) ∂Measure.pi (fun _ : N => ν) =
      (Fintype.card N - 1) * ∫ w, ⨆ j, w j ∂Measure.pi (fun _ : N => ν) + v := by
    rw [integral_add ((integrable_ciSup h).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have h₆ : ∫ w, ((Fintype.card N - 1) * (⨆ j, w j) + (v : ℝ)) ∂Measure.pi (fun _ : N => ν) ≤
      ∫ w, ∑ i, max (v : ℝ) (rivalMax i w) ∂Measure.pi (fun _ : N => ν) := h₄
  linarith

/-- **One owner.** Let the values of all partners lie in the same interval, and let each part of
this interval have a positive probability. If one partner owns everything, then the good cannot
always go to the partner with the highest value.

Reference: Ausubel, Cramton & Deneckere (2002), Corollary 2. There, all values have the same law. -/
theorem not_isEfficientTradePossible_oneOwner [DecidableEq N] {a b : ℝ} (hab : a < b)
    (h : AreValuesBetween μ (fun _ => a) fun _ => b)
    (hpos : ∀ i, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → 0 < μ i (Ioo x y)) (k : N) :
    ¬ IsEfficientTradePossible (shareChanges (Pi.single k 1)) μ (fun _ => a) fun _ => b := by
  rw [isEfficientTradePossible_partners_iff h, not_le]
  have howner : ⨅ v : Icc a b, (meanHighest μ k v - (Pi.single k 1 : N → ℝ) k * v) ≤ 0 := by
    refine (ciInf_le (bddBelow h _ k) ⟨b, hab.le, le_rfl⟩).trans_eq ?_
    have h₁ : meanHighest μ k b = b := by
      have h₂ : meanHighest μ k b = ∫ _w, b ∂Measure.pi μ := by
        refine integral_congr_ae (h.ae_pi.mono fun w hw => max_eq_left ?_)
        obtain ⟨j, -, he⟩ := exists_rivalMax_eq k w
        exact he ▸ hw.2 j
      simpa using h₂
    simp [h₁]
  have hother (i : N) (hi : i ≠ k) :
      ⨅ v : Icc a b, (meanHighest μ i v - (Pi.single k 1 : N → ℝ) i * v) <
        ∫ w, ⨆ j, w j ∂Measure.pi μ := by
    refine (ciInf_le (bddBelow h _ i) ⟨a, le_rfl, hab.le⟩).trans_lt ?_
    rw [Pi.single_eq_of_ne hi, zero_mul, sub_zero, ← sub_pos, meanHighest,
      ← integral_sub (integrable_ciSup h) (integrable_max h i a)]
    have hle : ∀ w ∈ Icc (fun _ : N => a) fun _ => b,
        max a (rivalMax i w) ≤ ⨆ j, w j := fun w hw =>
      max_le ((hw.1 i).trans (le_ciSup (finite_range w).bddAbove i)) (by
        obtain ⟨j, -, he⟩ := exists_rivalMax_eq i w
        exact he ▸ le_ciSup (finite_range w).bddAbove j)
    obtain ⟨m, hm₁, hm₂⟩ := exists_between hab
    have hbox : 0 < Measure.pi μ (univ.pi (update (fun _ => Ioo a m) i (Ioo m b))) := by
      rw [Measure.pi_pi]
      refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self]
        exact (hpos j m ⟨hm₁.le, hm₂.le⟩ b ⟨hab.le, le_rfl⟩ hm₂).ne'
      · rw [update_of_ne hj]
        exact (hpos j a ⟨le_rfl, hab.le⟩ m ⟨hm₁.le, hm₂.le⟩ hm₁).ne'
    refine (integral_pos_iff_support_of_nonneg_ae
      (h.ae_pi.mono fun w hw => sub_nonneg.2 (hle w hw))
      ((integrable_ciSup h).sub (integrable_max h i a))).2
      (hbox.trans_le (measure_mono fun w hw => ne_of_gt (sub_pos.2 ?_)))
    have h₁ : w i ∈ Ioo m b := by simpa using hw i (mem_univ i)
    refine (max_lt (hm₁.trans h₁.1) (rivalMax_lt_iff.2 fun j hj => ?_)).trans_le
      (le_ciSup (finite_range w).bddAbove i)
    have h₂ : w j ∈ Ioo a m := by simpa [hj] using hw j (mem_univ j)
    exact h₂.2.trans h₁.1
  have hcard : ∑ _i ∈ Finset.univ.erase k, ∫ w, ⨆ j, w j ∂Measure.pi μ =
      (Fintype.card N - 1) * ∫ w, ⨆ j, w j ∂Measure.pi μ := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_pred Fintype.card_pos]
  rw [← hcard, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  obtain ⟨i, hi⟩ := exists_ne k
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩⟩
    fun j hj => hother j (Finset.ne_of_mem_erase hj)
  linarith

end

end GameTheoryLib
