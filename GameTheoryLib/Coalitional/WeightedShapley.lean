module

public import GameTheoryLib.Coalitional.MultilinearExtension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Shapley values

Each player has a positive weight. The weighted Shapley value shares the dividend of each coalition
among its members in proportion to their weights. With equal weights, this is the Shapley value.

The value is also an integral of expected marginal contributions, where player `j` has arrived
before time `t` with probability `t ^ w j`. A theorem of Kalai and Samet characterizes the weighted
values by a condition on partners. These are players who can only contribute together.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N K : Type*}

section Partners

variable [DecidableEq N]

/-- The members of `S` are partners if a proper part of `S` never adds anything to a coalition of
the other players.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §5, where `S` is a coalition
of partners. -/
@[expose]
def ArePartners [Zero K] (G : CoalitionalGame N K) (S : Finset N) : Prop :=
  ∀ R Q : Finset N, Disjoint R S → Q ⊂ S → G.worth (R ∪ Q) = G.worth R

variable [AddCommGroup K] {G : CoalitionalGame N K} {S : Finset N}

/-- If the members of `S` add nothing to the coalitions with the property `p`, then the coalitions
with this property and a member in `S` have no dividend. -/
private theorem dividend_eq_zero_of_worth_sdiff {p : Finset N → Prop}
    (hp : ∀ ⦃R T⦄, R ⊆ T → p T → p R) (h : ∀ T, p T → G.worth T = G.worth (T \ S)) (T : Finset N)
    (hT : p T) (hTS : ¬ Disjoint T S) : G.dividend T = 0 := by
  induction T using Finset.strongInduction with
  | H T ih =>
    have hT' := h T hT
    rw [← G.sum_powerset_dividend, ← G.sum_powerset_dividend] at hT'
    have hsub : (T \ S).powerset ⊆ T.powerset := Finset.powerset_mono.2 Finset.sdiff_subset
    rw [← Finset.sum_sdiff hsub, add_eq_right] at hT'
    rw [← hT']
    symm
    refine Finset.sum_eq_single T (fun R hR hne => ?_) fun h => (h ?_).elim
    · obtain ⟨hR₁, hR₂⟩ := Finset.mem_sdiff.1 hR
      have hRT := Finset.mem_powerset.1 hR₁
      exact ih R (hRT.ssubset_of_ne hne) (hp hRT hT) fun hd =>
        hR₂ (Finset.mem_powerset.2 (Finset.subset_sdiff.2 ⟨hRT, hd⟩))
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_powerset_self T, fun h =>
        hTS (Finset.subset_sdiff.1 (Finset.mem_powerset.1 h)).2⟩

/-- A coalition with a null player has no dividend. -/
theorem IsNullPlayer.dividend_eq_zero {i : N} (h : G.IsNullPlayer i) {T : Finset N} (hi : i ∈ T) :
    G.dividend T = 0 := by
  refine dividend_eq_zero_of_worth_sdiff (S := {i}) (p := fun _ => True) (fun _ _ _ h => h)
    (fun T _ => ?_) T trivial (by simpa using hi)
  rw [Finset.sdiff_singleton_eq_erase, ← h (T.erase i)]
  by_cases hT : i ∈ T
  · rw [Finset.insert_erase hT]
  · rw [Finset.erase_eq_of_notMem hT, h]

/-- A coalition with some of the partners in `S`, but not all of them, has no dividend. -/
theorem ArePartners.dividend_eq_zero (h : G.ArePartners S) {T : Finset N} (hT : ¬ S ⊆ T)
    (hTS : ¬ Disjoint T S) : G.dividend T = 0 := by
  refine dividend_eq_zero_of_worth_sdiff (S := S) (p := fun T => ¬ S ⊆ T)
    (fun _ _ h hT h' => hT (h'.trans h)) (fun T hT => ?_) T hT hTS
  rw [← h (T \ S) (T ∩ S) Finset.sdiff_disjoint ?_, Finset.sdiff_union_inter]
  exact Finset.inter_subset_right.ssubset_of_ne fun h' => hT (h' ▸ Finset.inter_subset_left)

/-- In the game where only all players together are worth something, every coalition consists
of partners. -/
theorem arePartners_unanimityGame_univ [Fintype N] [One K] (S : Finset N) :
    (unanimityGame Finset.univ : CoalitionalGame N K).ArePartners S := by
  intro R Q hR hQ
  have h₁ : ¬ Finset.univ ⊆ R ∪ Q := fun h => by
    obtain ⟨i, hi, hiQ⟩ := Finset.exists_of_ssubset hQ
    rcases Finset.mem_union.1 (h (Finset.mem_univ i)) with hi' | hi'
    · exact Finset.disjoint_left.1 hR hi' hi
    · exact hiQ hi'
  have h₂ : ¬ Finset.univ ⊆ R := fun h => h₁ (h.trans Finset.subset_union_left)
  simp only [unanimityGame, h₁, h₂]

end Partners

variable [Fintype N] [DecidableEq N]

section Field

variable [Field K]

/-- The weighted Shapley value for the weights `w`. The members of each coalition share its dividend
in proportion to their weights.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §5, where the value is
defined by the shares in the unanimity games. -/
@[expose]
def weightedShapleyValue (w : N → K) (G : CoalitionalGame N K) (i : N) : K :=
  ∑ T with i ∈ T, w i / (∑ j ∈ T, w j) * G.dividend T

/-- The potential of a coalition for the weights `w`.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §5, equation (5.4). -/
@[expose]
def weightedPotential (w : N → K) (G : CoalitionalGame N K) (A : Finset N) : K :=
  ∑ T ∈ A.powerset, G.dividend T / ∑ j ∈ T, w j

variable (w : N → K) (G H : CoalitionalGame N K) (i : N)

/-- The weighted Shapley value is additive. -/
theorem weightedShapleyValue_add : weightedShapleyValue w (G + H) =
    weightedShapleyValue w G + weightedShapleyValue w H := by
  ext i
  simp only [weightedShapleyValue, Pi.add_apply, dividend_add, mul_add, Finset.sum_add_distrib]

/-- The weighted Shapley value of a multiple of a game. -/
theorem weightedShapleyValue_smul (c : K) :
    weightedShapleyValue w (c • G) = c • weightedShapleyValue w G := by
  ext i
  have h (T : Finset N) : (c • G).dividend T = c * G.dividend T := by
    simp only [dividend, worth_smul, Finset.mul_sum, smul_eq_mul, mul_smul_comm]
  simp only [weightedShapleyValue, Pi.smul_apply, h, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

/-- A null player receives nothing. -/
theorem IsNullPlayer.weightedShapleyValue_eq_zero {G : CoalitionalGame N K} {i : N}
    (h : G.IsNullPlayer i) : weightedShapleyValue w G i = 0 :=
  Finset.sum_eq_zero fun T hT => by rw [h.dividend_eq_zero (Finset.mem_filter.1 hT).2, mul_zero]

/-- In the unanimity game of `R`, the members of `R` share one unit in proportion to their weights.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §5, where this defines the
value. -/
theorem weightedShapleyValue_unanimityGame (R : Finset N) :
    weightedShapleyValue w (unanimityGame R) i = if i ∈ R then w i / ∑ j ∈ R, w j else 0 := by
  rcases R.eq_empty_or_nonempty with rfl | hR
  · have h : (unanimityGame ∅ : CoalitionalGame N K) = 0 := by
      ext S
      simp [unanimityGame]
    simp [h, weightedShapleyValue, dividend]
  · simp only [weightedShapleyValue, dividend_unanimityGame hR, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

/-- With equal weights, the weighted Shapley value is the Shapley value.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §5. -/
theorem weightedShapleyValue_const [CharZero K] {c : K} (hc : c ≠ 0) :
    weightedShapleyValue (fun _ => c) G = G.shapleyValue := by
  ext i
  rw [shapleyValue, shapleyValueOn_eq_sum_dividend, Finset.powerset_univ, weightedShapleyValue]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, div_mul_cancel_right₀ hc, inv_mul_eq_div]

/-- Only the ratios of the weights matter.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §5. -/
theorem weightedShapleyValue_mul_left {c : K} (hc : c ≠ 0) :
    weightedShapleyValue (fun i => c * w i) G = weightedShapleyValue w G := by
  ext i
  simp only [weightedShapleyValue, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- The weighted Shapley value of a player is the weight of the player times the contribution to
the potential.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 6. -/
theorem weightedShapleyValue_eq_weightedPotential_sub : weightedShapleyValue w G i =
    w i * (weightedPotential w G Finset.univ - weightedPotential w G (Finset.univ.erase i)) := by
  have h : ({T | i ∉ T} : Finset (Finset N)) = (Finset.univ.erase i).powerset := by
    ext T
    simp [Finset.subset_erase]
  rw [weightedPotential, weightedPotential, Finset.powerset_univ, ← h,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T => i ∈ T), add_sub_cancel_right,
    weightedShapleyValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

section Order

variable [LinearOrder K] [IsStrictOrderedRing K] {w}

omit [Fintype N] in
/-- The weighted contributions to the potential share the worth of each coalition.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), equation (5.4). -/
theorem sum_mul_weightedPotential_sub (hw : ∀ i, 0 < w i) (A : Finset N) :
    ∑ i ∈ A, w i * (weightedPotential w G A - weightedPotential w G (A.erase i)) = G.worth A := by
  have h (i : N) : w i * (weightedPotential w G A - weightedPotential w G (A.erase i)) =
      ∑ T ∈ A.powerset, if i ∈ T then w i * (G.dividend T / ∑ j ∈ T, w j) else 0 := by
    have h : {T ∈ A.powerset | i ∉ T} = (A.erase i).powerset := by
      ext T
      simp [Finset.subset_erase]
    rw [weightedPotential, weightedPotential, ← h,
      ← Finset.sum_filter_add_sum_filter_not A.powerset (fun T => i ∈ T), add_sub_cancel_right,
      Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm, ← G.sum_powerset_dividend]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (Finset.mem_powerset.1 hT), ← Finset.sum_mul]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact mul_div_cancel₀ _ (Finset.sum_pos (fun i _ => hw i) hne).ne'

/-- The weighted Shapley value shares the worth of all players. -/
theorem sum_weightedShapleyValue (hw : ∀ i, 0 < w i) :
    ∑ i, weightedShapleyValue w G i = G.worth Finset.univ := by
  simp only [weightedShapleyValue_eq_weightedPotential_sub]
  exact G.sum_mul_weightedPotential_sub hw Finset.univ

end Order

end Field

section Real

variable {G : CoalitionalGame N ℝ} {w : N → ℝ} {i : N} {c : ℝ}

/-- Between zero and one, the integrand is a sum of powers of `t`. -/
private theorem expectedMarginal_mul_eq (w : N → ℝ) (i : N) {t : ℝ} (ht : 0 < t) :
    G.expectedMarginal (fun j => t ^ w j) i * (w i * t ^ (w i - 1)) =
      ∑ T with i ∈ T, G.dividend T * w i * t ^ (∑ j ∈ T, w j - 1) := by
  rw [expectedMarginal_eq_sum_dividend, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← Real.rpow_sum_of_pos ht, ← Finset.add_sum_erase T w (Finset.mem_filter.1 hT).2,
    show w i + ∑ j ∈ T.erase i, w j - 1 = ∑ j ∈ T.erase i, w j + (w i - 1) by ring,
    Real.rpow_add ht]
  ring

private theorem intervalIntegrable_term (hw : ∀ i, 0 < w i) {T : Finset N}
    (hT : T ∈ ({T | i ∈ T} : Finset (Finset N))) : IntervalIntegrable
      (fun t : ℝ => G.dividend T * w i * t ^ (∑ j ∈ T, w j - 1)) MeasureTheory.volume 0 1 := by
  have h : 0 < ∑ j ∈ T, w j := Finset.sum_pos (fun j _ => hw j) ⟨i, (Finset.mem_filter.1 hT).2⟩
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _

/-- The integrand of the weighted Shapley value is integrable. -/
theorem intervalIntegrable_expectedMarginal_mul (hw : ∀ i, 0 < w i) : IntervalIntegrable
    (fun t => G.expectedMarginal (fun j => t ^ w j) i * (w i * t ^ (w i - 1)))
      MeasureTheory.volume 0 1 := by
  refine (IntervalIntegrable.sum {T | i ∈ T} fun T hT =>
    intervalIntegrable_term (G := G) (i := i) hw hT).congr ?_
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  simp only [Finset.sum_apply]
  exact (expectedMarginal_mul_eq w i ht.1).symm

/-- **Owen's formula for the weighted values.** At time `t`, each player `j` has arrived with
probability `t ^ w j`. The weighted Shapley value is the expected marginal contribution at the time
of arrival.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), equations (4.5)
and (5.1). -/
theorem weightedShapleyValue_eq_integral (hw : ∀ i, 0 < w i) : weightedShapleyValue w G i =
    ∫ t in (0 : ℝ)..1, G.expectedMarginal (fun j => t ^ w j) i * (w i * t ^ (w i - 1)) := by
  have h : ∫ t in (0 : ℝ)..1, G.expectedMarginal (fun j => t ^ w j) i * (w i * t ^ (w i - 1)) =
      ∫ t in (0 : ℝ)..1, ∑ T with i ∈ T, G.dividend T * w i * t ^ (∑ j ∈ T, w j - 1) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact expectedMarginal_mul_eq w i ht.1
  rw [h, intervalIntegral.integral_finsetSum fun T hT => intervalIntegrable_term hw hT,
    weightedShapleyValue]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT : 0 < ∑ j ∈ T, w j := Finset.sum_pos (fun j _ => hw j) ⟨i, (Finset.mem_filter.1 hT).2⟩
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.one_rpow, Real.zero_rpow hT.ne', sub_zero]
  ring

omit [Fintype N] [DecidableEq N] in
private theorem integral_density (hw : 0 < w i) :
    ∫ t in (0 : ℝ)..1, c * (w i * t ^ (w i - 1)) = c := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow, Real.zero_rpow hw.ne',
    sub_zero, mul_one_div_cancel hw.ne', mul_one]

omit [Fintype N] [DecidableEq N] in
private theorem intervalIntegrable_density (hw : 0 < w i) : IntervalIntegrable
    (fun t : ℝ => c * (w i * t ^ (w i - 1))) MeasureTheory.volume 0 1 :=
  ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _).const_mul _

/-- If every marginal contribution of a player is at least `c`, then so is the weighted Shapley
value. In particular, the value is nonnegative in a monotone game.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), axioms (A.7) and (A.8). -/
theorem le_weightedShapleyValue (hw : ∀ i, 0 < w i)
    (h : ∀ S, i ∉ S → c ≤ G.worth (insert i S) - G.worth S) : c ≤ weightedShapleyValue w G i := by
  rw [weightedShapleyValue_eq_integral hw, ← integral_density (c := c) (hw i)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (intervalIntegrable_density (hw i))
    (intervalIntegrable_expectedMarginal_mul hw) fun t ht => mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (hw i).le (Real.rpow_nonneg ht.1.le _))
  exact le_expectedMarginal (fun j => Real.rpow_nonneg ht.1.le _)
    (fun j => Real.rpow_le_one ht.1.le ht.2.le (hw j).le) h

/-- If every marginal contribution of a player is at most `c`, then so is the weighted Shapley
value.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), axiom (A.8). -/
theorem weightedShapleyValue_le (hw : ∀ i, 0 < w i)
    (h : ∀ S, i ∉ S → G.worth (insert i S) - G.worth S ≤ c) : weightedShapleyValue w G i ≤ c := by
  rw [weightedShapleyValue_eq_integral hw, ← integral_density (c := c) (hw i)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_expectedMarginal_mul hw) (intervalIntegrable_density (hw i))
      fun t ht => mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (hw i).le (Real.rpow_nonneg ht.1.le _))
  exact expectedMarginal_le (fun j => Real.rpow_nonneg ht.1.le _)
    (fun j => Real.rpow_le_one ht.1.le ht.2.le (hw j).le) h

/-- In a monotone game, every player who is not a null player receives a positive amount. -/
theorem weightedShapleyValue_pos (hw : ∀ i, 0 < w i) (hG : Monotone G.worth)
    (hi : ¬ G.IsNullPlayer i) : 0 < weightedShapleyValue w G i := by
  rw [weightedShapleyValue_eq_integral hw]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_expectedMarginal_mul hw) (fun t ht => ?_) zero_lt_one
  exact mul_pos (expectedMarginal_pos (fun j => Real.rpow_pos_of_pos ht.1 _)
    (fun j => Real.rpow_lt_one ht.1.le ht.2 (hw j)) hG hi)
      (mul_pos (hw i) (Real.rpow_pos_of_pos ht.1 _))

/-- The axioms of Kalai and Samet for a linear rule `φ`. Null players receive nothing. In a
monotone game without null players, everybody receives a positive amount. Partners share what they
receive together as in their unanimity game.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §5, before Theorem 4. -/
structure SatisfiesKalaiSametAxioms (φ : CoalitionalGame N ℝ →ₗ[ℝ] N → ℝ) : Prop where
  /-- Null players receive nothing. -/
  eq_zero_of_isNullPlayer : ∀ G i, G.IsNullPlayer i → φ G i = 0
  /-- In a monotone game without null players, everybody receives a positive amount. -/
  pos_of_monotone : ∀ G : CoalitionalGame N ℝ, Monotone G.worth → (∀ i, ¬ G.IsNullPlayer i) →
    ∀ i, 0 < φ G i
  /-- Partners share what they receive together as in their unanimity game. -/
  eq_of_arePartners : ∀ (G : CoalitionalGame N ℝ) (S : Finset N), G.ArePartners S →
    ∀ i ∈ S, φ G i = φ ((∑ j ∈ S, φ G j) • unanimityGame S) i

/-- Partners share what they receive together in proportion to their weights. -/
theorem ArePartners.weightedShapleyValue_eq (hw : ∀ i, 0 < w i) {S : Finset N}
    (hS : G.ArePartners S) (hi : i ∈ S) : weightedShapleyValue w G i =
      (∑ j ∈ S, weightedShapleyValue w G j) * (w i / ∑ j ∈ S, w j) := by
  have h (j : N) (hj : j ∈ S) : weightedShapleyValue w G j =
      w j * ∑ T with S ⊆ T, G.dividend T / ∑ k ∈ T, w k := by
    rw [weightedShapleyValue, Finset.mul_sum]
    symm
    refine Finset.sum_subset_zero_on_sdiff (fun T hT => ?_) (fun T hT => ?_) fun T _ => by ring
    · simpa using (Finset.mem_filter.1 hT).2 hj
    · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [hS.dividend_eq_zero hT.2 (Finset.not_disjoint_iff.2 ⟨j, hT.1, hj⟩), mul_zero]
  have hpos : 0 < ∑ j ∈ S, w j := Finset.sum_pos (fun j _ => hw j) ⟨i, hi⟩
  rw [Finset.sum_congr rfl h, h i hi, ← Finset.sum_mul]
  field_simp

/-- **Theorem of Kalai and Samet.** A linear rule satisfies the axioms if and only if it is a
weighted Shapley value with positive weights. The cited theorem asks for a probabilistic value.
Here linearity and the axiom for null players are enough.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 4, which cites Kalai
and Samet for the proof. -/
theorem satisfiesKalaiSametAxioms_iff {φ : CoalitionalGame N ℝ →ₗ[ℝ] N → ℝ} :
    SatisfiesKalaiSametAxioms φ ↔
      ∃ w : N → ℝ, (∀ i, 0 < w i) ∧ ∀ G, φ G = weightedShapleyValue w G := by
  constructor
  · intro h
    have hpos : ∀ i, 0 < φ (unanimityGame Finset.univ) i := by
      refine h.pos_of_monotone _ (fun S T hST => ?_) fun i hi => ?_
      · simp only [unanimityGame]
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact (h₂ ⟨h₁.1, h₁.2.trans hST⟩).elim
        · exact zero_le_one
        · exact le_rfl
      · have := hi (Finset.univ.erase i)
        have hne : (Finset.univ : Finset N).Nonempty := ⟨i, Finset.mem_univ i⟩
        rw [Finset.insert_erase (Finset.mem_univ i)] at this
        simp [unanimityGame, hne] at this
    refine ⟨φ (unanimityGame Finset.univ), hpos, fun G => ?_⟩
    have hR (R : Finset N) : φ (unanimityGame R) =
        weightedShapleyValue (φ (unanimityGame Finset.univ)) (unanimityGame R) := by
      ext i
      rw [weightedShapleyValue_unanimityGame]
      split_ifs with hi
      · have := h.eq_of_arePartners _ R (arePartners_unanimityGame_univ R) i hi
        rw [map_smul, Pi.smul_apply, smul_eq_mul] at this
        rw [eq_div_iff (Finset.sum_pos (fun j _ => hpos j) ⟨i, hi⟩).ne', mul_comm]
        exact this.symm
      · exact h.eq_zero_of_isNullPlayer _ i fun S => by
          simp only [unanimityGame, Finset.subset_insert_iff_of_notMem hi]
    -- Both rules are linear, and the unanimity games generate all games.
    let ψ : CoalitionalGame N ℝ →ₗ[ℝ] N → ℝ :=
      { toFun := weightedShapleyValue (φ (unanimityGame Finset.univ))
        map_add' := weightedShapleyValue_add _
        map_smul' := fun c G => weightedShapleyValue_smul _ G c }
    change φ G = ψ G
    rw [← G.sum_dividend_smul_unanimityGame, map_sum, map_sum]
    exact Finset.sum_congr rfl fun R _ => by
      rw [map_smul, map_smul, hR]
      rfl
  · rintro ⟨w, hw, h⟩
    refine ⟨fun G i hi => ?_, fun G hG hi i => ?_, fun G S hS i hi => ?_⟩
    · rw [h, hi.weightedShapleyValue_eq_zero]
    · rw [h]
      exact weightedShapleyValue_pos hw hG (hi i)
    · simp only [h, weightedShapleyValue_smul, Pi.smul_apply, weightedShapleyValue_unanimityGame,
        ite_eq_left hi, smul_eq_mul]
      exact hS.weightedShapleyValue_eq hw hi

end Real

end

end GameTheoryLib.CoalitionalGame
