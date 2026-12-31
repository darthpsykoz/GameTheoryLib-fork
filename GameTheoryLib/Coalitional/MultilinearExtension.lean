module

public import GameTheoryLib.Coalitional.ShapleyValue
public import GameTheoryLib.Coalitional.VotingGame
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The multilinear extension of a game

Each player `i` joins a random coalition with probability `q i`, independently of the others. The
multilinear extension gives the expected worth of this coalition. It is a polynomial in the
probabilities, and the dividends of the game are its coefficients.

The derivative in the direction of player `i` is the expected marginal contribution of this player.
If all probabilities are equal to `t`, the integral of the derivative over `t` from zero to one is
the Shapley value. With all probabilities equal to one half, the derivative is the Banzhaf value.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N K : Type*} [Fintype N] [DecidableEq N]

section Ring

variable [CommRing K] (G : CoalitionalGame N K)

/-- The expected worth of a random coalition, which each player `i` joins with probability `q i`.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §4, following Owen. -/
@[expose]
def multilinearExtension (q : N → K) : K :=
  ∑ S, (∏ i ∈ S, q i) * (∏ i ∈ Sᶜ, (1 - q i)) * G.worth S

/-- The expected marginal contribution of player `i` to a random coalition of the others, which each
other player `j` joins with probability `q j`. It is the partial derivative of the multilinear
extension (`hasDerivAt_multilinearExtension`).

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §4. -/
@[expose]
def expectedMarginal (q : N → K) (i : N) : K :=
  ∑ S ∈ (Finset.univ.erase i).powerset, (∏ j ∈ S, q j) *
    (∏ j ∈ Finset.univ.erase i \ S, (1 - q j)) * (G.worth (insert i S) - G.worth S)

omit [Fintype N] in
/-- A random coalition contains `T` with the product of the probabilities of the members of `T`. -/
private theorem sum_prod_mul_prod_superset (A T : Finset N) (hT : T ⊆ A) (q : N → K) :
    ∑ S ∈ A.powerset with T ⊆ S, (∏ i ∈ S, q i) * ∏ i ∈ A \ S, (1 - q i) = ∏ i ∈ T, q i := by
  have h := Finset.prod_add q (fun i => if i ∈ T then 0 else 1 - q i) A
  have hl : ∏ i ∈ A, (q i + if i ∈ T then 0 else 1 - q i) = ∏ i ∈ T, q i := by
    rw [← Finset.prod_subset hT fun i _ hi => by simp [hi]]
    exact Finset.prod_congr rfl fun i hi => by simp [hi]
  rw [← hl, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  split_ifs with hTS
  · refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
    rw [ite_eq_right fun h => (Finset.mem_sdiff.1 hi).2 (hTS h)]
  · obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.1 hTS
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hT hiT, hiS⟩) (by simp [hiT]), mul_zero]

omit [Fintype N] in
/-- The probabilities of all coalitions add up to one. -/
private theorem sum_prod_mul_prod (A : Finset N) (q : N → K) :
    ∑ S ∈ A.powerset, (∏ i ∈ S, q i) * ∏ i ∈ A \ S, (1 - q i) = 1 := by
  simpa using sum_prod_mul_prod_superset A ∅ (Finset.empty_subset A) q

/-- The multilinear extension is a polynomial. Its coefficients are the dividends. -/
theorem multilinearExtension_eq_sum_dividend (q : N → K) :
    G.multilinearExtension q = ∑ T, G.dividend T * ∏ i ∈ T, q i := by
  simp only [multilinearExtension, ← G.sum_powerset_dividend, Finset.mul_sum]
  rw [Finset.sum_comm' (s' := fun T => {S ∈ Finset.univ.powerset | T ⊆ S}) (t' := Finset.univ)
    (by simp)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_mul, mul_comm, ← sum_prod_mul_prod_superset _ T (Finset.subset_univ T) q]
  rfl

/-- The multilinear extension is additive in the game. -/
theorem multilinearExtension_add (G H : CoalitionalGame N K) (q : N → K) :
    (G + H).multilinearExtension q = G.multilinearExtension q + H.multilinearExtension q := by
  simp only [multilinearExtension, worth_add, mul_add, Finset.sum_add_distrib]

/-- The multilinear extension of a multiple of a game. -/
theorem multilinearExtension_smul (c : K) (G : CoalitionalGame N K) (q : N → K) :
    (c • G).multilinearExtension q = c * G.multilinearExtension q := by
  simp only [multilinearExtension, worth_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- In the unanimity game of `R`, the expected worth is the probability that all members of `R`
join. -/
theorem multilinearExtension_unanimityGame {R : Finset N} (hR : R.Nonempty) (q : N → K) :
    (unanimityGame R).multilinearExtension q = ∏ i ∈ R, q i := by
  simp [multilinearExtension_eq_sum_dividend, dividend_unanimityGame hR]

/-- For a coalition `S`, the multilinear extension at the indicator of `S` is the worth of `S`.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §4. -/
theorem multilinearExtension_indicator (S : Finset N) :
    G.multilinearExtension (fun i => if i ∈ S then 1 else 0) = G.worth S := by
  rw [multilinearExtension_eq_sum_dividend, ← G.sum_powerset_dividend S]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun T hT => ?_) fun T hT => ?_
  · obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.1 (by simpa using hT : ¬ T ⊆ S)
    rw [Finset.prod_eq_zero hiT (by simp [hiS]), mul_zero]
  · rw [Finset.prod_eq_one fun i hi => ite_eq_left (Finset.mem_powerset.1 hT hi), mul_one]

/-- Player `i` joins with probability `t`, and the others join as before. -/
private theorem multilinearExtension_update_eq_sum (q : N → K) (i : N) (t : K) :
    G.multilinearExtension (Function.update q i t) =
      ∑ S ∈ (Finset.univ.erase i).powerset, (∏ j ∈ S, q j) *
        (∏ j ∈ Finset.univ.erase i \ S, (1 - q j)) *
          ((1 - t) * G.worth S + t * G.worth (insert i S)) := by
  have hi := Finset.notMem_erase i Finset.univ
  have hprod (g : K → K) (A : Finset N) (hA : i ∉ A) :
      ∏ j ∈ A, g (Function.update q i t j) = ∏ j ∈ A, g (q j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hA)]
  rw [multilinearExtension, ← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib, Finset.erase_insert hi]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
  have h₁ : Sᶜ = insert i (Finset.univ.erase i \ S) := by
    ext j
    by_cases hj : j = i <;> simp [hj, hiS]
  have h₂ : (insert i S)ᶜ = Finset.univ.erase i \ S := by
    ext j
    simp
  have hi' : i ∉ Finset.univ.erase i \ S := by simp
  rw [h₁, h₂, Finset.prod_insert hi', Finset.prod_insert hiS, Function.update_self,
    hprod (fun x => x) S hiS, hprod (fun x => 1 - x) _ hi']
  ring

/-- The multilinear extension is affine in the probability of each player. -/
theorem multilinearExtension_update (q : N → K) (i : N) (t : K) :
    G.multilinearExtension (Function.update q i t) =
      G.multilinearExtension (Function.update q i 0) + t * G.expectedMarginal q i := by
  rw [multilinearExtension_update_eq_sum, multilinearExtension_update_eq_sum, expectedMarginal,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- The expected marginal contribution in terms of the dividends. -/
theorem expectedMarginal_eq_sum_dividend (q : N → K) (i : N) :
    G.expectedMarginal q i = ∑ T with i ∈ T, G.dividend T * ∏ j ∈ T.erase i, q j := by
  have h := G.multilinearExtension_update q i 1
  rw [multilinearExtension_eq_sum_dividend, multilinearExtension_eq_sum_dividend, one_mul,
    ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hT (t : K) (hi : i ∈ T) : ∏ j ∈ T, Function.update q i t j = t * ∏ j ∈ T.erase i, q j := by
    rw [← Finset.mul_prod_erase T _ hi, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj =>
      Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
  split_ifs with hi
  · rw [hT _ hi, hT _ hi, one_mul, zero_mul, mul_zero, sub_zero]
  · have (t : K) : ∏ j ∈ T, Function.update q i t j = ∏ j ∈ T, q j :=
      Finset.prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    rw [this, this, sub_self]

end Ring

/-- If every player joins with probability one half, the expected marginal contribution is the
Banzhaf value.

Reference: Straffin, *Power and Stability in Politics* (1994), §1. -/
theorem expectedMarginal_half [Field K] [CharZero K] (G : CoalitionalGame N K) (i : N) :
    G.expectedMarginal (fun _ => 1 / 2) i = G.banzhafValue i := by
  rw [expectedMarginal, banzhafValue, Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h : S.card + (Finset.univ.erase i \ S).card = Fintype.card N - 1 := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hS),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  rw [Finset.prod_const, Finset.prod_const, show (1 - 1 / 2 : K) = 1 / 2 by norm_num, ← pow_add, h,
    one_div, inv_pow, inv_mul_eq_div]

section Order

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {G : CoalitionalGame N K} {q : N → K}
  {i : N} {c : K}

/-- If every marginal contribution of a player is at least `c`, then so is the expected one. -/
theorem le_expectedMarginal (h₀ : ∀ j, 0 ≤ q j) (h₁ : ∀ j, q j ≤ 1)
    (h : ∀ S, i ∉ S → c ≤ G.worth (insert i S) - G.worth S) : c ≤ G.expectedMarginal q i := by
  rw [← one_mul c, ← sum_prod_mul_prod (Finset.univ.erase i) q, Finset.sum_mul]
  refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
    (h S fun hi => Finset.notMem_erase i _ (Finset.mem_powerset.1 hS hi)) ?_
  exact mul_nonneg (Finset.prod_nonneg fun j _ => h₀ j)
    (Finset.prod_nonneg fun j _ => sub_nonneg.2 (h₁ j))

/-- If every marginal contribution of a player is at most `c`, then so is the expected one. -/
theorem expectedMarginal_le (h₀ : ∀ j, 0 ≤ q j) (h₁ : ∀ j, q j ≤ 1)
    (h : ∀ S, i ∉ S → G.worth (insert i S) - G.worth S ≤ c) : G.expectedMarginal q i ≤ c := by
  rw [← one_mul c, ← sum_prod_mul_prod (Finset.univ.erase i) q, Finset.sum_mul]
  refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
    (h S fun hi => Finset.notMem_erase i _ (Finset.mem_powerset.1 hS hi)) ?_
  exact mul_nonneg (Finset.prod_nonneg fun j _ => h₀ j)
    (Finset.prod_nonneg fun j _ => sub_nonneg.2 (h₁ j))

/-- In a monotone game, a player who is not a null player has a positive expected marginal
contribution if all probabilities are strictly between zero and one. -/
theorem expectedMarginal_pos (h₀ : ∀ j, 0 < q j) (h₁ : ∀ j, q j < 1) (hG : Monotone G.worth)
    (hi : ¬ G.IsNullPlayer i) : 0 < G.expectedMarginal q i := by
  obtain ⟨S, hS⟩ := not_forall.1 hi
  have hiS : i ∉ S := fun h => hS (by rw [Finset.insert_eq_of_mem h])
  have hw (S : Finset N) : 0 < (∏ j ∈ S, q j) * ∏ j ∈ Finset.univ.erase i \ S, (1 - q j) :=
    mul_pos (Finset.prod_pos fun j _ => h₀ j) (Finset.prod_pos fun j _ => sub_pos.2 (h₁ j))
  refine Finset.sum_pos' (fun S _ => mul_nonneg (hw S).le
    (sub_nonneg.2 (hG (Finset.subset_insert i S)))) ⟨S, ?_, mul_pos (hw S) (sub_pos.2
      ((hG (Finset.subset_insert i S)).lt_of_ne' hS))⟩
  exact Finset.mem_powerset.2 fun j hj =>
    Finset.mem_erase.2 ⟨fun h => hiS (h ▸ hj), Finset.mem_univ j⟩

end Order

section Real

variable (G : CoalitionalGame N ℝ)

/-- The expected marginal contribution of player `i` is the partial derivative of the multilinear
extension in the direction of `i`. -/
theorem hasDerivAt_multilinearExtension (q : N → ℝ) (i : N) (t : ℝ) :
    HasDerivAt (fun s => G.multilinearExtension (Function.update q i s))
      (G.expectedMarginal q i) t := by
  rw [funext fun s => G.multilinearExtension_update q i s]
  simpa using ((hasDerivAt_id t).mul_const (G.expectedMarginal q i)).const_add
    (G.multilinearExtension (Function.update q i 0))

/-- **Owen's formula.** The Shapley value is the integral of the partial derivatives of the
multilinear extension along the diagonal of the cube.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), after equation (4.5). -/
theorem shapleyValue_eq_integral (i : N) :
    G.shapleyValue i = ∫ t in (0 : ℝ)..1, G.expectedMarginal (fun _ => t) i := by
  simp only [expectedMarginal_eq_sum_dividend, Finset.prod_const]
  rw [intervalIntegral.integral_finsetSum fun T _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [shapleyValue, shapleyValueOn_eq_sum_dividend, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hi := (Finset.mem_filter.1 hT).2
  have hc := Finset.card_pos.2 ⟨i, hi⟩
  rw [intervalIntegral.integral_const_mul, integral_pow, Finset.card_erase_of_mem hi,
    Nat.sub_add_cancel hc, one_pow, zero_pow hc.ne',
    sub_zero, Nat.cast_sub hc, Nat.cast_one, sub_add_cancel, mul_one_div]

end Real

end

end GameTheoryLib.CoalitionalGame
