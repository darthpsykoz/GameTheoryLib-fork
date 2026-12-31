module

public import GameTheoryLib.Examples.NormalForm.PowerControl
public import GameTheoryLib.Examples.NormalForm.RandomAccess
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Which demands of the users are possible?

Each user of a network needs a minimum quality. When can all users be satisfied at the same time?

**Power control.** User `i` needs a ratio of at least `β i` between the own received power and the
noise plus the received powers of the others. This is possible if and only if the sum of the numbers
`β i / (1 + β i)` is below one (`exists_power_iff`). Then there is a smallest solution with an
explicit formula (`isLeast_leastPower`). The users find it if each of them always chooses the
smallest power that is enough (`tendsto_iterate_targetPower`).

**Random access.** User `i` needs to be successful with a probability of at least `r`. For `K` users
with equal needs, this is possible if and only if `r ≤ 1 / K * (1 - 1 / K) ^ (K - 1)`
(`exists_access_iff`). So the set of possible success rates is not convex
(`not_convex_successRates`).

## References

* `[LT11]`, §1.5.4.11 and §9.2.1.6
-/

namespace GameTheoryLib.Examples.ServiceDemands

@[expose] public section

open Filter Finset Function MathlibExtras Topology
open scoped NNReal

variable {N : Type*} [Fintype N] [DecidableEq N]

/-! ### Power control -/

section Power

open PowerControl

/-- The smallest power that gives user `i` the ratio `β i`. -/
noncomputable def targetPower (h : N → ℝ≥0) (s : ℝ≥0) (β : N → ℝ≥0) (p : N → ℝ≥0) (i : N) : ℝ≥0 :=
  β i * interference h s p i / h i

/-- The sum of the numbers `β i / (1 + β i)`. We call it the total demand. -/
noncomputable def totalDemand (β : N → ℝ≥0) : ℝ :=
  ∑ i, (β i : ℝ) / (1 + β i)

/-- The smallest powers that satisfy all users. -/
noncomputable def leastPower (h : N → ℝ≥0) (s : ℝ≥0) (β : N → ℝ≥0) (i : N) : ℝ≥0 :=
  β i / (1 + β i) * (s / (1 - totalDemand β).toNNReal) / h i

variable {h : N → ℝ≥0} {s : ℝ≥0} {β p : N → ℝ≥0}

/-- A user has the needed ratio if and only if the power is at least the target power. -/
theorem le_ratio_iff (hh : ∀ i, 0 < h i) (hs : 0 < s) (i : N) :
    (β i : ℝ) ≤ h i * p i / interference h s p i ↔ targetPower h s β p i ≤ p i := by
  have hI : 0 < interference h s p i := add_pos_of_pos_of_nonneg hs zero_le
  rw [targetPower, div_le_iff₀ (hh i), ← NNReal.coe_le_coe, le_div_iff₀ (by exact_mod_cast hI)]
  push_cast
  rw [mul_comm (p i : ℝ)]

theorem isStandard_targetPower (hh : ∀ i, 0 < h i) (hs : 0 < s) (hβ : ∀ i, 0 < β i) :
    IsStandard (targetPower h s β) where
  monotone _ _ hpq i := (isStandard_bestPower hh hs (hβ i)).monotone hpq i
  scalable _ hα p i := (isStandard_bestPower hh hs (hβ i)).scalable hα p i

private theorem interference_coe (p : N → ℝ≥0) (i : N) :
    (interference h s p i : ℝ) = s + ∑ j, (h j : ℝ) * p j - h i * p i := by
  rw [interference]
  push_cast
  rw [← add_sum_erase _ _ (mem_univ i)]
  ring

omit [DecidableEq N] in
private theorem leastPower_coe (hlt : totalDemand β < 1) (i : N) :
    (leastPower h s β i : ℝ) = β i / (1 + β i) * (s / (1 - totalDemand β)) / h i := by
  rw [leastPower]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith)]

/-- With the least powers, each user has exactly the needed ratio. -/
theorem isFixedPt_leastPower (hh : ∀ i, 0 < h i) (hlt : totalDemand β < 1) :
    IsFixedPt (targetPower h s β) (leastPower h s β) := by
  have hd : 1 - totalDemand β ≠ 0 := by linarith
  have hr (i : N) : (h i : ℝ) * leastPower h s β i =
      β i / (1 + β i) * (s / (1 - totalDemand β)) := by
    have := (NNReal.coe_pos.2 (hh i)).ne'
    rw [leastPower_coe hlt]
    field_simp
  have hsum : ∑ j, (h j : ℝ) * leastPower h s β j =
      totalDemand β * (s / (1 - totalDemand β)) := by
    simp only [hr, ← sum_mul]
    rfl
  funext i
  apply NNReal.coe_injective
  have h₁ : (h i : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hh i)).ne'
  have h₂ : (1 : ℝ) + β i ≠ 0 := by positivity
  rw [targetPower]
  push_cast
  rw [interference_coe, hsum, hr, leastPower_coe hlt]
  field_simp
  ring

/-- If all users are satisfied, then the total demand is below one. -/
theorem totalDemand_lt_one (hs : 0 < s)
    (hp : ∀ i, (β i : ℝ) ≤ h i * p i / interference h s p i) : totalDemand β < 1 := by
  set T : ℝ := s + ∑ j, (h j : ℝ) * p j
  have hs' : (0 : ℝ) < s := hs
  have hT : 0 < T := add_pos_of_pos_of_nonneg hs' (sum_nonneg fun j _ => by positivity)
  have h₁ (i : N) : (β i : ℝ) / (1 + β i) * T ≤ h i * p i := by
    have hI : (0 : ℝ) < interference h s p i :=
      NNReal.coe_pos.2 (add_pos_of_pos_of_nonneg hs zero_le)
    have h₂ := (le_div_iff₀ hI).1 (hp i)
    rw [interference_coe] at h₂
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h₂ : totalDemand β * T ≤ T - s := by
    rw [totalDemand, sum_mul, add_sub_cancel_left]
    exact sum_le_sum fun i _ => h₁ i
  by_contra! hge
  linarith [mul_le_mul_of_nonneg_right hge hT.le]

/-- **When can all users have a good signal?** This is possible if and only if the total demand is
below one. -/
theorem exists_power_iff (hh : ∀ i, 0 < h i) (hs : 0 < s) :
    (∃ p : N → ℝ≥0, ∀ i, (β i : ℝ) ≤ h i * p i / interference h s p i) ↔ totalDemand β < 1 :=
  ⟨fun ⟨_, hp⟩ => totalDemand_lt_one hs hp, fun hlt =>
    ⟨leastPower h s β, fun i => (le_ratio_iff hh hs i).2
      (congrFun (isFixedPt_leastPower hh hlt) i).le⟩⟩

/-- **The least powers.** No user can be satisfied together with all others and use less power. -/
theorem isLeast_leastPower (hh : ∀ i, 0 < h i) (hs : 0 < s) (hβ : ∀ i, 0 < β i)
    (hlt : totalDemand β < 1) :
    IsLeast {p : N → ℝ≥0 | ∀ i, (β i : ℝ) ≤ h i * p i / interference h s p i}
      (leastPower h s β) := by
  have h₁ := (isStandard_targetPower hh hs hβ).isLeast_of_isFixedPt (isFixedPt_leastPower hh hlt)
  simp only [le_ratio_iff hh hs]
  exact h₁

/-- **The users find the least powers.** Each user only needs to know the own present ratio. -/
theorem tendsto_iterate_targetPower (hh : ∀ i, 0 < h i) (hs : 0 < s) (hβ : ∀ i, 0 < β i)
    (hlt : totalDemand β < 1) (p : N → ℝ≥0) :
    Tendsto (fun n => (targetPower h s β)^[n] p) atTop (𝓝 (leastPower h s β)) :=
  (isStandard_targetPower hh hs hβ).tendsto_iterate (isFixedPt_leastPower hh hlt) p

end Power

/-! ### Random access -/

section Access

open RandomAccess

/-- The best common success rate of `K` users. -/
noncomputable def bestRate (K : ℕ) : ℝ :=
  1 / K * (1 - 1 / K) ^ (K - 1)

private theorem pow_bound (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (n + 1) * y ^ n - n * y ^ (n + 1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : 0 ≤ (n + 1) * y ^ n * (1 - y) ^ 2 := by positivity
    push_cast
    linarith [show (n + 1) * y ^ n - n * y ^ (n + 1) -
      ((n + 1 + 1) * y ^ (n + 1) - (n + 1) * y ^ (n + 1 + 1)) = (n + 1) * y ^ n * (1 - y) ^ 2 by
        ring]

private theorem mul_pow_le_bestRate {K : ℕ} (hK : K ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * (1 - x) ^ (K - 1) ≤ bestRate K := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [bestRate] using hx.2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h₁ := pow_bound n (y := (n + 1) * (1 - x) / n)
    (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hx.2)) hn'.le)
  have h₂ : 0 ≤ (n : ℝ) ^ n / (n + 1) ^ (n + 1) := by positivity
  have h₃ := mul_le_mul_of_nonneg_left h₁ h₂
  have h₄ : (n : ℝ) ^ n / (n + 1) ^ (n + 1) * ((n + 1) * ((n + 1) * (1 - x) / n) ^ n -
      n * ((n + 1) * (1 - x) / n) ^ (n + 1)) = x * (1 - x) ^ n := by
    rw [div_pow, div_pow, mul_pow, mul_pow]
    field_simp
    ring
  have h₅ : bestRate (n + 1) = (n : ℝ) ^ n / (n + 1) ^ (n + 1) := by
    have h₆ : (1 : ℝ) - 1 / (n + 1) = n / (n + 1) := by
      field_simp
      ring
    rw [bestRate]
    push_cast
    rw [h₆, div_pow, pow_succ]
    field_simp
  rw [h₄, mul_one] at h₃
  rw [Nat.succ_eq_add_one, h₅, Nat.add_sub_cancel]
  exact h₃

/-- **A bound for all success rates.** The product of the success rates is at most the product for
the best common rate. -/
theorem prod_successRate_le [Nonempty N] {x : N → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∏ i, x i * silence x i ≤ bestRate (Fintype.card N) ^ Fintype.card N := by
  have h₁ : ∏ i, silence x i = ∏ j, (1 - x j) ^ (Fintype.card N - 1) := by
    simp only [silence]
    rw [prod_comm' (t' := univ) (s' := fun j => univ.erase j) (by
      intro i j
      simp [eq_comm])]
    refine prod_congr rfl fun j _ => ?_
    rw [prod_const, card_erase_of_mem (mem_univ j), card_univ]
  rw [prod_mul_distrib, h₁, ← prod_mul_distrib, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (hx i).1
    (pow_nonneg (sub_nonneg.2 (hx i).2) _)) fun i _ => ?_
  rw [card_univ]
  exact mul_pow_le_bestRate Fintype.card_ne_zero (hx i)

theorem bestRate_nonneg (K : ℕ) : 0 ≤ bestRate K := by
  unfold bestRate
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have h₁ : (1 : ℝ) / K ≤ 1 := (div_le_one (Nat.cast_pos.2 hK)).2 (by exact_mod_cast hK)
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.2 h₁) _)

/-- If each user transmits with the probability `1 / K`, then each has the best common rate.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(9.11) and (9.12). -/
theorem mul_silence_const (i : N) :
    1 / (Fintype.card N : ℝ) * silence (fun _ : N => 1 / (Fintype.card N : ℝ)) i =
      bestRate (Fintype.card N) := by
  rw [silence, prod_const, card_erase_of_mem (mem_univ i), card_univ, bestRate]

/-- **When can all users be successful often enough?** For equal needs, this is possible if and only
if the common rate is at most `1 / K * (1 - 1 / K) ^ (K - 1)`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.1.6,
where the best common rate is only shown to be possible. -/
theorem exists_access_iff [Nonempty N] {r : ℝ} :
    (∃ x : N → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, r ≤ x i * silence x i) ↔
      r ≤ bestRate (Fintype.card N) := by
  constructor
  · rintro ⟨x, hx, hr⟩
    rcases lt_or_ge r 0 with h₀ | h₀
    · exact h₀.le.trans (bestRate_nonneg _)
    · have h₁ : r ^ Fintype.card N ≤ bestRate (Fintype.card N) ^ Fintype.card N := by
        rw [← card_univ, ← prod_const, card_univ]
        exact (prod_le_prod₀ (fun _ _ => h₀) fun i _ => hr i).trans (prod_successRate_le hx)
      exact le_of_pow_le_pow_left₀ Fintype.card_ne_zero (bestRate_nonneg _) h₁
  · intro hr
    refine ⟨fun _ => 1 / Fintype.card N, fun i => ⟨by positivity, ?_⟩, fun i => ?_⟩
    · exact (div_le_one (Nat.cast_pos.2 Fintype.card_pos)).2 (by exact_mod_cast Fintype.card_pos)
    · exact hr.trans_eq (mul_silence_const i).symm

/-- The success rates that the users can have. -/
def successRates (N : Type*) [Fintype N] [DecidableEq N] : Set (N → ℝ) :=
  {u | ∃ x : N → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, u i = x i * silence x i}

/-- If one user transmits always and all others wait, then only this user is successful. -/
private theorem single_mem_successRates (i : N) : Pi.single i 1 ∈ successRates N := by
  refine ⟨Pi.single i 1, fun j => ?_, fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  · rcases eq_or_ne j i with rfl | h
    · have h₁ : silence (Pi.single j (1 : ℝ)) j = 1 :=
        prod_eq_one fun k hk => by simp [ne_of_mem_erase hk]
      rw [h₁, mul_one]
    · simp [h]

/-- **The set of possible success rates is not convex.** The users can take turns, and then each has
the rate `1 / K`. No fixed probabilities give this.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§9.2.1.6. -/
theorem not_convex_successRates [Nontrivial N] : ¬ Convex ℝ (successRates N) := by
  intro h
  have hK : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have h₁ : ∑ i : N, (1 / (Fintype.card N : ℝ)) • (Pi.single i 1 : N → ℝ) ∈ successRates N := by
    refine h.sum_mem (fun _ _ => by positivity) ?_ fun i _ => single_mem_successRates i
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  obtain ⟨x, hx, hu⟩ := h₁
  have h₂ (i : N) : 1 / (Fintype.card N : ℝ) ≤ x i * silence x i := by
    rw [← hu i]
    simp [Finset.sum_apply, Pi.single_apply]
  have h₃ := exists_access_iff.1 ⟨x, hx, h₂⟩
  have hK₂ : 1 < Fintype.card N := Fintype.one_lt_card
  have h₄ : (1 - 1 / (Fintype.card N : ℝ)) ^ (Fintype.card N - 1) < 1 := by
    refine pow_lt_one₀ ?_ (sub_lt_self _ (by positivity)) (by omega)
    exact sub_nonneg.2 ((div_le_one hK).2 (by exact_mod_cast hK₂.le))
  have h₅ := mul_lt_mul_of_pos_left h₄ (by positivity : 0 < 1 / (Fintype.card N : ℝ))
  rw [mul_one] at h₅
  exact h₅.not_ge h₃

end Access

end

end GameTheoryLib.Examples.ServiceDemands
