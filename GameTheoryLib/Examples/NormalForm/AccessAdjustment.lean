module

public import GameTheoryLib.Examples.NormalForm.RandomAccess
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Users of a shared channel adjust their probabilities

Several users share one channel. User `i` transmits with the probability `x i` and needs to be
successful with a probability of at least `ρ i > 0`. Again and again, all users change to the
smallest probability that is enough at present, or to one if nothing is enough (`adjust`).

- If the needs are possible, then there is a smallest solution, and each user is successful exactly
  as often as needed (`exists_isLeast_accessSolution`).
- If all users start at or below the smallest solution, then they find it (`tendsto_adjust`). For
  example, they can start with zero.
- From other starts, the users can stay in a state in which nobody is ever successful
  (`adjust_iterate_crowded`).
- For two users, the needs are possible if and only if `√ρ₁ + √ρ₂ ≤ 1` (`exists_two_users_iff`).
  For example, `ρ₁ + ρ₂ ≤ 1 / 2` is enough (`exists_two_users_of_add_le`).

## References

* `[LT11]`, §9.2.1.6
-/

namespace GameTheoryLib.Examples.AccessAdjustment

@[expose] public section

open Filter Finset Function RandomAccess Topology

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- With the probabilities `x`, each user is successful often enough.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.10). -/
def IsAccessSolution (ρ x : N → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, ρ i ≤ x i * silence x i

open Classical in
/-- Each user changes to the smallest probability that is enough if the others do not change. If
nothing is enough, then the user always transmits.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.16). -/
noncomputable def adjust (ρ x : N → ℝ) (i : N) : ℝ :=
  if ρ i ≤ silence x i then ρ i / silence x i else 1

variable {ρ x y : N → ℝ}

theorem silence_nonneg (hx : ∀ i, x i ≤ 1) (i : N) : 0 ≤ silence x i :=
  prod_nonneg fun j _ => sub_nonneg.2 (hx j)

/-- If the others transmit more, then there is less silence. -/
theorem silence_anti (hy : ∀ i, y i ≤ 1) (hxy : x ≤ y) (i : N) : silence y i ≤ silence x i :=
  prod_le_prod₀ (fun j _ => sub_nonneg.2 (hy j)) fun j _ => sub_le_sub_left (hxy j) 1

theorem adjust_mem (hρ : ∀ i, 0 < ρ i) (x : N → ℝ) (i : N) : adjust ρ x i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold adjust
  split_ifs with h
  · have h₁ := (hρ i).trans_le h
    exact ⟨(div_pos (hρ i) h₁).le, (div_le_one h₁).2 h⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- If all users transmit more now, then all users transmit more at the next step. -/
theorem adjust_mono (hρ : ∀ i, 0 < ρ i) (hy : ∀ i, y i ≤ 1) (hxy : x ≤ y) :
    adjust ρ x ≤ adjust ρ y := by
  intro i
  have h₁ := silence_anti hy hxy i
  by_cases h : ρ i ≤ silence y i
  · unfold adjust
    rw [ite_eq_left h, ite_eq_left (h.trans h₁)]
    exact div_le_div_of_nonneg_left (hρ i).le ((hρ i).trans_le h) h₁
  · exact (adjust_mem hρ x i).2.trans_eq (ite_eq_right h).symm

/-- For a solution, each user needs less than the silence of the others. -/
theorem IsAccessSolution.le_silence (h : IsAccessSolution ρ x) (i : N) : ρ i ≤ silence x i :=
  (h.2 i).trans (mul_le_of_le_one_left (silence_nonneg (fun j => (h.1 j).2) i) (h.1 i).2)

/-- At a solution, nobody has to transmit more. -/
theorem IsAccessSolution.adjust_le (hρ : ∀ i, 0 < ρ i) (h : IsAccessSolution ρ x) :
    adjust ρ x ≤ x := fun i => by
  unfold adjust
  rw [ite_eq_left (h.le_silence i)]
  exact (div_le_iff₀ ((hρ i).trans_le (h.le_silence i))).2 (h.2 i)

private theorem iterate_le (hρ : ∀ i, 0 < ρ i) (h : IsAccessSolution ρ y) (hxy : x ≤ y) (n : ℕ) :
    (adjust ρ)^[n] x ≤ y := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (adjust_mono hρ (fun i => (h.1 i).2) ih).trans (h.adjust_le hρ)

private theorem exists_limit (hρ : ∀ i, 0 < ρ i) (hsol : ∃ y, IsAccessSolution ρ y) :
    ∃ z, IsLeast {x | IsAccessSolution ρ x} z ∧ (∀ i, z i * silence z i = ρ i) ∧
      Tendsto (fun n => (adjust ρ)^[n] 0) atTop (𝓝 z) := by
  obtain ⟨y, hy⟩ := hsol
  let s : ℕ → N → ℝ := fun n => (adjust ρ)^[n] 0
  have hs₀ (n : ℕ) : 0 ≤ s n := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      intro i
      change 0 ≤ (adjust ρ)^[n + 1] 0 i
      rw [iterate_succ_apply']
      exact (adjust_mem hρ _ i).1
  have hsle {y : N → ℝ} (hy : IsAccessSolution ρ y) (n : ℕ) : s n ≤ y :=
    iterate_le hρ hy (fun i => (hy.1 i).1) n
  have hs₁ (n : ℕ) (i : N) : s n i ≤ 1 := (hsle hy n i).trans (hy.1 i).2
  have hmono : Monotone s := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact hs₀ 1
    | succ n ih =>
      change (adjust ρ)^[n + 1] 0 ≤ (adjust ρ)^[n + 1 + 1] 0
      rw [iterate_succ_apply', iterate_succ_apply' _ (n + 1)]
      exact adjust_mono hρ (hs₁ (n + 1)) ih
  let z : N → ℝ := fun i => ⨆ n, s n i
  have hbdd (i : N) : BddAbove (Set.range fun n => s n i) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hs₁ n i⟩
  have hlim : Tendsto s atTop (𝓝 z) := tendsto_pi_nhds.2 fun i =>
    tendsto_atTop_ciSup (fun _ _ h => hmono h i) (hbdd i)
  have hzy : z ≤ y := fun i => ciSup_le fun n => hsle hy n i
  have hpos (i : N) : 0 < silence z i :=
    ((hρ i).trans_le (hy.le_silence i)).trans_le (silence_anti (fun j => (hy.1 j).2) hzy i)
  have hcont (i : N) : Continuous fun x : N → ℝ => silence x i :=
    continuous_finsetProd _ fun j _ => continuous_const.sub (continuous_apply j)
  have hfix (i : N) : z i * silence z i = ρ i := by
    have h₁ : Tendsto (fun n => s (n + 1) i) atTop (𝓝 (z i)) :=
      ((tendsto_pi_nhds.1 hlim i).comp (tendsto_add_atTop_nat 1))
    have h₂ : Tendsto (fun n => ρ i / silence (s n) i) atTop (𝓝 (ρ i / silence z i)) :=
      tendsto_const_nhds.div (((hcont i).tendsto z).comp hlim) (hpos i).ne'
    have h₃ (n : ℕ) : s (n + 1) i = ρ i / silence (s n) i := by
      change (adjust ρ)^[n + 1] 0 i = _
      rw [iterate_succ_apply']
      exact ite_eq_left ((hy.le_silence i).trans
        (silence_anti (fun j => (hy.1 j).2) (hsle hy n) i))
    simp only [h₃] at h₁
    rw [tendsto_nhds_unique h₁ h₂, div_mul_cancel₀ _ (hpos i).ne']
  refine ⟨z, ⟨⟨fun i => ⟨(hs₀ 0 i).trans (le_ciSup (hbdd i) 0), (hzy i).trans (hy.1 i).2⟩,
    fun i => (hfix i).ge⟩, fun y' hy' i => ciSup_le fun n => hsle hy' n i⟩, hfix, hlim⟩

/-- **There is a smallest solution.** If the needs are possible, then one solution has the smallest
probability for each user. There, each user is successful exactly as often as needed.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.1.6,
the power-efficient solution. -/
theorem exists_isLeast_accessSolution (hρ : ∀ i, 0 < ρ i) (hsol : ∃ y, IsAccessSolution ρ y) :
    ∃ z, IsLeast {x | IsAccessSolution ρ x} z ∧ ∀ i, z i * silence z i = ρ i :=
  let ⟨z, h₁, h₂, _⟩ := exists_limit hρ hsol
  ⟨z, h₁, h₂⟩

/-- **The users find the smallest solution** if they do not start above it.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.1.6,
where this is claimed for each start. -/
theorem tendsto_adjust (hρ : ∀ i, 0 < ρ i) {z : N → ℝ}
    (hz : IsLeast {x | IsAccessSolution ρ x} z) (hx₀ : 0 ≤ x) (hxz : x ≤ z) :
    Tendsto (fun n => (adjust ρ)^[n] x) atTop (𝓝 z) := by
  obtain ⟨z', hz', -, hlim⟩ := exists_limit hρ ⟨z, hz.1⟩
  obtain rfl := hz.unique hz'
  have h₁ (n : ℕ) : (adjust ρ)^[n] 0 ≤ (adjust ρ)^[n] x := by
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact adjust_mono hρ (fun i => (iterate_le hρ hz.1 hxz n i).trans (hz.1.1 i).2) ih
  exact tendsto_pi_nhds.2 fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_pi_nhds.1 hlim i) tendsto_const_nhds (fun n => h₁ n i)
      fun n => iterate_le hρ hz.1 hxz n i

/-! ### Two users -/

/-- If two users start with too high probabilities, then both always transmit after one step, and
nobody is successful any more. But their needs are possible.

This is a counterexample to the convergence from each start in Lasaulce & Tembine, *Game Theory and
Learning for Wireless Networks* (2011), §9.2.1.6. There, the next step is not defined if there is no
silence. We let each user transmit always in this case. -/
theorem adjust_iterate_crowded (n : ℕ) :
    (adjust fun _ : Fin 2 => 1 / 10)^[n + 1] (fun _ => 19 / 20) = fun _ => 1 := by
  have h (c : ℝ) (i : Fin 2) : silence (fun _ => c) i = 1 - c := by
    rw [silence, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, pow_one]
  induction n with
  | zero =>
    funext i
    rw [iterate_one, adjust, h, ite_eq_right (by norm_num)]
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    funext i
    rw [adjust, h, ite_eq_right (by norm_num)]

/-- **When can two users be successful often enough?** This is possible if and only if the square
roots of the needs have at most the sum one. -/
theorem exists_two_users_iff {ρ : Fin 2 → ℝ} (hρ : 0 ≤ ρ) :
    (∃ x, IsAccessSolution ρ x) ↔ √(ρ 0) + √(ρ 1) ≤ 1 := by
  have h₀ (x : Fin 2 → ℝ) : silence x 0 = 1 - x 1 := by
    rw [silence, show (univ.erase (0 : Fin 2)) = {1} by decide, prod_singleton]
  have h₁ (x : Fin 2 → ℝ) : silence x 1 = 1 - x 0 := by
    rw [silence, show (univ.erase (1 : Fin 2)) = {0} by decide, prod_singleton]
  constructor
  · rintro ⟨x, hx, h⟩
    have key {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ≤ a * b) : √r ≤ (a + b) / 2 :=
      Real.sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg (a - b)]⟩
    have h₂ := key (hx 0).1 (sub_nonneg.2 (hx 1).2) ((h 0).trans_eq (by rw [h₀]))
    have h₃ := key (hx 1).1 (sub_nonneg.2 (hx 0).2) ((h 1).trans_eq (by rw [h₁]))
    linarith
  · intro h
    have h₂ := Real.sqrt_nonneg (ρ 0)
    have h₃ := Real.sqrt_nonneg (ρ 1)
    have h₄ : √(ρ 0) ≤ 1 := by linarith
    refine ⟨![√(ρ 0), 1 - √(ρ 0)], Fin.forall_fin_two.2 ⟨⟨h₂, h₄⟩,
      ⟨sub_nonneg.2 h₄, sub_le_self _ h₂⟩⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [h₀]
      simp [Real.mul_self_sqrt (hρ 0)]
    · rw [h₁]
      change ρ 1 ≤ (1 - √(ρ 0)) * (1 - √(ρ 0))
      nlinarith [Real.sq_sqrt (hρ 1)]

/-- Two users can be successful often enough if their needs have at most the sum `1 / 2`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.1.6,
where the sum is at most `1 / 4`. -/
theorem exists_two_users_of_add_le {ρ : Fin 2 → ℝ} (hρ : 0 ≤ ρ) (h : ρ 0 + ρ 1 ≤ 1 / 2) :
    ∃ x, IsAccessSolution ρ x :=
  (exists_two_users_iff hρ).2 (by
    nlinarith [Real.sq_sqrt (hρ 0), Real.sq_sqrt (hρ 1), sq_nonneg (√(ρ 0) - √(ρ 1)),
      Real.sqrt_nonneg (ρ 0), Real.sqrt_nonneg (ρ 1)])

end

end GameTheoryLib.Examples.AccessAdjustment
