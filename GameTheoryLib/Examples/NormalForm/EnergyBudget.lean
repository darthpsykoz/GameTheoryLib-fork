module

public import GameTheoryLib.Examples.NormalForm.RandomAccess
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Users of a shared channel who have a limited amount of energy

Several users share one channel for `T` time slots. User `i` transmits in the slot `t` with the
probability `x t i`. Each transmission needs one unit of energy, and user `i` has the energy `E i`
on average. Each user wants as many successful transmissions as possible.

- All users together have at most `T` successful transmissions, and they only have `T` if exactly
  one user transmits in each slot (`sum_payoff_eq_iff`). We call this a schedule.
- No group of users can leave a schedule such that each user of the group gains
  (`isStrongEquilibrium_schedule`).
- There is a schedule within the budgets if and only if `T ≤ ∑ i, ⌊E i⌋`
  (`exists_isFeasible_schedule_iff`).
- If all users have the same energy `e ≤ T`, then it is also an equilibrium that they always
  transmit with the probability `e / T` (`isEquilibrium_const`). But this wastes slots
  (`sum_payoff_const_lt`).
- With enough energy, there are at least `K ^ T` strong equilibria that are Pareto efficient
  (`exists_many_equilibria`).

## References

* `[LT11]`, §9.4
-/

namespace GameTheoryLib.Examples.EnergyBudget

@[expose] public section

open Finset Function RandomAccess

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ℕ}

/-- The expected number of successful transmissions of user `i`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.55). -/
def payoff (x : Fin T → N → ℝ) (i : N) : ℝ :=
  ∑ t, x t i * silence (x t) i

/-- The probabilities are possible, and each user has enough energy.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(9.56) and (9.57). -/
def IsFeasible (E : N → ℝ) (x : Fin T → N → ℝ) : Prop :=
  (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, ∑ t, x t i ≤ E i

/-- No user gains by a change that this user has enough energy for. -/
def IsEquilibrium (E : N → ℝ) (x : Fin T → N → ℝ) : Prop :=
  IsFeasible E x ∧ ∀ i y, IsFeasible E y → (∀ t, ∀ j ≠ i, y t j = x t j) → payoff y i ≤ payoff x i

/-- No group can change its probabilities such that each user of the group gains. -/
def IsStrongEquilibrium (E : N → ℝ) (x : Fin T → N → ℝ) : Prop :=
  IsFeasible E x ∧ ∀ S : Finset N, S.Nonempty → ∀ y, IsFeasible E y →
    (∀ t, ∀ j ∉ S, y t j = x t j) → ∃ i ∈ S, payoff y i ≤ payoff x i

/-- No other possible choice is at least as good for all users and better for one user. -/
def IsParetoEfficient (E : N → ℝ) (x : Fin T → N → ℝ) : Prop :=
  IsFeasible E x ∧ ∀ y : Fin T → N → ℝ, IsFeasible E y →
    (∀ i, payoff x i ≤ payoff y i) → payoff y = payoff x

/-- In the slot `t`, only the user `f t` transmits.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definition 193. -/
def schedule (f : Fin T → N) (t : Fin T) (i : N) : ℝ :=
  if f t = i then 1 else 0

variable {E : N → ℝ} {x : Fin T → N → ℝ}

theorem IsStrongEquilibrium.isEquilibrium (h : IsStrongEquilibrium E x) : IsEquilibrium E x := by
  refine ⟨h.1, fun i y hy hyx => ?_⟩
  obtain ⟨j, hj, h₁⟩ := h.2 {i} (singleton_nonempty i) y hy fun t j hj =>
    hyx t j (notMem_singleton.1 hj)
  obtain rfl := mem_singleton.1 hj
  exact h₁

/-! ### One slot -/

private theorem silence_mem {z : N → ℝ} (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (i : N) :
    silence z i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun j _ => sub_nonneg.2 (hz j).2,
    prod_le_one₀ (fun j _ => sub_nonneg.2 (hz j).2) fun j _ => sub_le_self _ (hz j).1⟩

/-- One slot is successful, or empty, or lost in a collision. -/
theorem sum_success_add_le {z : N → ℝ} (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, z i * silence z i + ∏ i, (1 - z i) ≤ 1 := by
  have h₁ : ∑ s ∈ (univ : Finset N).powerset, (∏ i ∈ s, z i) * ∏ i ∈ univ \ s, (1 - z i) = 1 := by
    rw [← prod_add]
    simp
  let e : N ↪ Finset N := ⟨singleton, singleton_injective⟩
  have h₂ : (∅ : Finset N) ∉ univ.map e := by simp [e]
  have h₃ : insert (∅ : Finset N) (univ.map e) ⊆ univ.powerset :=
    fun s _ => mem_powerset.2 (subset_univ s)
  refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg h₃ fun s _ _ =>
    mul_nonneg (prod_nonneg fun i _ => (hz i).1)
      (prod_nonneg fun i _ => sub_nonneg.2 (hz i).2)).trans_eq h₁)
  rw [sum_insert h₂, sum_map, add_comm]
  simp [silence, sdiff_singleton_eq_erase, e]

/-- A slot is always successful if and only if one user transmits and all others are silent. -/
theorem sum_success_eq_one_iff {z : N → ℝ} (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, z i * silence z i = 1 ↔ ∃ j, z = fun i => if j = i then 1 else 0 := by
  constructor
  · intro h
    have h₁ : ∏ i, (1 - z i) = 0 := le_antisymm (by linarith [sum_success_add_le hz])
      (prod_nonneg fun i _ => sub_nonneg.2 (hz i).2)
    obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.1 h₁
    have h₂ : ∑ i, z i * silence z i = silence z j := by
      rw [sum_eq_single j (fun i _ hij => ?_) (by simp), ← sub_eq_zero.1 hj, one_mul]
      rw [silence, prod_eq_zero (mem_erase.2 ⟨hij.symm, mem_univ j⟩) hj, mul_zero]
    refine ⟨j, funext fun i => ?_⟩
    split_ifs with hij
    · rw [← hij, ← sub_eq_zero.1 hj]
    · have h₃ : silence z j ≤ 1 - z i := by
        rw [silence, ← mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hij, mem_univ i⟩)]
        exact mul_le_of_le_one_right (sub_nonneg.2 (hz i).2)
          (prod_le_one₀ (fun j _ => sub_nonneg.2 (hz j).2) fun j _ => sub_le_self _ (hz j).1)
      exact le_antisymm (by linarith) (hz i).1
  · rintro ⟨j, rfl⟩
    rw [sum_eq_single j (fun i _ hij => by simp [hij.symm]) (by simp)]
    simp only [↓reduceIte, one_mul, silence]
    exact prod_eq_one fun i hi => by simp [(ne_of_mem_erase hi).symm]

/-! ### Schedules -/

theorem sum_payoff (x : Fin T → N → ℝ) :
    ∑ i, payoff x i = ∑ t, ∑ i, x t i * silence (x t) i :=
  sum_comm

/-- All users together have at most `T` successful transmissions. -/
theorem sum_payoff_le (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) : ∑ i, payoff x i ≤ T := by
  rw [sum_payoff]
  refine (sum_le_card_nsmul univ _ 1 fun t _ => ?_).trans_eq (by simp)
  linarith [sum_success_add_le (hx t),
    prod_nonneg (s := univ) fun i _ => sub_nonneg.2 (hx t i).2]

/-- **The schedules are the best choices for all users together.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.4,
problem (9.60). -/
theorem sum_payoff_eq_iff (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, payoff x i = T ↔ ∃ f, x = schedule f := by
  have h₁ (t : Fin T) : ∑ i, x t i * silence (x t) i ≤ 1 := by
    linarith [sum_success_add_le (hx t),
      prod_nonneg (s := univ) fun i _ => sub_nonneg.2 (hx t i).2]
  have h₂ : (T : ℝ) = ∑ _t : Fin T, (1 : ℝ) := by simp
  rw [sum_payoff, h₂, sum_eq_sum_iff_of_le fun t _ => h₁ t]
  simp only [mem_univ, forall_const, sum_success_eq_one_iff (hx _)]
  rw [Classical.skolem]
  exact exists_congr fun f => funext_iff.symm

omit [Fintype N] in
theorem schedule_mem (f : Fin T → N) (t : Fin T) (i : N) : schedule f t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold schedule
  split_ifs <;> simp

omit [Fintype N] in
/-- The energy that user `i` needs for a schedule. -/
theorem sum_schedule (f : Fin T → N) (i : N) : ∑ t, schedule f t i = #{t | f t = i} := by
  simp [schedule]

/-- In a schedule, all transmissions are successful. -/
theorem payoff_schedule (f : Fin T → N) (i : N) : payoff (schedule f) i = #{t | f t = i} := by
  rw [← sum_schedule, payoff]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : f t = i
  · rw [silence, prod_eq_one fun j hj => ?_, mul_one]
    rw [schedule, ite_eq_right (h.trans_ne (ne_of_mem_erase hj).symm), sub_zero]
  · rw [schedule, ite_eq_right h, zero_mul]

omit [Fintype N] in
theorem isFeasible_schedule_iff {f : Fin T → N} :
    IsFeasible E (schedule f) ↔ ∀ i, (#{t | f t = i} : ℝ) ≤ E i := by
  simp only [IsFeasible, sum_schedule, and_iff_right (schedule_mem f)]

/-- No user can have more successful transmissions than units of energy. So a schedule needs the
smallest amount of energy for its payoffs. -/
theorem payoff_le_energy (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) (i : N) :
    payoff x i ≤ ∑ t, x t i :=
  sum_le_sum fun t _ => mul_le_of_le_one_right (hx t i).1 (silence_mem (hx t) i).2

/-- **When is there a schedule?** The whole units of energy must be enough for all slots. -/
theorem exists_isFeasible_schedule_iff (hE : ∀ i, 0 ≤ E i) :
    (∃ f : Fin T → N, IsFeasible E (schedule f)) ↔ T ≤ ∑ i, ⌊E i⌋₊ := by
  simp only [isFeasible_schedule_iff, ← Nat.le_floor_iff (hE _)]
  constructor
  · rintro ⟨f, hf⟩
    calc T = #(univ : Finset (Fin T)) := by simp
      _ = ∑ i, #{t | f t = i} := card_eq_sum_card_fiberwise fun t _ => mem_univ (f t)
      _ ≤ ∑ i, ⌊E i⌋₊ := sum_le_sum fun i _ => hf i
  · intro h
    obtain ⟨g⟩ : Nonempty (Fin T ↪ Σ i, Fin ⌊E i⌋₊) :=
      Embedding.nonempty_of_card_le (by simpa using h)
    refine ⟨fun t => (g t).1, fun i => ?_⟩
    calc #{t | (g t).1 = i} = #(({t | (g t).1 = i} : Finset (Fin T)).map g) := (card_map g).symm
      _ ≤ #((univ : Finset (Fin ⌊E i⌋₊)).map
            (Embedding.sigmaMk (β := fun i => Fin ⌊E i⌋₊) i)) := by
          refine card_le_card fun p hp => ?_
          obtain ⟨t, ht, rfl⟩ := mem_map.1 hp
          obtain ⟨-, rfl⟩ := mem_filter.1 ht
          exact mem_map.2 ⟨(g t).2, mem_univ _, rfl⟩
      _ = ⌊E i⌋₊ := by simp

/-- **No group can leave a schedule** such that each user of the group gains.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.4, after
Altman et al. (2009). -/
theorem isStrongEquilibrium_schedule {f : Fin T → N} (hf : IsFeasible E (schedule f)) :
    IsStrongEquilibrium E (schedule f) := by
  refine ⟨hf, fun S hS y hy hyf => ?_⟩
  by_contra! h
  refine (sum_lt_sum_of_nonempty hS h).not_ge ?_
  simp only [payoff]
  rw [sum_comm, sum_comm (s := S)]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : f t ∈ S
  · have h₁ : ∑ i ∈ S, schedule f t i * silence (schedule f t) i = 1 := by
      have h₂ := (sum_success_eq_one_iff (schedule_mem f t)).2 ⟨f t, rfl⟩
      rw [← h₂]
      refine sum_subset (subset_univ S) fun i _ hi => ?_
      rw [schedule, ite_eq_right fun h => hi ((show f t = i from h) ▸ ht), zero_mul]
    rw [h₁]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ =>
      mul_nonneg (hy.1 t i).1 (silence_mem (hy.1 t) i).1).trans ?_
    linarith [sum_success_add_le (hy.1 t),
      prod_nonneg (s := univ) fun i _ => sub_nonneg.2 (hy.1 t i).2]
  · refine (sum_eq_zero fun i hi => ?_).trans_le (sum_nonneg fun i _ =>
      mul_nonneg (schedule_mem f t i).1 (silence_mem (schedule_mem f t) i).1)
    have hne : f t ≠ i := fun h => ht (h ▸ hi)
    rw [silence, prod_eq_zero (mem_erase.2 ⟨hne, mem_univ (f t)⟩), mul_zero]
    rw [hyf t _ ht, schedule, ite_eq_left rfl, sub_self]

/-- A schedule is Pareto efficient. -/
theorem isParetoEfficient_schedule {f : Fin T → N} (hf : IsFeasible E (schedule f)) :
    IsParetoEfficient E (schedule f) := by
  refine ⟨hf, fun y hy h => funext fun i => (h i).antisymm' (le_of_not_gt fun hi => ?_)⟩
  have h₁ := sum_lt_sum (fun j _ => h j) ⟨i, mem_univ i, hi⟩
  rw [(sum_payoff_eq_iff hf.1).2 ⟨f, rfl⟩] at h₁
  exact h₁.not_ge (sum_payoff_le hy.1)

/-! ### The same probability in each slot -/

/-- **All users can spread their energy equally.** If all have the energy `e ≤ T`, then it is an
equilibrium that each user transmits with the probability `e / T` in each slot.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.4, after
Altman et al. (2009). -/
theorem isEquilibrium_const {e : ℝ} (he : 0 ≤ e) (heT : e ≤ T) :
    IsEquilibrium (fun _ : N => e) fun (_ : Fin T) _ => e / T := by
  have h₀ (t : Fin T) : (0 : ℝ) < T := Nat.cast_pos.2 (Fin.pos t)
  have hx : ∀ (t : Fin T) (i : N), e / T ∈ Set.Icc (0 : ℝ) 1 := fun t _ =>
    ⟨div_nonneg he (h₀ t).le, (div_le_one (h₀ t)).2 heT⟩
  have h₁ : ∑ _t : Fin T, e / T = e := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simpa using (le_antisymm (by simpa using heT) he).symm
    · have := (Nat.cast_pos (α := ℝ)).2 hT
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  refine ⟨⟨hx, fun _ => h₁.le⟩, fun i y hy hyx => ?_⟩
  have h₂ (t : Fin T) : silence (y t) i = silence (fun _ => e / T) i :=
    prod_congr rfl fun j hj => by rw [hyx t j (ne_of_mem_erase hj)]
  simp only [payoff, h₂]
  rw [← sum_mul, ← sum_mul, h₁]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine (mul_nonneg he ?_).trans' (le_of_eq (by simp))
    exact prod_nonneg fun j _ => by simp
  · exact mul_le_mul_of_nonneg_right (hy.2 i) (silence_mem (hx ⟨0, hT⟩) i).1

/-- If two or more users always transmit with the same probability, then slots are lost. -/
theorem sum_payoff_const_lt [Nontrivial N] (hT : 0 < T) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, payoff (fun (_ : Fin T) (_ : N) => p) i < T := by
  refine (sum_payoff_le fun _ _ => hp).lt_of_ne fun h => ?_
  obtain ⟨f, hf⟩ := (sum_payoff_eq_iff fun _ _ => hp).1 h
  obtain ⟨j, hj⟩ := exists_ne (f ⟨0, hT⟩)
  have h₁ := congr_fun (congr_fun hf ⟨0, hT⟩) (f ⟨0, hT⟩)
  have h₂ := congr_fun (congr_fun hf ⟨0, hT⟩) j
  rw [schedule, ite_eq_left rfl] at h₁
  rw [schedule, ite_eq_right hj.symm] at h₂
  linarith

/-- **With enough energy, a user always transmits** if this can be successful. So there is no
equilibrium in which all probabilities are between zero and one.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.4, after
Altman et al. (2009). -/
theorem IsEquilibrium.eq_one_or (h : IsEquilibrium E x) {i : N} (hE : T ≤ E i) (t : Fin T) :
    x t i = 1 ∨ silence (x t) i = 0 := by
  by_contra! h₀
  have h₁ : 0 < silence (x t) i := (silence_mem (h.1.1 t) i).1.lt_of_ne h₀.2.symm
  have h₂ : x t i < 1 := (h.1.1 t i).2.lt_of_ne h₀.1
  let y : Fin T → N → ℝ := fun s => if s = t then update (x s) i 1 else x s
  have hyx (s : Fin T) (j : N) (hj : j ≠ i) : y s j = x s j := by
    simp only [y]
    split_ifs <;> simp [hj]
  have hy₁ (s : Fin T) (j : N) : y s j ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [y]
    split_ifs
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using h.1.1 s j
    · exact h.1.1 s j
  have hy₂ (j : N) : ∑ s, y s j ≤ E j := by
    rcases eq_or_ne j i with rfl | hj
    · exact ((sum_le_card_nsmul univ _ 1 fun s _ => (hy₁ s j).2).trans_eq (by simp)).trans hE
    · simpa only [hyx _ j hj] using h.1.2 j
  have hsil (s : Fin T) : silence (y s) i = silence (x s) i :=
    prod_congr rfl fun j hj => by rw [hyx s j (ne_of_mem_erase hj)]
  refine (h.2 i y ⟨hy₁, hy₂⟩ hyx).not_gt (sum_lt_sum (fun s _ => ?_) ⟨t, mem_univ t, ?_⟩)
  · rw [hsil]
    refine mul_le_mul_of_nonneg_right ?_ (silence_mem (h.1.1 s) i).1
    simp only [y]
    split_ifs
    · simpa using (h.1.1 s i).2
    · exact le_rfl
  · rw [hsil]
    refine mul_lt_mul_of_pos_right ?_ h₁
    simpa [y] using h₂

/-! ### How many equilibria? -/

omit [Fintype N] in
theorem schedule_injective : Injective (schedule : (Fin T → N) → Fin T → N → ℝ) := by
  intro f g h
  funext t
  have h₁ := congr_fun (congr_fun h t) (g t)
  by_contra hne
  rw [schedule, schedule, ite_eq_left rfl, ite_eq_right hne] at h₁
  exact zero_ne_one h₁

/-- **There are many equilibria.** If each of `K` users has enough energy for all slots, then there
are at least `K ^ T` strong equilibria that are Pareto efficient. -/
theorem exists_many_equilibria (hE : ∀ i, T ≤ E i) :
    ∃ F : Finset (Fin T → N → ℝ), (∀ x ∈ F, IsStrongEquilibrium E x ∧ IsParetoEfficient E x) ∧
      #F = Fintype.card N ^ T := by
  have h₁ (f : Fin T → N) : IsFeasible E (schedule f) := isFeasible_schedule_iff.2 fun i =>
    (Nat.cast_le.2 ((card_le_univ _).trans_eq (Fintype.card_fin T))).trans (hE i)
  refine ⟨univ.map ⟨schedule, schedule_injective⟩, fun x hx => ?_, by simp⟩
  obtain ⟨f, -, rfl⟩ := mem_map.1 hx
  exact ⟨isStrongEquilibrium_schedule (h₁ f), isParetoEfficient_schedule (h₁ f)⟩

end

end GameTheoryLib.Examples.EnergyBudget
