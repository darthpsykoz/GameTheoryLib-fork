module

public import GameTheoryLib.NormalForm.ExpectedUtility

import GameTheoryLib.MathlibExtras.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When probabilities can describe what is more likely

A player says which of two events is more likely. When do these comparisons come from probabilities?
For finitely many states, the answer is a condition about lists of events. Take two lists of events
`A 1, …, A m` and `B 1, …, B m` such that each state is in the same number of events in both lists.
Then it is not possible that each `A j` is at least as likely as `B j`, and one of them is more
likely. Together with two simple conditions, this is also enough
(`isComparativeProbability_iff`).

The proof writes the comparisons as linear inequalities with rational numbers. If they have no
solution, then Farkas' lemma gives multipliers. After a multiplication with all denominators, these
are numbers of copies of the comparisons, and the copies are two lists that violate the condition.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §6, after Kraft, Pratt and Seidenberg (1959).
-/

namespace GameTheoryLib

public section

open Finset

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Finset S → Finset S → Prop}

/-- The conditions for comparisons of events. Here `P A B` says that `A` is more likely than `B`.
And `A` is at least as likely as `B` if `P A B` holds or `P B A` does not hold.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §6, S2, S3 and S4'. The chapter
asks for the last condition if there are at least two events in each list. -/
structure IsComparativeProbability (P : Finset S → Finset S → Prop) : Prop where
  /-- Something is more likely than nothing. -/
  nontrivial : P univ ∅
  /-- Nothing is not more likely than an event. -/
  nonneg : ∀ A, ¬ P ∅ A
  /-- If each state is in the same number of events in both lists, then the first list cannot be
  better. -/
  balanced : ∀ (m : ℕ) (A B : Fin m → Finset S) (k : Fin m), 2 ≤ m →
    (∀ s, #{j | s ∈ A j} = #{j | s ∈ B j}) →
    (∀ j, j ≠ k → P (A j) (B j) ∨ ¬ P (B j) (A j)) → ¬ P (A k) (B k)

/-- The sum of the probabilities of a list of events counts how often each state appears. -/
private theorem sum_list {ι : Type*} [Fintype ι] (A : ι → Finset S) (π : S → ℝ) :
    ∑ j, ∑ s ∈ A j, π s = ∑ s, (#{j | s ∈ A j} : ℝ) * π s := by
  calc ∑ j, ∑ s ∈ A j, π s = ∑ j, ∑ s, if s ∈ A j then π s else 0 := by simp
    _ = ∑ s, ∑ j, if s ∈ A j then π s else 0 := sum_comm
    _ = _ := sum_congr rfl fun s _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Comparisons that come from probabilities satisfy the conditions. -/
private theorem isComparativeProbability_of_lotteries {π : S → ℝ} (hπ : π ∈ lotteries S)
    (h : ∀ A B, P A B ↔ ∑ s ∈ B, π s < ∑ s ∈ A, π s) : IsComparativeProbability P := by
  refine ⟨?_, fun A hA => ?_, fun m A B k _ hAB hj hk => ?_⟩
  · rw [h, hπ.2]
    simp
  · rw [h, sum_empty] at hA
    exact hA.not_ge (sum_nonneg fun s _ => hπ.1 s)
  · have h₁ : ∑ j, ∑ s ∈ A j, π s = ∑ j, ∑ s ∈ B j, π s := by
      simp only [sum_list, hAB]
    refine h₁.not_gt (sum_lt_sum (fun j _ => ?_) ⟨k, mem_univ k, (h _ _).mp hk⟩)
    by_cases hjk : j = k
    · subst hjk
      exact ((h _ _).mp hk).le
    · rcases hj j hjk with h' | h'
      · exact ((h _ _).mp h').le
      · exact not_lt.mp fun h'' => h' ((h _ _).mpr h'')

namespace IsComparativeProbability

variable (h : IsComparativeProbability P)

include h

/-- The condition for lists, with any finite set of indices. -/
private theorem not_of_balanced {ι : Type*} [Fintype ι] (A B : ι → Finset S) (k : ι)
    (hAB : ∀ s, #{j | s ∈ A j} = #{j | s ∈ B j}) (hj : ∀ j, P (A j) (B j) ∨ ¬ P (B j) (A j)) :
    ¬ P (A k) (B k) := by
  -- Add one more pair of equal events, so that there are at least two.
  let e := Fintype.equivFin (Option ι)
  let A' (j : Option ι) : Finset S := j.elim ∅ A
  let B' (j : Option ι) : Finset S := j.elim ∅ B
  have hcard (C : ι → Finset S) (s : S) :
      #{j | s ∈ (fun j : Option ι => j.elim ∅ C) (e.symm j)} = #{j | s ∈ C j} := by
    simp only [card_filter]
    rw [Equiv.sum_comp e.symm fun j : Option ι => if s ∈ j.elim ∅ C then 1 else 0]
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, notMem_empty, ite_false, zero_add]
    exact sum_congr rfl fun i _ => by congr
  have h₁ := h.balanced _ (fun j => A' (e.symm j)) (fun j => B' (e.symm j)) (e (some k))
    (by
      rw [Fintype.card_option]
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨k⟩
      lia)
    (fun s => (hcard A s).trans ((hAB s).trans (hcard B s).symm)) fun j _ => by
      cases e.symm j with
      | none => exact .inr (h.nonneg ∅)
      | some i => exact hj i
  simpa [A', B'] using h₁

private theorem asymm {A B : Finset S} (hAB : P A B) : ¬ P B A := fun hBA => by
  refine h.not_of_balanced ![A, B] ![B, A] 0 (fun s => ?_) (fun j => ?_) hAB
  · simp only [card_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact add_comm _ _
  · fin_cases j
    exacts [.inl hAB, .inl hBA]

/-- There are rational numbers that describe the comparisons. -/
private theorem exists_rat : ∃ x : S → ℚ, ∀ A B : Finset S,
    (P A B → ∑ s ∈ B, x s + 1 ≤ ∑ s ∈ A, x s) ∧ (¬ P B A → ∑ s ∈ B, x s ≤ ∑ s ∈ A, x s) := by
  classical
  let I := {q : Finset S × Finset S // ¬ P q.2 q.1}
  let val (A : Finset S) : (S → ℚ) →ₗ[ℚ] ℚ := ∑ s ∈ A, LinearMap.proj s
  have hval (A : Finset S) (x : S → ℚ) : val A x = ∑ s ∈ A, x s := by simp [val]
  by_cases hex : ∃ x, ∀ q : I, (if P q.1.1 q.1.2 then (1 : ℚ) else 0) ≤ (val q.1.1 - val q.1.2) x
  · obtain ⟨x, hx⟩ := hex
    refine ⟨x, fun A B => ⟨fun hAB => ?_, fun hBA => ?_⟩⟩
    · have := hx ⟨(A, B), h.asymm hAB⟩
      simp only [hAB, ite_true, LinearMap.sub_apply, hval] at this
      linarith
    · have := hx ⟨(A, B), hBA⟩
      simp only [LinearMap.sub_apply, hval] at this
      have h₀ : (0 : ℚ) ≤ if P A B then 1 else 0 := by split_ifs <;> norm_num
      linarith
  exfalso
  obtain ⟨l, hl, h₀, h₁⟩ := MathlibExtras.not_exists_forall_le_iff.mp hex
  -- Multiply with all denominators.
  let D : ℕ := ∏ q, (l q).den
  have hD : 0 < D := prod_pos fun q _ => (l q).den_pos
  have hint (q : I) : ∃ k : ℕ, (k : ℚ) = D * l q := by
    obtain ⟨c, hc⟩ := dvd_prod_of_mem (fun q => (l q).den) (mem_univ q)
    have hnum : ((l q).num.toNat : ℚ) = (l q).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hl q))
    refine ⟨c * (l q).num.toNat, ?_⟩
    rw [show D = (l q).den * c from hc]
    push_cast
    rw [hnum, ← Rat.mul_den_eq_num]
    ring
  choose k hk using hint
  obtain ⟨q, hq, hPq⟩ : ∃ q : I, 0 < k q ∧ P q.1.1 q.1.2 := by
    by_contra! hcon
    refine one_ne_zero (h₁.symm.trans (sum_eq_zero fun q _ => ?_))
    by_cases hP : P q.1.1 q.1.2
    · have : k q = 0 := by
        by_contra h'
        exact hcon q (Nat.pos_of_ne_zero h') hP
      have h₂ := hk q
      rw [this, Nat.cast_zero, zero_eq_mul] at h₂
      rw [h₂.resolve_left (by positivity), zero_mul]
    · simp [hP]
  -- Each comparison appears `k q` times in the lists.
  refine h.not_of_balanced (ι := Σ q : I, Fin (k q)) (fun j => j.1.1.1) (fun j => j.1.1.2)
    ⟨q, ⟨0, hq⟩⟩ (fun s => ?_) (fun j => .inr j.1.2) hPq
  have hcount (C : I → Finset S) : ((#{j : Σ q : I, Fin (k q) | s ∈ C j.1} : ℕ) : ℚ) =
      D * ∑ q, l q * if s ∈ C q then 1 else 0 := by
    rw [card_filter, Fintype.sum_sigma]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hk, mul_assoc]
  have hsingle (A : Finset S) : ∑ s' ∈ A, Pi.single s (1 : ℚ) s' = if s ∈ A then 1 else 0 := by
    simp [Pi.single_apply]
  have h₂ := LinearMap.congr_fun h₀ (Pi.single s 1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, hval, smul_eq_mul,
    LinearMap.zero_apply, mul_sub, sum_sub_distrib, hsingle] at h₂
  have h₃ := (hcount fun q => q.1.1).trans ((congrArg ((D : ℚ) * ·) (sub_eq_zero.mp h₂)).trans
    (hcount fun q => q.1.2).symm)
  exact_mod_cast h₃

/-- There are probabilities that describe the comparisons. -/
private theorem exists_lotteries :
    ∃ π ∈ lotteries S, ∀ A B, P A B ↔ ∑ s ∈ B, π s < ∑ s ∈ A, π s := by
  obtain ⟨x, hx⟩ := h.exists_rat
  have hx₀ (s : S) : 0 ≤ x s := by simpa using (hx {s} ∅).2 (h.nonneg _)
  have hpos : 0 < ∑ s, x s := by
    have := (hx univ ∅).1 h.nontrivial
    rw [sum_empty] at this
    linarith
  have hsum (A : Finset S) : ∑ s ∈ A, ((x s / ∑ s, x s : ℚ) : ℝ) =
      ((∑ s ∈ A, x s) / ∑ s, x s : ℚ) := by
    rw [sum_div]
    push_cast
    rfl
  refine ⟨fun s => ((x s / ∑ s, x s : ℚ) : ℝ), ⟨fun s => ?_, ?_⟩, fun A B => ?_⟩
  · exact Rat.cast_nonneg.mpr (div_nonneg (hx₀ s) hpos.le)
  · rw [hsum, div_self hpos.ne', Rat.cast_one]
  · rw [hsum, hsum, Rat.cast_lt, div_lt_div_iff_of_pos_right hpos]
    refine ⟨fun hAB => ?_, fun hlt => by_contra fun hAB => ?_⟩
    · linarith [(hx A B).1 hAB]
    · exact hlt.not_ge ((hx B A).2 hAB)

end IsComparativeProbability

/-- **When probabilities describe what is more likely.** There are probabilities of the states such
that `A` is more likely than `B` if and only if it has the larger probability, if and only if the
comparisons satisfy the three conditions.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 6.2, after Kraft, Pratt
and Seidenberg (1959). -/
theorem isComparativeProbability_iff : IsComparativeProbability P ↔
    ∃ π ∈ lotteries S, ∀ A B, P A B ↔ ∑ s ∈ B, π s < ∑ s ∈ A, π s :=
  ⟨fun h => h.exists_lotteries, fun ⟨_, hπ, h⟩ => isComparativeProbability_of_lotteries hπ h⟩

end

end GameTheoryLib
