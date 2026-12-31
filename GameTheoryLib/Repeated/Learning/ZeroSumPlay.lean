module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robinson's theorem for matrix games

Two players play a matrix game again and again. In each round, the row player chooses a row that is
best against the past columns, and the column player chooses a column that is best against the past
rows. This is *fictitious play*. The row player gets the entry of the matrix, and the column player
pays it.

Robinson proved that this procedure finds the value of the game and optimal strategies in the limit
(`MatrixGame.exists_forall_sum_sub_sum_le`): after enough rounds, no row is more than `ε` better on
average against the past columns than any column against the past rows. The number of rounds depends
only on the matrix, on `ε` and on the errors below, but not on the play.

The players may make errors: it is enough that each choice is best up to a constant for the *sum* of
the payoffs of the past rounds. So the result also holds if the players choose one after the other,
or if they get some news late.

The proof is the one of Robinson: *An iterative method of solving a game*, Annals of Mathematics 54
(1951). It uses induction on the size of the matrix.

Reference: Raghavan, *Zero-sum two-person games*, Handbook of Game Theory with Economic
Applications, Volume 2 (1994), Section 3, for the theorem, without a proof.
-/

namespace GameTheoryLib.MatrixGame

public section

variable {ι κ : Type*} {A : Matrix ι κ ℝ} {a b : ℝ} {R : Finset ι} {C : Finset κ} {T : ℕ}
  {V : ℕ → ι → ℝ} {U : ℕ → κ → ℝ} {r : ℕ → ι} {c : ℕ → κ}

/-- The players choose rows from `R` and columns from `C`. The number `V t i` is the total payoff of
the row `i` before the round `t`, and `U t j` is the total payment for the column `j`. At the start,
these numbers are arbitrary. Until the round `T`, all choices are best up to `b`. -/
private structure IsPlay (A : Matrix ι κ ℝ) (b : ℝ) (R : Finset ι) (C : Finset κ) (T : ℕ)
    (V : ℕ → ι → ℝ) (U : ℕ → κ → ℝ) (r : ℕ → ι) (c : ℕ → κ) : Prop where
  row_mem : ∀ t ≤ T, r t ∈ R
  col_mem : ∀ t ≤ T, c t ∈ C
  row_step : ∀ t i, V (t + 1) i = V t i + A i (c t)
  col_step : ∀ t j, U (t + 1) j = U t j + A (r t) j
  row_best : ∀ t ≤ T, ∀ i ∈ R, V t i ≤ V t (r t) + b
  col_best : ∀ t ≤ T, ∀ j ∈ C, U t (c t) ≤ U t j + b

/-- The payoff of the chosen row minus the payment for the chosen column. -/
private def gap (V : ℕ → ι → ℝ) (U : ℕ → κ → ℝ) (r : ℕ → ι) (c : ℕ → κ) (t : ℕ) : ℝ :=
  V t (r t) - U t (c t)

namespace IsPlay

/-- The rest of a play is a play. -/
private theorem shift {s : ℕ} (h : IsPlay A b R C (s + T) V U r c) :
    IsPlay A b R C T (fun t => V (s + t)) (fun t => U (s + t)) (fun t => r (s + t))
      fun t => c (s + t) where
  row_mem t ht := h.row_mem _ (by omega)
  col_mem t ht := h.col_mem _ (by omega)
  row_step t := h.row_step (s + t)
  col_step t := h.col_step (s + t)
  row_best t ht := h.row_best _ (by omega)
  col_best t ht := h.col_best _ (by omega)

/-- A shorter play. -/
private theorem mono {S : ℕ} (h : IsPlay A b R C T V U r c) (hS : S ≤ T) :
    IsPlay A b R C S V U r c where
  row_mem _ ht := h.row_mem _ (ht.trans hS)
  col_mem _ ht := h.col_mem _ (ht.trans hS)
  row_step := h.row_step
  col_step := h.col_step
  row_best _ ht := h.row_best _ (ht.trans hS)
  col_best _ ht := h.col_best _ (ht.trans hS)

private theorem row_eq (h : IsPlay A b R C T V U r c) (t : ℕ) (i : ι) :
    V t i = V 0 i + ∑ s ∈ Finset.range t, A i (c s) := by
  induction t with
  | zero => simp
  | succ t ih => rw [h.row_step, ih, Finset.sum_range_succ, add_assoc]

private theorem col_eq (h : IsPlay A b R C T V U r c) (t : ℕ) (j : κ) :
    U t j = U 0 j + ∑ s ∈ Finset.range t, A (r s) j := by
  induction t with
  | zero => simp
  | succ t ih => rw [h.col_step, ih, Finset.sum_range_succ, add_assoc]

private theorem abs_row_sub_le (h : IsPlay A b R C T V U r c) (ha : ∀ i j, |A i j| ≤ a) (t n : ℕ)
    (i : ι) : |V (t + n) i - V t i| ≤ a * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, h.row_step, add_sub_right_comm, Nat.cast_succ, mul_add, mul_one]
    exact (abs_add_le _ _).trans (add_le_add ih (ha _ _))

private theorem abs_col_sub_le (h : IsPlay A b R C T V U r c) (ha : ∀ i j, |A i j| ≤ a) (t n : ℕ)
    (j : κ) : |U (t + n) j - U t j| ≤ a * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, h.col_step, add_sub_right_comm, Nat.cast_succ, mul_add, mul_one]
    exact (abs_add_le _ _).trans (add_le_add ih (ha _ _))

/-- In a short time, the gap does not grow much. -/
private theorem gap_le_start (h : IsPlay A b R C T V U r c) (ha : ∀ i j, |A i j| ≤ a) :
    gap V U r c T ≤ gap V U r c 0 + 2 * b + 2 * (a * T) := by
  have h₁ := (abs_le.1 (h.abs_row_sub_le ha 0 T (r T))).2
  have h₂ := (abs_le.1 (h.abs_col_sub_le ha 0 T (c T))).1
  have h₃ := h.row_best 0 (Nat.zero_le _) _ (h.row_mem T le_rfl)
  have h₄ := h.col_best 0 (Nat.zero_le _) _ (h.col_mem T le_rfl)
  rw [zero_add] at h₁ h₂
  simp only [gap]
  linarith

/-- Suppose that all rows and columns were chosen in the last `L` rounds. Then the gap is small. -/
private theorem gap_le_of_forall_exists (h : IsPlay A b R C T V U r c) (ha : ∀ i j, |A i j| ≤ a)
    {L : ℕ} (hT : 0 < T) (hr : ∀ i ∈ R, ∃ n ≤ L, n ≤ T ∧ r (T - n) = i)
    (hc : ∀ j ∈ C, ∃ n ≤ L, n ≤ T ∧ c (T - n) = j) :
    gap V U r c T ≤ gap V U r c 0 + 4 * b + 4 * (a * L) := by
  have ha₀ : 0 ≤ a := (abs_nonneg _).trans (ha (r 0) (c 0))
  have hmul {n : ℕ} (hn : n ≤ L) : a * n ≤ a * L :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 hn) ha₀
  -- All rows have nearly the same total payoff, and so have all columns.
  have hV (i : ι) (hi : i ∈ R) : V T (r T) ≤ V T i + b + 2 * (a * L) := by
    obtain ⟨n, hn, hnT, rfl⟩ := hr i hi
    have h₁ := (abs_le.1 (h.abs_row_sub_le ha (T - n) n (r T))).2
    have h₂ := (abs_le.1 (h.abs_row_sub_le ha (T - n) n (r (T - n)))).1
    have h₃ := h.row_best (T - n) (Nat.sub_le _ _) _ (h.row_mem T le_rfl)
    rw [Nat.sub_add_cancel hnT] at h₁ h₂
    linarith [hmul hn]
  have hU (j : κ) (hj : j ∈ C) : U T j ≤ U T (c T) + b + 2 * (a * L) := by
    obtain ⟨n, hn, hnT, rfl⟩ := hc j hj
    have h₁ := (abs_le.1 (h.abs_col_sub_le ha (T - n) n (c T))).1
    have h₂ := (abs_le.1 (h.abs_col_sub_le ha (T - n) n (c (T - n)))).2
    have h₃ := h.col_best (T - n) (Nat.sub_le _ _) _ (h.col_mem T le_rfl)
    rw [Nat.sub_add_cancel hnT] at h₁ h₂
    linarith [hmul hn]
  -- The averages over the past choices agree, up to the numbers at the start.
  have hsum : ∑ t ∈ Finset.range T, (V T (r t) - V 0 (r t)) =
      ∑ t ∈ Finset.range T, (U T (c t) - U 0 (c t)) := by
    simp only [h.row_eq T, h.col_eq T, add_sub_cancel_left]
    exact Finset.sum_comm
  have hle : ∑ t ∈ Finset.range T, gap V U r c T ≤ ∑ t ∈ Finset.range T,
      ((V T (r t) - V 0 (r t)) - (U T (c t) - U 0 (c t)) +
        (gap V U r c 0 + 4 * b + 4 * (a * L))) := by
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' : t ≤ T := (Finset.mem_range.1 ht).le
    have h₁ := hV _ (h.row_mem t ht')
    have h₂ := hU _ (h.col_mem t ht')
    have h₃ := h.row_best 0 (Nat.zero_le _) _ (h.row_mem t ht')
    have h₄ := h.col_best 0 (Nat.zero_le _) _ (h.col_mem t ht')
    simp only [gap]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, sub_self, zero_add] at hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.2 hT)

end IsPlay

/-- The gap grows slower than each linear function of the time, for each choice of the rows `R` and
the columns `C`. -/
private theorem exists_forall_gap_le (ha : ∀ i j, |A i j| ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ∀ (R : Finset ι) (C : Finset κ), R.card + C.card = n → ∀ ε : ℝ, 0 < ε →
      ∃ S, ∀ T ≥ S, ∀ V U r c, IsPlay A b R C T V U r c →
        gap V U r c T ≤ gap V U r c 0 + ε * T := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R C hn ε hε
  -- After `L` rounds, the claim holds if a row or a column is not available.
  have hR (i : ι) (hi : i ∈ R) := ih _ (by
    have := Finset.card_erase_lt_of_mem hi
    omega) (R.erase i) C rfl (ε / 2) (half_pos hε)
  have hC (j : κ) (hj : j ∈ C) := ih _ (by
    have := Finset.card_erase_lt_of_mem hj
    omega) R (C.erase j) rfl (ε / 2) (half_pos hε)
  choose! f hf using hR
  choose! g hg using hC
  let L := R.sup f + C.sup g + 1
  have hfL (i : ι) (hi : i ∈ R) : f i ≤ L := by
    have := Finset.le_sup (f := f) hi
    omega
  have hgL (j : κ) (hj : j ∈ C) : g j ≤ L := by
    have := Finset.le_sup (f := g) hj
    omega
  let K : ℝ := 4 * b + 4 * (a * L)
  obtain ⟨S, hS⟩ := exists_nat_ge (2 * K / ε)
  refine ⟨S, fun T hT V U r c h => ?_⟩
  have ha₀ : 0 ≤ a := (abs_nonneg _).trans (ha (r 0) (c 0))
  -- Cut the time into blocks of the length `L`.
  have key (q : ℕ) : ∀ m < L, m + q * L ≤ T →
      gap V U r c (m + q * L) ≤ gap V U r c 0 + K + ε / 2 * (q * L : ℕ) := by
    induction q with
    | zero =>
      intro m hm hmT
      have h₁ := (h.mono (S := m) (by omega)).gap_le_start ha
      have h₂ : a * m ≤ a * L := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hm.le) ha₀
      have h₃ : 0 ≤ a * L := mul_nonneg ha₀ (Nat.cast_nonneg _)
      simp only [zero_mul, add_zero, Nat.cast_zero, mul_zero, K]
      linarith
    | succ q ihq =>
      intro m hm hmT
      have hsucc : m + (q + 1) * L = m + q * L + L := by ring
      rw [hsucc] at hmT ⊢
      have h₀ := ihq m hm (by omega)
      have h₁ := (h.mono hmT).shift
      have hcast : ((q + 1) * L : ℕ) = ((q * L : ℕ) : ℝ) + L := by push_cast; ring
      have hε' : 0 ≤ ε / 2 * ((q + 1) * L : ℕ) := mul_nonneg (half_pos hε).le (Nat.cast_nonneg _)
      by_cases hrow : ∃ i ∈ R, ∀ t ≤ L, r (m + q * L + t) ≠ i
      · -- A row was not chosen in this block.
        obtain ⟨i, hi, hne⟩ := hrow
        have h₂ := hf i hi L (hfL i hi) _ _ _ _ ({ h₁ with
          row_mem := fun t ht => Finset.mem_erase.2 ⟨hne t ht, h₁.row_mem t ht⟩
          row_best := fun t ht i hi => h₁.row_best t ht i (Finset.mem_of_mem_erase hi) } :
            IsPlay A b (R.erase i) C L _ _ _ _)
        rw [hcast]
        change gap V U r c (m + q * L + L) ≤ gap V U r c (m + q * L) + ε / 2 * L at h₂
        linarith
      by_cases hcol : ∃ j ∈ C, ∀ t ≤ L, c (m + q * L + t) ≠ j
      · -- A column was not chosen in this block.
        obtain ⟨j, hj, hne⟩ := hcol
        have h₂ := hg j hj L (hgL j hj) _ _ _ _ ({ h₁ with
          col_mem := fun t ht => Finset.mem_erase.2 ⟨hne t ht, h₁.col_mem t ht⟩
          col_best := fun t ht j hj => h₁.col_best t ht j (Finset.mem_of_mem_erase hj) } :
            IsPlay A b R (C.erase j) L _ _ _ _)
        rw [hcast]
        change gap V U r c (m + q * L + L) ≤ gap V U r c (m + q * L) + ε / 2 * L at h₂
        linarith
      -- All rows and all columns were chosen in this block.
      push Not at hrow hcol
      have h₂ := (h.mono hmT).gap_le_of_forall_exists ha (L := L) (by omega)
        (fun i hi => by
          obtain ⟨t, ht, hti⟩ := hrow i hi
          exact ⟨L - t, by omega, by omega, by rw [← hti]; congr 1; omega⟩)
        fun j hj => by
          obtain ⟨t, ht, htj⟩ := hcol j hj
          exact ⟨L - t, by omega, by omega, by rw [← htj]; congr 1; omega⟩
      simp only [K]
      linarith
  have hL : 0 < L := by omega
  have hdiv : T % L + T / L * L = T := by rw [mul_comm]; exact Nat.mod_add_div T L
  have h₁ := key (T / L) (T % L) (Nat.mod_lt T hL) hdiv.le
  rw [hdiv] at h₁
  have h₂ : ((T / L * L : ℕ) : ℝ) ≤ T := Nat.cast_le.2 (Nat.div_mul_le_self T L)
  have h₃ : K ≤ ε / 2 * T := by
    have h₄ : 2 * K / ε ≤ T := hS.trans (Nat.cast_le.2 hT)
    rw [div_le_iff₀ hε] at h₄
    linarith
  have h₄ := mul_le_mul_of_nonneg_left h₂ (half_pos hε).le
  linarith

/-- **Robinson's theorem.** Take a matrix game with finitely many rows and columns. In each round,
the row and the column are best up to `b` for the sum of the payoffs of the past rounds. Then after
enough rounds, the average payoff of each row against the past columns is at most the average
payment for each column against the past rows, plus `ε`. The number of rounds does not depend on the
play.

Reference: Raghavan, *Zero-sum two-person games*, Handbook of Game Theory with Economic
Applications, Volume 2 (1994), Section 3, without a proof. -/
theorem exists_forall_sum_sub_sum_le [Finite ι] [Finite κ] (A : Matrix ι κ ℝ) (b : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ S : ℕ, ∀ (r : ℕ → ι) (c : ℕ → κ),
      (∀ t i, ∑ s ∈ Finset.range t, A i (c s) ≤ ∑ s ∈ Finset.range t, A (r t) (c s) + b) →
      (∀ t j, ∑ s ∈ Finset.range t, A (r s) (c t) ≤ ∑ s ∈ Finset.range t, A (r s) j + b) →
      ∀ t ≥ S, ∀ i j,
        ∑ s ∈ Finset.range t, A i (c s) ≤ ∑ s ∈ Finset.range t, A (r s) j + ε * t := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨a, ha⟩ := (Set.finite_range fun p : ι × κ => |A p.1 p.2|).bddAbove
  have ha' (i : ι) (j : κ) : |A i j| ≤ a := ha ⟨(i, j), rfl⟩
  rcases lt_or_ge b 0 with hb | hb
  · exact ⟨0, fun r c hr => absurd (hr 0 (r 0)) (by simpa using hb)⟩
  obtain ⟨S₁, hS₁⟩ := exists_forall_gap_le ha' hb _ Finset.univ Finset.univ rfl (ε / 2)
    (half_pos hε)
  obtain ⟨S₂, hS₂⟩ := exists_nat_ge (4 * b / ε)
  refine ⟨max S₁ S₂, fun r c hr hc t ht i j => ?_⟩
  have h := hS₁ t ((le_max_left _ _).trans ht) (fun t i => ∑ s ∈ Finset.range t, A i (c s))
    (fun t j => ∑ s ∈ Finset.range t, A (r s) j) r c
    { row_mem := fun _ _ => Finset.mem_univ _
      col_mem := fun _ _ => Finset.mem_univ _
      row_step := fun t i => Finset.sum_range_succ _ _
      col_step := fun t j => Finset.sum_range_succ _ _
      row_best := fun t _ i _ => hr t i
      col_best := fun t _ j _ => hc t j }
  simp only [gap, Finset.range_zero, Finset.sum_empty, sub_self, zero_add] at h
  have h₁ : 4 * b / ε ≤ t := hS₂.trans (Nat.cast_le.2 ((le_max_right _ _).trans ht))
  rw [div_le_iff₀ hε] at h₁
  linarith [hr t i, hc t j]

end

end GameTheoryLib.MatrixGame
