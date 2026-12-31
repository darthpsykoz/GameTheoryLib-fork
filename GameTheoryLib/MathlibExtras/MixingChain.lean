module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.Real

/-!
# Finite Markov chains that forget the start

A Markov chain on a finite set stays at each state with a positive probability, and it can go from
each state to each other state. Then its law converges to the stationary law from every start. In
particular, there is only one stationary law.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter
open scoped Topology Matrix

variable {S : Type*} {P : S → StdSimplex ℝ S}

section Finite

variable [Fintype S]

/-- The matrix of the transition probabilities. -/
private noncomputable def kernel (P : S → StdSimplex ℝ S) : Matrix S S ℝ :=
  Matrix.of fun s t => (P s).weights t

variable [DecidableEq S]

private theorem kernel_pow_nonneg (n : ℕ) (s t : S) : 0 ≤ (kernel P ^ n) s t := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih u) ((P u).weights_nonneg t)

private theorem sum_kernel_pow (n : ℕ) (s : S) : ∑ t, (kernel P ^ n) s t = 1 := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [← ih]
    exact Finset.sum_congr rfl fun u _ => by
      rw [show ∑ t, kernel P u t = 1 from (P u).total_of_fintype, mul_one]

private theorem weights_iterate (p : StdSimplex ℝ S) (n : ℕ) (t : S) :
    (((fun q : StdSimplex ℝ S => q.iConvexComb P)^[n]) p).weights t =
      ∑ s, p.weights s * (kernel P ^ n) s t := by
  induction n generalizing t with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
    simp only [ih, pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

private theorem kernel_pow_pos_succ (h : ∀ s, 0 < (P s).weights s) {n : ℕ} {s t : S}
    (hn : 0 < (kernel P ^ n) s t) : 0 < (kernel P ^ (n + 1)) s t := by
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_pos' (fun u _ => mul_nonneg (kernel_pow_nonneg n s u) ((P u).weights_nonneg t))
    ⟨t, Finset.mem_univ t, mul_pos hn (h t)⟩

/-- After some number of steps, all states have a positive probability from every start. -/
private theorem exists_forall_kernel_pow_pos (h : ∀ s, 0 < (P s).weights s)
    (hirr : ∀ s t, Relation.ReflTransGen (fun s t => 0 < (P s).weights t) s t) :
    ∃ n, ∀ s t, 0 < (kernel P ^ n) s t := by
  have hone (s t : S) : ∃ n, 0 < (kernel P ^ n) s t := by
    induction hirr s t with
    | refl => exact ⟨0, by simp⟩
    | @tail u v _ huv ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun w _ => mul_nonneg (kernel_pow_nonneg n s w) ((P w).weights_nonneg v))
        ⟨u, Finset.mem_univ u, mul_pos hn huv⟩
  choose n hn using hone
  refine ⟨∑ s, ∑ t, n s t, fun s t => ?_⟩
  have hle : n s t ≤ ∑ s, ∑ t, n s t :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
      (Finset.single_le_sum (f := fun s => ∑ t, n s t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s))
  exact Nat.le_induction (hn s t) (fun m _ hm => kernel_pow_pos_succ h hm) _ hle

omit [DecidableEq S] in
/-- If all entries of a stochastic matrix are at least `ε`, then it is a contraction for the
distance of two laws. -/
private theorem sum_abs_le {K : Matrix S S ℝ} {ε : ℝ} (hK : ∀ s t, ε ≤ K s t)
    (hsum : ∀ s, ∑ t, K s t = 1) {v : S → ℝ} (hv : ∑ s, v s = 0) :
    ∑ t, |∑ s, v s * K s t| ≤ (1 - Fintype.card S * ε) * ∑ s, |v s| := by
  calc ∑ t, |∑ s, v s * K s t| = ∑ t, |∑ s, v s * (K s t - ε)| := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv, zero_mul, sub_zero]
    _ ≤ ∑ t, ∑ s, |v s| * (K s t - ε) := by
        refine Finset.sum_le_sum fun t _ => (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun s _ => by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hK s t))]
    _ = (1 - Fintype.card S * ε) * ∑ s, |v s| := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_comm]

end Finite

/-- **The law converges to the stationary law.** The chain stays at each state with a positive
probability, and each state can be reached from each other state. -/
theorem tendsto_iterate_iConvexComb [Finite S] (h : ∀ s, 0 < (P s).weights s)
    (hirr : ∀ s t, Relation.ReflTransGen (fun s t => 0 < (P s).weights t) s t)
    {q : StdSimplex ℝ S} (hq : q.iConvexComb P = q) (p : StdSimplex ℝ S) (t : S) :
    Tendsto (fun n => (((fun q : StdSimplex ℝ S => q.iConvexComb P)^[n]) p).weights t) atTop
      (𝓝 (q.weights t)) := by
  classical
  let := Fintype.ofFinite S
  have hne : Nonempty S := ⟨t⟩
  let F : StdSimplex ℝ S → StdSimplex ℝ S := fun q => q.iConvexComb P
  let D (n : ℕ) : ℝ := ∑ s, |(F^[n] p).weights s - q.weights s|
  have hfix (n : ℕ) : F^[n] q = q := Function.iterate_fixed hq n
  obtain ⟨m, hm⟩ := exists_forall_kernel_pow_pos h hirr
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_min fun x : S × S => (kernel P ^ m) x.1 x.2
  set ε := (kernel P ^ m) a b with hε
  have hε₀ : 0 < ε := hm a b
  have hstep (n k : ℕ) {δ : ℝ} (hδ : ∀ s t, δ ≤ (kernel P ^ k) s t) :
      D (n + k) ≤ (1 - Fintype.card S * δ) * D n := by
    have hv : ∑ s, ((F^[n] p).weights s - q.weights s) = 0 := by
      rw [Finset.sum_sub_distrib, StdSimplex.total_of_fintype, StdSimplex.total_of_fintype,
        sub_self]
    refine le_trans (le_of_eq ?_) (sum_abs_le hδ (sum_kernel_pow k) hv)
    refine Finset.sum_congr rfl fun u _ => ?_
    have h₁ : (F^[n + k] p).weights u = ∑ s, (F^[n] p).weights s * (kernel P ^ k) s u := by
      rw [add_comm n k, Function.iterate_add_apply]
      exact weights_iterate _ k u
    have h₂ : q.weights u = ∑ s, q.weights s * (kernel P ^ k) s u := by
      conv_lhs => rw [← hfix k]
      exact weights_iterate q k u
    rw [h₁, h₂, ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  have hD₀ (n : ℕ) : 0 ≤ D n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hanti : Antitone D := antitone_nat_of_succ_le fun n => by
    simpa using hstep n 1 (δ := 0) (kernel_pow_nonneg 1)
  let r := 1 - Fintype.card S * ε
  have hr₁ : r < 1 := sub_lt_self _ (mul_pos (by exact_mod_cast Fintype.card_pos) hε₀)
  have hr₀ : 0 ≤ r := by
    have := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hab (a, t)
    rw [sum_kernel_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact sub_nonneg.2 this
  have hpow (k : ℕ) : D (m * k) ≤ r ^ k * D 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, pow_succ', mul_assoc]
      exact (hstep _ m fun s t => hab (s, t)).trans (mul_le_mul_of_nonneg_left ih hr₀)
  have hlim : Tendsto D atTop (𝓝 0) := by
    have h₁ : Tendsto (fun k => r ^ k * D 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const (D 0)
    rw [Metric.tendsto_atTop] at h₁ ⊢
    intro e he
    obtain ⟨k, hk⟩ := h₁ e he
    refine ⟨m * k, fun n hn => ?_⟩
    have h₂ := hk k le_rfl
    rw [Real.dist_eq, sub_zero] at h₂ ⊢
    rw [abs_of_nonneg (hD₀ n)]
    exact (hanti hn).trans_lt ((hpow k).trans_lt ((le_abs_self _).trans_lt h₂))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  exact Finset.single_le_sum (f := fun s => |(F^[n] p).weights s - q.weights s|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ t)

/-- If the flows between each two states cancel each other, then the law is stationary. -/
theorem iConvexComb_eq_self_of_reversible [Finite S] {q : StdSimplex ℝ S}
    (h : ∀ s t, q.weights s * (P s).weights t = q.weights t * (P t).weights s) :
    q.iConvexComb P = q := by
  let := Fintype.ofFinite S
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun t => ?_)
  rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  simp only [h _ t]
  rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]

end

end GameTheoryLib.MathlibExtras
