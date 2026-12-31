module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.MathlibExtras.RelativeEntropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-!
# Gibbs laws

In the Gibbs law of a function `u` on a finite set, the point `a` has a probability proportional to
`exp (u a / η)`. If the noise `η > 0` goes to zero, then only the points where `u` is maximal
remain, and they have the same probability in the limit.

The Gibbs law is the best law for the average of `u` plus `η` times the entropy.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter
open scoped Topology

variable {A : Type*} [Fintype A] [Nonempty A] {η : ℝ} {u : A → ℝ}

private theorem sum_exp_pos (η : ℝ) (u : A → ℝ) : 0 < ∑ b, Real.exp (u b / η) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The law on `A` with probabilities proportional to `exp (u a / η)`. -/
noncomputable def gibbs (η : ℝ) (u : A → ℝ) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a => Real.exp (u a / η) / ∑ b, Real.exp (u b / η)
  nonneg a := div_nonneg (Real.exp_pos _).le (sum_exp_pos η u).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, Real.exp (u a / η) / ∑ b, Real.exp (u b / η) = 1
    rw [← Finset.sum_div]
    exact div_self (sum_exp_pos η u).ne'

/-- The probabilities of the Gibbs law. -/
theorem gibbs_weights (η : ℝ) (u : A → ℝ) (a : A) :
    (gibbs η u).weights a = Real.exp (u a / η) / ∑ b, Real.exp (u b / η) := by
  rfl

/-- All points have a positive probability in the Gibbs law. -/
theorem gibbs_weights_pos (η : ℝ) (u : A → ℝ) (a : A) : 0 < (gibbs η u).weights a := by
  exact div_pos (Real.exp_pos _) (sum_exp_pos η u)

/-- A point has a higher probability than another one if and only if its value is higher. -/
theorem gibbs_weights_lt_iff (hη : 0 < η) {u : A → ℝ} {a b : A} :
    (gibbs η u).weights a < (gibbs η u).weights b ↔ u a < u b := by
  rw [gibbs_weights, gibbs_weights, div_lt_div_iff_of_pos_right (sum_exp_pos η u), Real.exp_lt_exp,
    div_lt_div_iff_of_pos_right hη]

/-- The values of `u` are, up to a constant, `η` times the logarithms of the probabilities. -/
theorem gibbs_eq_mul_log (hη : η ≠ 0) (u : A → ℝ) (a : A) :
    u a = η * Real.log ((gibbs η u).weights a) + η * Real.log (∑ b, Real.exp (u b / η)) := by
  have h : ∑ b, Real.exp (u b / η) ≠ 0 := (sum_exp_pos η u).ne'
  rw [gibbs_weights, Real.log_div (Real.exp_pos _).ne' h, Real.log_exp]
  field_simp
  ring

/-- No value of `u` is more than `η * log n` above the average in the Gibbs law. Here `n` is the
number of points. -/
theorem le_sum_gibbs_add (hη : 0 < η) (u : A → ℝ) (a : A) :
    u a ≤ ∑ b, (gibbs η u).weights b * u b + η * Real.log (Fintype.card A) := by
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  let L := gibbs η u
  let Z := ∑ b, Real.exp (u b / η)
  have h₁ : ∑ b, L.weights b * u b =
      η * ∑ b, L.weights b * Real.log (L.weights b) + η * Real.log Z := by
    rw [Finset.mul_sum, ← one_mul (η * Real.log Z), ← L.total_of_fintype, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [gibbs_eq_mul_log hη.ne' u b]
    ring
  have h₂ : -Real.log (Fintype.card A) ≤ ∑ b, L.weights b * Real.log (L.weights b) := by
    have h (b : A) : L.weights b - (Fintype.card A : ℝ)⁻¹ ≤
        L.weights b * Real.log (L.weights b) + L.weights b * Real.log (Fintype.card A) := by
      have hb : 0 < L.weights b := gibbs_weights_pos η u b
      have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (mul_pos hb hn)) hb.le
      rw [Real.log_mul hb.ne' hn.ne', mul_inv, mul_sub, ← mul_assoc, mul_inv_cancel₀ hb.ne'] at this
      linarith
    have := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h b
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      L.total_of_fintype] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'] at this
    linarith
  have h₃ : u a ≤ η * Real.log Z := by
    have : u a / η ≤ Real.log Z := by
      rw [Real.le_log_iff_exp_le (show 0 < Z from sum_exp_pos η u)]
      exact Finset.single_le_sum (f := fun b => Real.exp (u b / η))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a)
    rwa [div_le_iff₀' hη] at this
  have h₄ := mul_le_mul_of_nonneg_left h₂ hη.le
  change u a ≤ ∑ b, L.weights b * u b + _
  linarith

/-- The average of `u` plus `η` times the entropy, for a law `p`. The difference to the largest
value is `η` times the relative entropy of `p` with respect to the Gibbs law. -/
theorem sum_mul_sub_eq (hη : η ≠ 0) (u : A → ℝ) (p : StdSimplex ℝ A) :
    ∑ a, p.weights a * u a - η * ∑ a, p.weights a * Real.log (p.weights a) =
      η * Real.log (∑ b, Real.exp (u b / η)) - η * relEntropy p (gibbs η u) := by
  rw [relEntropy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← one_mul (η * Real.log _), ← p.total_of_fintype, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases (p.weights_nonneg a).eq_or_lt with h | h
  · rw [← h]
    ring
  · rw [Real.log_div h.ne' (gibbs_weights_pos η u a).ne']
    conv_lhs => rw [gibbs_eq_mul_log hη u a]
    ring

/-- **The Gibbs law and the entropy.** The Gibbs law is the only law with the highest value of the
average of `u` plus `η` times the entropy.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Lemma 5,
without a proof. -/
theorem eq_gibbs_iff (hη : 0 < η) (u : A → ℝ) (p : StdSimplex ℝ A) :
    p = gibbs η u ↔ ∀ q : StdSimplex ℝ A,
      ∑ a, q.weights a * u a - η * ∑ a, q.weights a * Real.log (q.weights a) ≤
        ∑ a, p.weights a * u a - η * ∑ a, p.weights a * Real.log (p.weights a) := by
  have hg (q : StdSimplex ℝ A) (a : A) (_ : 0 < q.weights a) := gibbs_weights_pos η u a
  simp only [sum_mul_sub_eq hη.ne']
  constructor
  · rintro rfl q
    rw [relEntropy_self]
    linarith [mul_nonneg hη.le (relEntropy_nonneg (hg q))]
  · intro h
    have h₁ := h (gibbs η u)
    rw [relEntropy_self] at h₁
    have h₂ : relEntropy p (gibbs η u) ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hη
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
    have h₃ := sq_weights_sub_le_relEntropy (hg p) a
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

/-- If `u` changes to `v`, then the Gibbs law moves in the direction of the change. -/
theorem sum_gibbs_sub_mul_nonneg (hη : 0 < η) (u v : A → ℝ) :
    0 ≤ ∑ a, ((gibbs η u).weights a - (gibbs η v).weights a) * (u a - v a) := by
  have h₁ := (eq_gibbs_iff hη u _).1 rfl (gibbs η v)
  have h₂ := (eq_gibbs_iff hη v _).1 rfl (gibbs η u)
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Two Gibbs laws are close** if `u - v` is almost constant. Let the values of `u - v` differ by
at most `D`, and the values of `f` by at most `C`. Then the averages of `f` for the two laws differ
by at most `D / η * C`. -/
theorem iConvexComb_gibbs_sub_le (hη : 0 < η) {u v f : A → ℝ} {D C : ℝ}
    (hD : ∀ a b, (u a - v a) - (u b - v b) ≤ D) (hC : ∀ a b, f a - f b ≤ C) :
    (gibbs η u).iConvexComb f - (gibbs η v).iConvexComb f ≤ D / η * C := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hC₀ : 0 ≤ C := by simpa using hC a₀ a₀
  set p := gibbs η u
  set q := gibbs η v
  set κ := Real.exp (-(D / η))
  have hκ (a : A) : κ * q.weights a ≤ p.weights a := by
    simp only [p, q, gibbs_weights]
    rw [← mul_div_assoc, div_le_div_iff₀ (sum_exp_pos η v) (sum_exp_pos η u), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← neg_div, ← add_div,
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [hD b a]) hη.le
  have hf (a : A) : f a ≤ q.iConvexComb f + C := by
    have := iConvexComb_mono (p := q) (f := fun _ => f a) (g := fun b => f b + C)
      fun b _ => by linarith [hC a b]
    rwa [iConvexComb_const, iConvexComb_add_const] at this
  have hsum : ∑ a, (p.weights a - κ * q.weights a) = 1 - κ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, p.total_of_fintype, q.total_of_fintype, mul_one]
  have h₁ : p.iConvexComb f - κ * q.iConvexComb f ≤ (1 - κ) * (q.iConvexComb f + C) := by
    rw [← hsum, Finset.sum_mul, iConvexComb_eq_univ_sum p, iConvexComb_eq_univ_sum q f,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_assoc, ← sub_mul, ← iConvexComb_eq_univ_sum q f]
    exact mul_le_mul_of_nonneg_left (hf a) (sub_nonneg.2 (hκ a))
  have h₂ : (1 - κ) * C ≤ D / η * C :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(D / η))]) hC₀
  linarith

/-- If the Gibbs law does not move in the direction of the change, then it does not move. -/
theorem gibbs_eq_of_sum_nonpos (hη : 0 < η) {u v : A → ℝ}
    (h : ∑ a, ((gibbs η u).weights a - (gibbs η v).weights a) * (u a - v a) ≤ 0) :
    gibbs η u = gibbs η v := by
  refine (eq_gibbs_iff hη v _).2 fun q => ?_
  have h₁ := (eq_gibbs_iff hη u _).1 rfl (gibbs η v)
  have h₂ := (eq_gibbs_iff hη v _).1 rfl q
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib] at h
  linarith

open Classical in
/-- **Little noise.** If the noise goes to zero, then the Gibbs law converges to the uniform law on
the points where `u` is maximal. -/
theorem tendsto_gibbs_weights (u : A → ℝ) (a : A) :
    Tendsto (fun η => (gibbs η u).weights a) (𝓝[>] 0)
      (𝓝 (if ∀ b, u b ≤ u a then 1 / ({b | ∀ c, u c ≤ u b} : Finset A).card else 0)) := by
  obtain ⟨m, hm⟩ := Finite.exists_max u
  have hmax (b : A) : (∀ c, u c ≤ u b) ↔ u b = u m :=
    ⟨fun h => le_antisymm (hm b) (h m), fun h c => h ▸ hm c⟩
  have hterm (b : A) : Tendsto (fun η => Real.exp ((u b - u m) / η)) (𝓝[>] 0)
      (𝓝 (if ∀ c, u c ≤ u b then 1 else 0)) := by
    simp only [hmax]
    split_ifs with h
    · simp only [h, sub_self, zero_div, Real.exp_zero]
      exact tendsto_const_nhds
    · have h₁ : Tendsto (fun η => (u b - u m) * η⁻¹) (𝓝[>] 0) atBot :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.2 ((hm b).lt_of_ne h))
      exact Real.tendsto_exp_atBot.comp h₁
  have hcard : (∑ b, if ∀ c, u c ≤ u b then (1 : ℝ) else 0) =
      ({b | ∀ c, u c ≤ u b} : Finset A).card := by
    rw [Finset.sum_boole]
  have hcard₀ : (({b | ∀ c, u c ≤ u b} : Finset A).card : ℝ) ≠ 0 := by
    have : m ∈ ({b | ∀ c, u c ≤ u b} : Finset A) := by simpa using hm
    exact_mod_cast (Finset.card_pos.2 ⟨m, this⟩).ne'
  have hlim := (hterm a).div (tendsto_finsetSum Finset.univ fun b _ => hterm b)
    (by rwa [hcard])
  rw [hcard, ite_div, zero_div] at hlim
  refine hlim.congr fun η => ?_
  have h (b : A) : Real.exp ((u b - u m) / η) = Real.exp (u b / η) / Real.exp (u m / η) := by
    rw [sub_div, Real.exp_sub]
  simp only [Pi.div_apply, h, ← Finset.sum_div]
  rw [gibbs_weights, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

end

end GameTheoryLib.MathlibExtras
