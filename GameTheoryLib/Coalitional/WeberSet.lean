module

public import GameTheoryLib.Coalitional.Convex
public import GameTheoryLib.Coalitional.Core
public import GameTheoryLib.Coalitional.MarginalVector
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.Linarith

/-!
# The Weber set

Each order of the players gives a marginal vector. The Weber set contains the averages of these
vectors, for all probabilities on the orders. The Shapley value is the average with equal
probabilities.

The Weber set always contains the core. It is equal to the core if and only if the game is
convex.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [Fintype N] {G : CoalitionalGame N ℝ} {x : N → ℝ}

/-- The convex hull of the marginal vectors, for all orders of the players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), before Theorem 18.58. -/
@[expose]
def weberSet (G : CoalitionalGame N ℝ) : Set (N → ℝ) :=
  convexHull ℝ (Set.range fun e : N ≃ Fin (Fintype.card N) => G.marginalVector e)

/-- The marginal vectors belong to the Weber set. -/
theorem marginalVector_mem_weberSet (G : CoalitionalGame N ℝ) (e : N ≃ Fin (Fintype.card N)) :
    G.marginalVector e ∈ G.weberSet :=
  subset_convexHull ℝ _ ⟨e, rfl⟩

/-- An order that is given by any injective function to a linear order also has its marginal vector
in the Weber set. -/
theorem marginalVector_mem_weberSet_of_injective {ι : Type*} [LinearOrder ι]
    (G : CoalitionalGame N ℝ) {e : N → ι} (he : Function.Injective e) :
    G.marginalVector e ∈ G.weberSet := by
  let g : N ≃ Fin (Fintype.card N) :=
    letI := LinearOrder.lift' e he
    (Fintype.orderIsoFinOfCardEq N rfl).symm.toEquiv
  have hg (i j : N) : g i ≤ g j ↔ e i ≤ e j :=
    letI := LinearOrder.lift' e he
    (Fintype.orderIsoFinOfCardEq N rfl).symm.le_iff_le
  have h : G.marginalVector e = G.marginalVector g := by
    ext i
    simp only [marginalVector, ← not_le, hg]
  exact h ▸ G.marginalVector_mem_weberSet g

/-- The Weber set is convex. -/
theorem convex_weberSet (G : CoalitionalGame N ℝ) : Convex ℝ G.weberSet := convex_convexHull ℝ _

/-- The Weber set is compact. -/
theorem isCompact_weberSet (G : CoalitionalGame N ℝ) : IsCompact G.weberSet := by
  classical
  exact (Set.finite_range _).isCompact_convexHull ℝ

/-- A vector belongs to the Weber set if and only if it gives the expected marginal contributions
when the order of the players is random, for some probabilities of the orders.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §4, where these are the
random-order values. -/
theorem mem_weberSet_iff [DecidableEq N] : x ∈ G.weberSet ↔
    ∃ p : (N ≃ Fin (Fintype.card N)) → ℝ, (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      ∀ i, x i = ∑ e, p e * G.marginalVector e i := by
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ p : (N ≃ Fin (Fintype.card N)) → ℝ, (∀ e, 0 ≤ p e) ∧
      ∑ e, p e = 1 ∧ ∀ i, x i = ∑ e, p e * G.marginalVector e i}) ?_ ?_ hx
    · rintro _ ⟨e, rfl⟩
      refine ⟨Pi.single e 1, fun e' => ?_, by simp, fun i => ?_⟩
      · exact (Pi.single_nonneg.2 zero_le_one :
          (0 : (N ≃ Fin (Fintype.card N)) → ℝ) ≤ Pi.single e 1) e'
      · rw [Finset.sum_eq_single e (fun e' _ h => by simp [h]) (by simp)]
        simp
    · rintro x ⟨p, hp, hp1, hx⟩ y ⟨q, hq, hq1, hy⟩ a b ha hb hab
      refine ⟨fun e => a * p e + b * q e, fun e => ?_, ?_, fun i => ?_⟩
      · exact add_nonneg (mul_nonneg ha (hp e)) (mul_nonneg hb (hq e))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1, mul_one, mul_one,
          hab]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i, hy i, Finset.mul_sum, add_mul,
          Finset.sum_add_distrib, mul_assoc]
  · rintro ⟨p, hp, hp1, hx⟩
    have h : x = ∑ e, p e • G.marginalVector e := by
      ext i
      simp [hx i, Finset.sum_apply]
    rw [h]
    exact G.convex_weberSet.sum_mem (fun e _ => hp e) hp1 fun e _ => G.marginalVector_mem_weberSet e

/-- Every vector in the Weber set shares the worth of all players. -/
theorem sum_eq_of_mem_weberSet (hx : x ∈ G.weberSet) : ∑ i, x i = G.worth Finset.univ := by
  classical
  obtain ⟨p, -, hp1, hx⟩ := mem_weberSet_iff.1 hx
  simp only [hx]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, G.sum_marginalVector (Equiv.injective _), ← Finset.sum_mul, hp1,
    one_mul]

open scoped Nat in
/-- The Shapley value belongs to the Weber set.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), after Theorem 3. -/
theorem shapleyValue_mem_weberSet [DecidableEq N] (G : CoalitionalGame N ℝ) :
    G.shapleyValue ∈ G.weberSet := by
  have hcard : Fintype.card (N ≃ Fin (Fintype.card N)) = (Fintype.card N)! :=
    Fintype.card_equiv (Fintype.equivFin N)
  refine mem_weberSet_iff.2 ⟨fun _ => 1 / (Fintype.card N)!, fun _ => by positivity, ?_,
    fun i => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  · rw [G.shapleyValue_eq_sum_marginalVector, ← Finset.mul_sum, one_div_mul_eq_div]

omit [Fintype N] in
/-- Let the players enter in the order of `e`, and let `y` decrease in this order. If `d` has a
nonnegative sum on each first part of the order, then `∑ y i * d i` is at least `c * ∑ d i` for
every lower bound `c` of `y`. -/
private theorem mul_sum_le_sum_mul {ι : Type*} [LinearOrder ι] {e : N → ι}
    (he : Function.Injective e) {y d : N → ℝ} (hy : ∀ i j, e i ≤ e j → y j ≤ y i)
    (hd : ∀ S : Finset N, (∀ i ∈ S, ∀ j, e j ≤ e i → j ∈ S) → 0 ≤ ∑ i ∈ S, d i) (S : Finset N)
    (hS : ∀ i ∈ S, ∀ j, e j ≤ e i → j ∈ S) (c : ℝ) (hc : ∀ i ∈ S, c ≤ y i) :
    c * ∑ i ∈ S, d i ≤ ∑ i ∈ S, y i * d i := by
  classical
  induction S using Finset.induction_on_max_value e generalizing c with
  | empty => simp
  | insert i S hi hmax ih =>
    have hS' : ∀ k ∈ S, ∀ j, e j ≤ e k → j ∈ S := fun k hk j hj => by
      refine (Finset.mem_insert.1 (hS k (Finset.mem_insert_of_mem hk) j hj)).resolve_left ?_
      rintro rfl
      exact hi (he (le_antisymm (hmax k hk) hj) ▸ hk)
    have h := ih hS' (y i) fun k hk => hy k i (hmax k hk)
    have h₀ := hd _ hS
    have h₁ := mul_le_mul_of_nonneg_right (hc i (Finset.mem_insert_self i S)) h₀
    rw [Finset.sum_insert hi] at h₁ ⊢
    rw [Finset.sum_insert hi]
    linarith

/-- For every price vector `y`, some marginal vector costs at most as much as a given vector of
the core. The players enter in the order of decreasing prices. -/
theorem exists_sum_marginalVector_le (hx : x ∈ G.core) (y : N → ℝ) :
    ∃ e : N ≃ Fin (Fintype.card N), ∑ i, y i * G.marginalVector e i ≤ ∑ i, y i * x i := by
  let f : Fin (Fintype.card N) → ℝ := fun k => -y ((Fintype.equivFin N).symm k)
  let e : N ≃ Fin (Fintype.card N) := (Fintype.equivFin N).trans (Tuple.sort f).symm
  have hy (i j : N) (h : e i ≤ e j) : y j ≤ y i := by
    have := Tuple.monotone_sort f h
    simpa [f, e] using this
  refine ⟨e, ?_⟩
  have hc : ∀ i ∈ Finset.univ, -∑ j, |y j| ≤ y i := fun i hi =>
    (neg_le_neg (Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) hi)).trans
      (neg_abs_le _)
  have h := mul_sum_le_sum_mul (d := fun i => x i - G.marginalVector e i) e.injective hy
    (fun S hS => by
      rw [Finset.sum_sub_distrib, G.sum_marginalVector_of_forall_le e.injective hS]
      exact sub_nonneg.2 (hx.2 S)) Finset.univ (fun _ _ _ _ => Finset.mem_univ _) _ hc
  simp only [Finset.sum_sub_distrib, G.sum_marginalVector e.injective, hx.1, sub_self, mul_zero,
    mul_sub] at h
  exact sub_nonneg.1 h

/-- **Weber's theorem.** The Weber set always contains the core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Remark 18.59, which gives the idea of
the proof; Monderer & Samet, *Variations on the Shapley Value* (2002), after Theorem 8. -/
theorem core_subset_weberSet (G : CoalitionalGame N ℝ) : G.core ⊆ G.weberSet := by
  classical
  intro x hx
  by_contra hxW
  obtain ⟨f, u, hfx, hfW⟩ :=
    geometric_hahn_banach_point_closed G.convex_weberSet G.isCompact_weberSet.isClosed hxW
  have hf (z : N → ℝ) : f z = ∑ i, f (Pi.single i 1) * z i := by
    conv_lhs => rw [pi_eq_sum_univ' z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨e, he⟩ := exists_sum_marginalVector_le hx fun i => f (Pi.single i 1)
  have := hfW _ (G.marginalVector_mem_weberSet e)
  rw [hf] at hfx this
  linarith

/-- In a convex game, the core is the Weber set.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.58 and Remark 18.59. -/
theorem IsConvex.core_eq_weberSet [DecidableEq N] (hG : G.IsConvex) :
    G.core = G.weberSet := by
  refine G.core_subset_weberSet.antisymm (convexHull_min ?_ G.convex_core)
  rintro _ ⟨e, rfl⟩
  exact hG.marginalVector_mem_core e.injective

/-- A game is convex if and only if its core is the Weber set. One direction is Theorem 18.58 with
Remark 18.59, and the other uses that all marginal vectors belong to the core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.58 and Remark 18.59;
Shapley, *Cores of Convex Games* (RAND P-4620, 1971), proofs of Theorems 4 and 5. -/
theorem isConvex_iff_core_eq_weberSet [DecidableEq N] : G.IsConvex ↔ G.core = G.weberSet :=
  ⟨fun h => h.core_eq_weberSet, fun h => isConvex_iff_forall_marginalVector_mem_core.2
    fun _ he => h ▸ G.marginalVector_mem_weberSet_of_injective he⟩

end

end GameTheoryLib.CoalitionalGame
