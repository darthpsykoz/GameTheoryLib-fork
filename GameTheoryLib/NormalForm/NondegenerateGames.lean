module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import GameTheoryLib.MathlibExtras.GenericMatrix
import GameTheoryLib.MathlibExtras.PolytopeEdges
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An odd number of equilibria

A game with two players is *nondegenerate* if a mixed strategy never has more pure best responses
than it uses actions. Such a game has finitely many Nash equilibria, and their number is odd
(`odd_ncard_isNashEquilibrium`). Almost all games are nondegenerate (`ae_hasFewBestResponses`).

The proof does not use a fixed-point theorem. Add a constant to all payoffs so that they are
positive. Then the equilibria correspond to points of a polytope: for each action of a player, the
action is not used, or it is a best response. The point `0` has this property too, but it is not an
equilibrium. By `MathlibExtras.even_ncard_complementary`, the number of all these points is even.

Reference: von Stengel, *Computing Equilibria for Two-Person Games*, in: *Handbook of Game Theory* 3
(2002), ch. 45, §2.
-/

namespace GameTheoryLib

open Finset MathlibExtras StrategicGame Convexity

public section

universe u

/-! ### One player -/

section OnePlayer

variable {M K : Type*}

/-- The actions in `M` that are best responses to the mixed strategy `y` of the other player. -/
@[expose]
def pureBestResponses (u : M → K → ℝ) (y : StdSimplex ℝ K) : Set M :=
  {a | ∀ a', y.iConvexComb (u a') ≤ y.iConvexComb (u a)}

end OnePlayer

namespace TwoPlayerGame

/-- A game is **nondegenerate** if no mixed strategy has more pure best responses than it uses
actions.

Reference: von Stengel, *Computing Equilibria for Two-Person Games*, in: *Handbook of Game Theory* 3
(2002), ch. 45, Definition 2.6. -/
@[expose]
def HasFewBestResponses {A B : Type*} (G : TwoPlayerGame A B ℝ) : Prop :=
  (∀ y : StdSimplex ℝ B, (pureBestResponses G.payoff₁ y).ncard ≤ #y.weights.support) ∧
    ∀ x : StdSimplex ℝ A,
      (pureBestResponses (fun b a => G.payoff₂ a b) x).ncard ≤ #x.weights.support

end TwoPlayerGame

/-! ### The polytope -/

section Polytope

variable {M K : Type*} [Fintype M] [Fintype K] {u : M → K → ℝ} {c : ℝ}

omit [Fintype M] in
private theorem iConvexComb_add_eq (y : StdSimplex ℝ K) (a : M) :
    y.iConvexComb (u a) + c = ∑ k, (u a k + c) * y.weights k := by
  rw [← iConvexComb_add_const, iConvexComb_eq_univ_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Divide the weights by their sum. -/
private theorem exists_normalize {y : K → ℝ} (hy : ∀ k, 0 ≤ y k) (hne : y ≠ 0) :
    ∃ p : StdSimplex ℝ K, 0 < ∑ k, y k ∧ ∀ k, p.weights k = y k / ∑ k, y k := by
  have hpos : 0 < ∑ k, y k := by
    refine (sum_nonneg fun k _ => hy k).lt_of_ne' fun h => hne (funext fun k => ?_)
    exact (sum_eq_zero_iff_of_nonneg fun k _ => hy k).1 h k (mem_univ k)
  refine ⟨⟨Finsupp.equivFunOnFinite.symm fun k => y k / ∑ k, y k, fun k => ?_, ?_⟩, hpos,
    fun k => rfl⟩
  · exact div_nonneg (hy k) hpos.le
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← sum_div, div_self hpos.ne']

/-- At most as many payoffs are equal to the bound `1` as there are positive weights. -/
private theorem card_eq_one_le (h : ∀ y : StdSimplex ℝ K,
    (pureBestResponses u y).ncard ≤ #y.weights.support) {y : K → ℝ} (hy : ∀ k, 0 ≤ y k)
    (hle : ∀ a, ∑ k, (u a k + c) * y k ≤ 1) :
    #{a | ∑ k, (u a k + c) * y k = 1} ≤ #{k | y k ≠ 0} := by
  by_cases hne : y = 0
  · simp [hne]
  obtain ⟨p, hpos, hp⟩ := exists_normalize hy hne
  have hval (a : M) : p.iConvexComb (u a) + c = (∑ k, (u a k + c) * y k) / ∑ k, y k := by
    rw [iConvexComb_add_eq, sum_div]
    exact sum_congr rfl fun k _ => by rw [hp, mul_div_assoc]
  have hsupp : p.weights.support = ({k | y k ≠ 0} : Finset K) := by
    ext k
    simp [hp, hpos.ne']
  rw [← hsupp, ← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard (t := pureBestResponses u p) ?_ (Set.toFinite _)).trans (h p)
  intro a ha a'
  have ha' : ∑ k, (u a k + c) * y k = 1 := by simpa using ha
  have h₁ := hval a
  have h₂ := hval a'
  rw [ha'] at h₁
  have h₃ := div_le_div_of_nonneg_right (hle a') hpos.le
  linarith

variable [Nonempty M]

/-- The best payoff against `y`, after the constant `c` is added. -/
private noncomputable def bestValue (u : M → K → ℝ) (c : ℝ) (y : StdSimplex ℝ K) : ℝ :=
  univ.sup' univ_nonempty fun a => y.iConvexComb (u a) + c

omit [Fintype K] in
private theorem le_bestValue (y : StdSimplex ℝ K) (a : M) :
    y.iConvexComb (u a) + c ≤ bestValue u c y :=
  le_sup' (fun a => y.iConvexComb (u a) + c) (mem_univ a)

omit [Fintype K] in
private theorem bestValue_pos [Finite K] (hc : ∀ a k, 0 < u a k + c) (y : StdSimplex ℝ K) :
    0 < bestValue u c y := by
  have := Fintype.ofFinite K
  obtain ⟨a⟩ := ‹Nonempty M›
  refine lt_of_lt_of_le ?_ (le_bestValue y a)
  rw [iConvexComb_add_eq]
  refine (sum_nonneg fun k _ => mul_nonneg (hc a k).le (y.nonneg k)).lt_of_ne' fun h => ?_
  have h₁ (k : K) : y.weights k = 0 :=
    (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hc a k).le (y.nonneg k)).1 h k (mem_univ k))).resolve_left (hc a k).ne'
  have h₂ := y.total
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h₂
  simp [h₁] at h₂

omit [Fintype K] in
private theorem eq_bestValue_iff (y : StdSimplex ℝ K) (a : M) :
    y.iConvexComb (u a) + c = bestValue u c y ↔
      ∀ a', y.iConvexComb (u a') ≤ y.iConvexComb (u a) := by
  refine ⟨fun h a' => ?_, fun h => (le_bestValue y a).antisymm (sup'_le _ _ fun a' _ => ?_)⟩
  · have := le_bestValue (u := u) (c := c) y a'
    linarith
  · linarith [h a']

end Polytope

section TwoPlayers

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The equilibria, as pairs of mixed strategies: each action in use is a best response. -/
private def equilibriumPairs (u : A → B → ℝ) (w : B → A → ℝ) :
    Set (StdSimplex ℝ A × StdSimplex ℝ B) :=
  {p | (∀ a, 0 < p.1.weights a → a ∈ pureBestResponses u p.2) ∧
    ∀ b, 0 < p.2.weights b → b ∈ pureBestResponses w p.1}

/-- The inequalities of the polytope: all weights are nonnegative, and no payoff is more than
one. -/
private noncomputable def constraint (P : A → B → ℝ) (Q : B → A → ℝ) :
    (A ⊕ B) × Bool → (A ⊕ B → ℝ) →ₗ[ℝ] ℝ
  | (i, false) => -LinearMap.proj i
  | (.inl a, true) => ∑ b, P a b • LinearMap.proj (.inr b)
  | (.inr b, true) => ∑ a, Q b a • LinearMap.proj (.inl a)

private def bound : (A ⊕ B) × Bool → ℝ
  | (_, false) => 0
  | (_, true) => 1

omit [Fintype A] [Fintype B] in
private theorem bound_false (i : A ⊕ B) : bound (i, false) = 0 := rfl

omit [Fintype A] [Fintype B] in
private theorem bound_true (i : A ⊕ B) : bound (i, true) = 1 := rfl

variable {P : A → B → ℝ} {Q : B → A → ℝ} {z : A ⊕ B → ℝ}

private theorem constraint_false (i : A ⊕ B) : constraint P Q (i, false) z = -z i := by
  cases i <;> rfl

private theorem constraint_inl (a : A) :
    constraint P Q (.inl a, true) z = ∑ b, P a b * z (.inr b) := by
  simp [constraint]

private theorem constraint_inr (b : B) :
    constraint P Q (.inr b, true) z = ∑ a, Q b a * z (.inl a) := by
  simp [constraint]

private theorem mem_feasible : z ∈ feasibleSet (constraint P Q) bound ↔ (∀ i, 0 ≤ z i) ∧
    (∀ a, ∑ b, P a b * z (.inr b) ≤ 1) ∧ ∀ b, ∑ a, Q b a * z (.inl a) ≤ 1 := by
  simp only [feasibleSet, Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool, constraint_false,
    bound_false, bound_true, Sum.forall, constraint_inl, constraint_inr, neg_nonpos]
  exact ⟨fun h => ⟨⟨fun a => (h.1 a).1, fun b => (h.2 b).1⟩, fun a => (h.1 a).2,
    fun b => (h.2 b).2⟩, fun h => ⟨fun a => ⟨h.1.1 a, h.2.1 a⟩, fun b => ⟨h.1.2 b, h.2.2 b⟩⟩⟩

private theorem complementary_iff :
    (∀ i, ∃ β, constraint P Q (i, β) z = bound (i, β)) ↔
      (∀ a, z (.inl a) = 0 ∨ ∑ b, P a b * z (.inr b) = 1) ∧
        ∀ b, z (.inr b) = 0 ∨ ∑ a, Q b a * z (.inl a) = 1 := by
  simp only [Bool.exists_bool, constraint_false, bound_false, bound_true, Sum.forall,
    constraint_inl, constraint_inr, neg_eq_zero]

variable [Nonempty A] [Nonempty B] {u : A → B → ℝ} {w : B → A → ℝ} {c : ℝ}

/-- The polytope is bounded. -/
private theorem exists_constraint_pos (hP : ∀ a b, 0 < P a b) (hQ : ∀ b a, 0 < Q b a)
    (d : A ⊕ B → ℝ) (hd : d ≠ 0) : ∃ c, 0 < constraint P Q c d := by
  by_cases h : ∃ i, d i < 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨(i, false), by rw [constraint_false]; linarith⟩
  push Not at h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
  have hi' := (h i).lt_of_ne' hi
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  rcases i with a | b
  · refine ⟨(.inr b₀, true), ?_⟩
    rw [constraint_inr]
    exact sum_pos' (fun a _ => mul_nonneg (hQ b₀ a).le (h _))
      ⟨a, mem_univ a, mul_pos (hQ b₀ a) hi'⟩
  · refine ⟨(.inl a₀, true), ?_⟩
    rw [constraint_inl]
    exact sum_pos' (fun b _ => mul_nonneg (hP a₀ b).le (h _))
      ⟨b, mem_univ b, mul_pos (hP a₀ b) hi'⟩

omit [Nonempty A] [Nonempty B] in
/-- For a nondegenerate game, the polytope is simple. -/
private theorem card_tightSet_le
    (h₁ : ∀ y : StdSimplex ℝ B, (pureBestResponses u y).ncard ≤ #y.weights.support)
    (h₂ : ∀ x : StdSimplex ℝ A, (pureBestResponses w x).ncard ≤ #x.weights.support)
    (hz : z ∈ feasibleSet (constraint (fun a b => u a b + c) fun b a => w b a + c) bound) :
    #(tightSet (constraint (fun a b => u a b + c) fun b a => w b a + c) bound z) ≤
      Fintype.card (A ⊕ B) := by
  classical
  obtain ⟨hz₀, hzA, hzB⟩ := mem_feasible.1 hz
  have hA := card_eq_one_le h₁ (fun b => hz₀ (.inr b)) hzA
  have hB := card_eq_one_le h₂ (fun a => hz₀ (.inl a)) hzB
  have hA' := card_filter_add_card_filter_not (s := univ) fun a : A => z (.inl a) = 0
  have hB' := card_filter_add_card_filter_not (s := univ) fun b : B => z (.inr b) = 0
  have key : #(tightSet (constraint (fun a b => u a b + c) fun b a => w b a + c) bound z) =
      #{a | z (.inl a) = 0} + #{a | ∑ b, (u a b + c) * z (.inr b) = 1} +
        (#{b | z (.inr b) = 0} + #{b | ∑ a, (w b a + c) * z (.inl a) = 1}) := by
    simp only [tightSet, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fintype.sum_bool, constraint_false, constraint_inl, constraint_inr, bound_false, bound_true,
      neg_eq_zero, sum_add_distrib]
    omega
  rw [key, Fintype.card_sum, ← card_univ, ← card_univ]
  simp only [ne_eq] at hA hB
  omega

/-- The point of the polytope for a pair of mixed strategies. -/
private noncomputable def toPoint (u : A → B → ℝ) (w : B → A → ℝ) (c : ℝ)
    (p : StdSimplex ℝ A × StdSimplex ℝ B) : A ⊕ B → ℝ :=
  Sum.elim (fun a => p.1.weights a / bestValue w c p.1)
    fun b => p.2.weights b / bestValue u c p.2

omit [Fintype A] [Nonempty A] [Nonempty B] in
private theorem sum_mul_div (y : StdSimplex ℝ B) (a : A) (v : ℝ) :
    ∑ b, (u a b + c) * (y.weights b / v) = (y.iConvexComb (u a) + c) / v := by
  rw [iConvexComb_add_eq, sum_div]
  exact sum_congr rfl fun b _ => (mul_div_assoc _ _ _).symm

private theorem sum_weights {K : Type*} [Fintype K] (y : StdSimplex ℝ K) :
    ∑ k, y.weights k = 1 :=
  (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans y.total

private theorem eq_of_div_eq {K : Type*} [Finite K] {x y : StdSimplex ℝ K} {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (h : ∀ k, x.weights k / s = y.weights k / t) : x = y := by
  have := Fintype.ofFinite K
  have h₁ : ∑ k, x.weights k / s = ∑ k, y.weights k / t := sum_congr rfl fun k _ => h k
  rw [← sum_div, ← sum_div, sum_weights, sum_weights, one_div, one_div, inv_inj] at h₁
  subst h₁
  refine StdSimplex.ext (Finsupp.ext fun k => ?_)
  have := h k
  rwa [div_left_inj₀ hs.ne'] at this

omit [Nonempty B] in
/-- One half of `bijOn_toPoint`: if `a` is used only where the payoff is one, then the best payoff
against `y` is the inverse of the sum. -/
private theorem bestValue_eq {y : B → ℝ} {p : StdSimplex ℝ B} (hpos : 0 < ∑ b, y b)
    (hp : ∀ b, p.weights b = y b / ∑ b, y b) (hle : ∀ a, ∑ b, (u a b + c) * y b ≤ 1) {a₀ : A}
    (ha₀ : ∑ b, (u a₀ b + c) * y b = 1) : bestValue u c p = 1 / ∑ b, y b ∧
      ∀ a, ∑ b, (u a b + c) * y b = 1 → a ∈ pureBestResponses u p := by
  have hval (a : A) : p.iConvexComb (u a) + c = (∑ b, (u a b + c) * y b) / ∑ b, y b := by
    rw [iConvexComb_add_eq, sum_div]
    exact sum_congr rfl fun k _ => by rw [hp, mul_div_assoc]
  have hmem (a : A) (ha : ∑ b, (u a b + c) * y b = 1) : a ∈ pureBestResponses u p := fun a' => by
    have h₁ := hval a
    have h₂ := hval a'
    rw [ha] at h₁
    have h₃ := div_le_div_of_nonneg_right (hle a') hpos.le
    linarith
  exact ⟨by rw [← (eq_bestValue_iff p a₀).2 (hmem a₀ ha₀), hval, ha₀], hmem⟩

/-- Equilibria are the same as the points of the polytope other than `0` that are complementary. -/
private theorem bijOn_toPoint (hu : ∀ a b, 0 < u a b + c) (hw : ∀ b a, 0 < w b a + c) :
    Set.BijOn (toPoint u w c) (equilibriumPairs u w)
      ({z ∈ feasibleSet (constraint (fun a b => u a b + c) fun b a => w b a + c) bound |
        ∀ i, ∃ β, constraint (fun a b => u a b + c) (fun b a => w b a + c) (i, β) z =
          bound (i, β)} \ {0}) := by
  refine ⟨fun p hp => ?_, fun p _ q _ h => ?_, fun z ⟨⟨hz, hcomp⟩, hne⟩ => ?_⟩
  · have hu' := bestValue_pos hu p.2
    have hw' := bestValue_pos hw p.1
    refine ⟨⟨mem_feasible.2 ⟨?_, fun a => ?_, fun b => ?_⟩, complementary_iff.2
      ⟨fun a => ?_, fun b => ?_⟩⟩, fun h => ?_⟩
    · rintro (a | b)
      · exact div_nonneg (p.1.nonneg a) hw'.le
      · exact div_nonneg (p.2.nonneg b) hu'.le
    · exact (sum_mul_div p.2 a _).trans_le ((div_le_one hu').2 (le_bestValue p.2 a))
    · exact (sum_mul_div p.1 b _).trans_le ((div_le_one hw').2 (le_bestValue p.1 b))
    · rcases (p.1.nonneg a).eq_or_lt with h | h
      · exact .inl (by simp [toPoint, ← h])
      · refine .inr ((sum_mul_div p.2 a _).trans ?_)
        rw [(eq_bestValue_iff p.2 a).2 (hp.1 a h), div_self hu'.ne']
    · rcases (p.2.nonneg b).eq_or_lt with h | h
      · exact .inl (by simp [toPoint, ← h])
      · refine .inr ((sum_mul_div p.1 b _).trans ?_)
        rw [(eq_bestValue_iff p.1 b).2 (hp.2 b h), div_self hw'.ne']
    · have h₁ (a : A) : p.1.weights a = 0 := by
        have h₂ : p.1.weights a / bestValue w c p.1 = 0 := congrFun h (.inl a)
        exact (div_eq_zero_iff.1 h₂).resolve_right hw'.ne'
      have := sum_weights p.1
      simp [h₁] at this
  · exact Prod.ext (eq_of_div_eq (bestValue_pos hw p.1) (bestValue_pos hw q.1)
      fun a => congrFun h (.inl a))
      (eq_of_div_eq (bestValue_pos hu p.2) (bestValue_pos hu q.2) fun b => congrFun h (.inr b))
  · obtain ⟨hz₀, hzA, hzB⟩ := mem_feasible.1 hz
    obtain ⟨hcA, hcB⟩ := complementary_iff.1 hcomp
    -- Both players use some action.
    have hAB : (∃ a, z (.inl a) ≠ 0) → ∃ b, z (.inr b) ≠ 0 := fun ⟨a, ha⟩ => by
      by_contra! h
      have := (hcA a).resolve_left ha
      simp [h] at this
    have hBA : (∃ b, z (.inr b) ≠ 0) → ∃ a, z (.inl a) ≠ 0 := fun ⟨b, hb⟩ => by
      by_contra! h
      have := (hcB b).resolve_left hb
      simp [h] at this
    obtain ⟨⟨a₀, ha₀⟩, b₀, hb₀⟩ : (∃ a, z (.inl a) ≠ 0) ∧ ∃ b, z (.inr b) ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      rcases i with a | b
      · exact ⟨⟨a, hi⟩, hAB ⟨a, hi⟩⟩
      · exact ⟨hBA ⟨b, hi⟩, ⟨b, hi⟩⟩
    obtain ⟨x, hxpos, hx⟩ := exists_normalize (fun a => hz₀ (.inl a))
      fun h => ha₀ (congrFun h a₀)
    obtain ⟨y, hypos, hy⟩ := exists_normalize (fun b => hz₀ (.inr b))
      fun h => hb₀ (congrFun h b₀)
    obtain ⟨hvA, hmA⟩ := bestValue_eq hypos hy hzA ((hcA a₀).resolve_left ha₀)
    obtain ⟨hvB, hmB⟩ := bestValue_eq hxpos hx hzB ((hcB b₀).resolve_left hb₀)
    refine ⟨(x, y), ⟨fun a ha => hmA a ((hcA a).resolve_left fun h => ?_),
      fun b hb => hmB b ((hcB b).resolve_left fun h => ?_)⟩, funext fun i => ?_⟩
    · simp [hx, h] at ha
    · simp [hy, h] at hb
    · rcases i with a | b
      · simp only [toPoint, Sum.elim_inl, hvB, hx]
        field_simp
      · simp only [toPoint, Sum.elim_inr, hvA, hy]
        field_simp

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
private theorem exists_add_pos [Finite A] [Finite B] (u : A → B → ℝ) (w : B → A → ℝ) :
    ∃ c, (∀ a b, 0 < u a b + c) ∧ ∀ b a, 0 < w b a + c := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun p : A × B => -u p.1 p.2).bddAbove
  obtain ⟨n, hn⟩ := (Set.finite_range fun p : B × A => -w p.1 p.2).bddAbove
  refine ⟨max m n + 1, fun a b => ?_, fun b a => ?_⟩
  · have : -u a b ≤ m := hm ⟨(a, b), rfl⟩
    linarith [le_max_left m n]
  · have : -w b a ≤ n := hn ⟨(b, a), rfl⟩
    linarith [le_max_right m n]

omit [Fintype A] [Fintype B] in
private theorem odd_ncard_equilibriumPairs [Finite A] [Finite B]
    (h₁ : ∀ y : StdSimplex ℝ B, (pureBestResponses u y).ncard ≤ #y.weights.support)
    (h₂ : ∀ x : StdSimplex ℝ A, (pureBestResponses w x).ncard ≤ #x.weights.support) :
    (equilibriumPairs u w).Finite ∧ Odd (equilibriumPairs u w).ncard := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  obtain ⟨c, hu, hw⟩ := exists_add_pos u w
  have hbij := bijOn_toPoint hu hw
  obtain ⟨hfin, heven⟩ := even_ncard_complementary (exists_constraint_pos hu hw)
    fun z hz => card_tightSet_le h₁ h₂ hz
  have h₀ : (0 : A ⊕ B → ℝ) ∈
      {z ∈ feasibleSet (constraint (fun a b => u a b + c) fun b a => w b a + c) bound |
        ∀ i, ∃ β, constraint (fun a b => u a b + c) (fun b a => w b a + c) (i, β) z =
          bound (i, β)} :=
    ⟨mem_feasible.2 (by simp), complementary_iff.2 (by simp)⟩
  have hcard := Set.ncard_sdiff_singleton_add_one h₀ hfin
  rw [← hcard] at heven
  refine ⟨Set.Finite.of_finite_image (hbij.image_eq ▸ hfin.sdiff) hbij.injOn, ?_⟩
  rw [← hbij.injOn.ncard_image, hbij.image_eq]
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  exact Nat.not_even_iff_odd.2 h.add_one heven

end TwoPlayers

namespace TwoPlayerGame

/-- **A nondegenerate game has an odd number of equilibria.** If both players have at least one
action, then a nondegenerate game has finitely many Nash equilibria in mixed strategies, and their
number is odd.

Reference: von Stengel, *Computing Equilibria for Two-Person Games*, in: *Handbook of Game Theory* 3
(2002), ch. 45, Theorem 2.8. -/
theorem HasFewBestResponses.odd_ncard_isNashEquilibrium {A B : Type u} [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] {G : TwoPlayerGame A B ℝ} (hG : G.HasFewBestResponses) :
    {μ | G.toStrategicGame.mixedExtension.IsNashEquilibrium μ}.Finite ∧
      Odd {μ | G.toStrategicGame.mixedExtension.IsNashEquilibrium μ}.ncard := by
  let e (p : StdSimplex ℝ A × StdSimplex ℝ B) : G.toStrategicGame.mixedExtension.Profile
    | .row => p.1
    | .col => p.2
  have he : Function.Injective e := fun p q h =>
    Prod.ext (congrFun h .row) (congrFun h .col)
  have hset : {μ | G.toStrategicGame.mixedExtension.IsNashEquilibrium μ} =
      e '' equilibriumPairs G.payoff₁ fun b a => G.payoff₂ a b := by
    ext μ
    have hμ : e (μ .row, μ .col) = μ := by
      funext i
      cases i <;> rfl
    have hiff : G.toStrategicGame.mixedExtension.IsNashEquilibrium μ ↔
        ((μ .row, μ .col) : StdSimplex ℝ A × StdSimplex ℝ B) ∈
          equilibriumPairs G.payoff₁ fun b a => G.payoff₂ a b := by
      rw [isNashEquilibrium_mixedExtension_iff]
      constructor
      · refine fun h => ⟨fun a ha a' => ?_, fun b hb b' => ?_⟩
        · have := h .row a (Finsupp.mem_support_iff.2 ha.ne') a'
          rwa [expectedPayoff_deviate_row, expectedPayoff_deviate_row] at this
        · have := h .col b (Finsupp.mem_support_iff.2 hb.ne') b'
          rwa [expectedPayoff_deviate_col, expectedPayoff_deviate_col] at this
      · rintro h (_ | _) a ha a'
        · exact ((G.expectedPayoff_deviate_row μ a').trans_le (h.1 a
            (((μ .row).nonneg a).lt_of_ne' (Finsupp.mem_support_iff.1 ha)) a')).trans_eq
              (G.expectedPayoff_deviate_row μ a).symm
        · exact ((G.expectedPayoff_deviate_col μ a').trans_le (h.2 a
            (((μ .col).nonneg a).lt_of_ne' (Finsupp.mem_support_iff.1 ha)) a')).trans_eq
              (G.expectedPayoff_deviate_col μ a).symm
    rw [Set.mem_ofPred_eq, hiff]
    exact ⟨fun h => ⟨_, h, hμ⟩, fun ⟨p, hp, h⟩ => h ▸ hp⟩
  obtain ⟨h₁, h₂⟩ := odd_ncard_equilibriumPairs hG.1 hG.2
  rw [hset, Set.ncard_image_of_injective _ he]
  exact ⟨h₁.image e, h₂⟩

end TwoPlayerGame

/-! ### Almost all games -/

section Generic

open MeasureTheory

variable {A B : Type*} [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
/-- For almost all payoffs in a family that contains all payoff matrices, a mixed strategy does not
have too many best responses. -/
private theorem ae_ncard_pureBestResponses_le [Finite A] [Finite B] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (T : E →ₗ[ℝ] A → B → ℝ)
    (hT : Function.Surjective T) :
    ∀ᵐ e ∂μ, ∀ y : StdSimplex ℝ B, (pureBestResponses (T e) y).ncard ≤ #y.weights.support := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  classical
  -- Compare some actions with one other action, on a set of actions of the other player.
  let L (S : Finset B) (r : S → A) (a₀ : A) : E →ₗ[ℝ] Matrix S S ℝ :=
    { toFun := fun e => Matrix.of fun i j => T e (r i) j - T e a₀ j
      map_add' := fun e e' => by
        ext i j
        simp only [map_add, Pi.add_apply, Matrix.of_apply, Matrix.add_apply]
        ring
      map_smul' := fun t e => by
        ext i j
        simp only [map_smul, Pi.smul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have hL : ∀ᵐ e ∂μ, ∀ (S : Finset B) (r : S → A) (a₀ : A), Function.Injective r →
      (∀ i, r i ≠ a₀) → (L S r a₀ e).det ≠ 0 := by
    refine ae_all_iff.2 fun S => ae_all_iff.2 fun r => ae_all_iff.2 fun a₀ => ?_
    by_cases h : Function.Injective r ∧ ∀ i, r i ≠ a₀
    · refine (ae_det_ne_zero_of_one_mem_range μ (L S r a₀) ?_).mono fun e he _ _ => he
      obtain ⟨e, he⟩ := hT fun a b => if ∃ i, r i = a ∧ (i : B) = b then 1 else 0
      refine ⟨e, ?_⟩
      ext i j
      have h₁ : ¬ ∃ i', r i' = a₀ ∧ (i' : B) = j := fun ⟨i', h', _⟩ => h.2 i' h'
      have h₂ : (∃ i', r i' = r i ∧ (i' : B) = j) ↔ i = j :=
        ⟨fun ⟨i', h', h''⟩ => h.1 h' ▸ Subtype.ext h'', fun h' => ⟨i, rfl, by rw [h']⟩⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, he, h₁, h₂, ↓reduceIte,
        sub_zero, Matrix.one_apply]
    · exact .of_forall fun e h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  filter_upwards [hL] with e he y
  by_contra! hlt
  let S := y.weights.support
  have hfin := Set.toFinite (pureBestResponses (T e) y)
  -- Choose more best responses than there are actions in use.
  obtain ⟨a₀, ha₀⟩ : (pureBestResponses (T e) y).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hcard : Fintype.card S ≤ Fintype.card (hfin.toFinset.erase a₀) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_erase_of_mem (hfin.mem_toFinset.2 ha₀),
      ← Set.ncard_eq_toFinset_card _ hfin]
    exact Nat.le_sub_one_of_lt hlt
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hr (i : S) : (r i : A) ∈ pureBestResponses (T e) y :=
    hfin.mem_toFinset.1 (mem_of_mem_erase (r i).2)
  refine he S (fun i => r i) a₀ (Subtype.val_injective.comp r.injective)
    (fun i => ne_of_mem_erase (r i).2) ?_
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun i => y.weights i, fun h => ?_, ?_⟩
  · have h₁ : S.Nonempty := by
      by_contra h₁
      have h₂ := y.total
      have h₃ : y.weights.support = ∅ := not_nonempty_iff_eq_empty.1 h₁
      rw [Finsupp.sum, h₃, sum_empty] at h₂
      exact zero_ne_one h₂
    obtain ⟨i, hi⟩ := h₁
    exact Finsupp.mem_support_iff.1 hi (congrFun h ⟨i, hi⟩)
  · funext i
    have hval (a : A) : y.iConvexComb (T e a) = ∑ j : S, T e a j * y.weights j := by
      rw [iConvexComb_eq_univ_sum, sum_coe_sort S fun j => T e a j * y.weights j]
      refine (sum_congr rfl fun _ _ => mul_comm _ _).trans
        (sum_subset (subset_univ S) fun j _ hj => ?_).symm
      rw [Finsupp.notMem_support_iff.1 hj, mul_zero]
    have h₁ := (hr i a₀).antisymm (ha₀ (r i))
    rw [hval, hval] at h₁
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.of_apply,
      sub_mul, sum_sub_distrib, Pi.zero_apply]
    linarith

/-- **Almost all games are nondegenerate**, if the payoffs are chosen with a density.

Reference: von Stengel, *Computing Equilibria for Two-Person Games*, in: *Handbook of Game Theory* 3
(2002), ch. 45, §2.6. -/
theorem TwoPlayerGame.ae_hasFewBestResponses :
    ∀ᵐ p : (A → B → ℝ) × (A → B → ℝ), (TwoPlayerGame.mk p.1 p.2).HasFewBestResponses := by
  have (_ : A) : (volume : Measure (B → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi B
  have : (volume : Measure (A → B → ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure ((A → B → ℝ) × (A → B → ℝ))).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (A → B → ℝ)).prod volume).IsAddHaarMeasure
  have h₁ := ae_ncard_pureBestResponses_le (A := A) (B := B)
    (volume : Measure ((A → B → ℝ) × (A → B → ℝ))) (LinearMap.fst ℝ _ _) Prod.fst_surjective
  have h₂ := ae_ncard_pureBestResponses_le (A := B) (B := A)
    (volume : Measure ((A → B → ℝ) × (A → B → ℝ)))
    { toFun := fun p b a => p.2 a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun w => ⟨(0, fun a b => w b a), rfl⟩
  filter_upwards [h₁, h₂] with p hp hp'
  exact ⟨hp, hp'⟩

/-- **Almost all games have an odd number of equilibria.** -/
theorem TwoPlayerGame.ae_odd_ncard_isNashEquilibrium {A B : Type u} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] : ∀ᵐ p : (A → B → ℝ) × (A → B → ℝ),
      {μ | (TwoPlayerGame.mk p.1 p.2).toStrategicGame.mixedExtension.IsNashEquilibrium μ}.Finite ∧
      Odd {μ | (TwoPlayerGame.mk p.1 p.2).toStrategicGame.mixedExtension.IsNashEquilibrium
        μ}.ncard :=
  ae_hasFewBestResponses.mono fun _ h => h.odd_ncard_isNashEquilibrium

end Generic

end

end GameTheoryLib
