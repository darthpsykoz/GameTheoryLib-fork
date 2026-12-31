module

public import GameTheoryLib.Coalitional.WeberSet
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Positivity

/-!
# The Owen value

The players belong to unions, which enter the game together. First the unions are ordered at random,
and then the players inside each union. The Owen value gives each player the expected marginal
contribution. All players together still share the worth of the whole group.

The members of a union receive together the Shapley value of their union in the game between the
unions. If each player is alone, or if all players are in one union, then the Owen value is the
Shapley value.

The unions are given by a function `u`, and player `i` belongs to the union `u i`.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N B K : Type*}

section Defs

variable [Fintype N] [DecidableEq B]

/-- The game between the unions. A set of unions is worth what all their members are worth together.

Reference: Winter, *The Shapley Value* (2002), §7, where it is the game `v*`. -/
@[expose]
def unionGame [Zero K] (u : N → B) (G : CoalitionalGame N K) : CoalitionalGame B K where
  worth Q := G.worth {i | u i ∈ Q}
  worth_empty := by simp

/-- The **Owen value** for the unions `u`. The dividend of a coalition is first shared equally among
the unions that have members in it. Then each of these unions shares its part equally among its
members in the coalition. By `owenValue_eq_sum_marginalVector`, this is the expected marginal
contribution for a random order of the unions and of the players in each union.

Reference: Winter, *The Shapley Value* (2002), §7. -/
@[expose]
def owenValue [DecidableEq N] [Field K] (u : N → B) (G : CoalitionalGame N K) (i : N) : K :=
  ∑ T with i ∈ T, G.dividend T / ((T.image u).card * {j ∈ T | u j = u i}.card)

/-- The axioms of the Owen value for the unions `u`.

Reference: Winter, *The Shapley Value* (2002), §7. -/
structure SatisfiesOwenAxioms [DecidableEq N] [AddCommMonoid K] (u : N → B)
    (φ : CoalitionalGame N K → N → K) : Prop where
  /-- The payoffs share the worth of all players. -/
  sum_eq : ∀ G, ∑ i, φ G i = G.worth Finset.univ
  /-- Interchangeable players of the same union receive the same payoff. -/
  eq_of_areInterchangeable : ∀ G i j, u i = u j → G.AreInterchangeable i j → φ G i = φ G j
  /-- Two unions that are interchangeable in the game between the unions receive the same amount. -/
  sum_eq_of_areInterchangeable : ∀ G b c, (unionGame u G).AreInterchangeable b c →
    ∑ i with u i = b, φ G i = ∑ i with u i = c, φ G i
  /-- Null players receive nothing. -/
  eq_zero_of_isNullPlayer : ∀ G i, G.IsNullPlayer i → φ G i = 0
  /-- The payoffs in a sum of games are the sums of the payoffs. -/
  map_add : ∀ G H, φ (G + H) = φ G + φ H

end Defs

variable [Fintype N] [DecidableEq N] [DecidableEq B] {u : N → B}

section Uniqueness

variable [Field K] [CharZero K] {φ ψ : CoalitionalGame N K → N → K}

/-- The axioms determine the payoffs in a multiple of a unanimity game. -/
theorem SatisfiesOwenAxioms.smul_unanimityGame (h : SatisfiesOwenAxioms u φ) (c : K)
    (R : Finset N) (i : N) : φ (c • unanimityGame R) i =
      if i ∈ R then c / ((R.image u).card * {j ∈ R | u j = u i}.card) else 0 := by
  have hnull (j : N) (hj : j ∉ R) : φ (c • unanimityGame R) j = 0 :=
    h.eq_zero_of_isNullPlayer _ j fun S => by
      simp only [worth_smul, unanimityGame, Finset.subset_insert_iff_of_notMem hj]
  split_ifs with hi
  swap
  · exact hnull i hi
  have hne : R.Nonempty := ⟨i, hi⟩
  have hsym (j : N) (hj : j ∈ R) (hij : u j = u i) :
      φ (c • unanimityGame R) j = φ (c • unanimityGame R) i := by
    refine h.eq_of_areInterchangeable _ j i hij fun S hjS hiS => ?_
    rcases eq_or_ne j i with rfl | hji
    · rfl
    · have h₁ : ¬ R ⊆ insert j S := fun hR =>
        (Finset.mem_insert.1 (hR hi)).elim (fun h => hji h.symm) hiS
      have h₂ : ¬ R ⊆ insert i S := fun hR => (Finset.mem_insert.1 (hR hj)).elim hji hjS
      simp only [worth_smul, unanimityGame, h₁, h₂, and_false]
  -- Every union with members in `R` receives the same amount.
  have hunion (b : B) (hb : b ∈ R.image u) :
      ∑ j with u j = b, φ (c • unanimityGame R) j =
        ∑ j with u j = u i, φ (c • unanimityGame R) j := by
    refine h.sum_eq_of_areInterchangeable _ b (u i) fun Q hbQ hiQ => ?_
    rcases eq_or_ne b (u i) with rfl | hbi
    · rfl
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      have h₁ : ¬ R ⊆ ({k | u k ∈ insert (u j) Q} : Finset N) := fun hR => by
        have := (Finset.mem_filter.1 (hR hi)).2
        exact (Finset.mem_insert.1 this).elim (fun h => hbi h.symm) hiQ
      have h₂ : ¬ R ⊆ ({k | u k ∈ insert (u i) Q} : Finset N) := fun hR => by
        have := (Finset.mem_filter.1 (hR hj)).2
        exact (Finset.mem_insert.1 this).elim hbi hbQ
      simp only [unionGame, worth_smul, unanimityGame, h₁, h₂, and_false]
  have hinner : ∑ j with u j = u i, φ (c • unanimityGame R) j =
      {j ∈ R | u j = u i}.card * φ (c • unanimityGame R) i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset_filter _ (Finset.subset_univ R))
      (fun j hj => hnull j fun hjR => ?_) fun j hj => ?_
    · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj.2 ⟨hjR, hj.1⟩
    · exact (hsym j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).symm
  have htotal := h.sum_eq (c • unanimityGame R)
  have hw : (c • unanimityGame R : CoalitionalGame N K).worth Finset.univ = c := by
    simp [unanimityGame, hne]
  have hinR (b : B) (hb : b ∈ R.image u) : ∑ j ∈ R with u j = b, φ (c • unanimityGame R) j =
      {j ∈ R | u j = u i}.card * φ (c • unanimityGame R) i := by
    rw [← hinner, ← hunion b hb]
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ R))
      fun j hj hj' => hnull j fun hjR => hj' ?_
    exact Finset.mem_filter.2 ⟨hjR, (Finset.mem_filter.1 hj).2⟩
  rw [hw, ← Finset.sum_subset (Finset.subset_univ R) fun j _ hj => hnull j hj,
    ← Finset.sum_fiberwise_of_maps_to (t := R.image u) fun j hj => Finset.mem_image_of_mem u hj,
    Finset.sum_congr rfl hinR, Finset.sum_const, nsmul_eq_mul] at htotal
  have h₁ : ((R.image u).card : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 (hne.image u)).ne'
  have h₂ : ({j ∈ R | u j = u i}.card : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2
      ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩ : 0 < {j ∈ R | u j = u i}.card).ne'
  rw [eq_div_iff (mul_ne_zero h₁ h₂), mul_comm, mul_assoc]
  exact htotal

/-- The axioms determine the value.

Reference: Winter, *The Shapley Value* (2002), §7, the theorem of Owen. -/
theorem SatisfiesOwenAxioms.eq_owenValue (h : SatisfiesOwenAxioms u φ) : φ = owenValue u := by
  ext G i
  have hG := congrArg (AddMonoidHom.mk' φ h.map_add) G.sum_dividend_smul_unanimityGame
  rw [map_sum] at hG
  have := congrFun hG i
  rw [Finset.sum_apply] at this
  rw [show φ G i = _ from this.symm, owenValue, Finset.sum_filter]
  exact Finset.sum_congr rfl fun R _ => h.smul_unanimityGame _ R i

end Uniqueness

section Average

variable [Fintype B]

/-- The order of the players for an order `σ` of the unions and an order `τ` of the players. The
unions enter in the order `σ`, and the members of each union in the order `τ`. -/
@[expose]
def unionOrder (u : N → B) (σ : B ≃ Fin (Fintype.card B)) (τ : N ≃ Fin (Fintype.card N)) (i : N) :
    Fin (Fintype.card B) ×ₗ Fin (Fintype.card N) :=
  toLex (σ (u i), τ i)

omit [DecidableEq N] [DecidableEq B] in
/-- Different players have different places in the order. -/
theorem injective_unionOrder (u : N → B) (σ : B ≃ Fin (Fintype.card B))
    (τ : N ≃ Fin (Fintype.card N)) : Function.Injective (unionOrder u σ τ) := fun _ _ h =>
  τ.injective (congrArg Prod.snd (toLex.injective h))

omit [DecidableEq N] in
/-- The members of a union add together what the union adds in the game between the unions. -/
theorem sum_marginalVector_unionOrder [AddCommGroup K] (G : CoalitionalGame N K)
    (σ : B ≃ Fin (Fintype.card B)) (τ : N ≃ Fin (Fintype.card N)) (b : B) :
    ∑ i with u i = b, G.marginalVector (unionOrder u σ τ) i =
      (unionGame u G).marginalVector σ b := by
  classical
  have hle (i j : N) (h : unionOrder u σ τ j ≤ unionOrder u σ τ i) : σ (u j) ≤ σ (u i) :=
    (Prod.Lex.toLex_le_toLex.1 h).elim le_of_lt fun h => h.1.le
  have h₁ := G.sum_marginalVector_of_forall_le (injective_unionOrder u σ τ)
    (S := {i | σ (u i) ≤ σ b}) fun i hi j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hle i j hj).trans hi
  have h₂ := G.sum_marginalVector_of_forall_le (injective_unionOrder u σ τ)
    (S := {i | σ (u i) < σ b}) fun i hi j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hle i j hj).trans_lt hi
  have hsub : ({i | σ (u i) < σ b} : Finset N) ⊆ ({i | σ (u i) ≤ σ b} : Finset N) :=
    Finset.monotone_filter_right _ fun i _ => le_of_lt
  have hdiff : ({i | σ (u i) ≤ σ b} : Finset N) \ ({i | σ (u i) < σ b} : Finset N) =
      ({i | u i = b} : Finset N) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => σ.injective (le_antisymm h.1 h.2), fun h => by simp [h]⟩
  have h₃ := Finset.sum_sdiff (f := G.marginalVector (unionOrder u σ τ)) hsub
  rw [h₁, h₂, hdiff] at h₃
  rw [eq_sub_of_add_eq h₃]
  simp [marginalVector, unionGame]

variable [Field K] [CharZero K]

open scoped Nat

omit [Fintype N] [DecidableEq N] [DecidableEq B] [Fintype B] in
private theorem card_orders {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card (α ≃ Fin (Fintype.card α)) = (Fintype.card α)! :=
  Fintype.card_equiv (Fintype.equivFin α)

/-- The members of a union receive together the average for the order of the unions. -/
private theorem sum_average (u : N → B) (G : CoalitionalGame N K) (b : B) :
    ∑ i with u i = b, (∑ σ : B ≃ Fin (Fintype.card B), ∑ τ : N ≃ Fin (Fintype.card N),
      G.marginalVector (unionOrder u σ τ) i) / ((Fintype.card B)! * (Fintype.card N)! : K) =
        (∑ σ : B ≃ Fin (Fintype.card B), (unionGame u G).marginalVector σ b) /
          (Fintype.card B)! := by
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_comm (s := ({i | u i = b} : Finset N)), sum_marginalVector_unionOrder,
    Finset.sum_const, Finset.card_univ, card_orders, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]

/-- The expected marginal contributions satisfy the axioms. -/
private theorem satisfiesOwenAxioms_average : SatisfiesOwenAxioms (K := K) u fun G i =>
    (∑ σ : B ≃ Fin (Fintype.card B), ∑ τ : N ≃ Fin (Fintype.card N),
      G.marginalVector (unionOrder u σ τ) i) / ((Fintype.card B)! * (Fintype.card N)!) where
  sum_eq G := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset N)),
      G.sum_marginalVector (injective_unionOrder u _ _), Finset.sum_const, Finset.card_univ,
      card_orders, nsmul_eq_mul]
    rw [← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))]
  eq_of_areInterchangeable G i j hij h := by
    refine congrArg (· / _) (Finset.sum_congr rfl fun σ _ => ?_)
    rw [← Equiv.sum_comp ((Equiv.swap i j).equivCongr (Equiv.refl (Fin (Fintype.card N))))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← h.marginalVector_comp_swap]
    refine congrArg (fun e => G.marginalVector e i) (funext fun k => ?_)
    have hu : u (Equiv.swap i j k) = u k := by
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂
      · rw [h₁, hij]
      · rw [h₂, hij]
      · rfl
    simp [unionOrder, hu]
  sum_eq_of_areInterchangeable G b c h := by
    rw [sum_average, sum_average]
    congr 1
    rw [← Equiv.sum_comp ((Equiv.swap b c).equivCongr (Equiv.refl (Fin (Fintype.card B))))]
    exact Finset.sum_congr rfl fun σ _ => h.marginalVector_comp_swap σ
  eq_zero_of_isNullPlayer G i h := by
    refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun σ _ =>
      Finset.sum_eq_zero fun τ _ => ?_))
    rw [marginalVector, filter_le_eq_insert (injective_unionOrder u σ τ), h, sub_self]
  map_add G H := funext fun i => by
    rw [Pi.add_apply, ← add_div]
    simp only [← Finset.sum_add_distrib]
    exact congrArg (· / _) (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
      add_sub_add_comm _ _ _ _)

/-- The Owen value is the average of the marginal vectors over all orders of the unions and of the
players. The unions enter one after the other, and the members of each union enter together.

Reference: Winter, *The Shapley Value* (2002), §7, where this is the definition. The source takes
the average over all orders in which each union enters together. -/
theorem owenValue_eq_sum_marginalVector (u : N → B) (G : CoalitionalGame N K) (i : N) :
    owenValue u G i = (∑ σ : B ≃ Fin (Fintype.card B), ∑ τ : N ≃ Fin (Fintype.card N),
      G.marginalVector (unionOrder u σ τ) i) / ((Fintype.card B)! * (Fintype.card N)!) :=
  (congrFun (congrFun (satisfiesOwenAxioms_average (u := u)).eq_owenValue G) i).symm

omit [Fintype B] in
/-- The Owen value is the only rule that satisfies the axioms.

Reference: Winter, *The Shapley Value* (2002), §7, the theorem of Owen. -/
theorem satisfiesOwenAxioms_iff [Finite B] {φ : CoalitionalGame N K → N → K} :
    SatisfiesOwenAxioms u φ ↔ φ = owenValue u := by
  cases nonempty_fintype B
  refine ⟨fun h => h.eq_owenValue, ?_⟩
  rintro rfl
  have h := satisfiesOwenAxioms_average (K := K) (u := u)
  rwa [h.eq_owenValue] at h

/-- The members of a union receive together the Shapley value of the union in the game between the
unions.

Reference: Winter, *The Shapley Value* (2002), §7. -/
theorem sum_owenValue_eq_shapleyValue (u : N → B) (G : CoalitionalGame N K) (b : B) :
    ∑ i with u i = b, owenValue u G i = (unionGame u G).shapleyValue b := by
  rw [shapleyValue_eq_sum_marginalVector, ← sum_average]
  exact Finset.sum_congr rfl fun i _ => owenValue_eq_sum_marginalVector u G i

end Average

section Special

variable [Field K] [CharZero K] (G : CoalitionalGame N K)

/-- If every player is alone, then the Owen value is the Shapley value. -/
theorem owenValue_eq_shapleyValue_of_injective (hu : Function.Injective u) :
    owenValue u G = G.shapleyValue := by
  ext i
  rw [shapleyValue, shapleyValueOn_eq_sum_dividend, Finset.powerset_univ, owenValue]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hi := (Finset.mem_filter.1 hT).2
  have h : ({j ∈ T | u j = u i} : Finset N) = {i} := by
    ext j
    simp only [Finset.mem_filter, hu.eq_iff, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
  rw [h, Finset.card_image_of_injective _ hu, Finset.card_singleton, Nat.cast_one, mul_one]

/-- If all players are in one union, then the Owen value is the Shapley value. -/
theorem owenValue_eq_shapleyValue_of_const (hu : ∀ i j, u i = u j) :
    owenValue u G = G.shapleyValue := by
  ext i
  rw [shapleyValue, shapleyValueOn_eq_sum_dividend, Finset.powerset_univ, owenValue]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hi := (Finset.mem_filter.1 hT).2
  have h : T.image u = {u i} := by
    ext b
    simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ hu j i, fun h => ⟨i, hi, h.symm⟩⟩
  rw [h, Finset.filter_true_of_mem fun j _ => hu j i, Finset.card_singleton, Nat.cast_one, one_mul]

end Special

section Core

open scoped Nat

variable [Finite B]

/-- The Owen value belongs to the Weber set. -/
theorem owenValue_mem_weberSet (u : N → B) (G : CoalitionalGame N ℝ) :
    owenValue u G ∈ G.weberSet := by
  classical
  cases nonempty_fintype B
  have h : owenValue u G = ∑ q : (B ≃ Fin (Fintype.card B)) × (N ≃ Fin (Fintype.card N)),
      (1 / ((Fintype.card B)! * (Fintype.card N)!) : ℝ) •
        G.marginalVector (unionOrder u q.1 q.2) := by
    ext i
    rw [owenValue_eq_sum_marginalVector, ← Finset.smul_sum, Pi.smul_apply, Finset.sum_apply,
      Fintype.sum_prod_type, smul_eq_mul, one_div_mul_eq_div]
  rw [h]
  refine G.convex_weberSet.sum_mem (fun _ _ => by positivity) ?_ fun q _ =>
    G.marginalVector_mem_weberSet_of_injective (injective_unionOrder u q.1 q.2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_orders, card_orders,
    nsmul_eq_mul, Nat.cast_mul]
  exact mul_one_div_cancel (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))

/-- In a convex game, the Owen value belongs to the core for all unions. -/
theorem IsConvex.owenValue_mem_core {G : CoalitionalGame N ℝ} (hG : G.IsConvex) (u : N → B) :
    owenValue u G ∈ G.core :=
  hG.core_eq_weberSet ▸ owenValue_mem_weberSet u G

end Core

end

end GameTheoryLib.CoalitionalGame
