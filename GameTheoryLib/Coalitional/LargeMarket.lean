module

public import GameTheoryLib.Coalitional.Technology
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large markets almost have a core

In a market game, the players exchange goods and can also pay each other. If the utilities are
concave, then the core is not empty (`Market.isTotallyBalanced_game`). Now we allow any utilities
that do not grow faster than a linear function. There may be indivisible goods, for example. Then
the core can be empty. But with many players of each type, it is almost not empty
(`LargeMarket.exists_mem_weakEpsilonCore`).
-/

namespace GameTheoryLib

public section

open Finset Filter

/-- A market with the types of players `K` and the goods `L`. A player of type `t` owns
`endowment t`, and the bundle `x` is worth `utility t x` units of money for this player.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
§8. -/
structure LargeMarket (K L : Type*) where
  /-- The goods that a player of each type owns. -/
  endowment : K → L → ℝ
  /-- The amounts of goods are not negative. -/
  endowment_nonneg : ∀ t, 0 ≤ endowment t
  /-- What a bundle is worth for a player of each type, in units of money. -/
  utility : K → (L → ℝ) → ℝ

namespace LargeMarket

variable {K L : Type*} (m : LargeMarket K L)

/-- The largest total utility of a group after an exchange of goods. The member `i` has the type
`τ i`. It is a supremum, which does not need to be attained. -/
@[expose] noncomputable def groupWorth {ι : Type*} [Fintype ι] (τ : ι → K) : ℝ :=
  sSup ((fun x : ι → L → ℝ => ∑ i, m.utility (τ i) (x i)) ''
    {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ i, m.endowment (τ i)})

/-- The technology of a market: the worth of a group with `s t` players of each type `t`. -/
@[expose] noncomputable def technology [Fintype K] : Technology K where
  worth s := m.groupWorth (Sigma.fst : (Σ t, Fin (s t)) → K)
  worth_zero := by
    have : IsEmpty (Σ t, Fin ((0 : K → ℕ) t)) := ⟨fun i => Fin.elim0 i.2⟩
    have h : ({x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ i : Σ t, Fin ((0 : K → ℕ) t), m.endowment i.1} :
        Set ((Σ t, Fin ((0 : K → ℕ) t)) → L → ℝ)).Nonempty :=
      ⟨0, fun _ => le_rfl, by rw [univ_eq_empty, sum_empty, sum_empty]⟩
    rw [groupWorth]
    simp only [univ_eq_empty, sum_empty] at h ⊢
    rw [h.image_const, csSup_singleton]

variable {m} {ι ι' : Type*} [Fintype ι] [Fintype ι'] {τ : ι → K} {τ' : ι' → K}

/-- Only the types of the players matter. -/
private theorem groupWorth_congr (e : ι ≃ ι') (h : ∀ i, τ' (e i) = τ i) :
    m.groupWorth τ = m.groupWorth τ' := by
  have hsum : ∑ i, m.endowment (τ i) = ∑ i, m.endowment (τ' i) := by
    rw [← e.sum_comp]
    simp only [h]
  rw [groupWorth, groupWorth]
  congr 1
  ext c
  constructor
  · rintro ⟨x, ⟨hx₀, hx⟩, rfl⟩
    refine ⟨fun i => x (e.symm i), ⟨fun i => hx₀ _, ?_⟩, ?_⟩
    · rw [e.symm.sum_comp x, hx, hsum]
    · dsimp only
      rw [← e.sum_comp]
      simp only [h, Equiv.symm_apply_apply]
  · rintro ⟨x, ⟨hx₀, hx⟩, rfl⟩
    refine ⟨fun i => x (e i), ⟨fun i => hx₀ _, ?_⟩, ?_⟩
    · rw [e.sum_comp x, hx, ← hsum]
    · dsimp only
      rw [← e.sum_comp fun i => m.utility (τ' i) (x i)]
      simp only [h]

/-- The worth of a group is given by the technology. -/
theorem groupWorth_eq [Fintype K] [DecidableEq K] (τ : ι → K) :
    m.groupWorth τ = m.technology.worth fun t => #{i | τ i = t} := by
  refine groupWorth_congr ((Equiv.sigmaFiberEquiv τ).symm.trans
    (Equiv.sigmaCongrRight fun t => Fintype.equivFinOfCardEq (Fintype.card_subtype _))) fun i => rfl

/-- In the game with `k` players of each type, a coalition is worth the largest total utility of its
members after an exchange of goods. -/
theorem worth_replica [Fintype K] [DecidableEq K] {k : ℕ} (S : Finset (K × Fin k)) :
    (m.technology.replica k).worth S = m.groupWorth fun i : S => i.1.1 := by
  rw [groupWorth_eq]
  change m.technology.worth _ = _
  congr 1
  funext t
  rw [← card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext i
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and]
  refine ⟨fun h => ⟨⟨i, h.1⟩, h.2, rfl⟩, ?_⟩
  rintro ⟨j, h, rfl⟩
  exact ⟨j.2, h⟩

variable [Fintype L] {a : L → ℝ} {b : ℝ}

private theorem sum_utility_le (h : ∀ t x, 0 ≤ x → m.utility t x ≤ a ⬝ᵥ x + b) {x : ι → L → ℝ}
    (hx₀ : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = ∑ i, m.endowment (τ i)) :
    ∑ i, m.utility (τ i) (x i) ≤ ∑ i, (a ⬝ᵥ m.endowment (τ i) + b) := by
  refine (sum_le_sum fun i _ => h _ _ (hx₀ i)).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, ← dotProduct_sum, ← dotProduct_sum, hx]

omit [Fintype L] in
private theorem nonempty_image (τ : ι → K) : ((fun x : ι → L → ℝ => ∑ i, m.utility (τ i) (x i)) ''
    {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ i, m.endowment (τ i)}).Nonempty :=
  ⟨_, fun i => m.endowment (τ i), ⟨fun _ => m.endowment_nonneg _, rfl⟩, rfl⟩

private theorem groupWorth_le (h : ∀ t x, 0 ≤ x → m.utility t x ≤ a ⬝ᵥ x + b) (τ : ι → K) :
    m.groupWorth τ ≤ ∑ i, (a ⬝ᵥ m.endowment (τ i) + b) := by
  refine csSup_le (nonempty_image τ) ?_
  rintro _ ⟨x, ⟨hx₀, hx⟩, rfl⟩
  exact sum_utility_le h hx₀ hx

private theorem le_groupWorth (h : ∀ t x, 0 ≤ x → m.utility t x ≤ a ⬝ᵥ x + b) {x : ι → L → ℝ}
    (hx₀ : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = ∑ i, m.endowment (τ i)) :
    ∑ i, m.utility (τ i) (x i) ≤ m.groupWorth τ := by
  refine le_csSup ⟨∑ i, (a ⬝ᵥ m.endowment (τ i) + b), ?_⟩ ⟨x, ⟨hx₀, hx⟩, rfl⟩
  rintro _ ⟨y, ⟨hy₀, hy⟩, rfl⟩
  exact sum_utility_le h hy₀ hy

/-- Two groups together can keep their own exchanges. So they are worth at least as much as both
alone. -/
theorem isSuperadditive_technology [Fintype K]
    (h : ∀ t x, 0 ≤ x → m.utility t x ≤ a ⬝ᵥ x + b) : m.technology.IsSuperadditive := by
  classical
  intro s s'
  let τ : (Σ t, Fin (s t)) ⊕ (Σ t, Fin (s' t)) → K := Sum.elim Sigma.fst Sigma.fst
  have hτ : m.technology.worth (s + s') = m.groupWorth τ := by
    rw [groupWorth_eq]
    congr 1
    funext t
    have hcard (r : K → ℕ) : #{i : Σ t, Fin (r t) | i.1 = t} = r t := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype t), Fintype.card_fin]
    simp only [← Fintype.card_subtype, Pi.add_apply] at hcard ⊢
    rw [Fintype.card_congr (Equiv.subtypeSum ..), Fintype.card_sum]
    exact (congrArg₂ _ (hcard s) (hcard s')).symm
  rw [hτ, ← le_sub_iff_add_le]
  refine csSup_le (nonempty_image _) ?_
  rintro _ ⟨x, ⟨hx₀, hx⟩, rfl⟩
  rw [le_sub_comm]
  refine csSup_le (nonempty_image _) ?_
  rintro _ ⟨y, ⟨hy₀, hy⟩, rfl⟩
  rw [le_sub_iff_add_le']
  have := le_groupWorth (τ := τ) h (x := Sum.elim x y)
    (by rintro (i | i); exacts [hx₀ i, hy₀ i]) (by simp [Fintype.sum_sum_type, τ, hx, hy])
  simpa [Fintype.sum_sum_type, τ] using this

/-- The worth for each player is bounded. -/
theorem isBoundedPerCapita_technology [Fintype K]
    (h : ∀ t x, 0 ≤ x → m.utility t x ≤ a ⬝ᵥ x + b) : m.technology.IsBoundedPerCapita := by
  refine ⟨∑ t, (a ⬝ᵥ m.endowment t + b), fun k => (groupWorth_le h _).trans_eq ?_⟩
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  exact mul_comm _ _

/-- **Large markets almost have a core.** The utilities do not need to be concave or continuous.
They only need to be at most as large as a linear function plus a constant. Then for each `ε > 0`
and all large `k`, the market with `k` players of each type has an element of the weak `ε`-core.
Players of the same type get the same, and each player gets at least the own worth.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
Theorem 8.1 (Shapley and Shubik), for players with the same utility. This version follows from
Wooders' theorem. -/
theorem exists_mem_weakEpsilonCore [Fintype K] [DecidableEq K] [Nonempty K]
    (h : ∀ t x, 0 ≤ x → m.utility t x ≤ a ⬝ᵥ x + b) : ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ∃ x : K → ℝ, (∀ t, m.technology.worth (Pi.single t 1) ≤ x t) ∧
        (fun i : K × Fin k => x i.1) ∈ (m.technology.replica k).weakEpsilonCore ε := by
  obtain ⟨_, -, hp⟩ := Technology.exists_mem_weakEpsilonCore (isSuperadditive_technology h)
    (isBoundedPerCapita_technology h)
  exact fun ε hε => (hp ε hε).mono fun _ hk =>
    hk.imp fun _ hx => hx.2

end LargeMarket

end

end GameTheoryLib
