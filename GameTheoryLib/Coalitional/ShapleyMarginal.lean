module

public import GameTheoryLib.Coalitional.ShapleyAxioms
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Shapley value and marginal contributions

A player's marginal contribution to a coalition is what the coalition gains when the player joins.
The Shapley value depends only on these contributions, and it grows with them. By Young's theorem,
it is the only rule that shares the worth of all players, pays interchangeable players equally, and
depends only on the marginal contributions. This does not need additivity.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N K : Type*} [DecidableEq N] [Field K]

/-- The payoff of each player depends only on what this player adds to the coalitions of others.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 19.26. -/
@[expose]
def DependsOnMarginals (φ : CoalitionalGame N K → N → K) : Prop :=
  ∀ (G H : CoalitionalGame N K) (i : N),
    (∀ S, i ∉ S → G.worth (insert i S) - G.worth S = H.worth (insert i S) - H.worth S) →
      φ G i = φ H i

/-- Nobody gets less when their marginal contributions grow. This is also called strong
monotonicity.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 19.25. -/
@[expose]
def IsMonotoneInMarginals [LE K] (φ : CoalitionalGame N K → N → K) : Prop :=
  ∀ (G H : CoalitionalGame N K) (i : N),
    (∀ S, i ∉ S → G.worth (insert i S) - G.worth S ≤ H.worth (insert i S) - H.worth S) →
      φ G i ≤ φ H i

omit [DecidableEq N] in
/-- If the worths of some coalitions grow, and all other worths stay the same, then nobody gets less
who belongs to all these coalitions.

Reference: Young, *Cost Allocation*, equation (20), with a sign change because costs are not worths.
-/
@[expose]
def IsCoalitionallyMonotone [LE K] (φ : CoalitionalGame N K → N → K) : Prop :=
  ∀ (G H : CoalitionalGame N K) (i : N), (∀ S, i ∈ S → G.worth S ≤ H.worth S) →
    (∀ S, i ∉ S → G.worth S = H.worth S) → φ G i ≤ φ H i

theorem IsMonotoneInMarginals.dependsOnMarginals [PartialOrder K]
    {φ : CoalitionalGame N K → N → K} (h : IsMonotoneInMarginals φ) : DependsOnMarginals φ :=
  fun G H i hGH => (h G H i fun S hS => (hGH S hS).le).antisymm
    (h H G i fun S hS => (hGH S hS).ge)

theorem IsMonotoneInMarginals.isCoalitionallyMonotone [PartialOrder K] [IsOrderedAddMonoid K]
    {φ : CoalitionalGame N K → N → K} (h : IsMonotoneInMarginals φ) :
    IsCoalitionallyMonotone φ := fun G H i hle heq => h G H i fun S hS => by
  rw [heq S hS]
  exact sub_le_sub_right (hle _ (Finset.mem_insert_self i S)) _

/-- The Shapley value depends only on the marginal contributions, also in subgames.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.27. -/
theorem shapleyValueOn_congr {G H : CoalitionalGame N K} {A : Finset N} {i : N}
    (h : ∀ S ⊆ A, i ∉ S → insert i S ⊆ A →
      G.worth (insert i S) - G.worth S = H.worth (insert i S) - H.worth S) :
    G.shapleyValueOn A i = H.shapleyValueOn A i := by
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hSA, hi⟩ := Finset.mem_filter.1 hS
  rw [Finset.mem_powerset] at hSA
  have := h (S.erase i) ((Finset.erase_subset _ _).trans hSA) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at this
  rw [this hSA]

theorem dependsOnMarginals_shapleyValue [Fintype N] :
    DependsOnMarginals (shapleyValue : CoalitionalGame N K → N → K) :=
  fun _ _ _ h => shapleyValueOn_congr fun S _ hS _ => h S hS

/-- The Shapley value of a player grows with the marginal contributions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.27. -/
theorem isMonotoneInMarginals_shapleyValue [Fintype N] [LinearOrder K] [IsStrictOrderedRing K] :
    IsMonotoneInMarginals (shapleyValue : CoalitionalGame N K → N → K) := by
  intro G H i h
  refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := h (S.erase i) (Finset.notMem_erase i S)
  rwa [Finset.insert_erase (Finset.mem_filter.1 hS).2] at this

/-- The properties of the Shapley value in Young's theorem: efficiency, symmetry and marginality. -/
structure SatisfiesYoungAxioms [Fintype N] (φ : CoalitionalGame N K → N → K) : Prop where
  /-- The payoffs share the worth of all players. -/
  sum_eq : ∀ G, ∑ i, φ G i = G.worth Finset.univ
  /-- Interchangeable players receive the same payoff. -/
  eq_of_areInterchangeable : ∀ G i j, G.AreInterchangeable i j → φ G i = φ G j
  /-- The payoffs depend only on the marginal contributions. -/
  dependsOnMarginals : DependsOnMarginals φ

variable [Fintype N] [CharZero K]

theorem satisfiesYoungAxioms_shapleyValue :
    SatisfiesYoungAxioms (shapleyValue : CoalitionalGame N K → N → K) where
  sum_eq := satisfiesShapleyAxioms_shapleyValue.sum_eq
  eq_of_areInterchangeable := satisfiesShapleyAxioms_shapleyValue.eq_of_areInterchangeable
  dependsOnMarginals := dependsOnMarginals_shapleyValue

/-- Two rules with the properties agree on combinations of unanimity games. -/
private theorem SatisfiesYoungAxioms.eq_on_sum {φ ψ : CoalitionalGame N K → N → K}
    (hφ : SatisfiesYoungAxioms φ) (hψ : SatisfiesYoungAxioms ψ) (c : Finset N → K)
    (s : Finset (Finset N)) :
    φ (∑ R ∈ s, c R • unanimityGame R) = ψ (∑ R ∈ s, c R • unanimityGame R) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    set G : CoalitionalGame N K := ∑ R ∈ s, c R • unanimityGame R with hG
    -- A player outside `R` does not notice that the game of `R` is left out.
    have hout (i : N) (h : ∃ R ∈ s, i ∉ R) : φ G i = ψ G i := by
      obtain ⟨R, hR, hi⟩ := h
      have key (S : Finset N) (_ : i ∉ S) : G.worth (insert i S) - G.worth S =
          (∑ R ∈ s.erase R, c R • unanimityGame R : CoalitionalGame N K).worth (insert i S) -
            (∑ R ∈ s.erase R, c R • unanimityGame R : CoalitionalGame N K).worth S := by
        rw [hG, ← Finset.add_sum_erase _ _ hR]
        simp only [worth_add, worth_smul, unanimityGame, Finset.subset_insert_iff_of_notMem hi]
        ring
      rw [hφ.dependsOnMarginals G _ i key, hψ.dependsOnMarginals G _ i key,
        ih _ (Finset.erase_ssubset hR)]
    -- All other players are interchangeable.
    have hin (i j : N) (hi : ∀ R ∈ s, i ∈ R) (hj : ∀ R ∈ s, j ∈ R) : G.AreInterchangeable i j := by
      intro S hiS hjS
      rcases eq_or_ne i j with rfl | hij
      · rfl
      simp only [hG, worth_sum]
      refine Finset.sum_congr rfl fun R hR => ?_
      have h₁ : ¬ R ⊆ insert i S := fun h =>
        (Finset.mem_insert.1 (h (hj R hR))).elim hij.symm hjS
      have h₂ : ¬ R ⊆ insert j S := fun h => (Finset.mem_insert.1 (h (hi R hR))).elim hij hiS
      simp only [worth_smul, unanimityGame, h₁, h₂, and_false]
    funext i
    by_cases hi : ∃ R ∈ s, i ∉ R
    · exact hout i hi
    push Not at hi
    let D : Finset N := Finset.univ.filter fun j => ∀ R ∈ s, j ∈ R
    have hiD : i ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
    have hsum {χ : CoalitionalGame N K → N → K} (hχ : SatisfiesYoungAxioms χ) :
        D.card * χ G i + ∑ j ∈ Dᶜ, χ G j = G.worth Finset.univ := by
      rw [← hχ.sum_eq, ← Finset.sum_add_sum_compl D, ← nsmul_eq_mul, ← Finset.sum_const]
      congr 1
      exact Finset.sum_congr rfl fun j hj =>
        hχ.eq_of_areInterchangeable G i j (hin i j hi (Finset.mem_filter.1 hj).2)
    have hrest : ∑ j ∈ Dᶜ, φ G j = ∑ j ∈ Dᶜ, ψ G j := Finset.sum_congr rfl fun j hj => by
      refine hout j ?_
      by_contra h
      push Not at h
      exact Finset.mem_compl.1 hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hiD) :
      (D.card : K) ≠ 0) ?_
    linear_combination hsum hφ - hsum hψ - hrest

/-- **Young's theorem.** The Shapley value is the only rule that shares the worth of all players,
pays interchangeable players equally, and depends only on the marginal contributions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.29. -/
theorem satisfiesYoungAxioms_iff {φ : CoalitionalGame N K → N → K} :
    SatisfiesYoungAxioms φ ↔ φ = shapleyValue := by
  constructor
  · intro h
    funext G
    have := h.eq_on_sum satisfiesYoungAxioms_shapleyValue G.dividend Finset.univ
    rwa [sum_dividend_smul_unanimityGame] at this
  · rintro rfl
    exact satisfiesYoungAxioms_shapleyValue

end

end GameTheoryLib.CoalitionalGame
