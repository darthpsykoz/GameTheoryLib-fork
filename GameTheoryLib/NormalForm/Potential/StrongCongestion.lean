module

public import GameTheoryLib.NormalForm.Potential.Congestion
public import GameTheoryLib.NormalForm.StrongEquilibrium

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push

/-!
# Each player chooses one resource

Each player uses exactly one resource, for example one channel, one road or one server. A resource
costs more, or at least not less, if it has more users. Then every Nash equilibrium is a strong
equilibrium: no group of players can change its choices such that all its members gain
(`CongestionGame.isStrongEquilibrium_iff`). Since these games have Nash equilibria, they also have
strong equilibria (`CongestionGame.exists_isStrongEquilibrium`).

**The proof.** Let a group change its choices. If a resource gets more users than before, then some
member of the group is new there. This member pays at least the cost after a change alone, so it
does not gain. If no resource gets more users, then all numbers of users are the same as before.
Then the total cost of all players is the same, so not all members of the group can gain.

This is a theorem of Holzman and Law-Yone, who also treat more general sets of resources. The proof
here is our own.
-/

namespace GameTheoryLib.CongestionGame

public section

open Finset StrategicGame

variable {N R C : Type*} {G : CongestionGame N R C} [Fintype N] [DecidableEq R]
/-- The number of users of a resource if each player uses one resource. -/
private theorem load_eq {σ : ∀ i, G.strategy i} {ρ : N → R}
    (hρ : ∀ i, G.resources i (σ i) = {ρ i}) (r : R) : G.load σ r = #{i | ρ i = r} := by
  simp only [load, hρ, mem_singleton, card_filter, eq_comm]

private theorem playerCost_eq [AddCommMonoid C] {σ : ∀ i, G.strategy i} {ρ : N → R}
    (hρ : ∀ i, G.resources i (σ i) = {ρ i}) (i : N) :
    G.playerCost σ i = G.cost (ρ i) (G.load σ (ρ i)) := by
  rw [playerCost, hρ, sum_singleton]

variable [AddCommGroup C] [LinearOrder C] [IsOrderedAddMonoid C]

/-- **Nobody can organize a better agreement.** Let each action use exactly one resource, and let
the costs not decrease with the number of users. Then each Nash equilibrium is a strong
equilibrium. -/
theorem isStrongEquilibrium_of_isNashEquilibrium [DecidableEq N]
    (hone : ∀ i s, ∃ r, G.resources i s = {r}) (hcost : ∀ r, Monotone (G.cost r))
    {σ : ∀ i, G.strategy i} (hσ : G.toStrategicGame.IsNashEquilibrium σ) :
    G.toStrategicGame.IsStrongEquilibrium σ := by
  intro S hS σ' hσ'
  change ∀ i, G.strategy i at σ'
  change ∀ i ∉ S, σ' i = σ i at hσ'
  change ∃ i ∈ S, -G.playerCost σ' i ≤ -G.playerCost σ i
  by_contra! hall
  simp only [neg_lt_neg_iff] at hall
  choose ρ₀ hρ₀ using hone
  let ρ (i : N) : R := ρ₀ i (σ i)
  let ρ' (i : N) : R := ρ₀ i (σ' i)
  have hρ (i : N) : G.resources i (σ i) = {ρ i} := hρ₀ i _
  have hρ' (i : N) : G.resources i (σ' i) = {ρ' i} := hρ₀ i _
  by_cases hmore : ∃ r, G.load σ r < G.load σ' r
  · -- Some member of the group is new at the resource `r`.
    obtain ⟨r, hr⟩ := hmore
    obtain ⟨i, hi', hi⟩ : ∃ i, ρ' i = r ∧ ρ i ≠ r := by
      by_contra! hno
      rw [load_eq hρ, load_eq hρ'] at hr
      exact hr.not_ge (card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hno i hi)
    have hiS : i ∈ S := by
      by_contra hiS
      exact hi (by rw [← hi']; simp only [ρ, ρ', hσ' i hiS])
    -- After a change alone, there would be one more user at `r`.
    let ν : ∀ j, G.strategy j := Function.update σ i (σ' i)
    let κ : N → R := Function.update ρ i r
    have hκ (j : N) : G.resources j (ν j) = {κ j} := by
      rcases eq_or_ne j i with rfl | hj
      · rw [show ν j = σ' j from Function.update_self .., show κ j = r from Function.update_self ..,
          hρ', hi']
      · rw [show ν j = σ j from Function.update_of_ne hj .., hρ,
          show κ j = ρ j from Function.update_of_ne hj ..]
    have hload : G.load ν r = G.load σ r + 1 := by
      have hset : univ.filter (κ · = r) = insert i (univ.filter (ρ · = r)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        rcases eq_or_ne j i with rfl | hj
        · simp [κ]
        · simp [κ, hj]
      rw [load_eq hκ, load_eq hρ, hset, card_insert_of_notMem (by simpa using hi)]
    have h₁ : G.playerCost σ i ≤ G.playerCost ν i := neg_le_neg_iff.1 (hσ i (σ' i))
    have h₂ : G.playerCost ν i ≤ G.playerCost σ' i := by
      rw [playerCost_eq hκ, playerCost_eq hρ', hi', show κ i = r from Function.update_self ..,
        hload]
      exact hcost r hr
    exact (h₁.trans h₂).not_gt (hall i hiS)
  · -- No resource has more users than before, so all numbers of users are the same.
    push Not at hmore
    let T : Finset R := univ.image ρ ∪ univ.image ρ'
    have hT (i : N) : ρ i ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have hT' (i : N) : ρ' i ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have hsum : ∑ r ∈ T, G.load σ' r = ∑ r ∈ T, G.load σ r := by
      simp only [load_eq hρ, load_eq hρ']
      rw [← card_eq_sum_card_fiberwise fun i _ => hT i,
        ← card_eq_sum_card_fiberwise fun i _ => hT' i]
    have hsame : ∀ r ∈ T, G.load σ' r = G.load σ r :=
      (sum_eq_sum_iff_of_le fun r _ => hmore r).1 hsum
    have htotal : ∑ i, G.playerCost σ' i = ∑ i, G.playerCost σ i := by
      have h (τ : ∀ i, G.strategy i) (κ : N → R) (hκ : ∀ i, G.resources i (τ i) = {κ i})
          (hκT : ∀ i, κ i ∈ T) : ∑ i, G.playerCost τ i =
            ∑ r ∈ T, G.load τ r • G.cost r (G.load τ r) := by
        rw [← sum_fiberwise_of_maps_to fun i _ => hκT i]
        refine sum_congr rfl fun r _ => ?_
        rw [load_eq hκ, ← load_eq hκ]
        rw [sum_congr rfl fun i hi => by rw [playerCost_eq hκ, (mem_filter.1 hi).2], sum_const,
          load_eq hκ]
      rw [h σ' ρ' hρ' hT', h σ ρ hρ hT]
      exact sum_congr rfl fun r hr => by rw [hsame r hr]
    obtain ⟨i, hi⟩ := hS
    refine htotal.not_lt (sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, hall i hi⟩)
    by_cases hj : j ∈ S
    · exact (hall j hj).le
    · have h₁ : ρ' j = ρ j := by simp only [ρ, ρ', hσ' j hj]
      rw [playerCost_eq hρ', playerCost_eq hρ, h₁, hsame _ (hT j)]

/-- If each action uses exactly one resource and the costs do not decrease with the number of users,
then the strong equilibria are exactly the Nash equilibria. -/
theorem isStrongEquilibrium_iff [DecidableEq N] (hone : ∀ i s, ∃ r, G.resources i s = {r})
    (hcost : ∀ r, Monotone (G.cost r)) {σ : ∀ i, G.strategy i} :
    G.toStrategicGame.IsStrongEquilibrium σ ↔ G.toStrategicGame.IsNashEquilibrium σ :=
  ⟨fun h => h.isNashEquilibrium, isStrongEquilibrium_of_isNashEquilibrium hone hcost⟩

/-- **Strong equilibria exist** if each action uses exactly one resource and the costs do not
decrease with the number of users. -/
theorem exists_isStrongEquilibrium (hone : ∀ i s, ∃ r, G.resources i s = {r})
    (hcost : ∀ r, Monotone (G.cost r)) [Finite G.toStrategicGame.Profile]
    [Nonempty G.toStrategicGame.Profile] : ∃ σ, G.toStrategicGame.IsStrongEquilibrium σ := by
  classical
  obtain ⟨σ, hσ⟩ := G.exists_isNashEquilibrium
  exact ⟨σ, isStrongEquilibrium_of_isNashEquilibrium hone hcost hσ⟩

end

end GameTheoryLib.CongestionGame
