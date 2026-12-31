module

public import GameTheoryLib.Coalitional.CoreAxioms

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# No property of the core can be left out

The core is the only solution with four properties: there is a solution for each game with a
nonempty core, nobody gets less than what they are worth alone, solutions of two games add up, and
the shares of one or two players are a solution of their reduced game. For each property, there is
another feasible solution that has the other three:

* Without a solution for each game: no payoffs at all.
* Without individual rationality: the core, but a single player can also waste money.
* Without superadditivity: the best core payoffs for player `0`.
* Without consistency: all imputations.

The last two differ from the core in the game in which the players `0` and `1` together are worth
one unit.
-/

namespace GameTheoryLib.Examples.CoreAxioms

open CoalitionalGame CoalitionalSolution

public section

/-! ### No payoffs -/

/-- The solution without any payoffs. -/
@[expose]
def nothing : CoalitionalSolution (Fin 3) := fun _ _ => ∅

/-- Without nonemptiness: the solution without any payoffs has the other properties. -/
theorem without_nonempty : IsFeasible nothing ∧ IsIndividuallyRational nothing ∧
    IsSuperadditive nothing ∧ IsWeaklyConsistent nothing ∧ ¬ IsNonempty nothing := by
  refine ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ h => h.elim, fun h => ?_⟩
  obtain ⟨_, h⟩ := h ∅ 0 ⟨0, by simp, fun S => by simp⟩
  exact h

/-! ### A single player can waste money -/

/-- The core, but a single player can get less than what they are worth. -/
@[expose]
def wasteful : CoalitionalSolution (Fin 3) := fun N G =>
  if N.card = 1 then {x | ∑ i, x i ≤ G.worth Finset.univ} else G.core

private theorem feasible_wasteful : IsFeasible wasteful := by
  intro N G _ x hx
  by_cases hN : N.card = 1
  · simpa only [wasteful, hN, ↓reduceIte, Set.mem_ofPred_eq] using hx
  · simp only [wasteful, hN, ↓reduceIte] at hx
    exact hx.1.le

private theorem core_nonempty_of_card_eq_one {S : Finset (Fin 3)} (hS : S.card = 1)
    (G : CoalitionalGame S ℝ) : G.core.Nonempty := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
  refine ⟨fun _ => G.worth Finset.univ, by simp, fun R => ?_⟩
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp
  · have : R = Finset.univ := by
      obtain ⟨j, hj⟩ := hR
      exact Finset.eq_univ_iff_forall.2 fun k => Subsingleton.elim j k ▸ hj
    simp [this]

/-- Without individual rationality: the solution `wasteful` has the other properties. -/
theorem without_individuallyRational : IsFeasible wasteful ∧ IsNonempty wasteful ∧
    IsSuperadditive wasteful ∧ IsWeaklyConsistent wasteful ∧
      ¬ IsIndividuallyRational wasteful := by
  refine ⟨feasible_wasteful, fun N G hG => ?_, fun N G H _ _ x hx y hy => ?_,
    fun N G hG x hx S h hne hS => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := hG
    refine ⟨x, ?_⟩
    by_cases hN : N.card = 1
    · simpa only [wasteful, hN, ↓reduceIte, Set.mem_ofPred_eq] using hx.1.le
    · simpa only [wasteful, hN, ↓reduceIte] using hx
  · by_cases hN : N.card = 1
    · simp only [wasteful, hN, ↓reduceIte, Set.mem_ofPred_eq, Pi.add_apply, worth_add,
        Finset.sum_add_distrib] at hx hy ⊢
      exact add_le_add hx hy
    · simp only [wasteful, hN, ↓reduceIte] at hx hy ⊢
      exact add_mem_core hx hy
  · by_cases hS' : S.card = 1
    · refine ⟨core_nonempty_of_card_eq_one hS' _, ?_⟩
      have := hne.to_subtype
      simp only [wasteful, hS', ↓reduceIte, Set.mem_ofPred_eq, worth_reducedAlong_univ,
        Function.comp_apply]
      have h₁ := feasible_wasteful N G hG x hx
      have h₂ := Finset.sum_add_sum_compl (Finset.univ.map (inclusion h)) x
      rw [Finset.sum_map] at h₂
      linarith
    · have hN : N.card ≠ 1 := fun hN => by
        have h₁ := Finset.card_le_card h
        have h₂ := hne.card_pos
        omega
      simp only [wasteful, hN, hS', ↓reduceIte] at hx ⊢
      exact ⟨⟨_, comp_mem_core_reducedAlong hx _⟩, comp_mem_core_reducedAlong hx _⟩
  · have := h {0} 0 ⟨0, by simp, fun S => by simp⟩ (fun _ => -1) (by simp [wasteful])
      ⟨0, by simp⟩
    norm_num at this

/-! ### One pair of players -/

/-- Everybody plays. -/
abbrev Everybody : Finset (Fin 3) := Finset.univ

/-- Each of the three players, as a member of the coalition of everybody. -/
@[expose]
def player (i : Fin 3) : Everybody := ⟨i, Finset.mem_univ i⟩

/-- The players `0` and `1` together are worth one unit. -/
@[expose]
def pair : CoalitionalGame Everybody ℝ where
  worth S := if player 0 ∈ S ∧ player 1 ∈ S then 1 else 0
  worth_empty := by simp

private theorem single_mem_core {i : Fin 3} (hi : i = 0 ∨ i = 1) :
    (Pi.single (player i) 1 : Everybody → ℝ) ∈ pair.core := by
  refine ⟨by simp [pair], fun S => ?_⟩
  rw [Finset.sum_pi_single']
  simp only [pair]
  by_cases h : player 0 ∈ S ∧ player 1 ∈ S
  · have : player i ∈ S := by
      rcases hi with rfl | rfl
      exacts [h.1, h.2]
    simp [h, this]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

private theorem eq_core_of_axioms {σ : CoalitionalSolution (Fin 3)} (h : SatisfiesCoreAxioms σ) :
    σ Everybody pair = pair.core :=
  (satisfiesCoreAxioms_iff ⟨Finset.univ, by simp⟩).1 h _ _ ⟨_, single_mem_core (.inl rfl)⟩

/-! ### The best core payoffs for one player -/

/-- What player `0` gets, or `0` if player `0` does not play. -/
@[expose]
def share {N : Finset (Fin 3)} (x : N → ℝ) : ℝ := ∑ i, if i.1 = 0 then x i else 0

/-- The best core payoffs for player `0`. -/
@[expose]
def favorite : CoalitionalSolution (Fin 3) := fun _ G =>
  {x | x ∈ G.core ∧ ∀ y ∈ G.core, share y ≤ share x}

/-- If some players share in another way, then this changes the share of player `0` as much as in
the reduced game. -/
private theorem share_extend {N S : Finset (Fin 3)} (h : S ⊆ N) (x : N → ℝ) (y : S → ℝ) :
    share (Function.extend (inclusion h) y x) - share x =
      share y - share (x ∘ inclusion h) := by
  have key (z : N → ℝ) : share z = share (z ∘ inclusion h) +
      ∑ i ∈ (Finset.univ.map (inclusion h))ᶜ, if i.1 = 0 then z i else 0 := by
    unfold share
    rw [← Finset.sum_add_sum_compl (Finset.univ.map (inclusion h)), Finset.sum_map]
    rfl
  have hout : ∑ i ∈ (Finset.univ.map (inclusion h))ᶜ,
      (if i.1 = 0 then Function.extend (inclusion h) y x i else 0) =
        ∑ i ∈ (Finset.univ.map (inclusion h))ᶜ, if i.1 = 0 then x i else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.extend_apply' _ _ _ fun ⟨m, hm⟩ => Finset.mem_compl.1 hi
      (hm ▸ Finset.mem_map_of_mem _ (Finset.mem_univ m))]
  rw [key x, key (Function.extend _ _ _), hout, Function.extend_comp (inclusion h).injective]
  ring

/-- Without superadditivity: the best core payoffs for player `0` have the other properties. -/
theorem without_superadditive : IsFeasible favorite ∧ IsNonempty favorite ∧
    IsIndividuallyRational favorite ∧ IsWeaklyConsistent favorite ∧
      ¬ IsSuperadditive favorite := by
  have h₁ : IsFeasible favorite := fun _ _ _ _ hx => hx.1.1.le
  have h₂ : IsNonempty favorite := fun N G hG => by
    obtain ⟨x, hx, hmax⟩ := G.isCompact_core.exists_isMaxOn hG (f := share)
      (by unfold share; exact (continuous_finsetSum _ fun i _ => by
        split_ifs <;> fun_prop).continuousOn)
    exact ⟨x, hx, fun y hy => hmax hy⟩
  have h₃ : IsIndividuallyRational favorite := fun _ _ _ _ hx =>
    (core_subset_imputations hx.1).2
  have h₄ : IsWeaklyConsistent favorite := fun N G _ x hx S h _ _ => by
    have hx' := comp_mem_core_reducedAlong hx.1 (inclusion h)
    refine ⟨⟨_, hx'⟩, hx', fun y hy => ?_⟩
    linarith [hx.2 _ (extend_mem_core hx.1 hy), share_extend h x y]
  refine ⟨h₁, h₂, h₃, h₄, fun h₅ => ?_⟩
  have h := (eq_core_of_axioms ⟨h₁, h₂, h₃, h₅, h₄⟩).ge (single_mem_core (.inr rfl))
  have := h.2 _ (single_mem_core (.inl rfl))
  have hs (i : Fin 3) :
      share (Pi.single (player i) 1 : Everybody → ℝ) = if i = 0 then 1 else 0 := by
    unfold share
    rw [Finset.sum_eq_single (player i)]
    · simp [player]
    · intro j _ hj
      simp [hj]
    · simp
  rw [hs, hs] at this
  norm_num at this

/-! ### All imputations -/

/-- All imputations. -/
@[expose]
def allImputations : CoalitionalSolution (Fin 3) := fun _ G => G.imputations

/-- Without consistency: the set of all imputations has the other properties. -/
theorem without_weaklyConsistent : IsFeasible allImputations ∧ IsNonempty allImputations ∧
    IsIndividuallyRational allImputations ∧ IsSuperadditive allImputations ∧
      ¬ IsWeaklyConsistent allImputations := by
  have h₁ : IsFeasible allImputations := fun _ _ _ _ hx => hx.1.le
  have h₂ : IsNonempty allImputations := fun _ _ hG => hG.mono core_subset_imputations
  have h₃ : IsIndividuallyRational allImputations := fun _ _ _ _ hx => hx.2
  have h₄ : IsSuperadditive allImputations := fun _ _ _ _ _ _ hx _ hy =>
    ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, worth_add, hx.1, hy.1],
      fun i => add_le_add (hx.2 i) (hy.2 i)⟩
  refine ⟨h₁, h₂, h₃, h₄, fun h₅ => ?_⟩
  have hmem : (Pi.single (player 2) 1 : Everybody → ℝ) ∈ pair.imputations := by
    refine ⟨by simp [pair], fun i => ?_⟩
    have h : ¬ (player 0 ∈ ({i} : Finset Everybody) ∧ player 1 ∈ ({i} : Finset Everybody)) := by
      rintro ⟨h, h'⟩
      have := (Finset.mem_singleton.1 h).trans (Finset.mem_singleton.1 h').symm
      simp [player] at this
    simp only [pair, h, ↓reduceIte]
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have h := ((eq_core_of_axioms ⟨h₁, h₂, h₃, h₄, h₅⟩).le hmem).2 {player 0, player 1}
  simp [pair, player, Finset.sum_pi_single'] at h
  norm_num at h

end

end GameTheoryLib.Examples.CoreAxioms
