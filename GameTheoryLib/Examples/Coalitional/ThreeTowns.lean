module

public import GameTheoryLib.Coalitional.Teams
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three towns along a river

Two towns that trade earn `1` together, and a third town does not add anything.

If all towns can trade with each other, then no coalition structure is stable
(`coreFor_open_eq_empty`): each pair leaves a town without profit, and this town makes a better
offer to one of the others.

Now the towns lie along a river, and the outer towns can only trade if the town in the middle lets
the ships pass. Then only consecutive coalitions create worth, and some coalition structure is
stable (`exists_stable`). The town in the middle gets all the profit (`eq_of_mem_coreFor_river`).

Reference: Greenberg, *Coalition Structures*, in: *Handbook of Game Theory* 2 (1994), ch. 37, §6,
where landlords own the land along a river. The numbers are our own.
-/

namespace GameTheoryLib.Examples.ThreeTowns

public section

open CoalitionalGame Finset

/-- Each pair of towns can trade. -/
@[expose] noncomputable def openGame : CoalitionalGame (Fin 3) ℝ where
  worth S := if 2 ≤ #S then 1 else 0
  worth_empty := by simp

/-- Only neighbors can trade without the help of the third town. -/
@[expose] noncomputable def riverGame : CoalitionalGame (Fin 3) ℝ where
  worth S := if 1 ∈ S ∧ 2 ≤ #S then 1 else 0
  worth_empty := by simp

/-- Two separate pairs cannot exist, so a coalition structure earns at most `1`. -/
private theorem sum_le_one {G : CoalitionalGame (Fin 3) ℝ} (hG : ∀ S, G.worth S ≤ openGame.worth S)
    {P : Finpartition (univ : Finset (Fin 3))} {x : Fin 3 → ℝ} (hx : x ∈ G.coreFor P) :
    x 0 + x 1 + x 2 ≤ 1 := by
  have hsup : openGame.IsSuperadditive := by
    intro S T hST
    have h₁ := card_union_of_disjoint hST
    have h₂ := card_le_univ (S ∪ T)
    rw [Fintype.card_fin] at h₂
    simp only [openGame]
    split_ifs <;> first | omega | norm_num
  have h₂ : ∑ B ∈ P.parts, ∑ i ∈ B, x i ≤ openGame.worth univ :=
    (sum_le_sum fun B hB => (hx.1 B hB).trans_le (hG B)).trans (hsup.sum_parts_le P)
  rw [← sum_eq_sum_parts, Fin.sum_univ_three] at h₂
  simpa [openGame] using h₂

/-- If all towns can trade with each other, then no coalition structure is stable. -/
theorem coreFor_open_eq_empty (P : Finpartition (univ : Finset (Fin 3))) :
    openGame.coreFor P = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h := sum_le_one (fun _ => le_rfl) hx
  have h₁ := hx.2 {0, 1}
  have h₂ := hx.2 {1, 2}
  have h₃ := hx.2 {0, 2}
  simp [openGame] at h₁ h₂ h₃
  linarith

private theorem river_le (S : Finset (Fin 3)) : riverGame.worth S ≤ openGame.worth S := by
  simp only [riverGame, openGame]
  split_ifs <;> first | omega | norm_num

/-- Along the river, some coalition structure is stable, and its coalitions are consecutive. -/
theorem exists_stable : ∃ P : Finpartition (univ : Finset (Fin 3)),
    (∀ B ∈ P.parts, (B : Set (Fin 3)).OrdConnected) ∧ (riverGame.coreFor P).Nonempty := by
  refine exists_coreFor_nonempty_of_consecutive fun S => ?_
  by_cases h : 1 ∈ S
  · refine ⟨Finpartition.indiscrete (ne_empty_of_mem h), fun B hB => ?_, by simp⟩
    rw [Finpartition.indiscrete_parts, mem_singleton] at hB
    subst hB
    refine ⟨fun i hi j hj k hk => ?_⟩
    have : k = i ∨ k = 1 ∨ k = j := by
      have h₁ := Fin.le_def.1 hk.1
      have h₂ := Fin.le_def.1 hk.2
      simp only [Fin.ext_iff, Fin.val_one]
      omega
    rcases this with rfl | rfl | rfl
    exacts [hi, h, hj]
  · refine ⟨⊥, fun B hB => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB
      simpa using Set.ordConnected_singleton
    · refine (show riverGame.worth S = 0 by simp [riverGame, h]).trans_le
        (sum_nonneg fun B _ => ?_)
      simp only [riverGame]
      split_ifs <;> norm_num

/-- In each stable coalition structure along the river, the town in the middle gets all. -/
theorem eq_of_mem_coreFor_river {P : Finpartition (univ : Finset (Fin 3))} {x : Fin 3 → ℝ}
    (hx : x ∈ riverGame.coreFor P) : x = ![0, 1, 0] := by
  have h := sum_le_one river_le hx
  have h₀ := hx.2 {0}
  have h₂ := hx.2 {2}
  have h₀₁ := hx.2 {0, 1}
  have h₁₂ := hx.2 {1, 2}
  simp [riverGame] at h₀ h₂ h₀₁ h₁₂
  ext i
  fin_cases i <;> simp <;> linarith

end

end GameTheoryLib.Examples.ThreeTowns
