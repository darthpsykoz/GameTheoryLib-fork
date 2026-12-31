module

public import GameTheoryLib.Coalitional.Core
public import GameTheoryLib.Coalitional.ShapleyMarginal
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A windfall can hurt players in the core

Five players can earn money with projects. Each project needs some of the players, and a coalition
can carry out only one project. Then two projects become more profitable, and the players `1` and
`3` are needed for both of them. In both situations the core has only one payoff vector. But the
players `1` and `3` get less afterwards.

So no rule can always choose from the core and also be monotone: if only coalitions with player `i`
become worth more, then player `i` should not get less. The Shapley value is monotone.
-/

namespace GameTheoryLib.Examples.Windfall

open CoalitionalGame

public section

/-- The profit of the best project that a coalition can carry out, before the windfall. -/
@[expose]
def before (S : Finset (Fin 5)) : ℤ :=
  if S = Finset.univ then 11 else if {0, 2, 3} ⊆ S ∨ {1, 3, 4} ⊆ S then 9 else
    if {2, 4} ⊆ S ∨ {0, 1, 2} ⊆ S then 3 else 0

/-- The profits after the windfall. Only the coalition of all players and the coalition without
player `2` earn more. -/
@[expose]
def after (S : Finset (Fin 5)) : ℤ :=
  if S = {0, 1, 3, 4} ∨ S = Finset.univ then 12 else before S

/-- The game before the windfall. -/
@[expose]
def gameBefore : CoalitionalGame (Fin 5) ℝ where
  worth S := (before S : ℝ)
  worth_empty := by simp [show before ∅ = 0 by decide]

/-- The game after the windfall. -/
@[expose]
def gameAfter : CoalitionalGame (Fin 5) ℝ where
  worth S := (after S : ℝ)
  worth_empty := by simp [show after ∅ = 0 by decide]

private theorem mem_core {G : CoalitionalGame (Fin 5) ℝ} {v : Finset (Fin 5) → ℤ} {y : Fin 5 → ℤ}
    (hG : ∀ S, G.worth S = v S) (hy : ∑ i, y i = v Finset.univ) (hS : ∀ S, v S ≤ ∑ i ∈ S, y i) :
    (fun i => (y i : ℝ)) ∈ G.core := by
  refine ⟨?_, fun S => ?_⟩ <;> rw [hG] <;> beta_reduce
  · exact_mod_cast hy
  · exact_mod_cast hS S

/-- Before the windfall, the only core payoff is `(0, 1, 2, 7, 1)`.

Reference: Young, *Cost Allocation*, proof of Theorem 4, with worths instead of costs. -/
theorem core_gameBefore : gameBefore.core = {![0, 1, 2, 7, 1]} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun x hx => ?_⟩
  · have := mem_core (G := gameBefore) (y := ![0, 1, 2, 7, 1]) (fun _ => rfl) (by decide)
      (by decide)
    refine (congrArg (· ∈ gameBefore.core) (funext fun i => ?_)).mp this
    fin_cases i <;> simp
  · have h := hx.1
    have h₁ := hx.2 {2, 4}
    have h₂ := hx.2 {0, 1, 2}
    have h₃ := hx.2 {0, 2, 3}
    have h₄ := hx.2 {1, 3, 4}
    have h₅ := hx.2 {0, 1, 3, 4}
    simp only [gameBefore, show before Finset.univ = 11 by decide,
      show before {2, 4} = 3 by decide, show before {0, 1, 2} = 3 by decide,
      show before {0, 2, 3} = 9 by decide, show before {1, 3, 4} = 9 by decide,
      show before {0, 1, 3, 4} = 9 by decide, Fin.sum_univ_five] at h h₁ h₂ h₃ h₄ h₅
    simp at h h₁ h₂ h₃ h₄ h₅
    funext i
    fin_cases i <;> simp <;> linarith

/-- After the windfall, the only core payoff is `(3, 0, 0, 6, 3)`.

Reference: Young, *Cost Allocation*, proof of Theorem 4, with worths instead of costs. -/
theorem core_gameAfter : gameAfter.core = {![3, 0, 0, 6, 3]} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun x hx => ?_⟩
  · have := mem_core (G := gameAfter) (y := ![3, 0, 0, 6, 3]) (fun _ => rfl) (by decide)
      (by decide)
    refine (congrArg (· ∈ gameAfter.core) (funext fun i => ?_)).mp this
    fin_cases i <;> simp
  · have h := hx.1
    have h₁ := hx.2 {2, 4}
    have h₂ := hx.2 {0, 1, 2}
    have h₃ := hx.2 {0, 2, 3}
    have h₄ := hx.2 {1, 3, 4}
    have h₅ := hx.2 {0, 1, 3, 4}
    simp only [gameAfter, show after Finset.univ = 12 by decide,
      show after {2, 4} = 3 by decide, show after {0, 1, 2} = 3 by decide,
      show after {0, 2, 3} = 9 by decide, show after {1, 3, 4} = 9 by decide,
      show after {0, 1, 3, 4} = 12 by decide, Fin.sum_univ_five] at h h₁ h₂ h₃ h₄ h₅
    simp at h h₁ h₂ h₃ h₄ h₅
    funext i
    fin_cases i <;> simp <;> linarith

/-- **No monotone rule always chooses from the core**, for five players.

Reference: Young, *Cost Allocation*, Theorem 4. -/
theorem not_isCoalitionallyMonotone {φ : CoalitionalGame (Fin 5) ℝ → Fin 5 → ℝ}
    (h : ∀ G : CoalitionalGame (Fin 5) ℝ, G.core.Nonempty → φ G ∈ G.core) :
    ¬ IsCoalitionallyMonotone φ := by
  intro hmono
  have h₁ := h gameBefore (core_gameBefore ▸ Set.singleton_nonempty _)
  have h₂ := h gameAfter (core_gameAfter ▸ Set.singleton_nonempty _)
  rw [core_gameBefore, Set.mem_singleton_iff] at h₁
  rw [core_gameAfter, Set.mem_singleton_iff] at h₂
  have hle : ∀ S : Finset (Fin 5), before S ≤ after S := by decide
  have heq : ∀ S : Finset (Fin 5), 1 ∉ S → before S = after S := by decide
  have := hmono gameBefore gameAfter 1 (fun S _ => Int.cast_le.2 (hle S))
    fun S hS => congrArg Int.cast (heq S hS)
  rw [h₁, h₂] at this
  norm_num at this

end

end GameTheoryLib.Examples.Windfall
