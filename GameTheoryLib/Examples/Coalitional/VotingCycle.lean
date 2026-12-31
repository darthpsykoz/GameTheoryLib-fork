module

public import GameTheoryLib.Coalitional.Nakamura

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Fin

/-!
# A voting cycle

There are `n + 2` voters, and a new option wins if all voters but one like it better than the old
one. If there are fewer options than voters, then some option is never defeated. If there are as
many options as voters, then this can fail. Let each voter like the options in the same circular
order, but let each voter start at a different option. Then every option is defeated by the next
one.

For three voters, this is Condorcet's paradox. With four voters, not even a majority of three
quarters prevents the cycle.
-/

namespace GameTheoryLib.Examples.VotingCycle

public section

open CoalitionalGame

/-- All voters but one have to agree. -/
@[expose]
noncomputable def game (n : ℕ) : CoalitionalGame (Fin (n + 2)) ℝ :=
  majorityGame (n + 1) n.succ_pos fun _ => 1

/-- Voter `i` likes the options more and more in circular order. The best option has the number
`n + 1 - i`. -/
@[expose]
def value (n : ℕ) (i a : Fin (n + 2)) : ℕ := (a + i : Fin (n + 2))

/-- Every option is defeated by the next one. -/
theorem defeats_add_one (n : ℕ) (a : Fin (n + 2)) : (game n).Defeats (value n) (a + 1) a := by
  refine ⟨Finset.univ.erase (Fin.last (n + 1) - a), ?_, fun i hi => ?_⟩
  · simp [game, majorityGame]
  · have hne : a + i ≠ Fin.last (n + 1) := fun h =>
      Finset.ne_of_mem_erase hi (eq_sub_of_add_eq' h)
    change ((a + i : Fin (n + 2)) : ℕ) < (a + 1 + i : Fin (n + 2))
    rw [add_right_comm, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hne)]
    exact Nat.lt_succ_self _

/-- With fewer options than voters, some option is not defeated, for all preferences. -/
theorem exists_forall_not_defeats {n m : ℕ} (h₀ : 0 < m) (h : m < n + 2)
    (u : Fin (n + 2) → Fin m → ℕ) : ∃ b, ∀ a, ¬ (game n).Defeats u a b := by
  have : Nonempty (Fin m) := ⟨⟨0, h₀⟩⟩
  exact (forall_exists_not_defeats_majorityGame_iff n.succ_pos (by simp)).2 (by simpa using h) u

end

end GameTheoryLib.Examples.VotingCycle
