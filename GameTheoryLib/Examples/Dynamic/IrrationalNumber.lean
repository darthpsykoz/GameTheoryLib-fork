module

public import GameTheoryLib.Dynamic.InfiniteGame
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Data.Fintype.Fin

/-!
# Writing an irrational number

Two players write the decimal digits of a number between `0` and `1`, one after the other. The first
player wants a rational number, which means that the digits are periodic from some place on. The
second player wants an irrational number.

There are only countably many such sequences. So the second player can always win, although each of
the players writes infinitely many digits. This is still so if the second player only writes every
hundredth digit.
-/

namespace GameTheoryLib.Examples.IrrationalNumber

@[expose] public section

open InfiniteGame

/-- The sequences of digits that are periodic from some place on. -/
def periodic : Set (ℕ → Fin 10) := {p | ∃ m k, 0 < k ∧ ∀ n ≥ m, p (n + k) = p n}

/-- There are countably many such sequences. The first digits determine all others. -/
theorem countable_periodic : periodic.Countable := by
  let g (x : ℕ × ℕ × List (Fin 10)) (n : ℕ) : Fin 10 :=
    x.2.2.getD (if n < x.1 then n else x.1 + (n - x.1) % x.2.1) 0
  refine (Set.countable_range g).mono ?_
  rintro p ⟨m, k, hk, hp⟩
  have hmul (r j : ℕ) : p (m + r + k * j) = p (m + r) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, ← add_assoc, hp _ (by omega), ih]
  have hget {n : ℕ} (hn : n < m + k) : (history p (m + k)).getD n 0 = p n := by
    simp [history, hn]
  refine ⟨(m, k, history p (m + k)), funext fun n => ?_⟩
  by_cases hn : n < m
  · simp only [g, hn, ite_true]
    exact hget (by omega)
  · simp only [g, hn, ite_false]
    rw [hget (Nat.add_lt_add_left (Nat.mod_lt _ hk) m), ← hmul _ ((n - m) / k), add_assoc,
      Nat.mod_add_div, Nat.add_sub_cancel' (not_lt.mp hn)]

/-- The second player can write an irrational number, if they write infinitely many digits. -/
theorem canForce_compl_periodic {T : Set ℕ} (hT : Tᶜ.Infinite) : CanForce Tᶜ periodicᶜ :=
  canForce_compl_of_countable hT countable_periodic

/-- In the usual order, the first player has no strategy that always gives a rational number. -/
theorem not_canForce_periodic : ¬ CanForce {n | Even n} periodic := fun h =>
  h.not_canForce_compl <| canForce_compl_periodic <|
    Set.infinite_of_injective_forall_mem (f := fun n => 2 * n + 1)
      (fun _ _ h => by simpa using h) fun n => by simp

end

end GameTheoryLib.Examples.IrrationalNumber
