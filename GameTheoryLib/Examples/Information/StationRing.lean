module

public import GameTheoryLib.Information.Communication.MessageRelay

import Mathlib.Data.Fintype.Powerset

/-!
# Six stations, and one of them can be broken

Six stations on a circle want to agree on a value. One of them can be broken and can send any
messages.

- In a ring, each station only reaches its two neighbors. If two opposite stations leave the ring,
  then it falls into two parts. So the stations cannot agree.
- Now let each station reach all others except the opposite one. If two stations leave, then all
  others are still connected. So the stations can agree.
-/

namespace GameTheoryLib.Examples.StationRing

public section

/-- Each station is linked with the next one and the one before. -/
@[expose]
def ring : SimpleGraph (Fin 6) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

/-- Each station is linked with all others except the opposite one. -/
@[expose]
def dense : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ j ≠ i + 3
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- **The ring is not enough.** In a ring, the six stations cannot agree if one of them can be
broken. -/
theorem not_exists_ring :
    ¬ ∃ P : RoundProtocol.{0, 0, 0} (Fin 6) Bool, P.UsesOnly ring ∧ P.ReachesAgreement 1 := by
  rw [exists_usesOnly_reachesAgreement_iff (by simp)]
  rintro ⟨-, h⟩
  -- Without the stations `0` and `3`, no message leaves the part with `1` and `2`.
  obtain ⟨p⟩ := h {0, 3} (by decide) ⟨1, by simp⟩ ⟨4, by simp⟩
  have key {x y : {i : Fin 6 | i ∉ ({0, 3} : Finset (Fin 6))}}
      (p : (ring.induce {i | i ∉ ({0, 3} : Finset (Fin 6))}).Walk x y)
      (hx : x.1 = 1 ∨ x.1 = 2) : y.1 = 1 ∨ y.1 = 2 := by
    induction p with
    | nil => exact hx
    | @cons x y _ hxy _ ih =>
      have hxy' : y.1 = x.1 + 1 ∨ x.1 = y.1 + 1 := hxy
      have hy : y.1 ∉ ({0, 3} : Finset (Fin 6)) := y.2
      refine ih ?_
      revert hx hxy' hy
      generalize x.1 = a
      generalize y.1 = b
      revert a b
      decide
  exact absurd (key p (Or.inl rfl)) (by decide)

/-- **More links help.** If each station reaches all others except the opposite one, then the six
stations can agree although one of them can be broken. -/
theorem exists_dense :
    ∃ P : RoundProtocol.{0, 0, 0} (Fin 6) Bool, P.UsesOnly dense ∧ P.ReachesAgreement 1 := by
  rw [exists_usesOnly_reachesAgreement_iff (by simp)]
  refine ⟨by simp, fun S hS => ?_⟩
  -- Two stations without a link have a common neighbor that is still there.
  have key : ∀ S : Finset (Fin 6), S.card ≤ 2 → ∀ i ∉ S, ∀ j ∉ S,
      i = j ∨ (i ≠ j ∧ j ≠ i + 3) ∨
        ∃ k, k ∉ S ∧ (i ≠ k ∧ k ≠ i + 3) ∧ (k ≠ j ∧ j ≠ k + 3) := by
    decide +kernel
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  rcases key S hS i hi j hj with rfl | h | ⟨k, hk, h1, h2⟩
  · exact .refl _
  · exact SimpleGraph.Adj.reachable h
  · have e1 : (dense.induce {i | i ∉ S}).Adj ⟨i, hi⟩ ⟨k, hk⟩ := h1
    have e2 : (dense.induce {i | i ∉ S}).Adj ⟨k, hk⟩ ⟨j, hj⟩ := h2
    exact e1.reachable.trans e2.reachable

end

end GameTheoryLib.Examples.StationRing
