module

public import GameTheoryLib.NormalForm.VetoPower

/-!
# Ten users choose a power level

Ten users of a radio channel choose one of eight power levels, `0` to `7`, for all of them. Six
users like low levels better, for example because they are close to the receiver. The other four
users like high levels better.

- With direct votes, level `0` wins against all other levels. The four users have no influence.
- Let each group of users have the power to veto a share of the levels that is less than its own
  share of the users. Then the six users can veto four levels, and the four users can veto three
  levels. Exactly one level is stable, and this is level `3`.

The numbers are from the source. There, the users are voters, and the levels are candidates.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §4.1.
-/

namespace GameTheoryLib.Examples.PowerLevels

public section

/-- Users `0` to `5` like low levels better. Users `6` to `9` like high levels better. -/
@[expose]
def value (i : Fin 10) (a : Fin 8) : ℕ := if i.val < 6 then 7 - a else a

/-- Six of ten users like level `0` better than all other levels. -/
theorem majority {b : Fin 8} (hb : b ≠ 0) :
    ({i | value i b < value i 0} : Finset (Fin 10)).card = 6 := by
  revert b
  decide

/-- **The compromise.** Level `3` is the only level that respects all groups. If all members of a
group `T` like `k` levels better, then `|T| / 10 + k / 8 ≤ 1`. -/
theorem minority_principle_iff (a : Fin 8) :
    (∀ T : Finset (Fin 10), 8 * T.card +
      10 * ({b | ∀ i ∈ T, value i a < value i b} : Finset (Fin 8)).card ≤ 10 * 8) ↔ a = 3 := by
  have honly (a : Fin 8) (h : ∀ T : Finset (Fin 10), 8 * T.card +
      10 * ({b | ∀ i ∈ T, value i a < value i b} : Finset (Fin 8)).card ≤ 10 * 8) : a = 3 := by
    have h1 := h {0, 1, 2, 3, 4, 5}
    have h2 := h {6, 7, 8, 9}
    clear h
    revert a
    decide +kernel
  refine ⟨honly a, ?_⟩
  rintro rfl
  obtain ⟨a, ha⟩ := exists_minority_principle value
  simp only [Fintype.card_fin] at ha
  have h (T : Finset (Fin 10)) : 8 * T.card +
      10 * ({b | ∀ i ∈ T, value i a < value i b} : Finset (Fin 8)).card ≤ 10 * 8 := by
    convert ha T
  exact honly a h ▸ h

end

end GameTheoryLib.Examples.PowerLevels
