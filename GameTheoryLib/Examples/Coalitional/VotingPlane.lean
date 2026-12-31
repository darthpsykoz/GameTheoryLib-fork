module

public import GameTheoryLib.Coalitional.VotingChaos

/-!
# Votes in the plane

A budget has two parts, so the options are the points of the plane. Three voters decide by majority,
and their ideal points are the corners of a triangle. Then no budget is stable. By McKelvey's
theorem, the voters can go from each budget to each other budget, also to one that all of them
dislike.

With five voters, one voter can be in the center of the four others. Then the ideal point of this
voter is the only stable budget.

If three of four voters have to agree, then there is a stable budget for all ideal points in the
plane. But in a space with three dimensions, this can fail.
-/

namespace GameTheoryLib.Examples.VotingPlane

public section

open CoalitionalGame

/-- The points of the plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A coalition wins if it has at least `q` members. -/
@[expose]
noncomputable def game (n q : ℕ) (hq : 0 < q) : CoalitionalGame (Fin n) ℝ :=
  majorityGame q hq fun _ => 1

/-- A coalition wins if and only if it is large enough. -/
theorem worth_game {n q : ℕ} {hq : 0 < q} {S : Finset (Fin n)} :
    (game n q hq).worth S = 1 ↔ q ≤ S.card := by
  simp [game, majorityGame]

/-- The ideal points of three voters are the corners of a triangle. -/
@[expose]
noncomputable def triangle : Fin 3 → Plane := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]

/-- For the triangle, no budget is stable. -/
theorem not_isStableOption_triangle (x : Plane) :
    ¬ (game 3 2 two_pos).IsStableOption triangle x := by
  refine not_forall_not.2 (exists_defeats_iff.2 ?_)
  by_cases h₁ : x 1 = 0
  · by_cases h₀ : x 0 = 0
    · refine ⟨{1, 2}, worth_game.2 (by decide), !₂[1, 1], ?_⟩
      simp [triangle, PiLp.inner_apply, Fin.sum_univ_two, h₀, h₁]
    · refine ⟨{0, 2}, worth_game.2 (by decide), !₂[-x 0, 0], ?_⟩
      simp [triangle, PiLp.inner_apply, Fin.sum_univ_two, h₀]
  · refine ⟨{0, 1}, worth_game.2 (by decide), !₂[0, -x 1], ?_⟩
    simp [triangle, PiLp.inner_apply, Fin.sum_univ_two, h₁]

/-- For the triangle, a chain of votes leads from each budget to each other budget. -/
theorem transGen_triangle (x y : Plane) :
    Relation.TransGen ((game 3 2 two_pos).Defeats (spatialValue triangle)) y x :=
  transGen_defeats (worth_game.2 (by decide)) not_isStableOption_triangle x y

/-- One voter is in the center of four other voters. -/
@[expose]
noncomputable def cross : Fin 5 → Plane := ![0, !₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]]

/-- For the cross, the center is the only stable budget. -/
theorem isStableOption_cross_iff {x : Plane} :
    (game 5 3 three_pos).IsStableOption cross x ↔ x = 0 := by
  have hcenter : (game 5 3 three_pos).IsStableOption cross 0 := by
    refine not_exists.1 fun h => ?_
    obtain ⟨S, hS, u, hu⟩ := exists_defeats_iff.1 h
    have key : ∀ S : Finset (Fin 5), 3 ≤ S.card → 0 ∈ S ∨ (1 ∈ S ∧ 2 ∈ S) ∨ 3 ∈ S ∧ 4 ∈ S := by
      decide
    rcases key S (worth_game.1 hS) with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · simpa [cross] using hu _ h
    · have h₁ := hu _ h
      have h₂ := hu _ h'
      simp [cross, PiLp.inner_apply, Fin.sum_univ_two] at h₁ h₂
      linarith
    · have h₁ := hu _ h
      have h₂ := hu _ h'
      simp [cross, PiLp.inner_apply, Fin.sum_univ_two] at h₁ h₂
      linarith
  refine ⟨fun hx => hx.eq (fun S => ?_) hcenter, fun hx => hx ▸ hcenter⟩
  rw [worth_game, worth_game, Finset.card_compl, Fintype.card_fin]
  omega

/-- Three of four voters have to agree. Then there is always a stable budget in the plane. -/
theorem exists_isStableOption_plane (v : Fin 4 → Plane) :
    ∃ x, (game 4 3 three_pos).IsStableOption v x :=
  (forall_exists_isStableOption_majorityGame_iff three_pos (by simp)).2 (by simp) v

/-- Three of four voters have to agree. In a space with three dimensions, no option is stable for
some ideal points. -/
theorem exists_forall_not_isStableOption_space :
    ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3), ∀ x, ¬ (game 4 3 three_pos).IsStableOption v x := by
  by_contra! h
  have := (forall_exists_isStableOption_majorityGame_iff three_pos (by simp)).1 h
  simp at this

end

end GameTheoryLib.Examples.VotingPlane
