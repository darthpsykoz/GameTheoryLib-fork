module

public import GameTheoryLib.Repeated.Learning.FictitiousPlay.Basic
public import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Classification

import GameTheoryLib.Repeated.Learning.FictitiousPlay.Potential
import GameTheoryLib.Repeated.Learning.FictitiousPlayZeroSum

/-!
# Miyasawa's theorem for nondegenerate 2×2 games

By Robinson's theorem, all finite zero-sum games have the fictitious play property.
Best-response equivalence transfers the zero-sum and identical-interest cases to all
nondegenerate games.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

open Convexity Filter Finset Function MathlibExtras NoRegret StrategicGame Topology TwoPlayer

universe u

/-- **Robinson's theorem.** Every finite zero-sum game has the fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1, which cites Robinson (1951). -/
theorem hasFictitiousPlayProperty_zeroSum {A B : Type u} [Finite A] [Finite B]
    (Z : ZeroSumGame A B ℝ) : Z.toStrategicGame.HasFictitiousPlayProperty := by
  have (i : TwoPlayer) : Finite (Z.toStrategicGame.strategy i) := by
    cases i <;> assumption
  refine hasFictitiousPlayProperty_of_sum_eq (k := 0) rfl fun a => ?_
  change ∑ i ∈ ({row, col} : Finset TwoPlayer), _ = _
  rw [sum_pair (by decide)]
  exact neg_add_cancel _

variable (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ)

/-- Miyasawa's theorem for nondegenerate 2×2 games: every nondegenerate 2×2 game has the
fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
theorem IsNondegenerate.hasFictitiousPlayProperty (h : G.IsNondegenerate) :
    G.toStrategicGame.HasFictitiousPlayProperty := by
  let _ : ∀ i, Finite (G.toStrategicGame.strategy i) := fun i => by
    cases i <;> exact inferInstanceAs (Finite (Fin 2))
  rcases h.identicalInterests_or_zeroSum with hid | ⟨Z, -, hequiv⟩
  · exact hid.hasFictitiousPlayProperty
  · exact hequiv.hasFictitiousPlayProperty_iff.mpr (hasFictitiousPlayProperty_zeroSum Z)

end

end GameTheoryLib.TwoPlayerGame
