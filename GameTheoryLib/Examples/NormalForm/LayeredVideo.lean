module

public import GameTheoryLib.NormalForm.PartnershipShares

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two senders of a video in layers

A video has a basic layer and an additional layer for a better quality. The first sender works for
the basic layer, and the second one works for the additional layer. The output is the number of
layers that arrive: zero, one or two. The effort of the first sender turns a loss into one layer.
The effort of the second sender turns one layer into two.

The efforts have different effects, so the senders can share the whole output such that efficient
efforts are an equilibrium: the first sender gets the value of the first layer, and the second one
gets the value of the second layer. If they share equally, then both work too little.
-/

namespace GameTheoryLib.Examples.LayeredVideo

public section

/-- The efforts are between zero and one, and the effort `x` costs `x ^ 2 / 2`. -/
@[expose]
noncomputable def senders : Partnership (Fin 2) (Fin 3) where
  efforts _ := Set.Icc 0 1
  output := ![0, 1, 2]
  law a := ![(1 - a 0) / 2, (1 + a 0 - a 1) / 2, a 1 / 2]
  cost _ x := x ^ 2 / 2

/-- Both senders choose the same effort. -/
@[expose]
def same {x : ℝ} (hx : x ∈ Set.Icc 0 1) : (i : Fin 2) → senders.efforts i := fun _ => ⟨x, hx⟩

/-- The effort `1 / 2` of both senders is efficient. -/
theorem isEfficient_half : senders.IsEfficient (same (x := 1 / 2) (by norm_num)) := by
  intro b
  simp only [Partnership.welfare, senders, same, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.cons_val]
  nlinarith [sq_nonneg ((b 0 : ℝ) - 1 / 2), sq_nonneg ((b 1 : ℝ) - 1 / 2)]

/-- The marginal effects of the two efforts on the probabilities of the outputs. -/
@[expose]
noncomputable def effect : Fin 2 → Fin 3 → ℝ := ![![-1 / 2, 1 / 2, 0], ![0, -1 / 2, 1 / 2]]

/-- The two efforts have different effects. -/
theorem haveDifferentEffects : Partnership.HaveDifferentEffects effect :=
  ⟨0, 1, 0, 1, by norm_num [effect]⟩

/-- Each sender gets the value of the own layer. -/
@[expose]
def share : Fin 2 → Fin 3 → ℝ := ![![0, 1, 1], ![0, 0, 1]]

/-- The senders share the whole output. -/
theorem isBalanced_share : senders.IsBalanced share := by
  intro s
  fin_cases s <;> norm_num [share, senders]

private theorem payoff_eq (q : Fin 2 → Fin 3 → ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) (i : Fin 2)
    (x : senders.efforts i) :
    (senders.game q).toStrategicGame.payoff
        (StrategicGame.deviate (G := (senders.game q).toStrategicGame) (same hy) i x) i =
      ∑ s, senders.law (Function.update (fun _ => y) i x) s * q i s - (x : ℝ) ^ 2 / 2 :=
  Partnership.payoff_deviate q (same hy) i x

/-- If each sender gets the value of the own layer, then the efficient efforts are an equilibrium.
-/
theorem isNashEquilibrium_share :
    (senders.game share).toStrategicGame.IsNashEquilibrium (same (x := 1 / 2) (by norm_num)) := by
  rintro i ⟨x, hx⟩
  refine (payoff_eq _ _ i ⟨x, hx⟩).trans_le ?_
  change _ ≤ ∑ s, senders.law (fun _ => 1 / 2) s * _ - (1 / 2 : ℝ) ^ 2 / 2
  fin_cases i <;> simp [Fin.sum_univ_three, senders, share] <;> nlinarith [sq_nonneg (x - 1 / 2)]

/-- If the senders share equally, then the efficient efforts are not an equilibrium. A sender with
the effort `1 / 4` has more. -/
theorem not_isNashEquilibrium_equal_shares :
    ¬ (senders.game fun _ s => senders.output s / 2).toStrategicGame.IsNashEquilibrium
      (same (x := 1 / 2) (by norm_num)) := by
  intro h
  have hx : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have := (payoff_eq _ _ 0 ⟨1 / 4, hx⟩).symm.trans_le (h 0 ⟨1 / 4, hx⟩)
  change _ ≤ ∑ s, senders.law (fun _ => 1 / 2) s * _ - (1 / 2 : ℝ) ^ 2 / 2 at this
  norm_num [Fin.sum_univ_three, senders] at this

end

end GameTheoryLib.Examples.LayeredVideo
