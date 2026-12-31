module

public import GameTheoryLib.Coalitional.Sequencing
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three customers of an architect

Eileen, Barbara and Gail wait for an architect. Their jobs take `3`, `4` and `2` days, and they lose
`2000`, `1500` and `3000` dollars per day. Gail is last, but she should be first.

Together, they can save `14000` dollars. The Shapley value gives Barbara more than an equal split of
the savings of each pair, because Gail has to pass her on the way to the first place.

## References

* `[MSZ20]`, §17.1.6
-/

namespace GameTheoryLib.Examples.Queue

public section

open CoalitionalGame

/-- The days that each job takes. -/
@[expose]
def time : Fin 3 → ℝ :=
  ![3, 4, 2]

/-- The loss of each customer per day. -/
@[expose]
def loss : Fin 3 → ℝ :=
  ![2000, 1500, 3000]

private theorem swapGain_eq : swapGain time loss (0, 1) = 0 ∧ swapGain time loss (0, 2) = 5000 ∧
    swapGain time loss (1, 2) = 9000 := by
  norm_num [swapGain, time, loss]

/-- Barbara and Gail can save `9000`. Eileen and Gail cannot change their places without Barbara.
All three together save `14000`.

Reference: `[MSZ20]`, §17.1.6. -/
theorem worth_eq : (sequencingGame time loss).worth {0, 1} = 0 ∧
    (sequencingGame time loss).worth {0, 2} = 0 ∧
    (sequencingGame time loss).worth {1, 2} = 9000 ∧
    (sequencingGame time loss).worth Finset.univ = 14000 := by
  obtain ⟨h₁, h₂, h₃⟩ := swapGain_eq
  let F (S : Finset (Fin 3)) : Finset (Fin 3 × Fin 3) :=
    {q | q.1 < q.2 ∧ Finset.Icc q.1 q.2 ⊆ S}
  have hF : F {0, 1} = {(0, 1)} ∧ F {0, 2} = ∅ ∧ F {1, 2} = {(1, 2)} ∧
      F Finset.univ = {(0, 1), (0, 2), (1, 2)} := by decide
  obtain ⟨f₁, f₂, f₃, f₄⟩ := hF
  have hw (S : Finset (Fin 3)) : (sequencingGame time loss).worth S =
      ∑ q ∈ F S, swapGain time loss q := rfl
  rw [hw, hw, hw, hw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f₁, Finset.sum_singleton, h₁]
  · rw [f₂, Finset.sum_empty]
  · rw [f₃, Finset.sum_singleton, h₃]
  · rw [f₄, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h₁, h₂, h₃]
    norm_num

/-- The Shapley value. -/
theorem shapleyValue_eq : (sequencingGame time loss).shapleyValue =
    ![5000 / 3, 18500 / 3, 18500 / 3] := by
  obtain ⟨h₁, h₂, h₃⟩ := swapGain_eq
  funext i
  rw [shapleyValue_sequencingGame, Finset.sum_filter, Fintype.sum_prod_type]
  fin_cases i <;> simp [Fin.sum_univ_three, h₁, h₂, h₃] <;> norm_num

/-- An equal split of the savings of each pair. -/
theorem equalGainSplit_eq : equalGainSplit time loss = ![2500, 4500, 7000] := by
  obtain ⟨h₁, h₂, h₃⟩ := swapGain_eq
  funext i
  rw [equalGainSplit, Finset.sum_filter, Fintype.sum_prod_type]
  fin_cases i <;> simp [Fin.sum_univ_three, h₁, h₂, h₃] <;> norm_num

end

end GameTheoryLib.Examples.Queue
