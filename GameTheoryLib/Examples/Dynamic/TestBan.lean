module

public import GameTheoryLib.Dynamic.SequentialInspection

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-!
# Two inspections for ten events

A treaty forbids weapon tests. During its term there are ten suspicious events, and each of them can
be a secret test. The inspector can look at two of them. An undetected test is worth one unit, and a
detected test costs one unit.

If one test is possible, then the inspectee expects `9 / 14`. If a test is possible at every event,
then the inspectee expects `15 / 7`. In both cases, the inspector looks at the first event with the
probability `5 / 28`.
-/

namespace GameTheoryLib.Examples.TestBan

open SequentialInspection

public section

private theorem weight_ten : weight 1 10 2 = 56 := by
  norm_num [weight, Finset.sum_range_succ, Nat.choose]

/-- The value if one test is possible. -/
theorem value_one_test : value 1 10 2 1 = 9 / 14 := by
  rw [value, weight_ten]
  norm_num [Nat.choose]

/-- The value if there can be a test at each event. -/
theorem value_ten_tests : value 1 10 2 10 = 15 / 7 := by
  rw [value, weight_ten]
  norm_num [Nat.choose]

/-- The probability of an inspection at the first event. -/
theorem inspectProb_first : inspectProb 1 10 2 = 5 / 28 := by
  rw [inspectProb, weight_ten]
  norm_num [weight, Finset.sum_range_succ]

/-- With the optimal strategy, the inspectee never expects more than the value, even if the
inspector does not see undetected tests. -/
theorem cost_le (τ : Strategy) :
    (blindGame 1 10 2 10).cost (blindInspector 1 10 2) τ ≤ 15 / 7 := by
  have h := isSaddlePoint_blindGame zero_le_one 10 2 10
  refine (h (blindInspector 1 10 2) τ).trans_eq ?_
  rw [cost_optimal_blindGame zero_le_one, value_ten_tests]

end

end GameTheoryLib.Examples.TestBan
