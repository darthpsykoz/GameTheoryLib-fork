import GameTheoryLib

/-! One small example for each structure that has no other one. Each declaration needs a name:
`scripts/soundness/Structures.lean` looks for it. -/

open GameTheoryLib MeasureTheory Set
open scoped NNReal

namespace StructureExamples

/-- A source and two towns. Each link costs 1. -/
def network : SpanningTreeSystem (Fin 2) where
  graph := ⊤
  connected := SimpleGraph.connected_top
  cost _ := 1
  cost_nonneg _ := zero_le_one

/-- Control and disturbance push with the same strength, and all weights are 1. -/
def lq : ZeroSumDifferentialLQGame (Fin 1) (Fin 1) (Fin 1) where
  horizon := 1
  A _ := 1
  B _ := 1
  D _ := 1
  Q _ := 1
  R _ := 1
  finalQ := 1

theorem lq_hasPosWeights : lq.HasPosWeights where
  Q _ _ := Matrix.PosSemidef.one
  R _ _ := Matrix.PosDef.one
  finalQ := Matrix.PosSemidef.one

/-- The victim pays nothing exactly after taking the care 1. -/
theorem isContributoryRule : AccidentProblem.IsContributoryRule
    (fun _ y : ℝ≥0 => if 1 ≤ y then (1 : ℝ) else 0) 1 1 where
  eq_one x y h := by simp [h]
  eq_zero x y h _ := by simp [h]
  mem_Icc x y := by by_cases h : 1 ≤ y <;> simp [h]

/-- One player gets 1 for the action `true`. -/
def onePlayer : StrategicGame Unit ℝ where
  strategy _ := Bool
  payoff s _ := if s () then 1 else 0

theorem isTurnPlay : onePlayer.IsTurnPlay (fun _ _ => true) (fun _ => ()) 1 where
  isBestResponse t b := by cases b <;> simp [onePlayer, StrategicGame.deviate]
  stay t j h := (h rfl).elim
  exists_turn t j := ⟨0, by norm_num, rfl⟩

/-- The good is always sold at the price 1. -/
theorem isPossibleSale :
    IsPossibleSale (Measure.dirac 0) 0 1 (fun _ => 2) (fun _ => 1) fun _ => 1 := by
  constructor
  · intro s _; norm_num
  · intros; norm_num
  · intro s h; linarith [h.2]
  · norm_num

/-- The good is always given away. -/
theorem isPossibleOffer : IsPossibleOffer 0 1 (fun _ => 1) fun _ => 0 where
  mem v _ := by norm_num
  honest := by intros; norm_num
  nonneg v h := by linarith [h.1]

/-- A taxpayer who does not mind risk. -/
theorem isIncomeUtility : IncomeTax.IsIncomeUtility fun x => x where
  map_zero := rfl
  concaveOn := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).concaveOn (convex_Ici 0)
  continuousOn := continuousOn_id
  differentiableAt x _ := differentiableAt_id
  deriv_pos x _ := by simp
  continuousOn_deriv := by simpa using continuousOn_const

end StructureExamples
