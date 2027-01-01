import GameTheoryLib.NormalForm
import GameTheoryLib.Examples.ExtensiveForm.PowerHierarchyOutage
import GameTheoryLib.Examples.NormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples Set

-- Keep sections sorted alphabetically by topic.

section AccessAdjustment

open AccessAdjustment Filter Topology

-- Two users can have the success rates `1 / 4` and `1 / 4`, but not `1 / 4` and `4 / 9`.
example : (∃ x, IsAccessSolution ![1 / 4, 1 / 4] x) ∧ ¬ ∃ x, IsAccessSolution ![1 / 4, 4 / 9] x := by
  constructor
  · refine exists_two_users_of_add_le (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_ <;> norm_num
  · rw [exists_two_users_iff (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)]
    have h₁ : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h₂ : √(4 / 9 : ℝ) = 2 / 3 := by
      rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h₁, h₂]

-- If the users start with zero, then they find a solution.
example {ρ : Fin 3 → ℝ} (hρ : ∀ i, 0 < ρ i) (h : ∃ x, IsAccessSolution ρ x) :
    ∃ z, IsAccessSolution ρ z ∧ Tendsto (fun n => (adjust ρ)^[n] 0) atTop (𝓝 z) := by
  obtain ⟨z, hz, -⟩ := exists_isLeast_accessSolution hρ h
  exact ⟨z, hz.1, tendsto_adjust hρ hz le_rfl fun i => (hz.1.1 i).1⟩

end AccessAdjustment

section AntennaArray

open AntennaArray

-- With the same weight for all four antennas, the average power is 4. The largest power is 16.
example (u : Circle) :
    ∑ j : Fin 4, (1 / 4 : ℝ) * gain (fun _ : Fin 4 => 1) (direction j * u⁻¹) = 4 ∧
      gain (fun _ : Fin 4 => 1) 1 = 16 := by
  constructor
  · have h := average_jammer (fun _ : Fin 4 => 1) u
    norm_num at h ⊢
    exact h
  · norm_num [gain]

end AntennaArray

section AverageVote

open AverageVote

-- The median of the best values is zero, so it does not lose a vote against the average.
example : IsWeakCondorcetWinner value 0 :=
  (isWeakCondorcetWinner_iff_isMedian isSinglePeaked_value).2 (by
    rw [IsMedian, Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [peak])

end AverageVote

section BilinearGame

-- One player reacts to the other, who does not react back.
example : ¬ (Examples.BilinearGame.game (N := Bool)
    fun i j => if i && !j then 1 else 0).toStrategicGame.IsExactPotentialGame := by
  rw [Examples.BilinearGame.isExactPotentialGame_iff]
  intro h
  simpa using h true false

end BilinearGame

section BimatrixComparison

open CMOP11 PayoffSpace TwoPlayerGame

example : table5.toPayoffSpace ∈ zeroSumSubspace BinaryActions := table5_zeroSum
example : table5.toPayoffSpace ∈ potentialSubspace BinaryActions :=
  (mem_potentialSubspace_iff_isExactPotentialGame _).mpr ⟨_, table5_potential⟩
example : table5.toPayoffSpace ∉ harmonicSubspace BinaryActions := table5_not_harmonic
example : table6.toPayoffSpace ∈ potentialSubspace BinaryActions :=
  (mem_potentialSubspace_iff_isExactPotentialGame _).mpr ⟨_, table6_potential⟩
example : zeroSumComponent BinaryActions table6.toPayoffSpace = table5.toPayoffSpace :=
  table6_zeroSumComponent

-- In the proof of arXiv Lemma 5.4 the equilibrium witness can be the second endpoint.
-- It shares the same opponents there, but cannot be adjacent to itself.
example :
    IsUnilateralEdge (table6.profile 1 0) (table6.profile 0 0) ∧
    table6.toStrategicGame.IsNashEquilibrium (table6.profile 0 0) ∧
    ¬ IsUnilateralEdge (table6.profile 0 0) (table6.profile 0 0) := by
  refine ⟨⟨.row, ?_, ?_⟩, ?_, IsUnilateralEdge.irrefl _⟩
  · funext i
    cases i <;> rfl
  · exact (show (0 : Fin 2) ≠ 1 by decide)
  · have hb : ∀ a : Fin 2, 2 * bonus a - 1 ≤ 2 * bonus 0 - 1 := by
      rw [Fin.forall_fin_two]
      norm_num [bonus]
    intro i a
    cases i <;> exact hb a

-- In the bottom-right cell both players receive -1 in the mean component.
example (i : TwoPlayer) :
    identicalInterestComponent BinaryActions table6.toPayoffSpace (table6.profile 1 1) i = -1 := by
  refine (table6_identicalInterestComponent (table6.profile 1 1) i).trans ?_
  change bonus 1 + bonus 1 - 1 = -1
  norm_num [bonus]

example : ‖table6.toPayoffSpace - (potentialSubspace BinaryActions).starProjection
    table6.toPayoffSpace‖ <
    ‖table6.toPayoffSpace - identicalInterestComponent BinaryActions table6.toPayoffSpace‖ :=
  table6_strict_distance

example (v : PayoffSpace (action Bool Bool) ℝ)
    (hd : payoffDiff _ v = payoffDiff _ (MatchingPennies.game ℝ).toTwoPlayerGame.toPayoffSpace)
    (he : ∀ p, (StrategicGame.ofPayoff _ v).IsParetoOptimal p ↔
      (StrategicGame.ofPayoff _ v).IsNashEquilibrium p) : False :=
  matchingPennies_no_pareto_alignment ⟨v, hd, he⟩

end BimatrixComparison

section ChannelAgreement

open GameTheoryLib.Examples.ChannelAgreement

-- Three users on two channels: if both channels are used, then no group can do better.
example : (ChannelChoice.channelGame (Fin 3) (Fin 2)).IsStrongEquilibrium
    (![0, 0, 1] : Fin 3 → Fin 2) :=
  isStrongEquilibrium_channelGame_iff.2 (.inr (by decide))

end ChannelAgreement

section ChannelChoice

open ChannelChoice

-- Two users and three channels have six pure equilibria.
example : {p : Fin 2 → Fin 3 | (channelGame (Fin 2) (Fin 3)).IsNashEquilibrium p}.ncard = 6 := by
  rw [ncard_pure (by simp)]
  rfl

-- If two of three users always choose the first channel, then the third user has to be alone.
example (μ : Fin 3 → MixedStrategy Bool) (h₀ : (μ 0).weights true = 1)
    (h₁ : (μ 1).weights true = 1)
    (h : (channelGame (Fin 3) Bool).mixedExtension.IsNashEquilibrium μ) :
    (μ 2).weights false = 1 := by
  rcases isNashEquilibrium_two_iff.1 h with ⟨-, i, hi⟩ | h
  · have hsum (i : Fin 3) := sum_weights (μ i)
    simp only [Fintype.sum_bool] at hsum
    fin_cases i
    · have hi : (μ 0).weights false = 1 := hi
      linarith [hsum 0]
    · have hi : (μ 1).weights false = 1 := hi
      linarith [hsum 1]
    · exact hi
  · rw [h 0] at h₀
    norm_num at h₀

-- Three users who toss a coin are successful with probability one quarter.
example (μ : Fin 3 → MixedStrategy Bool) (h : ∀ i c, (μ i).weights c = 1 / Fintype.card Bool) :
    (channelGame (Fin 3) Bool).expectedPayoff μ 0 = 1 / 4 := by
  rw [expectedPayoff_uniform h]
  norm_num

end ChannelChoice

section ChannelHopping

open ChannelHopping MatrixGame

-- Splitting the power is as good as choosing a channel at random.
example : IsOptimalColumn arrives (1 / 2) ![0, 0, 1] ∧
    IsOptimalColumn arrives (1 / 2) ![1 / 2, 1 / 2, 0] := by
  constructor <;> refine isOptimalColumn_iff.2 ⟨fun w => ?_, ?_, rfl⟩
  · fin_cases w <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · fin_cases w <;> norm_num
  · norm_num [Fin.sum_univ_three]

end ChannelHopping

section ChannelLoads

open ChannelLoads

-- Two channels are good enough for two users each. So three users can be satisfied, but not five.
example {rate : Bool → ℕ → ℝ} (hM : ∀ c n, 1 ≤ rate c n ↔ n ≤ 2) :
    (∃ σ, (loadGame (Fin 3) rate).IsSatisfactionEquilibrium (fun _ => 1) σ) ∧
      ¬ ∃ σ, (loadGame (Fin 5) rate).IsSatisfactionEquilibrium (fun _ => 1) σ := by
  rw [exists_isSatisfactionEquilibrium_iff (M := fun _ => 2) hM,
    exists_isSatisfactionEquilibrium_iff (M := fun _ => 2) hM]
  decide

end ChannelLoads

section Commitment

open Stackelberg

example : investment.toStrategicGame.IsNashEquilibrium (investment.profile false false) ∧
    investment.payoff₁ false false = 1 :=
  ⟨(investment_nash_iff false false).mpr ⟨rfl, rfl⟩, rfl⟩

example (rule : TieBreaking) : investment.payoff₁ false false < investment.stackelbergValue rule :=
  strict_advantage rule ((investment_nash_iff false false).mpr ⟨rfl, rfl⟩)

example : investment.stackelbergValue .pessimistic = 2 := by
  rw [TwoPlayerGame.pessimisticValue_eq_optimisticValue unique_bestResponse, investment_value]

example : ¬ ∃! b, tiedInvestment.IsFollowerBestResponse false b := by
  intro hu
  exact Bool.false_ne_true (hu.unique tied_best_responses.1 tied_best_responses.2)

example : tiedInvestment.payoff₁ true true < tiedInvestment.payoff₁ false true := by
  rw [pessimistic_equilibrium.payoff_eq_stackelbergValue,
    optimistic_equilibrium.payoff_eq_stackelbergValue]
  exact pessimistic_lt_optimistic

-- A tie at the Nash row can invalidate the pessimistic payoff bound.
example : tiedInvestment.toStrategicGame.IsNashEquilibrium (tiedInvestment.profile false true) ∧
    tiedInvestment.stackelbergValue .pessimistic < tiedInvestment.payoff₁ false true := by
  refine ⟨tied_nash, ?_⟩
  rw [tied_values.2]
  decide

end Commitment

section ConcavePotentials

-- Two firms, price `10 - Q`, marginal cost one: each produces three.
example (σ : (Cournot.game (N := Bool) 10 1 (fun _ t => 1 * t) fun _ => 5).toStrategicGame.Profile)
    (h : (Cournot.game 10 1 (fun _ t => 1 * t) fun _ => 5).toStrategicGame.IsNashEquilibrium σ)
    (i : Bool) : (σ i).val = 3 := by
  rw [(Cournot.isNashEquilibrium_iff one_pos (by norm_num) (by norm_num) σ).mp h i]
  norm_num

-- Costs can differ between firms.
example : ∃! σ, (Cournot.game (N := Bool) 4 1 (fun i t => if i then t else 2 * t)
    fun _ => 4).toStrategicGame.IsNashEquilibrium σ := by
  refine Cournot.existsUnique_isNashEquilibrium one_pos (fun i => ?_) (fun i => ?_)
    fun _ => by norm_num
  · cases i
    · exact (LinearMap.mulLeft ℝ (2 : ℝ)).convexOn (convex_Icc _ _)
    · exact convexOn_id (convex_Icc _ _)
  · cases i
    · exact (differentiable_id.const_mul (2 : ℝ)).differentiableOn
    · exact differentiableOn_id

example : ¬ ∃! σ, ConcavePotentialTies.game.toStrategicGame.IsNashEquilibrium σ := fun h =>
  let ⟨_, _, hσ, hτ, hne⟩ := ConcavePotentialTies.exists_isNashEquilibrium_ne
  hne (h.unique hσ hτ)

end ConcavePotentials

section Coordination

open Convexity Examples.Coordination

-- Two fair coins are an equilibrium, but any agreement has a larger expected potential.
example (a : Bool) : game.mixedExtension.IsNashEquilibrium (fun _ => .barycenter) ∧
    game.expectedValue potential (fun _ => .barycenter) <
      game.expectedValue potential (fun _ => .single a) := by
  have hμ (_ a : Bool) : (.barycenter : StdSimplex ℝ Bool).weights a = 1 / 2 := by
    rw [StdSimplex.weights_barycenter_apply]
    norm_num
  exact ⟨isNashEquilibrium_of_uniform hμ, expectedValue_lt_of_uniform hμ a⟩

end Coordination

section CorrelatedOpponents

open Examples.CorrelatedOpponents

-- With three players, iterated elimination keeps a strategy that is not rationalizable.
example : ∃ a, (∀ n, a ∈ CorrelatedOpponents.game.mixedSurvivors n 2) ∧
    a ∉ CorrelatedOpponents.game.rationalizable 2 := by
  have (i : Fin 3) : Finite (CorrelatedOpponents.game.strategy i) := by
    fin_cases i
    exacts [inferInstanceAs (Finite Bool), inferInstanceAs (Finite Bool),
      inferInstanceAs (Finite Bet)]
  have (i : Fin 3) : Nonempty (CorrelatedOpponents.game.strategy i) := by
    fin_cases i
    exacts [⟨true⟩, ⟨true⟩, ⟨Bet.sure⟩]
  exact ⟨_, StrategicGame.mem_correlatedRationalizable_iff.1 same_mem_correlatedRationalizable,
    same_notMem_rationalizable⟩

end CorrelatedOpponents

section CostlyMistake

-- Not every perfect equilibrium is proper.
example : ∃ μ, CostlyMistake.game.IsPerfectEquilibrium μ ∧
    ¬ CostlyMistake.game.IsProperEquilibrium μ := by
  refine ⟨_, CostlyMistake.isPerfectEquilibrium_refuse, fun h => ?_⟩
  have := congrArg (fun p : MixedStrategy (Fin 3) => p.weights 0)
    (congrFun (CostlyMistake.isProperEquilibrium_iff_eq.1 h) 0)
  simp at this

end CostlyMistake

section Coupled

open CoupledQuadratic

example : StrictlyMonotoneOn CoupledQuadratic.game.feasible field :=
  stronglyMonotone.strict (by norm_num)

example (x y : EuclideanSpace ℝ Bool) :
    dist (field x) (field y) ≤ (NNReal.sqrt 5 : ℝ) * dist x y :=
  lipschitz.dist_le_mul x y

-- A binding upper constraint can leave a nonzero field at equilibrium.
example : CoupledQuadratic.game.toStrategicGame.IsNashEquilibrium solution ∧
    field (CoupledQuadratic.game.profileEquiv solution) false = -(1 / 2 : ℝ) := by
  refine ⟨(CoupledQuadratic.isNashEquilibrium_iff solution).mpr rfl, ?_⟩
  rw [field_apply]
  change 2 * (1 : ℝ) - (2 + 1 / 2) = -(1 / 2 : ℝ)
  norm_num

example (y : CoupledQuadratic.game.feasible) :
    let x := CoupledQuadratic.game.profileEquiv solution
    0 ≤ inner ℝ (field x) (y.val - x.val) :=
  solution_solvesVI y y.property

example {σ : CoupledQuadratic.game.toStrategicGame.Profile}
    (h : CoupledQuadratic.game.toStrategicGame.IsNashEquilibrium σ) :
    (σ false).val = (1 : ℝ) ∧ (σ true).val = (1 / 2 : ℝ) := by
  rw [unique_nash.unique h ((CoupledQuadratic.isNashEquilibrium_iff solution).mpr rfl)]
  exact ⟨rfl, rfl⟩

end Coupled

section CyclicCongestion

open Examples.CyclicCongestion

-- No constant below 5/2 bounds the cost of all equilibria.
example (c : ℚ) (h : ∀ σ τ, network.toStrategicGame.IsNashEquilibrium σ →
    network.socialCost σ ≤ c * network.socialCost τ) : 5 / 2 ≤ c := by
  have h := h _ (fun _ => true) isNashEquilibrium_neighbours
  rw [socialCost_neighbours, socialCost_own] at h
  linarith

-- The best equilibrium is optimal here.
example : ∃ σ, network.toStrategicGame.IsNashEquilibrium σ ∧
    ∀ τ, network.socialCost σ ≤ network.socialCost τ :=
  ⟨_, isNashEquilibrium_own, socialCost_own_le⟩

end CyclicCongestion

section CyclicCrowding

open GameTheoryLib.Examples.CyclicCrowding

-- The solution is unique although the field is not strictly monotone.
example : (∃! x : probabilitySimplex (Fin 3), SolvesVI (probabilitySimplex (Fin 3)) field x) ∧
    ¬ StrictlyMonotoneOn (probabilitySimplex (Fin 3)) field := by
  obtain ⟨x, hx⟩ := exists_solvesVI
  refine ⟨⟨x, hx, fun y hy => Subtype.ext ?_⟩, not_strictlyMonotone⟩
  ext i
  rw [(solvesVI_iff y).mp hy, (solvesVI_iff x).mp hx]

end CyclicCrowding

section CyclicSubmodular

-- Three players in a submodular game can lack a pure equilibrium.
example : ¬ ∃ σ, Examples.CyclicSubmodular.game.IsNashEquilibrium σ :=
  Examples.CyclicSubmodular.not_exists_isNashEquilibrium

end CyclicSubmodular

section EnergyBudget

open EnergyBudget

-- Three slots, and two users who can transmit once and twice. Then no slot is lost.
example : ∃ x : Fin 3 → Bool → ℝ, IsStrongEquilibrium (fun i => if i then 2 else 1) x ∧
    ∑ i, payoff x i = 3 := by
  obtain ⟨f, hf⟩ := (exists_isFeasible_schedule_iff (T := 3) (N := Bool)
    (E := fun i => if i then 2 else 1) (by simp)).2 (by simp)
  exact ⟨_, isStrongEquilibrium_schedule hf, (sum_payoff_eq_iff hf.1).2 ⟨f, rfl⟩⟩

-- Half a unit of energy is not enough to fill a slot alone.
example : ¬ ∃ f : Fin 1 → Bool, IsFeasible (fun _ => 1 / 2) (schedule f) := by
  rw [exists_isFeasible_schedule_iff (fun _ => by norm_num)]
  norm_num [Nat.floor_eq_zero.2 (show (1 / 2 : ℝ) < 1 by norm_num)]

end EnergyBudget

section ExpensiveChannel

open ExpensiveChannel SharedChannels

-- With 11 users, it takes at least 10 steps until the average share is at most `exp (-1)`.
example {m : Convexity.StdSimplex ℝ (Fin 11)} (hm : ∀ i, m.weights i = 1 / 11) {η : ℝ} {n : ℕ}
    (hn : ((game (Fin 11) price 0).logitLaw η m (.single (all (Fin 11) 0 true)) n).iConvexComb
      share ≤ Real.exp (-1)) : 10 ≤ n := by
  have h := le_of_average_share_le (by simpa using hm) (Real.exp_pos _) hn
  rw [one_div, ← Real.exp_neg, Real.log_exp] at h
  norm_num at h
  exact_mod_cast h

end ExpensiveChannel

section FillTheChannel

open FillTheChannel

-- If a change costs its square, then the users get two thirds and one third.
example {p : ℕ → game.Profile} (hp : StrategicGame.IsCostlyPlay (fun _ => game.payoff)
    (fun _ _ (a b : ℝ) => 1 * dist a b ^ 2) p Nat.bodd) (h₀ : p 0 = fun _ => 0) :
    Filter.Tendsto (fun k => p (2 * k) false) Filter.atTop (nhds (2 / 3)) := by
  have h := (tendsto_loads one_pos hp h₀).1
  norm_num at h ⊢
  exact h

end FillTheChannel

section FrankWolfeZigzag

open GameTheoryLib.Examples.FrankWolfeZigzag

-- The run never reaches the maximizer, but its value and its gap converge.
example {k : ℕ} (hk : 2 ≤ k) : iterate k ≠ 1 / 2 ∧
    objective (1 / 2) - objective (iterate k) ≤ 2 * 2 / (k + 2) ∧
    slope (iterate k) (target k - iterate k) ≤ 2 * 2 / √(k + 2) :=
  ⟨iterate_ne k,
    isFrankWolfe.sub_le (convex_Icc 0 1) hasCurvatureBound (fun x _ y _ => sub_le_slope x y)
      (fun _ => rfl) (by omega) (by norm_num),
    isFrankWolfe.gain_le_of_last (convex_Icc 0 1) hasCurvatureBound
      (fun x _ y _ => sub_le_slope x y) (fun _ => rfl) hk (isFrankWolfe.target_mem k)⟩

end FrankWolfeZigzag

section GameGraphs

open CMOP11 PayoffSpace TwoPlayer

-- With one companion, switching roads has zero gain for s.
example : roadGains roadSharing ![false, true, false] 0 = 0 := by
  have h := congrFun (Prod.mk.inj (roadSharing_flows ![false, true, false])).1 0
  norm_num at h
  exact h

example : roadGains (harmonicComponent Roads roadSharing) ![false, false, false] 0 = 2 := by
  have h := roadSharing_flows ![false, false, false]
  simp only [Prod.mk.injEq] at h
  have he := congrFun h.2.2 0
  norm_num at he
  exact he

example : curl Roads (payoffDiff Roads roadSharing) = 0 :=
  LinearMap.congr_fun (curl_comp_payoffDiff Roads) roadSharing

example : payoffDiff Roads roadSharing ∉ (coboundary Roads).range :=
  roadSharing_mixed_flow.1

example : divergence Roads (payoffDiff Roads roadSharing) ≠ 0 :=
  roadSharing_mixed_flow.2

example : payoffDiff BinaryActions battle.toPayoffSpace (battle.profile 1 0) row (0 : Fin 2) = 3 :=
  congrArg (fun t => t.2.1) battle_flows

example : battle.toStrategicGame.IsNashEquilibrium (battle.profile 1 1) :=
  (battle_nash_iff 1 1).mpr rfl

end GameGraphs

section GeneralizedRPS

open CMOP11 PayoffSpace

variable (x y z : ℝ)

example : nonStrategicComponent Actions (generalizedRPS x y z).toPayoffSpace =
    (rpsNonStrategic x y z).toPayoffSpace := generalizedRPS_nonStrategicComponent x y z

example : potentialComponent Actions (generalizedRPS x y z).toPayoffSpace =
    (rpsPotential x y z).toPayoffSpace := generalizedRPS_potentialComponent x y z

example : harmonicComponent Actions (generalizedRPS x y z).toPayoffSpace =
    (rpsHarmonic x y z).toPayoffSpace := generalizedRPS_harmonicComponent x y z

-- Rock against paper has stake 3x in the game and x + y + z in its harmonic part.
example : (generalizedRPS x y z).payoff₁ 0 1 = -(3 * x) := rfl
example : (rpsHarmonic x y z).payoff₂ 0 1 = x + y + z := by
  change - -(x + y + z) = _
  rw [neg_neg]

example : (generalizedRPS (1 / 3) (1 / 3) (1 / 3)).toPayoffSpace ∈
    normalizedHarmonicSubspace Actions := by
  rw [generalizedRPS_one_third]
  exact cycleGame_mem_normalizedHarmonic 1

example : potentialComponent Actions (generalizedRPS (1 / 3) (1 / 3) (1 / 3)).toPayoffSpace = 0 :=
  rockPaperScissors_potentialComponent

end GeneralizedRPS

section Hodge

open HodgeDecomposition PayoffSpace Convexity

example :
    potentialComponent Actions matchingPennies = 0 ∧
      harmonicComponent Actions matchingPennies ≠ 0 ∧
      nonStrategicComponent Actions matchingPennies = constPayoff (1 / 2) :=
  ⟨matchingPennies_potentialComponent,
    matchingPennies_harmonicComponent ▸ matchingPenniesHarmonic_ne_zero,
    matchingPennies_nonStrategicComponent⟩

example :
    (StrategicGame.ofPayoff Actions matchingPennies).mixedExtension.IsNashEquilibrium
      (fun _ => (StdSimplex.barycenter : MixedStrategy Bool)) :=
  matchingPennies_uniform_nash

example :
    harmonicComponent Actions twoRoute = 0 ∧
      potentialComponent Actions twoRoute = twoRoutePotential ∧
      nonStrategicComponent Actions twoRoute = constPayoff (-(3 / 2)) :=
  ⟨twoRoute_harmonicComponent, twoRoute_potentialComponent, twoRoute_nonStrategicComponent⟩

example :
    potentialComponent Actions composite ≠ 0 ∧
      harmonicComponent Actions composite ≠ 0 ∧
      nonStrategicComponent Actions composite ≠ 0 :=
  ⟨composite_potentialComponent_ne_zero,
    composite_harmonicComponent_ne_zero,
    composite_nonStrategicComponent_ne_zero⟩

end Hodge

section HonestBallots

open HonestBallots

-- A fair lottery breaks ties. Then approval voting has honest ballots that elect `x` alone.
example : ∃ S, electionWinners S = {Candidate.x} ∧ ∀ i, IsHigh (value i) (S i) := by
  have h i := isOutcomePreference_averageValue (value i)
  have hx : IsWeakCondorcetWinner value .x := fun c => by
    have h0 : ({i | value i .x < value i c} : Finset (Fin 3)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ =>
        (mem_bestCandidates.1 (x_mem_bestCandidates i) c).not_gt
    simp [h0]
  obtain ⟨S, hS, -⟩ := hx.exists_isHigh h exists_value_lt
  exact ⟨S, electionWinners_approval h fun i => (hS i).1, fun i => (hS i).2⟩

end HonestBallots

section HuntTogether

open HuntTogether Convexity

-- Three players prefer a stag with the value 2 to a hare with the value 1. But if they make few
-- mistakes, then after a long time all of them hunt hares with a probability of more than 1 / 2.
example {m : StdSimplex ℝ (Fin 3)} (hm : ∀ i, 0 < m.weights i) : ∃ η > 0,
    ∀ p, ∀ᶠ n in Filter.atTop,
      1 / 2 < ((game (Fin 3) 2 1).logitLaw η m p n).weights (all (Fin 3) 2 1 false) := by
  obtain ⟨η₀, hη₀, h⟩ := exists_eventually_hare (v := 2) one_pos (by norm_num) hm one_half_pos
  exact ⟨η₀ / 2, half_pos hη₀, fun p => by
    simpa only [sub_half] using h _ (half_pos hη₀) (half_lt_self hη₀) p⟩

end HuntTogether

section InfiniteLine

-- Neighbours who prefer to agree have an exact potential, although it is not the sum over all pairs.
example : (InfiniteLine.game fun a b : Bool => if a = b then (1 : ℤ) else 0).IsExactPotentialGame ∧
    {S | InfiniteLine.pairTerm (fun a b : Bool => if a = b then (1 : ℤ) else 0) S
      (fun _ => true) ≠ 0}.Infinite :=
  ⟨InfiniteLine.isExactPotentialGame _, InfiniteLine.infinite_pairTerm_ne_zero (by simp)⟩

-- No exact potential of the agreement game is continuous, so none is constant.
example (c : ℝ) : ¬InfiniteLine.agreementGame.IsExactPotential fun _ : ℤ → Bool => c := fun h =>
  InfiniteLine.not_continuous h continuous_const

end InfiniteLine

section InterferingLinks

open InterferingLinks

-- Three links with half of the power at the other receivers disturb each other too much.
example : ¬ ∀ s : Fin 3 → ℝ, (∀ i, 0 ≤ s i) →
    ∃ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ (links 2 (1 / 2)).mulVec p = s := by
  rw [forall_exists_powers_iff 2 (by norm_num)]
  norm_num

end InterferingLinks

section KeepTrying

open KeepTrying

-- With one experiment in ten steps, three players miss the equilibrium in more than a tenth of the
-- steps, but in less than a sixth.
example : (game (Fin 3)).equilibriumChance
    (fun _ => StrategicGame.uniformExperiment Bool (1 / 10)) (start (Fin 3)) 0 ∈
      Set.Ioo (5 / 6) (9 / 10) := by
  rw [equilibriumChance_eq ⟨by norm_num, by norm_num⟩]
  constructor <;> norm_num

end KeepTrying

section LargestNumber

-- The finiteness assumption of Nash's theorem cannot be dropped.
example : ¬ ∀ G : StrategicGame.{0, 0, 0} (Fin 2) ℝ, (∀ i, Nonempty (G.strategy i)) →
    ∃ μ, G.mixedExtension.IsNashEquilibrium μ := by
  intro h
  obtain ⟨μ, hμ⟩ := h LargestNumber.game fun _ => ⟨(0 : ℕ)⟩
  exact LargestNumber.not_isNashEquilibrium_mixedExtension μ hμ

end LargestNumber

section LargeHunt

open LargeHunt

-- There are 20 players. After 1000 steps, a successful hunt is still very unlikely, but in the long
-- run it is likely.
example (m : Convexity.StdSimplex ℝ (Fin 20)) :
    3 / 4 ≤ ∑ σ ∈ success (Fin 20) 10, (gibbs (1 / 4) (potential 10)).weights σ ∧
      ∑ σ ∈ success (Fin 20) 10, ((game (Fin 20) 10).logitLaw (1 / 4) m
        (.single (hares (Fin 20) 10)) 1000).weights σ ≤ 1 / 4 := by
  obtain ⟨h₁, h₂⟩ := exponential_time (N := Fin 20) (r := 10) (by simp) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 4) le_rfl m
  refine ⟨h₁, h₂ 1000 ?_⟩
  have h : (2 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 20
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith

end LargeHunt

section LayeredVideo

open LayeredVideo

-- The theorem also gives shares, without a formula for them.
example : ∃ q, senders.IsBalanced q ∧ (senders.game q).toStrategicGame.IsNashEquilibrium
    (same (x := 1 / 2) (by norm_num)) := by
  refine isEfficient_half.exists_isNashEquilibrium (fun i x _ s => ?_) haveDifferentEffects
  fin_cases i <;> fin_cases s <;> simp [senders, same, effect] <;> ring

end LayeredVideo

section Licensing

open Licensing

-- There are three firms, and the patent makes `K = 2`. With two licenses, the third firm stops.
example (σ : (market (N := Fin 3) 1 1 2 {0, 1}).toStrategicGame.Profile)
    (hσ : (market (N := Fin 3) 1 1 2 {0, 1}).toStrategicGame.IsNashEquilibrium σ) :
    (σ 0).val = 1 ∧ (σ 2).val = 0 := by
  have h := (isNashEquilibrium_iff one_pos (by norm_num) _ σ).1 hσ
  rw [h 0, h 2]
  norm_num [licensed, unlicensed]

-- Two licenses are best in an auction, and the inventor gets 2. This is more than `3 / 2`, the best
-- revenue from a payment for each unit.
example : (∀ k, auctionRevenue 1 2 3 k = 1 ^ 2 * 2 ↔ k = 2) ∧ royaltyRevenue 1 2 3 1 = 3 / 2 :=
  ⟨fun _ => auctionRevenue_eq_iff one_pos (by norm_num) (by norm_num),
    by norm_num [royaltyRevenue]⟩

end Licensing

section LuckyOutput

open LuckyOutput

-- The contract pays nothing for the lowest output and more than nothing for the others.
example : pay 0 = 0 ∧ 0 < pay 2 := ⟨rfl, Real.log_pos (by norm_num)⟩

end LuckyOutput

section MatchingPennies

open GameTheoryLib.Examples.MatchingPennies

-- Even without a pure saddle the follower matches the sign, costing the leader one.
example (rule : TieBreaking) : (game ℤ).toTwoPlayerGame.stackelbergValue rule = -1 := by
  rw [ZeroSumGame.stackelbergValue_eq_neg_upperValue, upperValue_eq_one]

example (p q : MixedStrategy Bool) :
    (game ℝ).expectedCost p q = (game ℝ).expectedCost q p := by
  rw [expectedCost_eq_sum_mul, expectedCost_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

example (p q : MixedStrategy Bool) :
    (game ℝ).mixedExtension.cost .barycenter q = (game ℝ).mixedExtension.cost p .barycenter :=
  (expectedCost_uniform_left q).trans (expectedCost_uniform_right p).symm

example {p q : MixedStrategy Bool} (h : (game ℝ).mixedExtension.IsSaddlePoint p q) :
    (game ℝ).expectedCost p q = 1 / 2 :=
  (h.cost_eq uniform_saddle).trans (expectedCost_uniform_left .barycenter)

example :
    (game ℝ).lowerValue < (⨆ q, ⨅ p, (game ℝ).expectedCost p q) ∧
      (⨅ p, ⨆ q, (game ℝ).expectedCost p q) < (game ℝ).upperValue := by
  rw [lowerValue_eq_zero, upperValue_eq_one, mixed_maximin_eq_half, mixed_minimax_eq_half]
  norm_num

end MatchingPennies

section MaxCut

-- In a triangle with unit weights, putting one player alone is an equilibrium.
example : (MaxCut.game fun _ _ : Fin 3 => (1 : ℤ)).IsNashEquilibrium
    (fun i => decide (i = 0)) := by
  rw [MaxCut.isNashEquilibrium_iff]
  decide

-- Putting everyone on the same side is not.
example : ¬ (MaxCut.game fun _ _ : Fin 3 => (1 : ℤ)).IsNashEquilibrium (fun _ => true) := by
  rw [MaxCut.isNashEquilibrium_iff]
  decide

example (c : Fin 5 → Fin 5 → ℤ) (hc : ∀ i j, c i j = c j i) :
    ∃ σ, (MaxCut.game c).IsNashEquilibrium σ :=
  MaxCut.exists_isNashEquilibrium hc

end MaxCut

section MistakesDecide

-- There is a perfect equilibrium, but it is not strictly perfect.
example : ∃ μ, MistakesDecide.game.IsPerfectEquilibrium μ ∧
    ¬ MistakesDecide.game.IsStrictlyPerfectEquilibrium μ := by
  have : ∀ i, Finite (MistakesDecide.game.strategy i) := by
    rintro (_ | _)
    exacts [inferInstanceAs (Finite (Fin 2)), inferInstanceAs (Finite (Fin 3))]
  have : ∀ i, Nonempty (MistakesDecide.game.strategy i) := by
    rintro (_ | _)
    exacts [inferInstanceAs (Nonempty (Fin 2)), inferInstanceAs (Nonempty (Fin 3))]
  obtain ⟨μ, hμ⟩ := MistakesDecide.game.exists_isPerfectEquilibrium
  exact ⟨μ, hμ, MistakesDecide.not_isStrictlyPerfectEquilibrium μ⟩

end MistakesDecide

section NightRound

-- A hidden round at the best random time is more than one hour better than a visible round.
example (s : unitInterval) :
    8 * ∫ t, Timeliness.hiddenGame.cost t s ∂(Timeliness.inspection : MeasureTheory.Measure unitInterval) + 1 <
      8 * (Timeliness.visibleGame 2).cost (Timeliness.equalDistances 2) .barycenter := by
  rw [NightRound.visible_round]
  linarith [NightRound.best_round s]

end NightRound

section NoBestReply

-- Without best responses, a game with countably many profiles and no best-response cycle
-- need not have a best-response potential.
example : Countable NoBestReply.game.Profile ∧
    (∀ σ τ, NoBestReply.game.BestResponds σ τ → ¬ Relation.ReflTransGen
      (fun ρ ρ' => ∃ i a, ρ' = StrategicGame.deviate ρ i a ∧
        NoBestReply.game.IsBestResponse ρ i a) τ σ) ∧
    ¬ ∃ Φ : NoBestReply.game.Profile → ℝ, NoBestReply.game.IsBestResponsePotential Φ :=
  ⟨NoBestReply.countable_profile, fun _ _ => NoBestReply.no_best_response_cycle,
    fun ⟨Φ, h⟩ => NoBestReply.not_isBestResponsePotential Φ h⟩

end NoBestReply

section NoLargestPayoff

open GameTheoryLib.Examples.NoLargestPayoff

-- Without a bound for the payoffs, a better-reply secure game may have no equilibrium.
example : game.IsBetterReplySecure ∧ ¬ ∃ σ, game.toStrategicGame.IsNashEquilibrium σ :=
  ⟨isBetterReplySecure, fun ⟨σ, hσ⟩ => not_isNashEquilibrium σ hσ⟩

end NoLargestPayoff

section NoMixedEquilibrium

open GameTheoryLib.Examples.NoMixedEquilibrium

-- It is not enough for a mixed equilibrium that the pure game is better-reply secure.
example : game.IsBetterReplySecure ∧
    ¬ ∃ μ, game.toStrategicGame.measureExtension.IsNashEquilibrium μ :=
  ⟨isBetterReplySecure, fun ⟨μ, hμ⟩ => not_isNashEquilibrium μ hμ⟩

end NoMixedEquilibrium

section NothingToLose

-- Not every equilibrium is perfect.
example : ∃ μ, NothingToLose.game.mixedExtension.IsNashEquilibrium μ ∧
    ¬ NothingToLose.game.IsPerfectEquilibrium μ := by
  refine ⟨_, NothingToLose.isNashEquilibrium_refuse, fun h => ?_⟩
  have := congrArg (fun p => p.weights true)
    (congrFun (NothingToLose.isPerfectEquilibrium_iff_eq.1 h) 0)
  simp at this

end NothingToLose

section OneAntenna

-- In the plane, three users already need the same range as all users.
example {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ (z : ℝ × ℝ) (r : ℝ) (a : Fin 3 → K), K ⊆ Metric.closedBall z r ∧
      ∀ z' r', (∀ i, (a i : ℝ × ℝ) ∈ Metric.closedBall z' r') → r ≤ r' := by
  have h := OneAntenna.exists_place hK hne
  rwa [Module.finrank_prod, Module.finrank_self] at h

end OneAntenna

section MultipleAntennas

open MultipleAntennas

-- Two users with two antennas each send to a receiver with one antenna. All entries of the channels
-- are independent and Gaussian. If each user treats the other one as noise, then there is one
-- equilibrium.
example : ∃! τ, (game (gaussianEntries (Fin 1) fun _ : Fin 2 => Fin 2)
    (profileChannel (fun _ => 1) (fun _ => 1) fun _ _ _ => 1) (fun _ : Unit => 1) (fun _ _ => 0)
      fun _ => budget (fun _ => 1) 1).toStrategicGame.IsNashEquilibrium τ :=
  existsUnique_isNashEquilibrium_sameTime (fun _ => isUnit_one) (fun _ => isUnit_one)
    (fun _ _ => ⟨0, one_ne_zero⟩) fun _ => zero_le_one

-- The channels are fixed, and their rank is smaller than the number of antennas of a user. If a
-- fair coin decides which user is decoded first, then there is still only one equilibrium.
example (h : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ) (hh : ∀ i, h i ≠ 0) :
    ∃! τ, (fixedGame h (fun _ : Bool => 1 / 2) (fun b i => if b then i else i.rev)
      fun _ => budget (fun _ => 1 / 2) 1).toStrategicGame.IsNashEquilibrium τ :=
  existsUnique_isNashEquilibrium_fixed_budget (fun _ => by norm_num)
    (fun b => by cases b <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> simp_all)
    hh fun _ => zero_le_one

-- Two users take turns. The channels are fixed and not zero. Then the sum rate converges, although
-- the matrices of the equilibria need not be unique.
example {h : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℂ} (hh : ∀ i, h i ≠ 0)
    {x : ℕ → (sameTime (MeasureTheory.Measure.dirac ()) (fun _ : Unit => h) (fun _ : Unit => 1)
      fun _ => budget (fun _ => 1) 1).toStrategicGame.Profile}
    (hx : (sameTime (MeasureTheory.Measure.dirac ()) (fun _ : Unit => h) (fun _ : Unit => 1)
      fun _ => budget (fun _ => 1) 1).toStrategicGame.IsTurnPlay x (fun t => Fin.ofNat 2 t) 2) :
    ∃ c, Filter.Tendsto (fun t => sumRate (MeasureTheory.Measure.dirac ()) (fun _ : Unit => h)
      (fun _ : Unit => 1) fun j => (x t j).val) Filter.atTop (nhds c) := by
  obtain ⟨c, -, hc⟩ := tendsto_potential_budget (P := fun _ => 1) hh hx
  exact ⟨c, hc⟩

end MultipleAntennas

section ParallelChannels

open Examples.ParallelChannels

-- Two users, two bands, and relays that amplify by constant factors: there is an equilibrium, and
-- the number of equilibria is one, two or three if it is finite.
example {h : Bool → Bool → Bool → ℂ} {u v : Bool → Bool → ℂ} {A r : Bool → ℝ}
    (hr : ∀ q, 0 ≤ r q) (hd : ∀ i q, (A q : ℂ) * u i q * v i q + h i i q ≠ 0) :
    let G := (game (fun _ => 1) (interferenceRate (amplifiedGain h u v A)
      (amplifiedNoise v A r fun _ _ => 1))).toStrategicGame
    (∃ σ, G.IsNashEquilibrium σ) ∧
      ({σ | G.IsNashEquilibrium σ}.Infinite ∨
        {σ | G.IsNashEquilibrium σ}.ncard ∈ ({1, 2, 3} : Set ℕ)) :=
  ⟨exists_isNashEquilibrium_amplified hr (fun _ _ => one_pos) fun _ => zero_le_one,
    equilibria_infinite_or (fun _ _ _ => Complex.normSq_nonneg _)
      (fun i q => Complex.normSq_pos.2 (hd i q))
      (fun _ q => add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) (hr q)) one_pos)
      fun _ => one_pos⟩

-- With one receiver for all users, this is the game of `PowerAllocation`.
example {h : Fin 3 → Fin 2 → ℝ} {s : Fin 2 → ℝ} {P : Fin 3 → ℝ} :
    game P (interferenceRate (fun j _ => h j) fun _ => s) = Examples.PowerAllocation.game h s P :=
  rfl

end ParallelChannels

section PhoneChoice

open GameTheoryLib.Examples.PhoneChoice

-- The payoff of the second buyer is not the sum of a payoff for speed and one for the battery.
example : ¬ ∃ (v w : Fin 2 → ℝ), ∀ a b, product (a, b) = v a + w b :=
  fun h => product_forms.1 (exists_eq_add_iff_marginals.1 h)

end PhoneChoice

section PotentialClasses

open Examples.PotentialClasses

-- Exact, ordinal and generalized ordinal potential games are three different classes.
example : dilemma.IsOrdinalPotentialGame ℕ ∧ ¬ dilemma.IsExactPotentialGame :=
  ⟨⟨_, dilemma_isOrdinalPotential⟩, dilemma_not_isExactPotentialGame⟩

example : (∃ Φ : indifference.Profile → ℕ, indifference.IsGeneralizedOrdinalPotential Φ) ∧
    ¬ indifference.IsOrdinalPotentialGame ℝ :=
  ⟨⟨_, indifference_isGeneralizedOrdinalPotential⟩, indifference_not_isOrdinalPotentialGame⟩

end PotentialClasses

section PotentialPrisonersDilemma

open Examples.PotentialPrisonersDilemma

-- The payoffs of the usual prisoner's dilemma, with a potential that peaks at defection.
example : (game (0 : ℤ) (-1) (-4) (-6)).IsExactPotential (potential 0 (-1) (-4) (-6)) ∧
    potential (0 : ℤ) (-1) (-4) (-6) (fun _ => true) = 3 :=
  ⟨isExactPotential _ _ _ _, by decide⟩

example (σ : Bool → Bool) :
    (game (0 : ℤ) (-1) (-4) (-6)).IsNashEquilibrium σ ↔ σ = fun _ => true :=
  isNashEquilibrium_iff (by decide) (by decide) σ

-- Matching pennies fails the four-cycle test directly in strategic form.
example : ¬ (MatchingPennies.game ℝ).toStrategicGame.IsExactPotentialGame :=
  not_isExactPotentialGame_matchingPennies

end PotentialPrisonersDilemma

section PowerAllocation

open Examples.PowerAllocation

-- All Nash equilibria have the same potential value.
example {h : Fin 2 → Fin 3 → ℝ} {s : Fin 3 → ℝ} {P : Fin 2 → ℝ} (hh : ∀ i q, 0 < h i q)
    (hs : ∀ q, 0 < s q) {σ τ : (game h s P).toStrategicGame.Profile}
    (hσ : (game h s P).toStrategicGame.IsNashEquilibrium σ)
    (hτ : (game h s P).toStrategicGame.IsNashEquilibrium τ) :
    potential h s ((game h s P).profileEquiv σ) = potential h s ((game h s P).profileEquiv τ) :=
  le_antisymm (((isNashEquilibrium_iff_isMaxOn hh hs τ).mp hτ) (Subtype.property _))
    (((isNashEquilibrium_iff_isMaxOn hh hs σ).mp hσ) (Subtype.property _))

-- For almost all gains, different budgets also have one equilibrium each.
example : ∀ᵐ h : Fin 2 → Fin 3 → ℝ, (∀ i q, 0 < h i q) → ∀ P : Fin 2 → ℝ, (∀ i, 0 < P i) →
    ∃! σ, (game h (fun _ => 1) P).toStrategicGame.IsNashEquilibrium σ :=
  ae_existsUnique_isNashEquilibrium.mono fun _ h hh => h hh _ fun _ => one_pos

-- If two users take turns, then they reach the best sum rate.
example {h : Fin 2 → Fin 3 → ℝ} {s : Fin 3 → ℝ} (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    {p : ℕ → (game h s fun _ => 1).toStrategicGame.Profile}
    (hbr : ∀ t, (game h s fun _ => 1).toStrategicGame.IsBestResponse (p t) (Fin.ofNat 2 t)
      (p (t + 1) (Fin.ofNat 2 t)))
    (hstay : ∀ t, ∀ i ≠ Fin.ofNat 2 t, p (t + 1) i = p t i) :
    ∃ c, IsGreatest (potential h s '' (game h s fun _ => 1).feasible) c ∧
      Filter.Tendsto (fun t => potential h s ((game h s fun _ => 1).profileEquiv (p t)))
        Filter.atTop (nhds c) :=
  tendsto_potential (B := 2) hh hs (fun _ => one_pos) ⟨hbr, hstay, fun t j => by
    rcases Nat.even_or_odd (t + j) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨0, by norm_num, Fin.ext (by simp only [Fin.ofNat]; omega)⟩
    · exact ⟨1, by norm_num, Fin.ext (by simp only [Fin.ofNat]; omega)⟩⟩

-- If all gains are equal, then there are many equilibria. But each recommendation of a mediator is
-- one of them.
example {μ : Convexity.StdSimplex ℝ
      (game (fun (_ : Fin 2) (_ : Fin 3) => 1) (fun _ => 1) fun _ => 1).toStrategicGame.Profile}
    (hμ : (game (fun (_ : Fin 2) (_ : Fin 3) => 1) (fun _ => 1)
      fun _ => 1).toStrategicGame.IsCorrelatedEquilibrium μ) :
    ∀ σ ∈ μ.weights.support, (game (fun (_ : Fin 2) (_ : Fin 3) => 1) (fun _ => 1)
      fun _ => 1).toStrategicGame.IsNashEquilibrium σ :=
  (isCorrelatedEquilibrium_iff (fun _ _ => one_pos) (fun _ => one_pos) μ).1 hμ

end PowerAllocation

section PowerControl

open Examples.PowerControl
open scoped NNReal

-- Two users with success rate `exp (-c / x)` have an equilibrium if and only if `c < 1`.
example {h : Fin 2 → ℝ≥0} (hh : ∀ i, 0 < h i) {c : ℝ≥0} (hc : 0 < c) :
    (∃ p, (game h 1 (fun _ => 1) fun x => Real.exp (-(c / x))).IsNashEquilibrium p) ↔ c < 1 := by
  rw [exists_isNashEquilibrium_iff hh one_pos (fun _ => one_pos) (isPeak_exp (by exact_mod_cast hc))]
  norm_num

-- Two users have noise, gains and rates equal to one, and powers between `1 / 6` and `1 / 3`. For
-- the price `4 * exp (-5 / 4)`, the only equilibrium is the power `1 / 4` for both users. Without
-- a price, both would use `1 / 3`.
example {p : Fin 2 → Icc (1 / 6 : ℝ≥0) (1 / 3)} :
    (pricedGame (fun _ : Fin 2 => 1) 1 (fun _ => 1) (fun x => Real.exp (-(1 / 4 / x)))
      (fun _ => 4 * Real.exp (-(5 / 4))) (fun _ => 1 / 6) fun _ => 1 / 3).IsNashEquilibrium p ↔
      ∀ i, (p i : ℝ≥0) = 1 / 4 := by
  have hγ : IsTarget (fun x => Real.exp (-(1 / 4 / x))) ((Fintype.card (Fin 2) : ℝ) - 1)
      (1 / 5) := by
    have h := isTarget_exp (b := 1) (c := 1 / 4) (by norm_num) zero_le_one
    norm_num at h ⊢
    exact h
  have hp (i : Fin 2) : equalPowers (fun _ : Fin 2 => 1) 1 (1 / 5) i = 1 / 4 := by
    refine NNReal.coe_injective ?_
    have h := mul_equalPowers (N := Fin 2) (h := fun _ => 1) (s := 1) (fun _ => one_pos)
      (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num) i
    norm_num at h ⊢
    exact h
  have h := isNashEquilibrium_cooperationPrice_iff (h := fun _ : Fin 2 => 1) (s := 1)
    (R := fun _ => 1) (L := fun _ => 1 / 6) (P := fun _ => 1 / 3) (p := p) (fun _ => one_pos)
    one_pos (fun _ => one_pos) (isConcaveAbove_exp (c := 1 / 4) (by norm_num))
    (fun i => by
      have hI : interference (fun _ : Fin 2 => 1) 1 (fun _ => (1 / 3 : ℝ≥0)) i = 4 / 3 := by
        refine NNReal.coe_injective ?_
        fin_cases i <;> simp [interference] <;> norm_num
      rw [hI]
      norm_num) hγ (by norm_num) fun i => by
        rw [hp]
        exact ⟨NNReal.coe_le_coe.1 (by norm_num), NNReal.coe_le_coe.1 (by norm_num)⟩
  have hprice : cooperationPrice (fun _ : Fin 2 => 1) 1 (fun _ => 1)
      (fun x => Real.exp (-(1 / 4 / x))) (1 / 5) = fun _ => 4 * Real.exp (-(5 / 4)) := by
    funext i
    norm_num [cooperationPrice]
    ring
  rw [hprice] at h
  simpa only [hp] using h

end PowerControl

section PowerLevels

open PowerLevels

-- The level that wins the direct votes does not respect the four other users.
example : ¬ ∀ T : Finset (Fin 10), 8 * T.card +
    10 * ({b | ∀ i ∈ T, value i 0 < value i b} : Finset (Fin 8)).card ≤ 10 * 8 :=
  fun h => absurd ((minority_principle_iff 0).1 h) (by decide)

end PowerLevels

section PriceCompetition

open Examples.PriceCompetition

-- Strong cross effects do not matter for existence.
example : ∃ p, (game (fun _ : Fin 2 => 1) (fun _ _ => 5) 1).IsNashEquilibrium p :=
  let ⟨p, _, hp, _⟩ := exists_isNashEquilibrium_bounds (a := fun _ => 1)
    (fun _ _ => by norm_num) zero_le_one
  ⟨p, hp⟩

end PriceCompetition

section PseudoPotentialCycle

open Examples.PseudoPotentialCycle

-- An equilibrium exists, but best-response play need not find it.
example : (∃ σ, game.IsNashEquilibrium σ) ∧
    ∃ p : ℕ → game.Profile, ∀ n, game.BestResponds (p n) (p (n + 1)) :=
  have : Nonempty game.Profile := ⟨pair 0 0⟩
  ⟨isPseudoPotential.exists_isNashEquilibrium, exists_infinite_best_response_path⟩

end PseudoPotentialCycle

section RandomAccess

open RandomAccess

-- Three users, a reward of three quarters and a cost of one quarter: there are seven equilibria.
example : {μ : Fin 3 → MixedStrategy Bool | (accessGame (fun _ => 3 / 4)
    fun _ => 1 / 4).mixedExtension.IsNashEquilibrium μ}.ncard = 7 := by
  rw [ncard_isNashEquilibrium (by norm_num) (by norm_num)]
  rfl

-- In one of them, everybody transmits with the probability one half.
example : IsAccessEquilibrium (fun _ : Fin 3 => 1 / 4) fun _ => 1 / 2 := by
  refine (isAccessEquilibrium_iff fun _ => by constructor <;> norm_num).2 (Or.inr
    ⟨Finset.univ, by simp, 1 / 8, by norm_num, by norm_num, by norm_num, by simp⟩)

end RandomAccess

section RandomAccessRegret

open RandomAccessRegret SpatialAccess

-- Three users in a circle have an equilibrium by chance. By fixed actions, they have none.
example : ∃ x, ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
    (regretGame (fun j i : ZMod 3 => i = j + 1) (1 / 2) 0 0).mixedExtension.IsNashEquilibrium
      fun _ => RandomAccess.coin x ⟨hx.1.le, hx.2.le⟩ := by
  obtain ⟨x, hx, -, h⟩ := exists_isNashEquilibrium_regular (d := fun j i : ZMod 3 => i = j + 1)
    (δ := 1 / 2) (γ := 0) (κ := 0) (m := 1) (by decide) (by norm_num) (by norm_num) one_ne_zero
    fun i => Set.ncard_eq_one.2 ⟨i - 1, Set.ext fun j => by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_sub_iff_add_eq, eq_comm]⟩
  exact ⟨x, hx, h⟩

-- Three users who all disturb each other have seven equilibria, also with regret.
example : {μ : Fin 3 → MixedStrategy Bool | (regretGame (· ≠ ·) (1 / 4) (1 / 4)
    (1 / 4)).mixedExtension.IsNashEquilibrium μ}.ncard = 7 := by
  rw [ncard_isNashEquilibrium_regret (by norm_num) (by norm_num)]
  norm_num

end RandomAccessRegret

section RectangularHarmonic

open CMOP11 PayoffSpace TwoPlayerGame

example : (tableB 1 0).payoff₁ 0 0 = 3 := by norm_num [tableB]

example : (tableB 0 1).payoff₂ 1 2 = -2 := by norm_num [tableB]

example (α β : ℝ) : (tableB α β).toPayoffSpace ∈ normalizedHarmonicSubspace RectActions :=
  tableB_mem α β

-- Unequal action counts allow a nonzero payoff sum even after normalization.
example : (tableB 1 0).toPayoffSpace ∉ zeroSumSubspace RectActions := by
  intro h
  have hz := (mem_zeroSumSubspace_iff RectActions).mp h ((tableB 1 0).profile 0 0)
  change (tableB 1 0).payoff₁ 0 0 + (tableB 1 0).payoff₂ 0 0 = 0 at hz
  norm_num [tableB] at hz

example (α β : ℝ) :
    ∃ f : ℝ → MixedStrategy (Fin 3), Function.Injective f ∧
      ∀ t, (StrategicGame.ofPayoff RectActions (tableB α β).toPayoffSpace).mixedExtension.IsNashEquilibrium
        (mixedPair .barycenter (f t)) :=
  rectangular_continuum (u := (tableB α β).toPayoffSpace) (tableB_mem α β).2

example : (tableB 0 0).toStrategicGame.mixedExtension.IsNashEquilibrium
    (mixedPair (.single 0) (.single 2)) :=
  tableB_zero_all_mixed _ _

example : ∃ μ : Convexity.StdSimplex ℝ (∀ i, BinaryActions i),
    (StrategicGame.ofPayoff BinaryActions 0).IsCorrelatedEquilibrium μ ∧
      ∀ p : ∀ i, MixedStrategy (BinaryActions i), μ ≠ independentProduct p :=
  zeroGame_nonproduct

end RectangularHarmonic

section RelaysWithEstimates

open ParallelChannels

-- All gains, powers and noises are one, and the relay has the power `100`. The formula without the
-- correlation gives more than the exact signal of the relay could give.
example : estimateRatio 1 1 1 1 2 2 100 1 ≤ 2 / 3 ∧ 2 / 3 < estimateRatio 0 1 1 1 2 2 100 1 := by
  constructor
  · refine (estimateRatio_le two_pos (by norm_num) (by norm_num) zero_le_one).trans_eq ?_
    norm_num [jointGain, correlation]
  · norm_num [estimateRatio, compressionNoise, jointGain, correlation]

-- Two users and three channels, with arbitrary complex gains.
example (h : Fin 2 → Fin 2 → Fin 3 → ℂ) (u : Fin 2 → Fin 3 → ℂ) :
    ∃ σ, (game (fun _ => 1) (estimatedRate h u 1 (fun _ _ => 1) (fun _ => 1)
      fun _ _ => 1)).toStrategicGame.IsNashEquilibrium σ :=
  exists_isNashEquilibrium_estimated ⟨zero_le_one, le_rfl⟩ (fun _ _ => zero_le_one)
    (fun _ => one_pos) (fun _ _ => one_pos) fun _ => zero_le_one

end RelaysWithEstimates

section ScalarQuadraticSaddle

open QuadraticSaddle

example (x : ℝ) :
    (QuadraticSaddle.game 1 2 x).IsSaddlePoint (-(4 / 7 : ℝ) * x) ((1 / 7 : ℝ) * x) := by
  have h := (isSaddlePoint_iff_of_one_lt_sq (ρ := 1) (γ := 2) (by norm_num) (by norm_num) x
    (-(4 / 7 : ℝ) * x) ((1 / 7 : ℝ) * x)).mpr
  apply h
  simp only [uStar, wStar]
  constructor <;> ring

example (x : ℝ) :
    (QuadraticSaddle.game 1 2 x).cost (uStar 1 2 x) (wStar 1 2 x) = (4 / 7 : ℝ) * x ^ 2 := by
  rw [cost_saddle_of_one_lt_sq (by norm_num) (by norm_num) x]
  ring

example (x : ℝ) :
    (QuadraticSaddle.game 1 1 x).IsSaddlePoint (-x) x ∧
      (QuadraticSaddle.game 1 1 x).cost (-x) x = x ^ 2 := by
  refine ⟨by simpa using isSaddlePoint_boundary (ρ := 1) (γ := 1) (by norm_num) (by norm_num) x, ?_⟩
  simpa using cost_boundary (ρ := 1) (γ := 1) (by norm_num) x

example (x u : ℝ) :
    ¬ BddAbove (Set.range ((QuadraticSaddle.game 1 (1 / 2) x).cost u)) ∧
      ¬ ∃ u' w', (QuadraticSaddle.game 1 (1 / 2) x).IsSaddlePoint u' w' :=
  ⟨not_bddAbove_of_sq_lt_one (by norm_num) x u, no_saddle_of_sq_lt_one (by norm_num) x⟩

example {ρ γ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    (∃ u w, (QuadraticSaddle.game ρ γ x).IsSaddlePoint u w) ↔ 1 ≤ γ ^ 2 :=
  QuadraticSaddle.exists_saddle_iff hρ x

end ScalarQuadraticSaddle

section SecondBest

-- Being weakly acyclic is not enough for random best replies.
example : ∃ P : SecondBest.game.Profile → Convexity.StdSimplex ℝ SecondBest.game.Profile,
    IsRandomWalkAlong SecondBest.game.BestResponds P ∧ SecondBest.game.IsWeaklyAcyclic ∧
    ∀ᵐ x ∂chainLaw P (SecondBest.profile 0 0), ∀ n,
      ¬ SecondBest.game.IsNashEquilibrium (chainState (SecondBest.profile 0 0) n x) :=
  let ⟨P, hP⟩ := exists_isRandomWalkAlong _
  ⟨P, hP, SecondBest.isWeaklyAcyclic, SecondBest.ae_forall_not_isNashEquilibrium hP⟩

end SecondBest

section SecondChoice

open SecondChoice

-- Some rules lead to the restaurant that the planner wants with a probability of at least 99%.
example : ∃ M : Mechanism.{0, 0, 0} (Fin 3) (Convexity.StdSimplex ℝ (Fin 3)), ∀ θ, ∃ m,
    0.99 ≤ (M.outcome m).weights (goal θ) := by
  obtain ⟨M, hM⟩ := exists_mechanism (ε := 0.01) (by norm_num)
  exact ⟨M, fun θ => (hM θ).imp fun m hm => by linarith [hm.2]⟩

end SecondChoice

section ServiceDemands

open ServiceDemands PowerControl RandomAccess
open scoped NNReal

-- Two users can both have a ratio of `1 / 2`, but not a ratio of `1`.
example : (∃ p : Fin 2 → ℝ≥0, ∀ i, ((1 / 2 : ℝ≥0) : ℝ) ≤ (1 : ℝ≥0) * p i /
      interference (fun _ => 1) 1 p i) ∧
    ¬ ∃ p : Fin 2 → ℝ≥0, ∀ i, ((1 : ℝ≥0) : ℝ) ≤ (1 : ℝ≥0) * p i /
      interference (fun _ => 1) 1 p i := by
  constructor
  · refine (exists_power_iff (h := fun _ => 1) (β := fun _ => 1 / 2) (fun _ => one_pos)
      one_pos).2 ?_
    norm_num [totalDemand]
  · refine fun h => absurd ((exists_power_iff (h := fun _ => 1) (β := fun _ => 1)
      (fun _ => one_pos) one_pos).1 h) ?_
    norm_num [totalDemand]

-- Two users cannot both be successful in more than one quarter of the time slots.
example {x : Fin 2 → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : ∀ i, r ≤ x i * silence x i) : r ≤ 1 / 4 := by
  have h := exists_access_iff.1 ⟨x, hx, hr⟩
  norm_num [bestRate] at h
  linarith

end ServiceDemands

section SharedRelays

open SharedRelays

-- Two relays with equal shares only choose half of the efficient effort.
example : ((relays (Fin 2)).game fun _ s =>
    (relays (Fin 2)).output s / Fintype.card (Fin 2)).toStrategicGame.IsNashEquilibrium
      (same (Fin 2) (x := 1 / 4) (by norm_num)) :=
  isNashEquilibrium_equal_shares _ _ (by norm_num)

end SharedRelays

section SharedWell

open GameTheoryLib.Examples.SharedWell

-- With the old value 1, the new well is the less risky choice.
example : (well 1).RiskDominates true := riskDominates_well_iff.2 (by norm_num)

end SharedWell

section SixStations

-- Two different equilibria for six stations.
example : IsBalanced (SixStations.places (1 / 8) (3 * (1 / 8))) ∧
    IsBalanced (SixStations.places (1 / 7) (3 * (1 / 7))) :=
  ⟨SixStations.isBalanced_six le_rfl (by norm_num),
    SixStations.isBalanced_six (by norm_num) (by norm_num)⟩

end SixStations

section SpatialAccess

open SpatialAccess

-- Three users in a circle cannot find a stable state, but four can.
example : (¬ ∃ p, (spatialGame (Disturbs (N := ZMod 3) id fun r j => r = j ∨ r = j + 1)
      (1 / 2)).IsNashEquilibrium p) ∧
    ∃ p, (spatialGame (Disturbs (N := ZMod 4) id fun r j => r = j ∨ r = j + 1)
      (1 / 2)).IsNashEquilibrium p := by
  rw [exists_isNashEquilibrium_circle_iff (by norm_num) (by norm_num) (by norm_num),
    exists_isNashEquilibrium_circle_iff (by norm_num) (by norm_num) (by norm_num)]
  decide

-- All users send to one receiver, and exactly one of them transmits. No price below one changes this.
example {N : Type*} [DecidableEq N] (i : N) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (spatialGame (Disturbs (fun _ : N => ()) fun _ _ => True) c).IsNashEquilibrium
      fun j => decide (j = i) := by
  refine isNashEquilibrium_of_covers hc₀ hc₁ (fun j k hj hk h => h.1 ?_) fun _ => ⟨i, by simp⟩
  simp only [decide_eq_true_eq] at hj hk
  exact hk.trans hj.symm

end SpatialAccess

section SquareRootLoss

open Examples.SquareRootLoss Set

-- Although the field is not monotone, zero is the only solution of the variational inequality.
example (x : Icc (0 : ℝ) 1) (hx : SolvesVI (Icc 0 1) field x) : (x : ℝ) = 0 :=
  isVariationallyStable.mem_of_solvesVI hx

end SquareRootLoss

section StationsOnStreet

open GameTheoryLib.Examples.StationsOnStreet

-- The users can be spread evenly over the street.
example : ∃ σ, (game fun t => t).toStrategicGame.IsNashEquilibrium σ :=
  exists_isNashEquilibrium continuous_id monotone_id rfl rfl

end StationsOnStreet

section StatusQuo

open StatusQuo

-- Three voters want `2`, `3` and `4`, and the present state is `1`. The outcome is `2`.
example : IsOutcome 1 ![2, 3, 4] 2 :=
  isOutcome_of_forall_ge (i := (0 : Fin 3)) (by decide) (by decide)

-- If one of them wants `0` instead, then nothing changes.
example : IsOutcome 1 ![0, 3, 4] 1 :=
  isOutcome_self (i := (0 : Fin 3)) (j := 1) (by decide) (by decide)

end StatusQuo

section ThreeRoads

open ThreeRoads

-- No other distance than `1` has the property of the theorem.
example {v : ℝ} {x : Place} (hx : ∀ i, Metric.infDist x (road i) = v)
    (h : ∀ y, ∃ i, v ≤ Metric.infDist y (road i)) : v = 1 := by
  obtain ⟨i, hi⟩ := h relay
  obtain ⟨j, hj⟩ := exists_le_infDist x
  exact (hi.trans_eq (infDist_relay i)).antisymm (hj.trans_eq (hx j))

end ThreeRoads

section TippingPoint

open Convexity StrategicGame

-- If one player always takes part and the other one never does, then this is an equilibrium if and
-- only if the project does not pay a positive amount.
example (t : ℝ) : (ofPayoffFun (TippingPoint.pay t)).mixedExtension.IsNashEquilibrium
    (fun i => .single i) ↔ t ≤ 0 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine iff_of_true ((TippingPoint.isNashEquilibrium_iff_of_neg ht).mpr ⟨false, ?_⟩) ht.le
    simp
  · exact iff_of_true (TippingPoint.isNashEquilibrium_zero _) le_rfl
  · refine iff_of_false (fun h => ?_) ht.not_ge
    rcases (TippingPoint.isNashEquilibrium_iff_of_pos ht).mp h with h | h
    · simpa using h true
    · simpa using h false

end TippingPoint

section TwoMistakes

-- With three players, an equilibrium without weakly dominated strategies need not be perfect.
example : ∃ μ, TwoMistakes.game.mixedExtension.IsNashEquilibrium μ ∧
    (∀ i p, ¬ TwoMistakes.game.mixedExtension.WeaklyDominates (fun _ => Set.univ) i p (μ i)) ∧
    ¬ TwoMistakes.game.IsPerfectEquilibrium μ :=
  ⟨_, TwoMistakes.isNashEquilibrium, TwoMistakes.not_weaklyDominates,
    TwoMistakes.not_isPerfectEquilibrium⟩

end TwoMistakes

section TwoMothers

open TwoMothers

-- Both women can lie in an equilibrium, and then the wrong woman receives the child.
example : ∃ m, (nameTheMother.game (value 0)).IsNashEquilibrium m ∧
    nameTheMother.outcome m ∉ goal 0 :=
  ⟨_, isNashEquilibrium_const 0 1, by simp [goal, nameTheMother]⟩

end TwoMothers

section TwoOfThree

open GameTheoryLib.Examples.TwoOfThree

-- A Pareto-optimal Nash equilibrium does not need to be strong.
example : ∃ p, game.IsNashEquilibrium p ∧ game.IsParetoOptimal p ∧ ¬ game.IsStrongEquilibrium p :=
  ⟨agreement, isNashEquilibrium_agreement, isParetoOptimal_agreement,
    fun h => agreement_not_strong (h.isStrongUpTo 2)⟩

end TwoOfThree

section TwoRouteAndMinimax

example : TwoRoute.network.rosenthalPotential (fun i => i) -
    TwoRoute.network.rosenthalPotential (fun _ => false) = 1 := by
  rw [TwoRoute.potential_eq, TwoRoute.potential_eq]
  decide

example : TwoRoute.network.rosenthalPotential (fun _ => false) <
    TwoRoute.network.rosenthalPotential (fun i => i) :=
  TwoRoute.isExactPotential.isOrdinalPotential.isGeneralizedOrdinalPotential
    TwoRoute.switch_improves

example : TwoRoute.game.IsNashEquilibrium (fun i => !i) :=
  (TwoRoute.isNashEquilibrium_iff _).mpr (by decide)

example : ¬ TwoRoute.game.IsNashEquilibrium (fun _ => true) := by
  rw [TwoRoute.isNashEquilibrium_iff]
  decide

-- Unique equilibrium does not imply the existence of an improvement potential.
example : (∃! σ, MatchingPenniesExit.game.IsNashEquilibrium σ) ∧
    ¬ MatchingPenniesExit.game.IsOrdinalPotentialGame ℝ :=
  ⟨MatchingPenniesExit.unique_nash, MatchingPenniesExit.not_isOrdinalPotentialGame ℝ⟩

example (Φ : MatchingPenniesExit.game.Profile → ℤ) :
    ¬ MatchingPenniesExit.game.IsGeneralizedOrdinalPotential Φ :=
  fun h => MatchingPenniesExit.no_generalizedOrdinalPotential ℤ ⟨Φ, h⟩

example : IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1) (QuadraticMinimax.game 1).cost 0 0 :=
  (QuadraticMinimax.zero_saddle_iff zero_le_one).mpr le_rfl

example : ¬ ∃ u ∈ Icc (-1 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
    IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1) (QuadraticMinimax.game (1 / 2)).cost u w := by
  rw [QuadraticMinimax.exists_saddle_iff]
  norm_num

end TwoRouteAndMinimax

section TwoStations

open TwoStations

-- If both providers can choose, then they do not stay at one third and two thirds.
example : ¬ ((∀ x' ∈ Set.Icc (0 : ℝ) 1, placeProfit 1 x' (2 / 3) ≤ placeProfit 1 (1 / 3) (2 / 3)) ∧
    ∀ y' ∈ Set.Icc (0 : ℝ) 1, placeProfit 1 y' (1 / 3) ≤ placeProfit 1 (2 / 3) (1 / 3)) := by
  rw [places_are_ends_iff one_pos (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

example : ¬ ∃ p q, IsPriceEquilibrium (marketShare (fun d => 1 * d) (1 / 3) (2 / 3)) p q :=
  no_linear_prices_at_thirds

end TwoStations

section UnevenPennies

open UnevenPennies

-- With a higher prize for heads, no logit equilibrium is a Nash equilibrium.
example {μ : (game 2).mixedExtension.Profile} (h : (game 2).IsLogitEquilibrium (fun _ => 1) μ) :
    ¬(game 2).mixedExtension.IsNashEquilibrium μ := fun hμ =>
  (half_lt_rowWeight one_lt_two (fun _ => one_pos) h).1.ne' (rowWeight_eq_half two_pos hμ)

end UnevenPennies

section UnboundedPotential

open Examples.UnboundedPotential

-- Bounded payoffs and an ordinal potential do not give an approximate equilibrium.
example : game.IsOrdinalPotentialGame ℝ ∧ ¬ ∃ σ, game.IsApproxNashEquilibrium (1 / 2) σ :=
  ⟨⟨_, isOrdinalPotential⟩, fun ⟨σ, hσ⟩ =>
    not_isApproxNashEquilibrium (by linarith [Real.two_le_pi]) σ hσ⟩

end UnboundedPotential

section WeakDominance

-- For strict dominance, the order does not matter in this game, as in any finite game.
example {D E : ∀ i, Set (WeakDominance.game.strategy i)}
    (hD : WeakDominance.game.IsStrictEliminationResult D)
    (hE : WeakDominance.game.IsStrictEliminationResult E) : D = E := by
  have (i : Fin 2) : Finite (WeakDominance.game.strategy i) := inferInstanceAs (Finite (Fin 3))
  have (i : Fin 2) : Nonempty (WeakDominance.game.strategy i) := inferInstanceAs (Nonempty (Fin 3))
  exact hD.unique hE

example : ∃ D E, WeakDominance.game.IsWeakEliminationResult D ∧
    WeakDominance.game.IsWeakEliminationResult E ∧ D ≠ E :=
  WeakDominance.not_unique_weakEliminationResult

end WeakDominance

section WeakInterference

open Examples.ParallelChannels Filter

-- Three users with cross gains one third.
private noncomputable abbrev threeUsers :=
  (game (fun _ : Fin 3 => 1) (interferenceRate
    (fun j i (_ : Fin 5) => if j = i then 1 else 1 / 3) fun _ _ => 1)).toStrategicGame

-- They take turns: the user `t mod 3` changes in step `t`.
example {p : ℕ → threeUsers.Profile}
    (hbr : ∀ t, threeUsers.IsBestResponse (p t) (Fin.ofNat 3 t) (p (t + 1) (Fin.ofNat 3 t)))
    (hstay : ∀ t i, i ≠ Fin.ofNat 3 t → p (t + 1) i = p t i) :
    ∃ σ, threeUsers.IsNashEquilibrium σ ∧
      ∀ i q, Tendsto (fun t => (p t i).val q) atTop (nhds ((σ i).val q)) := by
  have hh (j i : Fin 3) (_ : Fin 5) : (0 : ℝ) ≤ if j = i then 1 else 1 / 3 := by
    split_ifs <;> norm_num
  have hd (i : Fin 3) (_ : Fin 5) : (0 : ℝ) < if i = i then 1 else 1 / 3 := by simp
  obtain ⟨σ, hσ⟩ := exists_isNashEquilibrium_interferenceRate (P := fun _ => 1)
    (s := fun _ _ => 1) hh (fun _ _ => one_pos) fun _ => zero_le_one
  refine ⟨σ, hσ, tendsto_of_isBestResponse hh hd (fun _ _ => one_pos) (fun _ => one_pos)
    (isWeak_of_le (g := 1 / 3) (fun i j q hij => by simp [hij]) (by norm_num)) hσ
    (S := fun t => {Fin.ofNat 3 t}) (fun t i hi => hi ▸ hbr t) (fun t i hi => hstay t i hi)
    fun i => frequently_atTop.2 fun T => ⟨3 * T + i, by omega, ?_⟩⟩
  ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]

end WeakInterference

section WeightedPrisonersDilemma

open Examples.PotentialPrisonersDilemma Examples.WeightedPrisonersDilemma

-- Payoffs scaled by two and three keep an ordinal potential but lose every exact one.
example : (scaledGame (fun i => if i then 3 else 2) (0 : ℤ) (-1) (-4) (-6)).IsOrdinalPotential
      (potential 0 (-1) (-4) (-6)) ∧
    ¬ (scaledGame (fun i => if i then 3 else 2) (0 : ℤ) (-1) (-4) (-6)).IsExactPotentialGame :=
  ⟨(isWeightedPotential _ _ _ _ _).isOrdinalPotential fun i => by cases i <;> decide,
    not_isExactPotentialGame⟩

end WeightedPrisonersDilemma

section MeetingPoint

-- The number of equilibria is even, so the theorem shows again that this game is degenerate.
example : ¬ (Examples.MeetingPoint.game 0).HasFewBestResponses := by
  intro h
  have h₁ := h.odd_ncard_isNashEquilibrium.2
  rw [Examples.MeetingPoint.ncard_eq_two] at h₁
  exact absurd h₁ (by decide)

end MeetingPoint

section LargeGames

-- With a thousand seekers and a thousand avoiders, nobody gains more than `1 / 200`.
example : ∃ σ, (distributionGame (fun _ a => a)
    (SeekersAvoiders.payoff (n := 1000))).IsApproxNashEquilibrium (1 / 200) σ := by
  obtain ⟨σ, h⟩ := SeekersAvoiders.exists_isApproxNashEquilibrium (n := 1000)
  exact ⟨σ, fun i a => (h i a).trans (by norm_num)⟩

-- With one sensitive player, this is not possible for any number of players.
example (n : ℕ) : ¬ ∃ σ : Fin (n + 1) → Bool, ∀ i a,
    SensitivePlayer.one n i a (empiricalLaw σ) ≤
      SensitivePlayer.one n i (σ i) (empiricalLaw σ) + 1 / 2 :=
  SensitivePlayer.not_exists_one n (by norm_num)

end LargeGames

section EightVoters

-- Three voters cannot gain together with another position.
example {S : Set (Fin 8)} (hS : 3 ≤ S.ncard) (a : Fin 4) :
    ∃ i ∈ S, ∃ b ∈ ({0, 2} : Finset (Fin 4)), EightVoters.payoff i a ≤ EightVoters.payoff i b :=
  EightVoters.isEntryEquilibrium.exists_le (fun _ _ h hS => hS.trans (Set.ncard_le_ncard h))
    (by simp) hS a

-- The parties at the two ends are not an equilibrium for two seats.
example : ¬ IsSeatEquilibrium 2 EightVoters.payoff {0, 3} := EightVoters.not_isSeatEquilibrium _

end EightVoters

section LotteryChoices

-- A planner who is indifferent between the two children does not like the coin better.
example {S : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop} (hS : IsLotteryPreference (lotteries (Fin 2)) S) :
    ∃ i, S (LotteryChoices.toy i) LotteryChoices.coin := by
  by_contra! h
  exact LotteryChoices.not_isLotteryPreference_of_coin h hS

end LotteryChoices

section UnknownUrn

-- With equal probabilities, the two bets on one color are equally good.
example {C : Set ℝ} {R : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop} {w l : ℝ} (hw : w ∈ C) (hl : l ∈ C)
    (h : IsSubjectiveUtility C R (fun _ => 1 / 3) id) :
    R (UnknownUrn.bet w l {1}) (UnknownUrn.bet w l {0}) := by
  refine (h.iff_le _ (fun s => ?_) _ fun s => ?_).2 ?_
  · unfold UnknownUrn.bet; split_ifs; exacts [hw, hl]
  · unfold UnknownUrn.bet; split_ifs; exacts [hw, hl]
  · simp [UnknownUrn.bet, Fin.sum_univ_three, add_comm]

end UnknownUrn

section SparePart

-- The equilibrium with reliance damages is worse than the one with expectation damages.
example {x y x' y' : NNReal}
    (h : ((SparePart.part 0).game (SparePart.part 0).value).toStrategicGame.IsNashEquilibrium
      (((SparePart.part 0).game _).profile x y))
    (h' : ((SparePart.part 0).game fun y => y).toStrategicGame.IsNashEquilibrium
      (((SparePart.part 0).game _).profile x' y')) :
    (SparePart.part 0).welfare x' y' < (SparePart.part 0).welfare x y := by
  obtain ⟨rfl, rfl⟩ := SparePart.isNashEquilibrium_expectation_part_iff.1 h
  obtain ⟨rfl, rfl⟩ := SparePart.isNashEquilibrium_reliance_part_iff.1 h'
  rw [(SparePart.welfare_part 0).1, (SparePart.welfare_part 0).2.1]
  norm_num

end SparePart

section SugarInCoffee

-- The indifference is not transitive.
example : ¬ ∀ x y z : ℕ, ¬ SugarInCoffee.Prefers x y → ¬ SugarInCoffee.Prefers y z →
    ¬ SugarInCoffee.Prefers x z := fun h =>
  h 0 60 120 (by simp [SugarInCoffee.Prefers]) (by simp [SugarInCoffee.Prefers])
    (by simp [SugarInCoffee.Prefers])

end SugarInCoffee

section FiveTeams

-- Together, the four comparisons use each team equally often on both sides.
example (i : Fin 5) :
    Finset.card {A ∈ ({{3}, {1, 2}, {0, 4}, {0, 2, 3}} : Finset (Finset (Fin 5))) | i ∈ A} =
      Finset.card {B ∈ ({{0, 2}, {0, 3}, {2, 3}, {1, 4}} : Finset (Finset (Fin 5))) | i ∈ B} := by
  revert i
  decide

-- The fan also compares two single teams.
example : FiveTeams.MoreLikely {1} {2} := by
  unfold FiveTeams.MoreLikely
  decide +kernel

end FiveTeams

section LaptopChoice

-- The buyer does not prefer a laptop to the fair lottery.
example (x : Fin 3) : LaptopChoice.value (Pi.single x 1) (fun _ => 1 / 3) ≤ 0 := by
  have hp : (fun _ => 1 / 3 : Fin 3 → ℝ) ∈ lotteries (Fin 3) :=
    ⟨fun _ => by norm_num, by norm_num⟩
  have h := (LaptopChoice.forall_nonneg_iff hp).2 rfl _ (single_mem_lotteries x)
  rw [LaptopChoice.isComparisonUtility.skew _ hp _ (single_mem_lotteries x)]
  exact neg_nonpos.2 h

end LaptopChoice

section NoisyFactory

-- For a small damage, it is better if the factory has the right to make noise.
example : NoisyFactory.lost (1 / 4) (1 / 8) < NoisyFactory.lost (1 / 4) (5 / 8) := by
  have h := (NoisyFactory.lost_lt_lost_iff (1 / 4)).2 (by norm_num)
  norm_num at h ⊢
  exact h

end NoisyFactory

section CleanAirAct

open GameTheoryLib.Examples.CleanAirAct

-- The agency gets a smaller policy than the two houses would choose.
example {σ : LawPlan} (hσ : lawmakers.IsLegislation 10 σ) {y : ℝ} {τ : ℝ → LawPlan}
    (hτ : lawmakers.IsDelegation y τ) : (τ y).law y (τ y).propose < σ.law 10 σ.propose := by
  rw [legislation.2 σ hσ, delegation.2 y τ hτ]
  norm_num

end CleanAirAct

section RandomNumber

open GameTheoryLib.Examples.RandomNumber

-- An odd number is as likely as an even number.
example : share {n | Even n}ᶜ = 1 / 2 := by
  have h := isAdditiveProbability_share.union {n | Even n} _ disjoint_compl_right
  rw [Set.union_compl_self, isAdditiveProbability_share.univ, share_even] at h
  linarith

end RandomNumber

section NumberPrizes

open GameTheoryLib.Examples GameTheoryLib.Examples.NumberPrizes

-- A book for sure is better than a trip that is only for the number seven.
example : Better (fun _ => .book) (bet .trip {7} .nothing) := by
  rw [Better, actUtility_const RandomNumber.isAdditiveProbability_share,
    actUtility_bet RandomNumber.isAdditiveProbability_share, RandomNumber.share_singleton]
  norm_num [value]

end NumberPrizes

section RandomWait

open GameTheoryLib.Examples

-- Even a wait of a million days is better than the random wait.
example : RandomWait.Better (fun _ => 1000000) fun s => s :=
  RandomWait.fixed_better_than_random _

end RandomWait

section CubicVoters

open GameTheoryLib.Examples

-- The equilibrium position does not have the largest sum of the utilities.
example : ¬ IsMaxOn (fun z => ∑ i, CubicVoters.utility i z) (Set.Icc (-1) 1) 0 := fun h =>
  (h (show (3 / 5 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)).not_gt CubicVoters.sum_utility_lt

end CubicVoters
