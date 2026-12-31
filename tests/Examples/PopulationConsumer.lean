import GameTheoryLib.MeanField
import GameTheoryLib.Population
import GameTheoryLib.Examples.Population
import Mathlib.Tactic.NormNum

open Convexity GameTheoryLib GameTheoryLib.Examples PopulationGame Filter
open scoped Topology

-- Keep sections sorted alphabetically by topic.

section BaseStations

open GameTheoryLib.Examples.BaseStations

-- If all three stations have the same noise, then each one gets a third of the users.
example {x : Convexity.StdSimplex ℝ (Fin 3)}
    (hx : (PopulationGame.loadGame (rate (fun _ => 1) 100 2)).IsNashEquilibrium x) (s : Fin 3) :
    x.weights s = 1 / 3 := by
  simpa using (isNashEquilibrium_iff_formula (fun _ => one_pos) (by norm_num) (by norm_num)
    (fun _ => by simp)).1 hx s

-- Without a toll, two stations with different noise do not get the highest total rate.
example : ∃ y, (PopulationGame.loadGame (rate noise 4 (1 / 2))).welfare (.single 0) <
    (PopulationGame.loadGame (rate noise 4 (1 / 2))).welfare y :=
  ⟨equalSplit, welfare_single_lt (by norm_num) (by norm_num)⟩

end BaseStations

section CancellingRules

-- Both rules rest only at the equilibrium, but a population that uses both rests at another state.
example : CancellingRules.game.HasNashStationarity CancellingRules.first ∧
    CancellingRules.game.HasNashStationarity CancellingRules.second ∧
    ∃ x, ¬ CancellingRules.game.IsNashEquilibrium x ∧
      ∀ a, drift (mixture (fun _ => 1 / 2) ![CancellingRules.first, CancellingRules.second]) x a =
        0 := by
  refine ⟨CancellingRules.hasNashStationarity_first, CancellingRules.hasNashStationarity_second,
    ?_⟩
  by_contra! h
  refine CancellingRules.not_hasNashStationarity_mixture fun x => ⟨fun hx => ?_, fun hx a => ?_⟩
  · by_contra hne
    obtain ⟨a, ha⟩ := h x hne
    exact ha (hx a)
  · simp [drift_mixture, Fin.sum_univ_two, (CancellingRules.hasNashStationarity_first x).2 hx a,
      (CancellingRules.hasNashStationarity_second x).2 hx a]

end CancellingRules

section ChannelChoice

open ChannelChoice

-- Three users share two channels. In each assignment, some user can move without a loss. So no
-- profile attracts all paths that start close to it.
example (μ : Fin 3 → MixedStrategy (Fin 2)) :
    ¬(channelGame (Fin 3) (Fin 2)).IsAsymptoticallyStable μ :=
  not_isAsymptoticallyStable (by simp) μ

-- With as many channels as users, one channel for each user is stable.
example : (channelGame (Fin 3) (Fin 3)).IsAsymptoticallyStable fun i => .single i :=
  isAsymptoticallyStable_iff.2 ⟨id, Function.bijective_id, rfl⟩

end ChannelChoice

section ChannelLearning

-- All users start on the second channel and compare the rates. In the long run, more than 60
-- percent are on the first channel.
example : ∃ x, IsRevisionPath ((loadGame ChannelLearning.rate).comparisonRule 1) x ∧
    x 0 = .single 1 ∧ ∀ᶠ t in atTop, 3 / 5 < (x t).weights 0 := by
  obtain ⟨x, hx, h₀⟩ := ChannelLearning.exists_isRevisionPath le_rfl (.single 1)
  refine ⟨x, hx, h₀, ?_⟩
  have h := ((StdSimplex.continuous_weights_apply ℝ 0).tendsto _).comp
    (ChannelLearning.tendsto_comparisonRule one_pos hx)
  exact h.eventually_const_lt (by norm_num [ChannelLearning.balanced_weights])

-- Users with little noise gain at most one percent of a rate unit if they change the channel.
example : ∃ z : StdSimplex ℝ (Fin 2), z ≠ ChannelLearning.balanced ∧ ∀ a,
    (loadGame ChannelLearning.rate).payoff z a ≤
      (loadGame ChannelLearning.rate).groupPayoff z z + 1 / 100 := by
  obtain ⟨z, hz, h, -⟩ := ChannelLearning.exists_tendsto_logitRule
    (show (0 : ℝ) < 1 / 100 by norm_num)
  have := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))
  exact ⟨z, hz, fun a => (h a).trans (by linarith)⟩

end ChannelLearning

section CrowdedBar

-- The payoffs are not continuous. Otherwise there would be a Nash equilibrium.
example : ¬ ∀ a, Continuous fun x => CrowdedBar.game.payoff x a := fun h =>
  let ⟨x, hx⟩ := CrowdedBar.game.exists_isNashEquilibrium h
  CrowdedBar.not_isNashEquilibrium x hx

-- A mean field game without continuous payoffs need not have an equilibrium either.
example (π : MeanFieldGame.Policy 0 Unit Bool) :
    ¬ CrowdedBar.game.toMeanFieldGame.IsEquilibrium π := by
  rw [isEquilibrium_toMeanFieldGame_iff]
  exact CrowdedBar.not_isNashEquilibrium _

end CrowdedBar

section CrowdedChannels

open CrowdedChannels

-- Three channels with the total rates `1`, `2` and `3` have room for five users who need the rate
-- `1`. All of them have enough in the end, for each start.
example {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j) (hsum : ∑ j, x j = 5) : ∃ y : Fin 3 → ℝ,
    Filter.Tendsto (fun t => (CrowdedPlaces.step (leaving (fun j y => ![1, 2, 3] j / y) 1 5))^[t] x)
      Filter.atTop (nhds y) ∧ (∀ j, 0 ≤ y j ∧ y j ≤ ![1, 2, 3] j / 1) ∧ ∑ j, y j = 5 :=
  exists_tendsto (by intro j; fin_cases j <;> norm_num) one_pos (by norm_num)
    (by intro j; fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_three]) hx hsum

end CrowdedChannels

section HawkDove

-- One dove for every four hawks is the only Nash equilibrium of the first game.
example {x : StdSimplex ℝ (Fin 2)} (hx : (matching HawkDove.descendants).IsNashEquilibrium x) :
    x = HawkDove.balance :=
  HawkDove.isGloballyEvolutionarilyStable_balance.eq_of_isNashEquilibrium hx

end HawkDove

section HawksWithRoles

open AsymmetricConflict

-- With roles, it is not stable that owners and intruders both mix hawk and dove.
example : ¬ (HawksWithRoles.ownership 1 2).IsEvolutionarilyStable
    (fun | .inl _ => HawksWithRoles.balance 1 2 one_pos one_lt_two
         | .inr _ => HawksWithRoles.balance 1 2 one_pos one_lt_two) := by
  have hne (a : Fin 2) : HawksWithRoles.balance 1 2 one_pos one_lt_two ≠ .single a := fun h => by
    have h₁ := congrArg (fun x : StdSimplex ℝ (Fin 2) => x.weights 1) h
    fin_cases a <;> norm_num [HawksWithRoles.balance, StdSimplex.duple] at h₁
  intro h
  rcases (HawksWithRoles.isEvolutionarilyStable_ownership_iff one_pos one_lt_two).1 h with h | h
  · exact hne 1 (congrFun h (.inl ()))
  · exact hne 0 (congrFun h (.inl ()))

-- Two players want to do the same. If both actions are in use, then the state does not
-- resist all mutants, because the move from one action to the other earns a positive payoff
-- against itself.
example {x : StdSimplex ℝ (Fin 2)} (hx : ∀ a, x.weights a ≠ 0) :
    ¬ (matching (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ)).ResistsMutants x := by
  intro h
  have h₁ := h.sum_mul_lt_zero (z := ![1, -1]) (fun a ha => absurd ha (hx a)) (by simp)
    fun h => by simpa using congrFun h 0
  norm_num [Fin.sum_univ_two] at h₁

-- A game with two actions has only finitely many states that resist all mutants.
example (u : Fin 2 → Fin 2 → ℝ) : {x | (matching u).ResistsMutants x}.Finite :=
  finite_setOf_resistsMutants u

end HawksWithRoles

section HelpInACircle

-- With five types, no state is stable. But no type dies out, and all types are equally frequent on
-- average.
example : (∀ p, ¬ (matching (HelpInACircle.payoffs 5)).IsEvolutionarilyStable p) ∧
    ∀ x, (matching (HelpInACircle.payoffs 5)).IsReplicatorSolution x →
      (∀ a, 0 < (x 0).weights a) → ∀ a,
        Tendsto (fun T => T⁻¹ * ∫ t in 0..T, (x t).weights a) atTop (𝓝 (1 / 5)) :=
  ⟨HelpInACircle.not_isEvolutionarilyStable (by norm_num), fun _ hx h₀ a => by
    simpa using HelpInACircle.tendsto_timeAverage hx h₀ a⟩

end HelpInACircle

section IrregularState

-- After a change of one payoff by 1/100, the stable state is gone.
example : ¬∃ x, (matching (IrregularState.payoff (1 / 100))).ResistsMutants x := fun ⟨x, hx⟩ =>
  IrregularState.not_resistsMutants (by norm_num) x hx

end IrregularState

section ManyBaseStations

open GameTheoryLib.Examples.BaseStations

-- There is no universal bound of 1.99 for the best total rate, relative to an equilibrium.
example : ¬∀ (N : ℕ) (σ : Option (Fin N) → ℝ) (K P : ℝ) (x y : StdSimplex ℝ (Option (Fin N))),
    (∀ s, 0 < σ s) → 0 < K → 0 < P → (loadGame (rate σ K P)).IsNashEquilibrium x →
      (loadGame (rate σ K P)).welfare y ≤ 1.99 * (loadGame (rate σ K P)).welfare x := fun h => by
  obtain ⟨N, σ, K, P, x, y, hσ, hK, hP, hx, hlt⟩ := exists_welfare_lt (ρ := 1.99) (by norm_num)
  exact (h N σ K P x y hσ hK hP hx).not_gt hlt

end ManyBaseStations

section MovingTarget

-- For `a = -1` and `b = 1`, mutants cannot enter, and small mutations lead to zero.
example : (MovingTarget.game (-1) 1).HasUniformInvasionBarrier 0 ∧
    (MovingTarget.game (-1) 1).IsContinuouslyStable 0 :=
  ⟨MovingTarget.hasUniformInvasionBarrier (by norm_num),
    MovingTarget.isContinuouslyStable_iff.2 (by norm_num)⟩

end MovingTarget

section NoCommonBarrier

-- The payoffs are not those of random matching. There, both notions of stability agree.
example (u : Fin 3 → Fin 3 → ℝ) : NoCommonBarrier.game ≠ matching u := by
  intro h
  refine NoCommonBarrier.not_isEvolutionarilyStable_state ?_
  have h₁ := NoCommonBarrier.resistsMutants_state
  rw [h] at h₁ ⊢
  exact isEvolutionarilyStable_matching_iff.mpr h₁

end NoCommonBarrier

section NoisyThrows

-- In the standard game, the uniform state is the only equilibrium with an entropy reward.
example {x : StdSimplex ℝ (Fin 3)}
    (h : (matching (RockPaperScissors.payoffs 1 1)).IsLogitEquilibrium 1 x) :
    x = RockPaperScissors.center :=
  (NoisyThrows.isLogitEquilibrium_iff_eq_center le_rfl one_pos).mp h

end NoisyThrows

section OwnStations

open OwnStations

-- From each of three places, the own station has twice the gain of the others. At the start, the
-- users divide equally. There is a path from there, and all users learn to use their own station.
example : ∃ y, (game (fun _ : Fin 3 => 1) 30 2 5 (fun θ s => if s = θ then 2 else 1)
    .barycenter).IsReplicatorPath y ∧ (∀ θ, y 0 θ = .barycenter) ∧
      Tendsto y atTop (𝓝 fun θ => .single θ) := by
  obtain ⟨y, hy, hy₀⟩ := exists_isReplicatorPath (Θ := Fin 3) (B := Fin 3) (σ := fun _ => 1)
    (K := 30) (P := 2) (α := 5) (g := fun θ s => if s = θ then 2 else 1) (w := .barycenter)
    (fun _ => one_pos) (by norm_num) two_pos fun _ => .barycenter
  refine ⟨y, hy, congrFun hy₀, tendsto_own one_pos (by norm_num) two_pos (by norm_num)
    (fun θ s => by split_ifs <;> norm_num) (fun θ s hs => by simp [hs])
    (fun θ ψ => by simp [StdSimplex.weights_barycenter_apply]) hy fun θ => ?_⟩
  rw [hy₀]
  simp [StdSimplex.weights_barycenter_apply]

-- Now all users start at the first station. If they imitate, then they can stay there. If they compare
-- the stations, then they learn to use their own station.
example : let G := game (fun _ : Fin 3 => 1) 30 2 5 (fun θ s => if s = θ then 2 else 1) .barycenter
    (∃ y, G.IsReplicatorPath y ∧ ∀ t, y t = fun _ => .single 0) ∧
      ∃ y, ClassGame.IsRevisionPath (ClassGame.perClass (fun _ H => H.comparisonRule 1) G) y ∧
        y 0 = (fun _ => .single 0) ∧ Tendsto y atTop (𝓝 fun θ => .single θ) := by
  intro G
  obtain ⟨⟨y, hy, hy₀⟩, h⟩ := exists_forall_tendsto_own (σ₀ := 1) (K := 30) (P := 2) (α := 5)
    (g := fun θ s : Fin 3 => if s = θ then 2 else 1) (w := .barycenter) (γ := fun _ => 1)
    one_pos (by norm_num) two_pos (by norm_num) (fun θ s => by split_ifs <;> norm_num)
    (fun θ s hs => by simp [hs]) (fun θ ψ => by simp [StdSimplex.weights_barycenter_apply])
    (fun _ => le_rfl) fun _ => .single 0
  exact ⟨exists_isReplicatorPath_stay fun _ => 0, y, hy, hy₀, h y hy⟩

end OwnStations

section PowerCapture

open PowerCapture

-- Two mobiles with the levels zero, low and high. A low level costs a quarter, and a high level costs
-- a half. Then a mobile waits with the probability one quarter.
example {x : StdSimplex ℝ (Fin 3)} (h : (PowerCapture.game (Fin 2)
    ![0, 1 / 4, 1 / 2]).mixedExtension.IsNashEquilibrium (fun _ => x)) :
    x.weights 0 = 1 / 4 ∧ x.weights 1 = 1 / 4 ∧ x.weights 2 = 1 / 2 := by
  have hc : StrictMono (![0, 1 / 4, 1 / 2] : Fin 3 → ℝ) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> norm_num
  have h₀ := isNashEquilibrium_mixedExtension_iff.1 h
  rw [Fintype.card_fin, show 2 - 1 = 1 from rfl] at h₀
  have h₁ := (isNashEquilibrium_iff one_ne_zero hc (by simp) (by
    rw [show (Fin.last 2) = 2 from rfl]
    norm_num)).1 h₀
  have h₂ := StdSimplex.total_of_fintype x
  rw [Fin.sum_univ_three] at h₂
  have e₁ : x.weights 0 = 1 / 4 := by
    have := h₁ 1
    rwa [pow_one, below, show Finset.Iio (1 : Fin 3) = {0} from rfl, Finset.sum_singleton] at this
  have e₂ : x.weights 0 + x.weights 1 = 1 / 2 := by
    have := h₁ 2
    rwa [pow_one, below, show Finset.Iio (2 : Fin 3) = {0, 1} from rfl,
      Finset.sum_pair (by decide)] at this
  exact ⟨e₁, by linarith, by linarith⟩

-- With one level above zero and no costs, all mobiles transmit, so this is not an interior state.
example {x : StdSimplex ℝ (Fin 2)} (h : (population 1 0).IsNashEquilibrium x) :
    x.weights 0 = 0 := by
  simp [(isNashEquilibrium_zero_iff_eq_single one_ne_zero).1 h]

-- Four mobiles learn the equilibrium with the replicator dynamics, for all costs.
example (c : Fin 3 → ℝ) : ∃ p, ∀ x, (population 3 c).IsReplicatorSolution x →
    (∀ a, 0 < (x 0).weights a) → Tendsto x atTop (𝓝 p) := by
  obtain ⟨p, _, _, h⟩ := exists_forall_tendsto (k := 3) (by norm_num) c
  exact ⟨p, h⟩

end PowerCapture

section PowerClasses

open PowerClasses

-- The users of the first class are at one of two equal stations, and the others are at the other
-- station. This is an equilibrium for all powers of the single users.
example {P : Bool → ℝ} (hP : ∀ θ, 0 < P θ) : (ClassGame.loadGame .barycenter
    (rate (fun _ : Bool => 1) P 3)).IsNashEquilibrium fun θ => .single θ := by
  rw [isNashEquilibrium_equal_iff one_pos three_pos hP]
  simp

end PowerClasses

section RockPaperScissors

-- If a win is worth as much as a loss costs, then the equilibrium is not globally evolutionarily
-- stable.
example : ¬ (matching (RockPaperScissors.payoffs 1 1)).IsGloballyEvolutionarilyStable
    RockPaperScissors.center := by
  intro h
  have h₁ := h (.single 0) fun h => by
    have := congrArg (fun x => x.weights 1) h
    norm_num [RockPaperScissors.center, Convexity.StdSimplex.weights_barycenter_apply] at this
  rw [← sub_pos, RockPaperScissors.groupPayoff_center_sub] at h₁
  norm_num at h₁

-- The averages over time converge to the equilibrium, but the shares do not.
example {x : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : (matching (RockPaperScissors.payoffs 1 1)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) (h₁ : x 0 ≠ RockPaperScissors.center) :
    (∀ a, Tendsto (fun T => T⁻¹ * ∫ t in 0..T, (x t).weights a) atTop (𝓝 (1 / 3))) ∧
      ¬ Tendsto x atTop (𝓝 RockPaperScissors.center) :=
  ⟨RockPaperScissors.tendsto_timeAverage one_pos hx h₀,
    RockPaperScissors.not_tendsto_center le_rfl hx h₁⟩

-- A win is worth as much as a loss costs. From the same start, comparing payoffs leads to the
-- equilibrium, but imitation does not.
example {x y : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : IsRevisionPath ((matching (RockPaperScissors.payoffs 1 1)).comparisonRule 1) x)
    (hy : IsRevisionPath (matching (RockPaperScissors.payoffs 1 1)).imitationRule y)
    (h₀ : y 0 = x 0) (h₁ : x 0 ≠ RockPaperScissors.center) :
    Tendsto x atTop (𝓝 RockPaperScissors.center) ∧
      ¬ Tendsto y atTop (𝓝 RockPaperScissors.center) :=
  ⟨RockPaperScissors.tendsto_comparisonRule one_pos le_rfl hx,
    RockPaperScissors.not_tendsto_center le_rfl (isRevisionPath_imitationRule_iff.1 hy)
      (h₀ ▸ h₁)⟩

-- Even with a lot of noise, the logit rule leads to the equilibrium.
example {x : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : IsRevisionPath ((matching (RockPaperScissors.payoffs 1 1)).logitRule 100) x) :
    Tendsto x atTop (𝓝 RockPaperScissors.center) :=
  RockPaperScissors.tendsto_logitRule le_rfl (by norm_num) hx

end RockPaperScissors

section RootPayoffs

-- The state does not have an invasion barrier either.
example : ¬ RootPayoffs.game.HasInvasionBarrier RootPayoffs.state := fun h =>
  RootPayoffs.not_isEvolutionarilyStable_state (isEvolutionarilyStable_iff_hasInvasionBarrier.mpr h)

-- So its payoffs are not Lipschitz.
example (K : ℝ) : ¬ RootPayoffs.game.IsLipschitz K := fun h =>
  RootPayoffs.not_isEvolutionarilyStable_state (h.isEvolutionarilyStable
    RootPayoffs.isNashEquilibrium_state (eventually_nhdsWithin_of_forall fun _ hy heq =>
      RootPayoffs.groupPayoff_lt_of_eq hy heq))

end RootPayoffs

section SeedDispersal

-- If half of the seeds in the wind survive, then two thirds of all seeds should fly away.
example : ∃ ε₀ > 0, ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ 2 / 3 → ∀ ε ∈ Set.Ioo 0 ε₀,
    (SeedDispersal.game (1 / 2)).payoff q (2 / 3) q ε <
      (SeedDispersal.game (1 / 2)).payoff (2 / 3) (2 / 3) q ε := by
  have h := SeedDispersal.hasUniformInvasionBarrier (s := 1 / 2) (by norm_num) (by norm_num)
  rwa [show SeedDispersal.fraction (1 / 2) = 2 / 3 by norm_num [SeedDispersal.fraction]] at h

end SeedDispersal

section ShareMatters

-- A strict equilibrium is evolutionarily stable, but it can lack a uniform invasion barrier.
example : ∃ (G : FieldGame ℝ) (p : ℝ),
    G.IsEvolutionarilyStable p ∧ ¬ G.HasUniformInvasionBarrier p :=
  ⟨_, _, ShareMatters.isStrictEquilibrium_zero.isEvolutionarilyStable,
    ShareMatters.not_hasUniformInvasionBarrier⟩

end ShareMatters

section StableWithoutBarrier

-- A state can attract all paths that use all actions without being evolutionarily stable.
example : ∃ (u : Fin 3 → Fin 3 → ℝ) (p : StdSimplex ℝ (Fin 3)),
    (∀ x, (matching u).IsReplicatorSolution x → (∀ a, 0 < (x 0).weights a) →
      Tendsto x atTop (𝓝 p)) ∧ ¬ (matching u).IsEvolutionarilyStable p :=
  ⟨_, _, fun _ hx h₀ => StableWithoutBarrier.tendsto_state hx h₀, fun h =>
    StableWithoutBarrier.not_resistsMutants (isEvolutionarilyStable_matching_iff.1 h)⟩

end StableWithoutBarrier

section TwoRounds

-- The action `1` is not dominated in the whole game, but its share still converges to zero.
example {x : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : (matching TwoRounds.payoffs).IsReplicatorSolution x) (h₀ : ∀ a, 0 < (x 0).weights a) :
    Filter.Tendsto (fun t => (x t).weights 1) Filter.atTop (nhds 0) :=
  hx.tendsto_weights_zero_of_isEliminated (continuous_payoff_matching _) h₀
    TwoRounds.isEliminated_compl 1 (by simp)

end TwoRounds

section NoCommonBarrier

-- Evolutionary stability is weaker than a uniform invasion barrier.
example : ∃ G : FieldGame (ℝ × ℝ), ∃ p, G.IsEvolutionarilyStable p ∧
    ¬ G.HasUniformInvasionBarrier p :=
  ⟨_, _, NoCommonBarrier.isEvolutionarilyStable_field,
    NoCommonBarrier.not_hasUniformInvasionBarrier⟩

end NoCommonBarrier

section DriftAway

-- Evolutionary stability does not imply that the share of a new gene always falls at the start.
example : (matching DriftAway.model.fitness).ResistsMutants DriftAway.half ∧
    ¬ ∀ᶠ x in nhds DriftAway.start,
      GeneModel.alleleShare (DriftAway.model.next x) 2 ≤ GeneModel.alleleShare x 2 :=
  ⟨DriftAway.resistsMutants_half, fun h => DriftAway.frequently_alleleShare_lt
    (h.mono fun _ h => h.not_gt)⟩

end DriftAway
