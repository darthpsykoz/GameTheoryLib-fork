import GameTheoryLib.Repeated
import GameTheoryLib.Examples.Repeated
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section BigMatch

open GameTheoryLib.Examples GameTheoryLib.ZeroSumStochasticGame

-- No stationary strategy of the maximizer secures more than `-1/2`, but the value is zero.
example (q : SignType → GameTheoryLib.MixedStrategy Bool) :
    BigMatch.game.limitValue 0 = 0 ∧ ∃ σ n,
      BigMatch.game.averageCost 0 σ (stationary q) n ≤ -1 / 2 := by
  obtain ⟨σ, N, h⟩ := BigMatch.stationary_fails q (ε := 1 / 2) (by norm_num)
  exact ⟨by simp [← BigMatch.isUniformValue.eq_limitValue], σ, N, (h N le_rfl).trans (by norm_num)⟩

end BigMatch

section ChainStore

open GameTheoryLib.Examples.ChainStore

-- A store is strong with the probability `1 / 10`, and a fight hurts half as much as an easy entry
-- helps. Nobody enters in the first 97 of 100 periods.
example {x : ℝ} {k : ℕ} (hk : k < 97) :
    enter (1 / 2) (1 / 10) x 100 (List.replicate k .out) = 0 := by
  refine enter_eq_zero (n := 99 - k) (by omega) ?_
  calc (1 / 2 : ℝ) ^ (99 - k + 1) ≤ (1 / 2) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < 1 / 10 := by norm_num

end ChainStore

section CirclingPennies

open Filter GameTheoryLib.Examples.CirclingPennies

-- From each start that uses both sides and is not the center, there is a path without a limit.
example (x : game.mixedExtension.Profile) (h₀ : ∀ i c, 0 < (x i).weights c) (hx : x ≠ center) :
    ∃ y, game.IsReplicatorPath y ∧ y 0 = x ∧ ∀ z, ¬Tendsto y atTop (nhds z) := by
  obtain ⟨y, hy, rfl⟩ := StrategicGame.exists_isReplicatorPath x
  exact ⟨y, hy, rfl, not_tendsto hy h₀ hx⟩

-- In the long run, both players use each side half of the time on average.
example {y : ℝ → game.mixedExtension.Profile} (hy : game.IsReplicatorPath y)
    (h₀ : ∀ i c, 0 < (y 0 i).weights c) (i : Fin 2) (c : game.strategy i) :
    Tendsto (fun T => (StrategicGame.averageStrategy y T i).weights c) atTop (nhds (1 / 2)) := by
  rw [← center_weights i c]
  exact ((Convexity.StdSimplex.continuous_weights_apply ℝ c).tendsto _).comp
    (((continuous_apply i).tendsto _).comp (tendsto_averageStrategy hy h₀))

-- Fictitious play in continuous time has a path from each start, and it always ends at the center.
example (p : game.mixedExtension.Profile) :
    ∃ x, game.toClassGame.IsFictitiousPlayPath x ∧ x 1 = p ∧ Tendsto x atTop (nhds center) := by
  have (i : Fin 2) : Finite (game.strategy i) := Finite.of_fintype _
  obtain ⟨x, hx, hx₁⟩ := StrategicGame.exists_isFictitiousPlayPath_toClassGame p
  exact ⟨x, hx, hx₁, tendsto_fictitiousPlay hx⟩

-- The players can also make mistakes, with different levels of noise.
example {y : ℝ → game.mixedExtension.Profile} (hy : game.toClassGame.IsLogitPath ![1, 1 / 2] y) :
    Tendsto y atTop (nhds center) :=
  tendsto_logit (fun i => by fin_cases i <;> norm_num) hy

-- The target projection dynamics do not find the center from each start.
example : ∃ y, game.toClassGame.IsTargetPath (fun _ => 1) y ∧ ¬Tendsto y atTop (nhds center) := by
  obtain ⟨y, hy, h⟩ := exists_isTargetPath_forall_not_tendsto one_pos
  exact ⟨y, hy, h center⟩

end CirclingPennies

section CoordinationPlay

open GameTheoryLib.Examples GameTheoryLib.StochasticGame

-- In a game played once, the potential is not affine: the constant zero is too small.
example (μ : Convexity.StdSimplex ℝ Unit) : ¬ ∀ π π',
    ∑ i, (CoordinationPlay.game ⟨0, by simp⟩).linearGain μ π i (π' i) - 0 / 2 * sqDist π' π ≤
      (μ.iConvexComb fun s => (CoordinationPlay.game ⟨0, by simp⟩).value π' s false) -
        μ.iConvexComb fun s => (CoordinationPlay.game ⟨0, by simp⟩).value π s false := fun h => by
  have := CoordinationPlay.one_div_le_of_lower_bound _ h
  norm_num at this

-- Gradient play can stay at a Nash policy that is worse than another policy for both players.
example (b : Set.Ico (0 : ℝ) 1) (μ : Convexity.StdSimplex ℝ Unit) (t : ℕ) :
    (CoordinationPlay.game b).gradientPlay μ 1 CoordinationPlay.uniform t =
      CoordinationPlay.uniform ∧ ∃ π, ∀ s i, (CoordinationPlay.game b).value
        CoordinationPlay.uniform s i < (CoordinationPlay.game b).value π s i :=
  ⟨CoordinationPlay.gradientPlay_uniform b μ one_pos t, _,
    CoordinationPlay.value_uniform_lt b true⟩

end CoordinationPlay

section CournotCollusion

open CournotCollusion

example {N : Type*} [Fintype N] [DecidableEq N] {capacity : N → ℝ} {a b c δ : ℝ}
    (hn : 2 ≤ Fintype.card N) (hb : 0 < b) (hca : c < a)
    (hc : ∀ i, bestOutput a b c (Fintype.card N) ≤ capacity i) (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (repeated a b c capacity h₀ h₁).IsSubgamePerfect (collusion h₀ h₁ hn hb hca hc) ↔
      (Fintype.card N + 1 : ℝ) ^ 2 / ((Fintype.card N + 1 : ℝ) ^ 2 + 4 * Fintype.card N) ≤ δ :=
  collusion_iff hn hb hca hc h₀ h₁

-- With demand intercept eight and unit slope, capacity three just fits a best deviation.
example :
    let h₀ : (0 : ℝ) ≤ 9 / 17 := by norm_num
    let h₁ : (9 : ℝ) / 17 < 1 := by norm_num
    let cap : Fin 2 → ℝ := fun _ => 3
    let hc : ∀ i, bestOutput 8 1 0 (Fintype.card (Fin 2)) ≤ cap i := by
      intro i
      norm_num [bestOutput, cap]
    (repeated 8 1 0 cap h₀ h₁).IsSubgamePerfect
      (collusion h₀ h₁ (by decide) one_pos (by norm_num) hc) := by
  intro h₀ h₁ cap hc
  exact (duopoly_iff h₀ h₁ one_pos (by norm_num) hc).mpr le_rfl

end CournotCollusion

section CournotLearning

open Filter Set Topology

-- Identical firms with quadratic costs learn the equilibrium quantities.
example {N : Type*} [Fintype N] [DecidableEq N]
    {σ : (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2) fun _ => 1).toStrategicGame.Profile}
    (hσ : (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).toStrategicGame.IsNashEquilibrium σ)
    {Q : EuclideanSpace ℝ N → EuclideanSpace ℝ N} {γ : ℕ → ℝ} {Y : ℕ → EuclideanSpace ℝ N}
    (hY : IsDualAveraging ((Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).weightedGradient fun _ => 1) Q γ Y)
    (hQ : IsMirrorMap (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2) fun _ => 1).feasible
      (fun x => ‖x‖ ^ 2 / 2) Q)
    (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Q (Y n)) atTop (𝓝 ((Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).profileEquiv σ)) :=
  Examples.Cournot.tendsto_dualAveraging one_pos
    (fun _ => (convexOn_pow 2).subset Icc_subset_Ici_self (convex_Icc 0 1))
    (fun _ => contDiff_id.pow 2) (fun _ => zero_le_one) hσ hY hQ
    (strongConvexOn_half_sq_norm fun _ hx _ hy _ _ ha hb hab i =>
      convex_Icc 0 1 (hx i) (hy i) ha hb hab) one_pos hγ hdiv hsq

end CournotLearning

section DiscProjection

open Filter Metric Topology

-- For projections to the unit disc, the played points can converge while the coupling does not.
example {Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQ : IsMirrorMap (closedBall 0 1) (fun x => ‖x‖ ^ 2 / 2) Q) :
    ∃ y : ℕ → EuclideanSpace ℝ (Fin 2), Tendsto (fun n => Q (y n)) atTop (𝓝 DiscProjection.limit) ∧
      ¬ Tendsto (fun n => fenchelCoupling (fun x => ‖x‖ ^ 2 / 2) Q DiscProjection.limit (y n))
        atTop (𝓝 0) := by
  obtain ⟨y, hy, h⟩ := DiscProjection.exists_tendsto_one_le_fenchelCoupling hQ
  exact ⟨y, hy, fun h₀ => absurd (ge_of_tendsto' h₀ h) (by norm_num)⟩

end DiscProjection

section FictitiousPlay

open Filter Topology

example : ¬ ∃ t, Examples.FictitiousPlay.play t false = Examples.FictitiousPlay.play t true := by
  rintro ⟨t, h⟩
  have := Examples.FictitiousPlay.payoff_play t false
  simp [h] at this

-- The coordination game's beliefs are eventually an approximate equilibrium.
example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, Examples.Coordination.game.mixedExtension.IsApproxNashEquilibrium ε
      (Examples.Coordination.game.beliefs Examples.FictitiousPlay.play t) :=
  Examples.Coordination.isExactPotential.eventually_isApproxNashEquilibrium
    Examples.FictitiousPlay.isFictitiousPlay hε

-- Two fictitious plays with the same first two rounds can have different limits.
example : (∀ t < 2, Examples.FictitiousPlay.settle t = Examples.FictitiousPlay.play t) ∧
    Tendsto (fun t => (Examples.Coordination.game.beliefs
      Examples.FictitiousPlay.settle t true).weights true) atTop (𝓝 1) ∧
    Tendsto (fun t => (Examples.Coordination.game.beliefs
      Examples.FictitiousPlay.play t true).weights true) atTop (𝓝 (1 / 2)) := by
  refine ⟨fun t ht => funext fun i => ?_, Examples.FictitiousPlay.tendsto_beliefs_settle true,
    Examples.FictitiousPlay.tendsto_beliefs true true⟩
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals simp [Examples.FictitiousPlay.settle, Examples.FictitiousPlay.play]

end FictitiousPlay

section FictitiousPlayStep

-- The bound (1.6) of Monderer & Shapley (1996) does not hold for all fictitious plays.
example : ¬ ∀ s, Examples.FictitiousPlayStep.game.IsFictitiousPlay s →
    1 / 2 * ∑ j, (Examples.FictitiousPlayStep.game.expectedPayoff
        (StrategicGame.deviate (Examples.FictitiousPlayStep.game.beliefs s 0) j (.single (s 1 j))) j -
      Examples.FictitiousPlayStep.game.expectedPayoff
        (Examples.FictitiousPlayStep.game.beliefs s 0) j) - (1 / 2) ^ 2 ≤
      Examples.FictitiousPlayStep.game.expectedPayoff
          (Examples.FictitiousPlayStep.game.beliefs s 1) 0 -
        Examples.FictitiousPlayStep.game.expectedPayoff
          (Examples.FictitiousPlayStep.game.beliefs s 0) 0 := by
  obtain ⟨s, hs, h⟩ := Examples.FictitiousPlayStep.exists_isFictitiousPlay_rise_lt
  exact fun H => (H s hs).not_gt (h 0)

-- If two of three players mix equally and one never chooses `true`, the common payoff is zero.
example {μ : Examples.FictitiousPlayStep.game.mixedExtension.Profile} (h₀ : (μ 0).weights true = 0)
    (h₁ : (μ 1).weights true = 1 / 2) (h₂ : (μ 2).weights true = 1 / 2) :
    Examples.FictitiousPlayStep.game.expectedPayoff μ 0 = 0 := by
  rw [Examples.FictitiousPlayStep.expectedPayoff_eq, h₀, h₁, h₂]
  norm_num

end FictitiousPlayStep

section FictitiousPlayTransform

-- A single strictly increasing utility map turns a 2×2 game without FPPS into one with FPPS.
example : StrictMono Examples.FictitiousPlayTransform.transform ∧
    Examples.FictitiousPlayTransform.transformed.toStrategicGame.HasFPPS ∧
    ¬ Examples.FictitiousPlayTransform.game.toStrategicGame.HasFPPS :=
  ⟨Examples.FictitiousPlayTransform.strictMono_transform,
    Examples.FictitiousPlayTransform.hasFPPS_transformed,
    Examples.FictitiousPlayTransform.not_hasFPPS_game⟩

end FictitiousPlayTransform

section FixedHorizon

open StrategicGame PotentialPrisonersDilemma

-- The only equilibrium payoff of the repeated prisoners' dilemma is the payoff of defection.
example {T : ℕ} (hT : T ≠ 0) {σ : ((game (4 : ℝ) 3 1 0).finitelyRepeated T).Profile}
    (hσ : ((game (4 : ℝ) 3 1 0).finitelyRepeated T).IsNashEquilibrium σ) (i : Bool) :
    ((game (4 : ℝ) 3 1 0).finitelyRepeated T).payoff σ i = 1 := by
  have h (t : ℕ) (ht : t ∈ Finset.range T) :
      (game (4 : ℝ) 3 1 0).payoff ((game (4 : ℝ) 3 1 0).play σ t) i = 1 := by
    rw [FixedHorizon.prisonersDilemma_play (by norm_num) (by norm_num) (by norm_num) hσ
      (Finset.mem_range.1 ht)]
    cases i <;> simp [game, pairPayoff]
  rw [FinitelyRepeated.payoff_eq, Finset.sum_congr rfl h]
  simp [hT]

-- In the game of chicken, some equilibrium pays both players more than `5`.
example : ∃ T σ, (FixedHorizon.chicken.finitelyRepeated T).IsNashEquilibrium σ ∧
    ∀ i, 5 < (FixedHorizon.chicken.finitelyRepeated T).payoff σ i := by
  obtain ⟨T, hT⟩ := (FixedHorizon.chicken_cooperation one_pos).2
  obtain ⟨σ, hσ, h⟩ := hT T le_rfl
  exact ⟨T, σ, hσ, fun i => by linarith [(abs_lt.1 (h i)).1]⟩

end FixedHorizon

section ForwardOrJam

open ForwardOrJam

-- Some equilibrium for a known number of rounds is not subgame perfect.
example : ∃ T σ, (ForwardOrJam.game.finitelyRepeated T).IsNashEquilibrium σ ∧
    ¬ ForwardOrJam.game.IsSubgamePerfectFor T σ := by
  obtain ⟨T, hT⟩ := exists_forward one_pos
  obtain ⟨σ, hσ, h⟩ := hT T le_rfl
  refine ⟨T, σ, hσ, fun hs => ?_⟩
  have hplay (t : ℕ) (ht : t ∈ Finset.range T) :
      ForwardOrJam.game.payoff (ForwardOrJam.game.play σ t) true = 1 := by
    have : ForwardOrJam.game.play σ t = fun _ => Action.drop := by
      rw [FinitelyRepeated.play_eq]
      exact funext fun i => drops_after_each_history hs (Finset.mem_range.1 ht) _ i
    rw [this]
    norm_num [ForwardOrJam.game, own, fromOther]
  have h₁ := (abs_lt.1 (h true)).1
  rw [FinitelyRepeated.payoff_eq, Finset.sum_congr rfl hplay] at h₁
  have h₂ : (∑ _t ∈ Finset.range T, (1 : ℝ)) / T ≤ 1 := by
    simpa using div_self_le_one (T : ℝ)
  linarith

end ForwardOrJam

section HiddenState

-- Two equally likely states: the value is one quarter of the cost, or zero if the cost is a gain.
example : (HiddenState.game 1).IsUniformValue
    (.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)) (1 / 4) := by
  convert HiddenState.isUniformValue_of_nonneg 1 _ zero_le_one using 1
  simp [Convexity.StdSimplex.duple]
  norm_num

example (p : Convexity.StdSimplex ℝ (Fin 2)) : (HiddenState.game (-1)).IsUniformValue p 0 :=
  HiddenState.isUniformValue_zero _ p (by norm_num)

-- If the first state has probability `1 / 4`, the target of the textbook is not approachable.
example (p : Convexity.StdSimplex ℝ (Fin 2)) (hp : p.weights 0 = 1 / 4) :
    ¬ (HiddenState.game 1).costVector.IsApproachable
      (convexHull ℝ {!₂[0, 0], !₂[p.weights 1 / 2, 0], !₂[0, p.weights 0 / 2],
        !₂[p.weights 1 / 2, p.weights 0 / 2]}) := by
  have h₀ := p.weights_nonneg 0
  have h₁ := p.weights_nonneg 1
  refine HiddenState.not_isApproachable_of_subset_below p (by rw [hp]; norm_num) ?_
    (convexHull_nonempty_iff.mpr ⟨_, Set.mem_insert _ _⟩)
    ((Set.toFinite _).isCompact_convexHull ℝ).isClosed (convex_convexHull ℝ _)
  refine convexHull_min ?_ fun x hx y hy a b ha hb hab s => ?_
  · rintro x (rfl | rfl | rfl | rfl) s <;> fin_cases s <;> simp <;> linarith
  · calc a * x s + b * y s ≤ a * _ + b * _ :=
          add_le_add (mul_le_mul_of_nonneg_left (hx s) ha) (mul_le_mul_of_nonneg_left (hy s) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

end HiddenState

section HonestShop

open Convexity GameTheoryLib.Examples.HonestShop VectorGame

-- The bad equilibrium disappears if half of the shops are honest and the normal shops are patient:
-- each equilibrium gives more than `1`.
example {p : StdSimplex ℝ Bool} (hp : p.weights true = 1 / 2)
    {σ : Bool → Strategy Bool Bool Bool} {τ : Strategy Bool Bool Bool}
    (hσ : σ true = ReputationGame.always true)
    (hE : (game p).IsNashEquilibrium (3 / 4) false σ τ) :
    1 < (game p).longPayoff (3 / 4) (σ false) τ := by
  have h := le_longPayoff (by rw [hp]; norm_num) (by norm_num) (by norm_num) hσ hE
  have h₁ : Real.log (1 / p.weights true) / Real.log 2 = 1 := by
    rw [hp]
    norm_num
  rw [h₁, Real.rpow_one] at h
  linarith

end HonestShop

section LatePunishment

-- A long-run equilibrium need not be a uniform equilibrium, although some uniform equilibrium
-- has the same payoffs.
example : (∃ σ, LatePunishment.game.IsLongRunEquilibrium σ (fun _ => 0) ∧
      ¬ LatePunishment.game.IsUniformEquilibrium σ fun _ => 0) ∧
    ∃ σ, LatePunishment.game.IsUniformEquilibrium σ fun _ => 0 := by
  let : Finite LatePunishment.game.Profile := inferInstanceAs (Finite (Bool → Bool))
  exact ⟨⟨_, LatePunishment.isLongRunEquilibrium_late,
      LatePunishment.not_isUniformEquilibrium_late _⟩,
    (StrategicGame.exists_isUniformEquilibrium_iff
      (StrategicGame.boundedPayoff_of_finite _) StrategicGame.isClosed_feasiblePayoffs).2
      ⟨_, LatePunishment.isLongRunEquilibrium_late⟩⟩

end LatePunishment

section MinimaxVsNashReversion

open MinimaxVsNashReversion

example : two.IsNashEquilibrium (fun _ => true) :=
  (PotentialPrisonersDilemma.isNashEquilibrium_iff
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) < 4) _).mpr rfl

-- A pure minmax of one leaves room beneath the unique Nash payoff of four.
example (p : two.Profile) (hp : two.IsNashEquilibrium p) (i : Bool) :
    two.pureMinmax i < 2 ∧ 2 < two.payoff p i := by
  rw [two_pureMinmax, two_nash_payoff hp]
  norm_num

example : (fun _ => (2 : ℝ)) ∈ two.pureIR := two_target_mem

example : ∃ δ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1), δ₀ ≤ δ →
    (fun _ => (2 : ℝ)) ∈ (two.repeated δ h₀ h₁).spePayoffs :=
  two_target_patient.exists_cutoff

example (p : two.Profile) (hp : two.IsNashEquilibrium p) (y : ℕ → two.Profile)
    (hy : (two.repeated (3 / 4) (by norm_num) (by norm_num)).pathPayoff (3 / 4) y false = 2) :
    let H := two.repeated (3 / 4) (by norm_num) (by norm_num)
    ¬H.IsSubgamePerfect (H.simpleProfile y (fun _ _ => p)) :=
  two_no_reversion _ _ (by norm_num) hp y hy

-- In a coordination game, matching pays one or two and mismatching pays zero.
-- A genuine change gives 0 now and 2 thereafter. Charging the same switch to
-- an unchanged action would incorrectly give 1 now and 2 thereafter.
example :
    let H := RepeatedPrisonersDilemma.repeated 0 1 2 0 (δ := 1 / 2) (by norm_num) (by norm_num)
    let y : ℕ → H.stage.Profile := fun _ _ => false
    let p : Bool → ℕ → H.stage.Profile := fun _ _ _ => true
    H.IsSubgamePerfect (H.simpleProfile y p) ∧ ¬H.Deters y p := by
  intro H y p
  let : Finite H.stage.Profile := inferInstanceAs (Finite (Bool → Bool))
  have ht (b : Bool) (t : ℕ) (i : Bool) :
      H.tailPayoff (fun _ _ => b) t i = if b then 2 else 1 := by
    exact (discountedAverage_const H.discount_nonneg H.discount_lt_one
      (H.stage.payoff (fun _ => b) i)).trans (by cases b <;> cases i <;> rfl)
  have hp (i : Bool) : H.pathPayoff H.discount (p i) i = 2 := ht true 0 i
  have hd : H.discount = 1 / 2 := rfl
  constructor
  · apply (H.isSubgamePerfect_simpleProfile_iff y p H.boundedPayoff_of_finite).mpr
    intro j t _ i x hx
    have hzero : H.stage.payoff (StrategicGame.deviate (j.elim y p t) i x) i = 0 := by
      change Bool at x
      cases j <;> cases i <;> cases x <;> first | rfl | exact (hx rfl).elim
    rw [hzero, hp, hd]
    cases j <;> norm_num [Option.elim, y, p, ht]
  · intro h
    specialize h 0 false false
    rw [hp, hd, StrategicGame.deviate_eq_self, show H.stage.payoff (y 0) false = 1 from rfl] at h
    norm_num [y, ht] at h

-- The unanimity example violates the utility hypothesis.
example : ¬three.NonEquivalentUtilities := by
  intro h
  apply h 0 1 (by decide)
  exact ⟨0, 1, zero_lt_one, fun a => by simp⟩

-- Blocking a given player is possible, but someone can always force unanimity.
example (a : three.Profile) : ∃ i x,
    three.pureMinmax i < three.payoff (StrategicGame.deviate a i x) i := by
  obtain ⟨i, x, hx⟩ := three_can_match a
  exact ⟨i, x, by rw [three_pureMinmax, hx]; norm_num⟩

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) {v : Fin 3 → ℝ}
    (hv : v ∈ (three.repeated δ h₀ h₁).spePayoffs) (i : Fin 3) : 1 / 4 ≤ v i :=
  le_trans (by norm_num) (three_spe_lower_bound h₀ h₁ hv i)

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    ¬ (three.pureIR ⊆ (three.repeated δ h₀ h₁).spePayoffs) :=
  fun h => (three_counterexample h₀ h₁).2 (h (three_counterexample h₀ h₁).1)

end MinimaxVsNashReversion

section MixedMinimaxPunishment

open MixedMinimaxPunishment

example : game.mixedMinmax false < game.pureMinmax false := by
  rw [row_mixedMinmax, row_pureMinmax]
  norm_num

example : ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1), δ₀ ≤ δ →
    (fun _ => (3 / 4 : ℝ)) ∈
      (game.repeated δ h₀ h₁).behavioralSPEPayoffs \ (game.repeated δ h₀ h₁).spePayoffs := by
  obtain ⟨d, hd, h⟩ := target_patient.exists_cutoff
  exact ⟨d, hd, fun δ h₀ h₁ hδ => ⟨h δ h₀ h₁ hδ, target_not_pure h₀ h₁⟩⟩

-- A shared private coin makes every reply worse than independent minmax.
example : ∃ μ : MixedStrategy guessing.Profile, ∀ x : guessing.strategy 0,
    (μ.iConvexComb fun a => guessing.payoff (StrategicGame.deviate a 0 x) 0) <
      guessing.mixedMinmax 0 := by
  obtain ⟨μ, h⟩ := shared_guess
  exact ⟨μ, fun x => by rw [h x, guessing_mixedMinmax]; norm_num⟩

end MixedMinimaxPunishment

section NoisyPrisonersDilemma

open NoisyPrisonersDilemma

example :
    (policy informative (δ := 1/2) (by norm_num) (by norm_num) false).payoff false true = 20/11 := by
  rw [policy_payoff]
  norm_num [informative, recovery, value]

-- At this discount either rule can sustain effort. Erasing the output
-- signal destroys the grim equilibrium and strictly reduces the payoff set.
example : (policy informative (δ := 1/2) (by norm_num) (by norm_num) true).IsPPE := by
  rw [forgiving_iff]
  norm_num [informative]

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) : ¬ (policy blind h₀ h₁ false).IsPPE :=
  (grim_separation h₀ h₁).2

example : (monitored blind (δ := 1/2) (by norm_num) (by norm_num)).correlatedPayoffs ⊂
    (monitored informative (δ := 1/2) (by norm_num) (by norm_num)).correlatedPayoffs :=
  strict_garbling

-- Losing one fifth of good reports moves the cutoff past one half.
example :
    ¬ (policy (thin informative ⟨4/5, by constructor <;> norm_num⟩)
      (δ := 1/2) (by norm_num) (by norm_num) false).IsPPE := by
  rw [(grim_cutoffs (δ := 1/2) (by norm_num) (by norm_num)).2]
  norm_num

example (c : Noise) (t : Set.Icc (0 : ℝ) 1) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (monitored (thin c t) h₀ h₁).correlatedPayoffs ⊆ (monitored c h₀ h₁).correlatedPayoffs :=
  PublicGame.correlatedPayoffs_subset_of_garbling (stage.repeated _ h₀ h₁) (thin_garbling c t)

open Filter Topology

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) {v : Bool → ℝ}
    (hv : v ∈ (monitored pooled h₀ h₁).ppePayoffs) : v true + v false < 4 :=
  binary_inefficiency pooled h₀ h₁ (by norm_num [pooled]) (by norm_num [pooled])
    (by norm_num [pooled]) ((monitored pooled h₀ h₁).payoffs_subset_correlatedPayoffs Unit hv)

example (α : stage.mixedExtension.Profile) :
    (inspected (δ := 0) le_rfl zero_lt_one).IndividualFullRank α false :=
  (inspection_pairwise le_rfl zero_lt_one α true false (by decide)).symm.individual

example : (inspected (δ := 0) le_rfl zero_lt_one).boundingSet = stage.weakMixedIR :=
  inspection_boundingSet le_rfl zero_lt_one

-- The anonymous version loses the common target 3/2 even with public lotteries.
example : ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
    (monitored pooled h₀ h₁).correlatedPayoffs ⊂ (inspected h₀ h₁).correlatedPayoffs := by
  filter_upwards [inspection_patient (t := 3/2) (by norm_num) (by norm_num)] with d h h₀ h₁
  refine ⟨PublicGame.correlatedPayoffs_subset_of_garbling (stage.repeated d h₀ h₁)
    pooled_garbling, fun hs => ?_⟩
  exact pooled_exclusion h₀ h₁ (t := 3/2) (by norm_num)
    (hs ((inspected h₀ h₁).payoffs_subset_correlatedPayoffs Unit (h h₀ h₁)))

end NoisyPrisonersDilemma

section OneMistake

open Convexity GameTheoryLib.Examples GameTheoryLib.StochasticGame

-- With one state, the loss is one, but the bound with `√|S|` is only `1 / √2`.
example (μ : StdSimplex ℝ Unit) :
    (OneMistake.game Unit).IsUnitBallStationary μ (1 / √2) (OneMistake.mistake ()) ∧
      ¬ (OneMistake.game Unit).IsApproxNashPolicy (1 / √2) (OneMistake.mistake ()) := by
  have hμ : μ.weights () = 1 := by simp
  refine ⟨hμ ▸ OneMistake.isUnitBallStationary, fun h => ?_⟩
  rw [OneMistake.isApproxNashPolicy_iff, le_div_iff₀ (by positivity), one_mul] at h
  exact h.not_gt (Real.one_lt_sqrt_two)

-- With two equally likely states, the factor `√(2 * |S|)` does not save the coefficient one.
example {μ : StdSimplex ℝ Bool} (hμ : μ.weights true = 1 / 2) :
    ¬ (OneMistake.game Bool).IsApproxNashPolicy (√(2 * Fintype.card Bool) * 1 *
      (μ.weights true / √2) / (1 - (OneMistake.game Bool).discount)) (OneMistake.mistake true) := by
  refine OneMistake.not_isApproxNashPolicy_corrected ?_
  rw [hμ, Fintype.card_bool, Nat.cast_ofNat]
  nlinarith only [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]

end OneMistake

section OnePlan

open Filter Topology

-- Patient players can get 3 each by one plan, but no plan for all long games gives this.
example : (∃ σ : (PotentialPrisonersDilemma.game 5 3 1 0 : StrategicGame Bool ℝ).ForeverProfile,
      ∀ i, Tendsto (fun δ => ((PotentialPrisonersDilemma.game 5 3 1 0).repeated 0 le_rfl
        zero_lt_one).payoffAt δ σ i) (𝓝[<] 1) (𝓝 3)) ∧
    ¬ ∃ σ : (PotentialPrisonersDilemma.game 5 3 1 0 : StrategicGame Bool ℝ).ForeverProfile,
      (∀ᶠ T in atTop, ((PotentialPrisonersDilemma.game 5 3 1 0).finitelyRepeated
        T).IsNashEquilibrium σ) ∧ ∀ i, Tendsto (fun T =>
          ((PotentialPrisonersDilemma.game 5 3 1 0).finitelyRepeated T).payoff σ i)
            atTop (𝓝 ((fun _ => 3) i)) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨σ, -, h⟩ := OnePlan.patient_cooperation (t := 5) (r := 3) (p := 1) (s := 0)
      (by norm_num) (by norm_num)
    exact ⟨σ, h⟩
  · have := congrFun ((OnePlan.long_payoff_iff (by norm_num) (by norm_num)).1 h) false
    norm_num at this

end OnePlan

section OnlineLearning

open NoRegret Set

-- With unit steps the learner loses one payoff unit every two rounds.
example {Q : ℝ → ℝ} (hQ : IsMirrorMap (Icc (-1) 1) (fun x : ℝ => ‖x‖ ^ 2 / 2) Q) (p : ℝ) :
    ∑ k ∈ Finset.range (2 * 10), Examples.OnlineLinear.payoff k *
      (p - Q (score (fun _ => 1) Examples.OnlineLinear.payoff 0 k)) = 10 := by
  simpa using Examples.OnlineLinear.regret_eq hQ zero_le_one le_rfl p 10

-- Equal cumulative losses give equal probabilities.
example (η : ℝ) (t : ℕ) : (hedge η (fun _ (_ : Bool) => (1 : ℝ)) t).weights true = 1 / 2 := by
  rw [Examples.LogisticHedge.hedge_weights_true]
  norm_num

end OnlineLearning

section OpposingStates

open GameTheoryLib.Examples

-- At discount one half, moving to a fair coin costs the player who likes the current state one.
example : (OpposingStates.game ⟨1 / 2, by norm_num⟩).value OpposingStates.stay true true = 4 ∧
    (OpposingStates.game ⟨1 / 2, by norm_num⟩).value (fun _ _ => .barycenter) true true = 3 := by
  rw [OpposingStates.value_stay, OpposingStates.value_of_fair _ (k := true) fun _ => rfl]
  norm_num

-- Every state has a potential and a Nash policy exists, but there is no Markov potential.
example (b : Set.Ico (0 : ℝ) 1) (hb : 0 < b.val) :
    (∀ s, ((OpposingStates.game b).stateGame s).IsExactPotentialGame) ∧
      (∃ π, (OpposingStates.game b).IsNashPolicy π) ∧
        ¬ ∃ Φ, (OpposingStates.game b).IsMarkovPotential Φ :=
  ⟨fun s => ⟨_, OpposingStates.isExactPotential_stateGame b s⟩,
    ⟨_, OpposingStates.isNashPolicy_fair b⟩, OpposingStates.not_exists_isMarkovPotential b hb⟩

-- Mixing is needed: a Nash policy exists, but never a deterministic one.
example (b : Set.Ico (0 : ℝ) 1) (hb : 0 < b.val) :
    (∃ π, (OpposingStates.game b).IsNashPolicy π) ∧
      ¬ ∃ d : Bool → Bool → Bool, (OpposingStates.game b).IsNashPolicy fun i s => .single (d i s) :=
  ⟨(OpposingStates.game b).exists_isNashPolicy,
    fun ⟨d, hd⟩ => OpposingStates.not_isNashPolicy_single b hb d hd⟩

end OpposingStates

section PenniesMatching

open Convexity Filter GameTheoryLib.Examples.PenniesMatching Topology

-- A correlated equilibrium of matching pennies never predicts the winner.
example (μ : StdSimplex ℝ game.Profile) (h : game.IsCorrelatedEquilibrium μ) :
    μ.weights (pair false false) + μ.weights (pair true true) = 1 / 2 := by
  rw [(isCorrelatedEquilibrium_iff μ).mp h, (isCorrelatedEquilibrium_iff μ).mp h]
  norm_num

-- Both players can learn this equilibrium.
example : ∃ σ : ∀ i, game.PlayStrategy i, ∀ᵐ x ∂game.playLaw σ,
    Tendsto (fun n => (game.empiricalPlay x n).weights (pair true true)) atTop (𝓝 (1 / 4)) := by
  obtain ⟨σ, hσ⟩ := exists_isInertialMatching
  exact ⟨σ, (ae_tendsto_weights hσ).mono fun _ h => h _⟩

end PenniesMatching

section PlanarTargets

open VectorGame

-- The average can approach the target with a sum of at least one half, but not of two thirds.
example : PlanarTargets.game.IsApproachable (PlanarTargets.target (1 / 2)) :=
  PlanarTargets.isApproachable_target_iff.mpr le_rfl

example : ¬ PlanarTargets.game.IsApproachable (PlanarTargets.target (2 / 3)) := by
  rw [PlanarTargets.isApproachable_target_iff]
  norm_num

end PlanarTargets

section PowerCooperation

open GameTheoryLib.Examples.PowerControl
open scoped NNReal

-- Two patient users can keep the powers of the agreement.
example : ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
    (repeatedPowerGame (fun _ : Fin 2 => 1) 1 (fun _ => 1)
      (fun x => Real.exp (-(1 / 2 / x))) h₀ h₁).IsSubgamePerfect
        ((grimPlan _ _ _ _ h₀ h₁ (1 / 2 : ℝ≥0) (1 / 3)).profile true) := by
  refine exists_isSubgamePerfect_grimPlan (fun _ => one_pos) one_pos (fun _ => one_pos) ?_
    (fun _ => (Real.exp_pos _).le) (by norm_num) ?_ (by norm_num)
  · rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    exact isPeak_exp (by norm_num)
  · convert isTarget_exp (b := 1) (c := 1 / 2) (by norm_num) (by norm_num) using 1 <;> norm_num

end PowerCooperation

section PowerFading

open GameTheoryLib.Examples.PowerControl

-- The channel of each user is good in even rounds and bad in odd rounds.
example (h₀ : (0 : ℝ) ≤ 9 / 10) (h₁ : (9 / 10 : ℝ) < 1) :
    (repeatedPowerGame (fun _ : Fin 2 => 1) 1 (fun _ => 1) quarterRate h₀ h₁).IsSubgamePerfectWith
      (fun t _ => if Even t then 10 else 1)
      ((grimPlan (fun _ => 1) 1 (fun _ => 1) quarterRate h₀ h₁ (1 / 4) (1 / 5)).profile true) :=
  (strong_channels h₀ h₁).1 _ fun t _ => by split_ifs <;> norm_num

end PowerFading

section PowerSteps

open GameTheoryLib.Examples.PowerSteps StrategicGame

-- The links find the power `4`, also if they start with the highest power.
example : ∃ s, s 0 = (fun _ => (7 : Fin 8) : game.Profile) ∧ game.IsFictitiousPlay s ∧
    ∃ T, ∀ t ≥ T, ∀ i, s t i = (4 : Fin 8) := by
  obtain ⟨s, h₀, hs⟩ := exists_isFictitiousPlay (G := game) fun _ => (7 : Fin 8)
  obtain ⟨T, hT⟩ := exists_forall_eq
  exact ⟨s, h₀, hs, T, fun t ht i => congrFun (hT s hs t ht) i⟩

-- Both links can use regret matching. Then they use the power `4` in almost all rounds.
example : ∃ σ : ∀ i, game.PlayStrategy i, ∀ᵐ x ∂game.playLaw σ,
    Filter.Tendsto (fun n => (game.empiricalPlay x n).weights middle) Filter.atTop (nhds 1) := by
  have h (i : Fin 2) : ∃ σ, game.IsInertialMatching i 1600 σ := by
    have : Nonempty (game.strategy i) := ⟨(0 : Fin 8)⟩
    refine exists_isInertialMatching (abs_gain_le i) (by norm_num) ?_
    change ((Fintype.card (Fin 8) : ℝ) - 1) * 225 ≤ 1600
    norm_num
  choose σ hσ using h
  exact ⟨σ, ae_tendsto_empiricalPlay hσ⟩

-- The replicator dynamics have a path from each start, and it leads to the power `4`.
example (x : game.mixedExtension.Profile) (hx : ∀ i b, 0 < (x i).weights b) :
    ∃ y, IsReplicatorPath game y ∧ y 0 = x ∧ Filter.Tendsto y Filter.atTop
      (nhds (fun i => .single (middle i) : game.mixedExtension.Profile)) := by
  obtain ⟨y, hy, rfl⟩ := exists_isReplicatorPath (G := game) x
  exact ⟨y, hy, rfl, tendsto_replicator hy hx⟩

end PowerSteps

section PrisonersDilemma

open RepeatedPrisonersDilemma

-- The threshold is inclusive and every lower discount fails.
example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) (h : δ < 1 / 2) :
    ¬ (repeated 5 3 1 0 h₀ h₁).IsSubgamePerfect (grimTrigger 5 3 1 0 h₀ h₁) := by
  rw [grimTrigger_iff h₀ h₁ (by norm_num) (by norm_num) (by norm_num)]
  norm_num at h ⊢
  exact h

example :
    let h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let h₁ : (1 : ℝ) / 2 < 1 := by norm_num
    (repeated 5 3 1 0 h₀ h₁).IsSubgamePerfect (grimTrigger 5 3 1 0 h₀ h₁) := by
  intro h₀ h₁
  exact (grimTrigger_iff h₀ h₁ (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

end PrisonersDilemma

section PrivatePayoffRange

open PrivatePayoffRange

variable {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)

example (w : Fin 3 → Bool) :
    (monitored h₀ h₁).IsBeliefFree ((copy h₀ h₁).profile 0 w) :=
  (isBeliefFree h₀ h₁).profile 0 w

example (u w : Fin 3 → Bool) :
    ∃ o ∈ ((monitored h₀ h₁).draw ((copy h₀ h₁).action 0 u)).weights.support,
      (copy h₀ h₁).step 0 u o = w :=
  reachable h₀ h₁ 0 u w

example (w : Fin 3 → Bool) : (copy h₀ h₁).payoff 1 w 1 = (copy h₀ h₁).payoff 1 w 2 := by
  rw [payoff, payoff]
  rfl

example : Set.range ((copy h₀ h₁).payoff 1) ≠ {v | ∀ i, v i ∈ (copy h₀ h₁).menu 1 i} :=
  range_ne_product h₀ h₁ 1

end PrivatePayoffRange

section PrivatePrisonersDilemma

open PrivatePrisonersDilemma Filter Topology
open NoisyPrisonersDilemma (informative stage coin_eq)

local notation "pGood" => informative.p
local notation "qGood" => informative.r

-- When only the reporter cooperates the good report has probability 1/10.
example :
    ((monitored pGood qGood (δ := 1/2) (by norm_num) (by norm_num)).marginal false id).iConvexComb
      (fun z => if z then (1 : ℝ) else 0) = 1/10 := by
  rw [marginal, coin_eq]
  norm_num [informative]

example (v : Bool → ℝ) (j : Bool) :
    Nat.card (PrivateGame.Promises two (menu pGood qGood (1/2) v) j) ≤ 5 :=
  card_menu_le _ _ _ _ _

-- Both boundary payoffs at once, with different initial states.
example : (fun i : Bool => if i then (15/8 : ℝ) else 1/8) ∈
    (monitored pGood qGood (δ := 1/2) (by norm_num) (by norm_num)).beliefFreePayoffs := by
  apply mem_beliefFreePayoffs _ _ (by norm_num [informative]) (by norm_num [informative])
  intro i
  cases i <;> norm_num [Set.mem_Icc, low, high, informative]

-- The cutoff is attained even though both reports are noisy.
example (j : Bool) : ∃ S : Set ℝ, S.Nonempty ∧ Bornology.IsBounded S ∧
    S ⊆ (monitored pGood qGood (δ := 5/12) (by norm_num) (by norm_num)).strongB two full j S := by
  rw [exists_menu_iff _ _ (by norm_num [informative])]
  norm_num [informative]

example (j : Bool) (δ : ℝ) (h₀ : 0 ≤ δ) (h : δ < 5/12) :
    ¬ ∃ S : Set ℝ, S.Nonempty ∧ Bornology.IsBounded S ∧ S ⊆
      (monitored pGood qGood h₀ (h.trans (by norm_num))).strongB two full j S := by
  rw [exists_menu_iff _ _ (by norm_num [informative])]
  norm_num [informative]
  linarith

variable {Z : Bool → Type*} [Finite (∀ i, Z i)] (P : Experiment stage.Profile (∀ i, Z i))

-- Only individual accuracy bounds are needed, even at the cutoff.
example (ha : Accurate P (9/10) (1/10)) :
    (fun _ => (1 : ℝ)) ∈
      (PrivateGame.mk (stage.repeated (5/12) (by norm_num) (by norm_num)) P).beliefFreePayoffs := by
  apply mem_of_accurate (p := pGood) (q := qGood) _ _ P (by norm_num [informative]) ha
    (by norm_num [informative])
  intro i
  norm_num [Set.mem_Icc, low, high, informative]

example {v : Bool → ℝ} (hv : ∀ i, v i ∈ Set.Ioo (0 : ℝ) 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Accurate P (1 - ε) ε →
      v ∈ (PrivateGame.mk (stage.repeated (1/2) (by norm_num) (by norm_num)) P).beliefFreePayoffs := by
  filter_upwards [almostPerfect hv (d := 1/2) (by norm_num)] with ε he
  exact he _ _ le_rfl P

end PrivatePrisonersDilemma

section RepeatedMatchingPennies

open MatchingPennies NoRegret Real

example (k : ℕ) :
    externalRegret cycleRow ((game ℝ).rowLoss cycleColumn) (4 * k) = 0 ∧
      externalRegret cycleColumn ((game ℝ).columnLoss cycleRow) (4 * k) = 0 :=
  cycle_regrets k

example {k : ℕ} (h : 0 < 4 * k) :
    (game ℝ).mixedSaddleGap (empirical h cycleRow) (empirical h cycleColumn) <
      (game ℝ).mixedSaddleGap (cycleRow (4 * k - 1)) (cycleColumn (4 * k - 1)) := by
  rw [cycle_empirical_gap, cycle_gap]
  exact zero_lt_one

example : (game ℝ).mixedExtension.IsSaddlePoint
    (empirical (T := 8) (by decide) cycleRow) (empirical (T := 8) (by decide) cycleColumn) :=
  cycle_saddle (k := 2) (by decide)

-- A concrete simultaneous Hedge path. Both signs tie against a fair opponent.
open Convexity in
example (η : ℝ) (t : ℕ) :
    let fair : ℕ → MixedStrategy Bool := fun _ => .barycenter
    hedge η ((game ℝ).rowLoss fair) t = fair t ∧
      hedge η ((game ℝ).columnLoss fair) t = fair t := by
  intro fair
  have tied (loss : ℕ → Bool → ℝ) (h : ∀ s b, loss s b = 1 / 2) :
      hedge η loss t = StdSimplex.barycenter := by
    ext b
    rw [hedge_weights, StdSimplex.weights_barycenter_apply]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_mul_eq_div_div_swap, div_self (Real.exp_pos _).ne', one_div]
  constructor
  · apply tied
    intro s b
    simpa only [ZeroSumGame.rowLoss, fair, ZeroSumGame.expectedCost, iConvexComb_single] using
      expectedCost_uniform_right (.single b)
  · apply tied
    intro s b
    have h := expectedCost_uniform_left (.single b)
    rw [ZeroSumGame.expectedCost_eq_iConvexComb_right, iConvexComb_single] at h
    change 1 - (StdSimplex.barycenter (K := ℝ)).iConvexComb (fun u => (game ℝ).cost u b) = 1 / 2
    rw [h]
    norm_num

example {T : ℕ} (hT : 0 < T) (p q : ℕ → MixedStrategy Bool)
    (hp : ∀ t < T, p t = hedge (√(8 * log 2 / T)) ((game ℝ).rowLoss q) t)
    (hq : ∀ t < T, q t = hedge (√(8 * log 2 / T)) ((game ℝ).columnLoss p) t) :
    (game ℝ).mixedSaddleGap (empirical hT p) (empirical hT q) ≤ √(2 * log 2 / T) :=
  hedge_gap_le hT p q hp hq

end RepeatedMatchingPennies

section RockPaperScissorsPlay

open GameTheoryLib.Examples.RockPaperScissorsPlay Convexity Filter

-- In the long run, each player uses paper between 33% and 34% of the time.
example {s : ℕ → game.Profile} (hs : game.IsFictitiousPlay s) (i : Fin 2) :
    ∀ᶠ t in atTop, (game.beliefs s t i).weights (1 : Fin 3) ∈ Set.Ioo (33 / 100 : ℝ) (34 / 100) := by
  have : Finite (game.strategy i) := inferInstanceAs (Finite (Fin 3))
  have h := ((StdSimplex.continuous_weights_apply ℝ (1 : Fin 3)).tendsto _).comp
    ((continuous_apply i).tendsto _ |>.comp (tendsto_beliefs hs))
  refine h.eventually (isOpen_Ioo.mem_nhds ?_)
  exact (center_weights i (1 : Fin 3)) ▸ (by norm_num :
    (1 / 3 : ℝ) ∈ Set.Ioo (33 / 100 : ℝ) (34 / 100))

end RockPaperScissorsPlay

section SatisfiedLinks

open GameTheoryLib.Examples.SatisfiedLinks

-- If both links use the high power, then both want to leave it with the aspiration level `1/4`, but
-- not with `1/8`.
example (i : Fin 2) : payoff (fun _ => true) i < 1 / 4 ∧ 1 / 8 < payoff (fun _ => true) i := by
  simp only [payoff, power, ite_true]
  exact ⟨high_high_mem.2, high_high_mem.1⟩

end SatisfiedLinks

section ServerRequests

open Convexity Filter GameTheoryLib.Examples.ServerRequests

-- After two requests in a row, the user surely sends a packet.
example (h : List Move) :
    (twoStep (.request :: .request :: h)).weights .packet = 1 := by
  simp [twoStep, packetOrRequest_weights]

-- In the first slot, the printed probabilities of the book do not add up to one.
example : (twoStep []).weights .packet = 1 / 3 ∧ (twoStep []).weights .request = 2 / 3 := by
  constructor <;> simp only [twoStep, packetOrRequest_weights]
  norm_num

example (τ : Plan) : -(1 / 100) ≤ gain twoStep τ 17 .free [] [] := by
  have := neg_pow_le_gain_twoStep τ 17
  norm_num at this ⊢
  linarith

example : ∀ᶠ n in atTop, ∀ τ : Plan, gain τ twoStep n .free [] [] ≤ 1 / 1000 := by
  filter_upwards [value_zero (show (0 : ℝ) < 1 / 1000 by norm_num)] with n h τ using (h τ).2

-- A user who always sends a request first and then a packet can lose.
example : ∃ τ : Plan, ∃ δ > 0, ∀ᶠ n in atTop, gain (lastAction fun o =>
    if o = some .request then .single .packet else .single .request) τ n .free [] [] ≤ -δ :=
  exists_gain_le_of_lastAction _

end ServerRequests

section ShapleyCycle

open GameTheoryLib.Examples.ShapleyCycle Filter StrategicGame
open scoped Topology

-- The play of the book starts with the first two actions. Its beliefs have no limit.
example : ∃ s : ℕ → game.toStrategicGame.Profile, s 0 .row = (0 : Fin 3) ∧ s 0 .col = (0 : Fin 3) ∧
    game.toStrategicGame.IsFictitiousPlay s ∧
      ∀ z, ¬ Tendsto (game.toStrategicGame.beliefs s) atTop (𝓝 z) := by
  have (i : TwoPlayer) : Finite (game.toStrategicGame.strategy i) := by
    cases i <;> exact inferInstanceAs (Finite (Fin 3))
  obtain ⟨s, h₀, hs⟩ := exists_isFictitiousPlay (G := game.toStrategicGame)
    (game.profile (0 : Fin 3) (0 : Fin 3))
  have hr : s 0 .row = (0 : Fin 3) := congrFun h₀ .row
  have hc : s 0 .col = (0 : Fin 3) := congrFun h₀ .col
  refine ⟨s, hr, hc, hs, not_tendsto_beliefs hs ?_⟩
  rw [hr, hc]
  exact fun h => absurd h (by decide : (0 : Fin 3) ≠ 0 + 1)

end ShapleyCycle

section SharedReceiver

open GameTheoryLib.Examples.SharedReceiver

-- Two senders with the power `3` start with the rate `log 2`. In some fictitious play, they never
-- reach the largest sum of the rates.
example : ∃ s : ℕ → (rateGame 3 3).toStrategicGame.Profile,
    (rateGame 3 3).toStrategicGame.IsFictitiousPlay s ∧ s 0 .row = Real.log 2 ∧
      ∀ t, ∃ d, s t = (rateGame 3 3).profile d d ∧ d + d ≠ Real.log (1 + 3 + 3) := by
  refine exists_isFictitiousPlay_forall_add_ne (by norm_num)
    (Real.log_le_log (by norm_num) (by norm_num)) ?_
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end SharedReceiver

section ShopReviews

open Convexity GameTheoryLib.Examples.ShopReviews NoisyReputationGame

-- If some shops do good work in `3 / 5` of all cases, then a patient shop gets more than `2.3`,
-- also if the reviews are nearly useless.
example {Ω : Type*} {p : StdSimplex ℝ Ω} {ω : Ω} (hp : 0 < p.weights ω) {α : StdSimplex ℝ Bool}
    (hα : α.weights true = 3 / 5) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∀ (ω₀ : Ω)
      (σ : Ω → Strategy Bool Bool) (τ : Strategy Bool Bool), σ ω = always α →
        (game p (r := 51 / 100) (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)).IsNashEquilibrium δ ω₀ σ τ →
          2.3 < (game p (r := 51 / 100) (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)).longPayoff δ (σ ω₀) τ := by
  obtain ⟨δ₀, h₀, h₁, h⟩ := exists_forall_le_longPayoff (p := p) (r := 51 / 100) (s := 1 / 2)
    (hr := by norm_num) (hr' := by norm_num) (hs := by norm_num) (hs' := by norm_num)
    (by norm_num) hp (α := α) (by rw [hα]; norm_num) (ε := 1 / 20) (by norm_num)
  refine ⟨δ₀, h₀, h₁, fun δ hδ hδ' ω₀ σ τ hσ hE => ?_⟩
  have h₂ := h δ hδ hδ' ω₀ σ τ hσ hE
  rw [hα] at h₂
  norm_num at h₂ ⊢
  linarith

end ShopReviews

section SmallStepLinks

open Filter MathlibExtras Reinforcement GameTheoryLib.Examples.SmallStepLinks

-- After a long time, the probability that both links use the high power is more than 99 percent.
example (p : MixedStrategy Bool) (hp : p.weights true = 1 / 2) :
    ∀ᶠ t in atTop, eventWeight (crossLaw game (1 / 200) (fun _ => p) t)
      {y | ¬Close (1 / 100) (fun _ => true) y} < 1 / 100 :=
  eventually_lt fun _ => hp

end SmallStepLinks

section StochasticPrisonersDilemma

open StochasticPrisonersDilemma StochasticGame Filter Topology

private noncomputable def halfDiscount : Discount := ⟨1/2, by constructor <;> norm_num⟩

example : game.CommunicatesWithout true := irreducible.communicatesWithout true

-- A slump and a boom have different values at the same discount.
example : (game.withDiscount halfDiscount).pureValue (purePolicy cooperate) false true = 19/8 := by
  rw [cooperation_value]
  norm_num [cooperationValue, halfDiscount]

example : (game.withDiscount halfDiscount).pureValue (purePolicy cooperate) true true = 23/8 := by
  rw [cooperation_value]
  norm_num [cooperationValue, halfDiscount]

example : (game.withDiscount halfDiscount).pureMinmax true false = 1/8 := by
  rw [(security _ _).pureMinmax_eq]
  norm_num [securityValue, halfDiscount]

example : (game.withDiscount halfDiscount).pureValue (purePolicy (reward true)) false true = -1/3 := by
  rw [reward_value]
  norm_num [rewardValue, halfDiscount]

example (s i : Bool) : game.limitingMinmax i s = 1/4 := limiting_minmax i s

example (s : Bool) :
    Tendsto (fun d => (game.withDiscount d).pureValue (purePolicy (reward true)) s false)
      atTop (𝓝 3) := reward_limit true s false

-- The policy itself is vulnerable at every discount, yet its payoff is sustainable.
example (d : Discount) : ¬ (Plan.ofPolicy cooperate).IsSPE (game.withDiscount d) := by
  intro h
  have he := ((Plan.ofPolicy cooperate).isSPE_iff _).mp h () false true true
  have hv (u : Unit) (y : Bool) :
      (Plan.ofPolicy cooperate).value (game.withDiscount d) u y true = cooperationValue d y :=
    ((game.withDiscount d).pureValue_policy cooperate y true).symm.trans (cooperation_value d y true)
  simp only [hv] at he
  simp only [Plan.eval, Plan.ofPolicy, Convexity.iConvexComb_single] at he
  exact (deviation_gain d false true).not_ge he

example : ∀ᶠ d : Discount in atTop,
    (fun s _ => cooperationValue d s) ∈ (game.withDiscount d).spePayoffs :=
  eventually_cooperation

example : game.PatientPayoff (fun _ _ => 11/4) := folk

end StochasticPrisonersDilemma

section TruncatedTarget

open TruncatedTarget VectorGame

-- The part of a closed B-set in a ball that contains the payoffs need not be a B-set.
example : ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsClosed S ∧ game.IsBSet S ∧
    (∀ u w, game.payoff u w ∈ Metric.closedBall 0 4) ∧
      ¬ game.IsBSet (S ∩ Metric.closedBall 0 4) :=
  ⟨target, (((Set.finite_singleton _).insert _).insert _).isClosed, isBSet_target,
    fun u w => mem_closedBall_zero_iff.mpr (norm_payoff_le u w), not_isBSet_inter_closedBall⟩

-- An approachable set need not be a B-set.
example : ∃ S : Set (EuclideanSpace ℝ (Fin 2)), game.IsApproachable S ∧ ¬ game.IsBSet S :=
  ⟨_, isApproachable_inter_closedBall, not_isBSet_inter_closedBall⟩

end TruncatedTarget

section StubbornPrisoners

open GameTheoryLib.Examples.StubbornPrisoners FinitelyRepeated

-- With the probability 1 / 5, two players cooperate in the first 99 of 100 rounds.
example (t : ℕ) (ht : t < 99) : dilemma.play (T := 100)
    (fun i => plans (S := dilemma) (fun _ => false) (fun _ => true) 100 i false) t =
      fun _ => false :=
  (cooperation 100 (by norm_num)).2 (fun _ => false) t (by omega)

end StubbornPrisoners

section TwoState

open GameTheoryLib.Examples GameTheoryLib.ZeroSumStochasticGame

variable (τ : Strategy Bool (Option Bool) Bool Bool)

-- At the threshold the two policies tie, including against behavioral deviations.
example : (TwoState.game ⟨1 / 2, by norm_num⟩).discountedCost false
    (stationary fun _ => TwoState.greedy) τ =
    (TwoState.game ⟨1 / 2, by norm_num⟩).discountedCost false
      (stationary fun _ => .single none) τ := by
  rw [TwoState.greedy_cost, TwoState.exit_cost]
  norm_num [TwoState.playCost]

-- At discount 3/4 the value is one while greedy play costs two.
example : (TwoState.game ⟨3 / 4, by norm_num⟩).value false = 1 ∧
    (TwoState.game ⟨3 / 4, by norm_num⟩).discountedCost false
      (stationary fun _ => TwoState.greedy) τ = 2 := by
  rw [TwoState.value_eq, TwoState.greedy_cost]
  norm_num [TwoState.playCost]

example (b : Set.Ico (0 : ℝ) 1) (hb : 1 / 2 < b.val)
    (σ : Strategy Bool (Option Bool) Bool (Option Bool))
    (h : ∀ τ, (TwoState.game b).discountedCost false σ τ ≤ (TwoState.game b).value false) :
    σ 0 (false, Fin.elim0) = .single none :=
  TwoState.optimal_first_move b hb σ h

end TwoState

section SevereThreats

open GameTheoryLib.Examples

-- With credible threats, both players can get less than `3`. No equilibrium of one round does this.
example : ∃ T σ, SevereThreats.game.IsSubgamePerfectFor T σ ∧
    ∀ i, (SevereThreats.game.finitelyRepeated T).payoff σ i < 3 := by
  obtain ⟨T, hT⟩ := SevereThreats.low_payoffs one_pos
  obtain ⟨σ, hσ, h⟩ := hT T le_rfl
  exact ⟨T, σ, hσ, fun i => by linarith [(abs_lt.1 (h i)).2]⟩

end SevereThreats

section LastRoundTemptation

open GameTheoryLib.Examples

-- If one percent does not matter, then both players can work in all of 100 rounds.
example : ∃ σ, (LastRoundTemptation.dilemma (δ := 0) le_rfl one_pos).IsExAntePerfect 1 100
    (1 / 100) σ ∧ ∀ t < 100, (LastRoundTemptation.dilemma le_rfl one_pos).outcome σ t =
      fun _ => false :=
  LastRoundTemptation.work_in_all_rounds le_rfl one_pos (by norm_num)

end LastRoundTemptation

section PaidPenance

open GameTheoryLib.Examples

-- For the discount factor one half, both players can work forever without a threat that is bad for
-- both of them.
example : ∃ σ, (PaidPenance.dilemma (δ := 1 / 2) (by norm_num)
    (by norm_num)).IsWeaklyRenegotiationProof σ ∧
      ∀ t, (PaidPenance.dilemma (δ := 1 / 2) (by norm_num) (by norm_num)).outcome σ t =
        fun _ => false :=
  ⟨_, PaidPenance.isWeaklyRenegotiationProof_penance _ _ (by norm_num)⟩

end PaidPenance

section OscillatingHorizon

open GameTheoryLib.Examples

-- With two rounds, both players get `10` in total.
example : OscillatingHorizon.game.renegotiationSums 2 = {fun _ => 10} := by
  simpa using (OscillatingHorizon.renegotiationSums_eq 1).1

end OscillatingHorizon

section NoLastingAgreement

open GameTheoryLib.Examples

-- For `z = -2`, each weakly renegotiation-proof plan can be replaced by another one.
example : ¬ ∃ σ, (NoLastingAgreement.game (-2)).IsStronglyRenegotiationProof σ := by
  rintro ⟨σ, hσ⟩
  exact NoLastingAgreement.not_isStronglyRenegotiationProof (by norm_num) σ hσ

end NoLastingAgreement
