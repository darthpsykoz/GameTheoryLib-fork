import GameTheoryLib.Information
import GameTheoryLib.Dynamic.Observation

open GameTheoryLib

section Bayesian

open BayesianGame Convexity StrategicGame

variable {N : Type*} [Fintype N] [DecidableEq N] {T : N → Type*} [∀ i, DecidableEq (T i)]
  (G : BayesianGame N T)

-- A finite game with a common prior has a Nash equilibrium before the types are drawn.
example [∀ i, Finite (T i)] [∀ i τ, Finite (G.action i τ)] [∀ i τ, Nonempty (G.action i τ)] :
    ∃ σ, G.exAnteGame.IsNashEquilibrium σ := by
  obtain ⟨σ, h⟩ := G.exists_isBayesianEquilibrium
  exact ⟨σ, G.isNashEquilibrium_exAnteGame_iff.mpr h⟩

-- Private signals about nothing lead to a correlated equilibrium in every finite game.
example [∀ i, Finite (T i)] (H : StrategicGame N ℝ) [∀ i, Finite (H.strategy i)]
    [∀ i, Nonempty (H.strategy i)] (p : StdSimplex ℝ (∀ i, T i)) :
    ∃ σ : ∀ i, T i → MixedStrategy (H.strategy i),
      H.IsCorrelatedEquilibrium (H.actionLaw p σ) := by
  have (i : N) (τ : T i) : Finite ((H.withSignals p).action i τ) :=
    inferInstanceAs (Finite (H.strategy i))
  have (i : N) (τ : T i) : Nonempty ((H.withSignals p).action i τ) :=
    inferInstanceAs (Nonempty (H.strategy i))
  obtain ⟨σ, h⟩ := (H.withSignals p).exists_isBayesianEquilibrium
  exact ⟨σ, H.isCorrelatedEquilibrium_actionLaw h⟩

-- A player with private information who knows a dominant action uses it in every state.
example {S A B : Type} [DecidableEq S] (p : StdSimplex ℝ S) (H : S → TwoPlayerGame A B ℝ)
    (a : S → A) (b : B) (ha : ∀ s a' b', (H s).payoff₁ a' b' ≤ (H s).payoff₁ (a s) b')
    (hb : ∀ s b', (H s).payoff₂ (a s) b' ≤ (H s).payoff₂ (a s) b) :
    (oneSided p H).IsBayesianEquilibrium (oneSidedProfile (fun s => .single (a s)) (.single b)) := by
  refine isBayesianEquilibrium_oneSided_iff.mpr ⟨fun s _ a' => ?_, fun b' => ?_⟩
  · simpa using ha s a' b
  · simp only [iConvexComb_single]
    exact MathlibExtras.iConvexComb_mono fun s _ => hb s b'

end Bayesian

section Communication

open Convexity Experiment MathlibExtras PersuasionGame

variable {Ω A S M : Type*} [Finite Ω] [Finite A] [Nonempty A] (G : PersuasionGame Ω A)
  (μ : StdSimplex ℝ Ω)

-- An experiment never hurts a sender who can choose it.
example : ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
    G.senderValue μ ≤ G.expectedSenderPayoff μ P id := by
  obtain ⟨P, hP, h, -⟩ := G.exists_expectedSenderPayoff_eq μ
  exact ⟨P, hP, h ▸ le_concaveEnvelope G.bddAbove_range_senderValue μ⟩

-- A linear function above the sender's value bounds their payoff under every experiment.
example {P : Experiment Ω S} {δ : S → A} (hδ : G.IsOptimalRule μ P δ) {a : Ω → ℝ}
    (ha : ∀ q, G.senderValue q ≤ q.iConvexComb a) :
    G.expectedSenderPayoff μ P δ ≤ μ.iConvexComb a :=
  (G.expectedSenderPayoff_le hδ).trans (concaveEnvelope_le_iConvexComb ha μ)

-- Cheap talk with any nonempty set of messages has an equilibrium.
example [Nonempty M] : ∃ (σ : Experiment Ω M) (ρ : Experiment M A),
    G.IsCheapTalkEquilibrium μ σ ρ := by
  obtain ⟨a, ha⟩ := G.exists_isBestResponse μ
  exact ⟨_, _, ha.isCheapTalkEquilibrium (.single (Classical.arbitrary M))⟩

-- With the intuitive criterion, the price shows the quality, for each prior.
example {θ : Bool → ℝ} {c : Bool → NNReal → ℝ} {s₁ : NNReal}
    (h : SignallingGame.IsRegularMarket θ c s₁) (p : StdSimplex ℝ Bool)
    (hp : ∀ t, p.weights t ≠ 0) {σ : Experiment Bool NNReal} {ρ : Experiment NNReal ℝ}
    {β : NNReal → StdSimplex ℝ Bool}
    (heq : (SignallingGame.market θ c).IsSequentialEquilibrium p σ ρ β)
    (hint : ¬ (SignallingGame.market θ c).FailsIntuitiveCriterion σ ρ) (t : Bool) :
    σ.postprocess ρ t = .single (θ t) := by
  obtain ⟨rfl, h₀, h₁⟩ := h.eq_of_not_failsIntuitiveCriterion hp heq hint
  cases t
  · simpa [postprocess, SignallingGame.separatingRule, deterministic] using h₀
  · simpa [postprocess, SignallingGame.separatingRule, deterministic] using h₁

-- The posterior beliefs average to the prior, for infinitely many signals too.
example (P : Experiment Ω S) : ∃ q : S → StdSimplex ℝ Ω, (μ.iConvexComb P).iConvexComb q = μ := by
  obtain ⟨q, hq⟩ := exists_isPosterior μ P
  exact ⟨q, hq.iConvexComb_eq⟩

end Communication

section Teams

variable {N Ω : Type*} {Y E : N → Type*} (T : StaticTeam N Ω Y E)
  (γ : ∀ i, Y i → E i)

-- A deviation replaces an entire local rule. No finiteness is needed yet.
example [DecidableEq N] (σ : T.policyGame.toStrategicGame.Profile) :
    T.policyGame.toStrategicGame.IsNashEquilibrium σ ↔
      T.IsPersonByPersonOptimal (fun i => (σ i).val) :=
  T.isNashEquilibrium_iff_isPersonByPersonOptimal σ

example [DecidableEq N] (h : T.IsTeamOptimal γ) (i : N) (δ : Y i → E i)
    (hδ : δ ∈ T.admissible i) :
    T.expectedCost γ ≤ T.expectedCost (Function.update γ i δ) :=
  h.isPersonByPersonOptimal.2 i δ hδ

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

example (hc : ∀ ω ∈ T.prior.weights.support, StrictConvexOn ℝ Set.univ (T.cost ω))
    (hs : ∀ i y, ∃ ω ∈ T.prior.weights.support, T.signal i ω = y) :
    StrictConvexOn ℝ Set.univ T.expectedCost :=
  T.strictConvexOn_expectedCost hc hs

variable [Finite N] [DecidableEq N] [∀ i, Finite (Y i)]

-- At a boundary, a derivative within the feasible set is enough.
example (hc : ConvexOn ℝ T.feasible T.expectedCost)
    (hd : DifferentiableWithinAt ℝ T.expectedCost T.feasible γ) :
    T.IsPersonByPersonOptimal γ ↔ T.IsTeamOptimal γ :=
  T.isPersonByPersonOptimal_iff_isTeamOptimal hc hd

-- Check only supported states and the actions realized at the candidate.
example (hs : ∀ i, Convex ℝ (T.admissible i))
    (hc : ∀ ω ∈ T.prior.weights.support, ConvexOn ℝ Set.univ (T.cost ω))
    (hd : ∀ ω ∈ T.prior.weights.support, DifferentiableAt ℝ (T.cost ω) (T.actionsAt γ ω))
    (hp : T.IsPersonByPersonOptimal γ) (δ : ∀ i, Y i → E i) (hδ : δ ∈ T.feasible) :
    T.expectedCost γ ≤ T.expectedCost δ := by
  have h := T.isPersonByPersonOptimal_iff_isTeamOptimal
    ((T.convexOn_expectedCost hc).subset (Set.subset_univ _) (T.convex_feasible hs))
    (T.differentiableAt_expectedCost hd).differentiableWithinAt
  exact isMinOn_iff.mp (h.mp hp).2 δ hδ

end Teams

section Experiments

open Convexity Experiment

-- States, signals and actions can all be infinite.
variable {Θ Y Z W A : Type*} (P : Experiment Θ Y) (K : Experiment Y Z)
  (δ : Experiment Z A) (loss : Θ → A → ℝ) (π : StdSimplex ℝ Θ)

example (y : Y) (a : A) :
    (K.postprocess δ y).weights a = (K y).iConvexComb fun z => (δ z).weights a :=
  K.weights_postprocess δ y a

example : (P.postprocess (deterministic id)).postprocess K = P.postprocess K := by
  simp

example (θ : Θ) : P.postprocess (K.postprocess δ) θ = (P.postprocess K).postprocess δ θ :=
  congrFun (P.postprocess_assoc K δ) θ

example (θ : Θ) : P.risk loss (K.postprocess δ) θ =
    (P.postprocess K θ).iConvexComb fun z => (δ z).iConvexComb (loss θ) := by
  rw [risk_postprocess, risk_eq]

example : P.IsGarblingOf P := IsGarblingOf.refl P

variable {Q : Experiment Θ Z} {R : Experiment Θ W}

example (h : Q.IsGarblingOf P) (g : R.IsGarblingOf Q) (τ : Experiment W A) :
    ∃ γ, P.risk loss γ = R.risk loss τ := by
  obtain ⟨L, rfl⟩ := g.trans h
  exact ⟨_, P.risk_postprocess L _ _⟩

example (h : Q.IsGarblingOf P) : ∃ γ, P.risk loss γ = Q.risk loss δ :=
  h.riskSet_subset loss (Set.mem_range_self δ)

example (h : Q.IsGarblingOf P) (F : (Θ → ℝ) → EReal) :
    (⨅ γ, F (P.risk loss γ)) ≤ ⨅ γ, F (Q.risk loss γ) :=
  h.iInf_le loss F

example (h : Q.IsGarblingOf P) : P.bayesRisk loss π ≤ Q.bayesRisk loss π :=
  h.bayesRisk_le loss π

example (h : Q.IsGarblingOf P) : P.minimaxRisk loss ≤ Q.minimaxRisk loss :=
  h.minimaxRisk_le loss

example : P.bayesRisk loss π ≤ P.minimaxRisk loss := P.bayesRisk_le_minimaxRisk loss π

-- A comparison with the signals of `Q` as actions extends to every action set and to minimax risk.
example [Finite Θ] [Finite Y] [Finite Z] (hπ : ∀ θ, 0 < π.weights θ)
    (h : ∀ ℓ : Θ → Z → ℝ, P.bayesRisk ℓ π ≤ Q.bayesRisk ℓ π) :
    P.minimaxRisk loss ≤ Q.minimaxRisk loss :=
  (isGarblingOf_of_forall_bayesRisk_le hπ h).minimaxRisk_le loss

example [Finite Θ] [Nonempty Θ] [Finite Y] [Finite Z]
    (h : ∀ (ℓ : Θ → Z → ℝ) (μ : StdSimplex ℝ Θ), P.bayesRisk ℓ μ ≤ Q.bayesRisk ℓ μ) :
    ∃ L, P.postprocess L = Q :=
  isGarblingOf_iff_forall_bayesRisk_le.mpr h

end Experiments

section Knowledge

open Convexity MathlibExtras

variable {N Ω : Type*} {F : N → Setoid Ω} {A : Set Ω} {ω : Ω}

-- An event that is common knowledge occurs, and everybody knows that everybody knows it.
example (h : IsCommonKnowledge F A ω) (i j : N) : ω ∈ knowledge (F i) (knowledge (F j) A) :=
  h [i, j]

-- A public event is common knowledge when it occurs.
example (h : ∀ i, ∀ x ∈ A, ∀ y, F i x y → y ∈ A) (hω : ω ∈ A) : IsCommonKnowledge F A ω := by
  intro l
  have hsub : A ⊆ l.foldr (fun i B => knowledge (F i) B) A := by
    induction l with
    | nil => exact subset_rfl
    | cons i l ih => exact fun x hx y hy => ih (h i x hx y hy)
  exact hsub hω

-- Two players who are certain of different values of a quantity cannot have common knowledge of it.
example (p : StdSimplex ℝ Ω) (f : Ω → ℝ) (hω : 0 < p.weights ω) (i j : N) :
    ¬ IsCommonKnowledge F
      {x | posteriorMean p (F i) f x = 0 ∧ posteriorMean p (F j) f x = 1} ω := fun h =>
  zero_ne_one (eq_of_isCommonKnowledge_posteriorMean hω (h.mono fun _ hx => hx.1)
    (h.mono fun _ hx => hx.2))

end Knowledge

section Refinement

open Convexity DynamicGame Experiment

-- Specialize to a single time of a 3A refinement, with histories as states.
variable {T : ℕ} {X A U : Type*} {Y Z : Fin T → Type*}
  {fine : Observation X A Y} {coarse : Observation X A Z}
  (r : Refinement fine coarse) (t : Fin T)

include r in
example : (deterministic (coarse t)).IsGarblingOf (deterministic (fine t)) :=
  isGarblingOf_of_decode (r.decode t) (r.decode_observe t)

example (p : Policy Z (StdSimplex ℝ U)) :
    (deterministic (r.decode t)).postprocess (p t) = r.lift p t :=
  deterministic_postprocess _ _

end Refinement

section Statistics

open Convexity MathlibExtras

variable {X Y J : Type*} [Fintype Y]

-- A code with a guaranteed redundancy bounds the information of the letter about its source.
example (W : Experiment X Y) (r : StdSimplex ℝ X) {l : Y → ℝ} (hl : IsCodeLength l) {c : ℝ}
    (h : ∀ x, redundancy (W x) l ≤ c) : informationGain W r ≤ c :=
  (informationGain_le W r hl).trans
    ((iConvexComb_mono fun x _ => h x).trans_eq (iConvexComb_const r c))

-- If all sources are the same, nothing is lost.
example [Finite X] [Nonempty X] (p : StdSimplex ℝ Y) :
    IsGLB {c | ∃ l, IsCodeLength l ∧ ∀ _ : X, redundancy p l ≤ c} 0 := by
  have h (r : StdSimplex ℝ X) : informationGain (fun _ : X => p) r = 0 := by
    simp [informationGain]
  have h₁ := isGLB_redundancy (W := fun _ : X => p)
  simpa only [h, ciSup_const] using h₁

-- All log-optimal splits have the same growth, and they stay ahead of each other equally often.
example [Fintype J] {p : StdSimplex ℝ Y} {R : Y → J → ℝ} (hR : ∀ y j, 0 ≤ R y j)
    {b b' : StdSimplex ℝ J} (hb : IsLogOptimal p R b) (hb' : IsLogOptimal p R b')
    (hpos : ∀ y, 0 < p.weights y → 0 < wealth R b y) :
    aheadProbability p R (b', uniformStake) (b, uniformStake) = 1 / 2 := by
  have hG := le_antisymm (hb' b) (hb b')
  have hpos' := (growthFactor_pos_iff hR).mp (((growthFactor_pos_iff hR).mpr hpos).trans_eq hG)
  have h₁ := aheadProbability_uniformStake_le hR hpos hb (b', uniformStake)
  have h₂ := aheadProbability_uniformStake_le hR hpos' hb' (b, uniformStake)
  linarith [one_le_aheadProbability_add p R (b, uniformStake) (b', uniformStake)]

-- A useless signal does not change the growth rate.
example [Fintype J] [DecidableEq J] {o : J → ℝ} (ho : ∀ i, 0 < o i) (p : StdSimplex ℝ J)
    (r : StdSimplex ℝ X) :
    informationGain (fun _ : X => p) r = 0 := by
  rw [← log_growthFactor_signal_sub ho]
  simp only [iConvexComb_const, sub_self]

-- More alarms are worth more to an inspector who faces a known violation.
example (P₀ P₁ : StdSimplex ℝ Y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ∃ φ ψ, alarmProbability P₀ φ = s ∧ alarmProbability P₀ ψ = t ∧
      alarmProbability P₁ φ ≤ alarmProbability P₁ ψ := by
  obtain ⟨-, -, φ, -, hφ⟩ := exists_isLikelihoodRatioTest P₀ P₁ ⟨hs, hst.trans ht⟩
  obtain ⟨k, hk, ψ, hψ, hψt⟩ := exists_isLikelihoodRatioTest P₀ P₁ ⟨hs.trans hst, ht⟩
  exact ⟨φ, ψ, hφ, hψt, hψ.alarmProbability_le hk (by rw [hφ, hψt]; exact hst)⟩

-- The rules are sometimes broken in equilibrium, whatever the payoffs are.
example {A S : Type} [Fintype S] [Finite A] (c : InspectionPayoffs) (P₀ : StdSimplex ℝ S)
    (W : Experiment A S) (hW : ∃ x, ∀ y, 0 < (W x).weights y → 0 < P₀.weights y) :
    ∃ φ q r, c.IsEquilibrium P₀ W φ q r ∧ 0 < (q : ℝ) := by
  have : Nonempty A := ⟨hW.choose⟩
  obtain ⟨φ, q, r, h⟩ := c.exists_isEquilibrium P₀ W
  exact ⟨φ, q, r, h, ((InspectionPayoffs.isEquilibrium_iff hW).mp h).1.1⟩

end Statistics

section BeliefSpaces

open Convexity BeliefSpace

variable {N Y : Type*} {M : BeliefSpace N Y} {ω : Y}

-- What is common knowledge under a common prior is also common belief.
example (P : StdSimplex ℝ Y) (F : N → Setoid Y) (hP : ∀ ω, P.weights ω ≠ 0) {A : Set Y}
    (h : IsCommonKnowledge F A ω) : (ofPrior P F hP).IsCommonBelief A ω := by
  intro l _
  have hB : (ofPrior P F hP).believes = fun i B => knowledge (F i) B :=
    funext₂ fun i B => believes_ofPrior P F hP i B
  rw [hB]
  exact h l

-- With a common prior, all states are consistent.
example (P : StdSimplex ℝ Y) (F : N → Setoid Y) (hP : ∀ ω, P.weights ω ≠ 0) :
    (ofPrior P F hP).consistentStates = Set.univ :=
  Set.eq_univ_of_forall fun ω => ⟨P, isConsistent_ofPrior P F hP, hP ω⟩

-- If all states are linked, then the common prior is unique.
example (h : ∀ ω, M.minimal ω = Set.univ) {p q : StdSimplex ℝ Y} (hp : M.IsConsistent p)
    (hq : M.IsConsistent q) : p = q := by
  refine hp.eq_of_minimal hq (Z := Set.univ) (fun Z' _ ⟨ω, hω⟩ hZ' => ?_) (fun _ _ => trivial)
    fun _ _ => trivial
  exact Set.univ_subset_iff.mp ((h ω).symm.trans_subset ((M.isLeast_minimal ω).2 ⟨hZ', hω⟩))

end BeliefSpaces

section SubjectiveBeliefs

open Convexity BeliefSpace SubjectiveGame

variable {N Y : Type*} [Fintype N]

-- If knowledge comes from a common prior and partitions, then no bet always looks good to all.
example [Nonempty N] (P : StdSimplex ℝ Y) (F : N → Setoid Y) (hP : ∀ ω, P.weights ω ≠ 0)
    {x : N → Y → ℝ} (hx : ∀ ω, ∑ i, x i ω = 0) :
    ¬ ∀ i ω, 0 < (ofPrior P F hP).expectedGain x i ω := fun h => by
  obtain ⟨i, ω, -, hω⟩ := (isConsistent_ofPrior P F hP).exists_expectedGain_nonpos hx
  exact hω.not_gt (h i ω)

variable [DecidableEq N] {T : N → Type*} [∀ i, DecidableEq (T i)] (G : SubjectiveGame N Y T)

-- With a consistent prior, the equilibria are those of the game with this common prior.
example {q : StdSimplex ℝ Y} (hq : ∀ ω, q.weights ω ≠ 0) {σ : G.Profile} :
    (G.exAnteGame fun _ => q).IsNashEquilibrium σ ↔ (G.rescaled q).IsBayesianEquilibrium σ := by
  rw [isBayesianEquilibrium_rescaled_iff G hq]
  exact G.isNashEquilibrium_exAnteGame_iff fun i τ =>
    (G.exists_type_eq i τ).imp fun ω h => ⟨h, hq ω⟩

end SubjectiveBeliefs

section Auctions

open MeasureTheory SealedBidAuction Set

variable {N : Type*} [Fintype N] [DecidableEq N] [Nontrivial N] {V : Set ℝ}

-- Two symmetric equilibria of the first-price auction in increasing strategies are equal.
example {win : (N → ℝ) → N → ℝ} (hwin : IsHighestBidRule win) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) {b b' : ℝ → ℝ} (hb : StrictMonoOn b V)
    (hb' : StrictMonoOn b' V) (heq : (firstPrice win).IsEquilibrium (fun _ => μ) V fun _ => b)
    (heq' : (firstPrice win).IsEquilibrium (fun _ => μ) V fun _ => b') : EqOn b b' V := by
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  exact fun v hv => (heq.eq_firstPriceBid hwin h hpos hb i hv).trans
    (heq'.eq_firstPriceBid hwin h hpos hb' i hv).symm

-- The rule for ties does not change the revenue of a second-price auction.
example {win win' : (N → ℝ) → N → ℝ} (hwin : IsHighestBidRule win)
    (hwin' : IsHighestBidRule win') {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (h : IsValueSpace μ V)
    (hint : ∀ i, Integrable (fun v => v) (μ i)) :
    (secondPrice win).revenue μ (fun _ v => v) = (secondPrice win').revenue μ fun _ v => v :=
  (revenue_secondPrice hwin h hint).trans (revenue_secondPrice hwin' h hint).symm

-- For buyers who only look at the mean, the power formula with `c = 1` gives the first-price bid.
example {win : (N → ℝ) → N → ℝ} (hwin : IsHighestBidRule win) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (h : IsValueSpace (fun _ : N => μ) V)
    (hpos : ∀ x ∈ V, ∀ y ∈ V, x < y → 0 < μ (Ioo x y)) (i : N) {v : ℝ} (hv : v ∈ V) :
    powerBid 1 (fun _ => μ) i v = firstPriceBid (fun _ => μ) i v := by
  have heq := isUtilityEquilibrium_powerBid (U := fun x => x) hwin one_pos h hpos
    (fun x _ => (Real.rpow_one x).symm) fun x hx => hx.le
  have hβ : (powerBid 1 fun _ : N => μ) = fun _ => powerBid 1 (fun _ => μ) i :=
    funext₂ fun j v => by simp only [powerBid, rivalLaw_const_eq μ j i]
  rw [isUtilityEquilibrium_ownBid_id, hβ] at heq
  exact heq.eq_firstPriceBid hwin h hpos (strictMonoOn_powerBid one_pos h hpos i) i hv

-- The reserve price zero changes no payment.
example {μ : N → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] (h : IsValueSpace μ V) (i : N)
    (v : ℝ) : reservePay μ i 0 v = allPayBid μ i v := by
  refine setIntegral_congr_ae measurableSet_Iic ?_
  filter_upwards [h.ae_rivalLaw] with y hy _ using max_eq_left (h.nonneg y hy)

-- If all values have the same law, then the auction has an equilibrium for every entry fee.
example {win : (N → ℝ) → N → ℝ} (hwin : IsHighestBidRule win) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (h : IsValueSpace (fun _ : N => μ) V) {l : ℝ}
    (hl : 0 ≤ l) : ∃ r, (secondPriceFee l win).IsEquilibrium (fun _ => μ) V fun _ => feeBid r := by
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  obtain ⟨r, hr0, hr⟩ := exists_mul_rivalLaw_eq (fun _ : N => μ) i hl
  exact ⟨r, isEquilibrium_secondPriceFee hwin h hr0 fun j => rivalLaw_const_eq μ i j ▸ hr⟩

end Auctions

section Screening

open SignallingGame
open scoped NNReal

-- In each equilibrium with offers, a good of low quality gives the seller the same payoff.
example {N : Type*} [Finite N] [DecidableEq N] [Nontrivial N] {θ : Bool → ℝ} {c : Bool → ℝ≥0 → ℝ}
    {μ : Convexity.StdSimplex ℝ Bool} {s₁ : ℝ≥0} {m : N → Finset (ℝ≥0 × ℝ)}
    {χ : (N → Finset (ℝ≥0 × ℝ)) → Bool → Option (N × ℝ≥0 × ℝ)}
    (h : IsScreeningEquilibrium μ θ c m χ) (hM : IsRegularMarket θ c s₁)
    (hμ : ∀ t, 0 < μ.weights t) (hpart : ∀ t, c t 0 < θ false) :
    sellerValue c false (χ m false) = θ false - c false 0 := by
  obtain ⟨i, j, h1, -⟩ := h.exists_choice_eq hM hμ hpart
  rw [h1]
  rfl

end Screening

section ByzantineAgreement

variable {N V : Type} [Fintype N]

-- A protocol against more bad players also works against fewer bad players.
example {P : RoundProtocol N V} {s t : ℕ} (hst : s ≤ t) (h : P.ReachesAgreement t) :
    P.ReachesAgreement s := fun F x b hF => h F x b (hF.trans hst)

-- Seven players can agree if two of them are bad, but not if three of them are bad.
example : (∃ P : RoundProtocol.{0, 0, 0} (Fin 7) Bool, P.ReachesAgreement 2) ∧
    ¬ ∃ P : RoundProtocol.{0, 0, 0} (Fin 7) Bool, P.ReachesAgreement 3 := by
  constructor
  · exact (exists_reachesAgreement_iff (N := Fin 7) (V := Bool) (by simp) 2).2 (by simp)
  · rw [exists_reachesAgreement_iff (N := Fin 7) (V := Bool) (by simp) 3]
    simp

-- If the players of a network can agree, then each player has a neighbor.
example [Nontrivial V] {P : RoundProtocol N V} {G : SimpleGraph N} (h : P.ReachesAgreement 1)
    (hG : P.UsesOnly G) {i j : N} (hij : i ≠ j) : ∃ k, G.Adj i k := by
  have := h.preconnected hG (S := ∅) (by simp)
  obtain ⟨p⟩ := this ⟨i, by simp⟩ ⟨j, by simp⟩
  cases p with
  | nil => exact absurd rfl hij
  | cons hadj _ => exact ⟨_, hadj⟩

end ByzantineAgreement

section PrivateComputation

open Finset

variable {ι F : Type} [Field F] [Fintype ι] [DecidableEq ι]

-- Two groups with enough players find the same secret.
example {v : ι → F} (hv : Function.Injective v) {S S' : Finset ι} (hS : 2 < #S) (hS' : 2 < #S')
    (s : F) (c : Fin 2 → F) : ∑ i ∈ S, revealWeight v S i * secretShare v s c i =
      ∑ i ∈ S', revealWeight v S' i * secretShare v s c i := by
  rw [sum_revealWeight_mul_secretShare hv hS, sum_revealWeight_mul_secretShare hv hS']

-- The players compute the sum of their numbers. Player `i` cannot see if two others exchange
-- their numbers.
example {v : Fin 3 → F} (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0) (a b c : F) :
    let e : Fin 3 → Formula (Fin 3) F := fun _ => .add (.add (.input 0) (.input 1)) (.input 2)
    ∃ φ : (∀ k, (e k).Choices 1) ≃ (∀ k, (e k).Choices 1),
      ∀ r, finalView v e ![a, c, b] (φ r) 0 = finalView v e ![a, b, c] r 0 := by
  intro e
  obtain ⟨φ, hφ⟩ := exists_equiv_finalView_eq hv hv0 (t := 1) (by decide) e (T := {0}) (by simp)
    (x := ![a, b, c]) (x' := ![a, c, b]) (by simp) (by simp [e, Formula.eval, add_right_comm])
  exact ⟨φ, fun r => hφ r 0 (mem_singleton_self 0)⟩

end PrivateComputation

section RoundBound

-- Four sensors cannot agree after one round if one of them can lie.
example (P : RoundProtocol (Fin 4) Bool) (hP : P.rounds = 1) : ¬P.ReachesAgreement 1 := fun h => by
  have := h.lt_rounds (by simp)
  omega

end RoundBound

section PrivacyLimit

open RandomProtocol

-- Four players cannot compute "or" in private if any two of them can work together.
example (P : RandomProtocol (Fin 4) Bool Prop) (hP : P.Computes fun _ x => ∃ i, x i = true) :
    ∃ T : Finset (Fin 4), T.card ≤ 2 ∧ ¬P.IsPrivateAgainst (fun _ x => ∃ i, x i = true) T := by
  by_contra! h
  exact not_isPrivate_or (t := 2) (by simp) P hP h

end PrivacyLimit

section Trade

open MeasureTheory Set TradingMechanism

variable {N : Type*} [Fintype N] [DecidableEq N] {μ : N → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {lo hi : N → ℝ}

-- For each efficient rule, some payments make sure that nobody wants to lie.
example (h : AreValuesBetween μ lo hi) {K : Set (N → ℝ)} {q : (N → ℝ) → N → ℝ}
    (hq : IsEfficientRule K lo hi q) : ∃ m, IsIncentiveCompatible ⟨q, m⟩ μ lo hi :=
  ⟨_, hq.isIncentiveCompatible_groves h 0⟩

-- If the highest type of the seller has a lower value than all types of the buyer, then they trade.
example {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (h : AreValuesBetween μ ![1, 4] ![3, 5]) :
    IsEfficientTradePossible oneUnitTrades μ ![1, 4] ![3, 5] :=
  isEfficientTradePossible_oneUnit h (.inl (show (3 : ℝ) ≤ 4 by norm_num))

-- If two mechanisms have the same amounts and the same payoffs for the lowest types, then all payoffs
-- are the same.
omit [∀ i, IsProbabilityMeasure (μ i)] in
example {q m m' : (N → ℝ) → N → ℝ} (h : IsIncentiveCompatible ⟨q, m⟩ μ lo hi)
    (h' : IsIncentiveCompatible ⟨q, m'⟩ μ lo hi) (i : N)
    (hlo : payoff ⟨q, m⟩ μ i (lo i) (lo i) = payoff ⟨q, m'⟩ μ i (lo i) (lo i)) {v : ℝ}
    (hv : v ∈ Icc (lo i) (hi i)) : payoff ⟨q, m⟩ μ i v v = payoff ⟨q, m'⟩ μ i v v := by
  rw [h.payoff_eq_add_rent hv, h'.payoff_eq_add_rent hv, hlo]

-- If a rule for trade is possible, then better qualities are sold less often.
example {ν : Measure ℝ} {g p x : ℝ → ℝ} (h : IsPossibleSale ν 0 2 g p x) : p 2 ≤ p 1 :=
  h.antitoneOn (by norm_num) (by norm_num) one_le_two

-- If the buyer values each quality at least as much as the best quality is worth to the seller, then
-- everything can be sold.
example {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ∀ᵐ s ∂ν, s ∈ Icc (0 : ℝ) 1) :
    ∃ x, IsPossibleSale ν 0 1 (fun _ => 2) (fun _ => 1) x :=
  (exists_alwaysSell_iff zero_le_one h (integrable_const 2)).2 (by simp)

-- If only buyers with the value `2` pay more than `1`, and they are half of all buyers, then no offer
-- gives the seller more than `1`.
example {p x : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : IsPossibleOffer 0 2 p x)
    (hν : ∀ᵐ v ∂ν, v ∈ Icc (0 : ℝ) 2) (hhalf : ∀ t > 1, ν.real (Ici t) ≤ 1 / 2) :
    ∫ v, x v ∂ν ≤ 1 := by
  refine h.integral_le le_rfl hν fun t ht => ?_
  rcases le_or_gt t 1 with h₁ | h₁
  · exact (mul_le_mul h₁ measureReal_le_one measureReal_nonneg zero_le_one).trans_eq (one_mul 1)
  · linarith [mul_le_mul ht.2 (hhalf t h₁) measureReal_nonneg zero_le_two]

-- After a price that all remaining buyers accept, nobody is left.
example {accept : ℝ → ℝ} (h : ∀ v, 1 ≤ accept v) : nextState accept 3 1 = 0 := by
  have h₁ : {v ∈ Icc (0 : ℝ) 3 | accept v < 1} = ∅ :=
    eq_empty_of_forall_notMem fun v hv => (h v).not_gt hv.2
  rw [nextState, h₁, insert_empty_eq, csSup_singleton]

-- Nobody accepts a price above the own value.
example {ν : Measure ℝ} {δ v p : ℝ} {A σ V : ℝ → ℝ} (h : IsStationaryEquilibrium ν 5 δ A σ V)
    (hv : v ∈ Icc (0 : ℝ) 5) (hp : v < p) : A v < p :=
  (h.accept_le hv).trans_lt hp

end Trade

section Search

open Filter MeasureTheory ProbabilityTheory Search

-- If the search costs more, then the best expected payoff is lower, also if old offers stay open.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    {X : ℕ → Ω → ℝ} (hX : ∀ n, StronglyMeasurable (X n)) (hind : iIndepFun X μ)
    (hmap : ∀ n, μ.map (X n) = ν) (hν : Integrable id ν) {k k' x x' : ℝ} (hk : 0 < k)
    (hkk : k < k') (hx : IsReservationValue ν 1 k x) (hx' : IsReservationValue ν 1 k' x') :
    ∫ ω, payoff 1 k' (bestOffer X) (reservationRule X x') ω ∂μ <
      ∫ ω, payoff 1 k X (reservationRule X x) ω ∂μ := by
  have h := isOfferSequence_natural hX hind hmap
  have := h.isProbabilityMeasure
  rw [h.integral_payoff_bestOffer_reservationRule hν hx' zero_le_one le_rfl (.inr (hk.trans hkk)),
    h.integral_payoff_reservationRule hν hx zero_le_one le_rfl (.inr hk)]
  exact hx'.lt_of_cost_lt hx hν zero_le_one le_rfl (.inr hk) hkk

-- Buyers want one unit and pay at most two dollars, and each unit costs one dollar. Then all stores
-- ask two dollars, for each positive cost of a visit.
example {T : Type*} [MeasurableSpace T] {G : Measure T} [IsProbabilityMeasure G] {P : T → ℝ}
    {k x : ℝ} (hk : 0 < k)
    (h : (SearchMarket.mk (Set.Iic 2) (fun p => 2 - p) (fun _ : T => fun p => p - 1) k).IsEquilibrium
      G P x) : P =ᵐ[G] fun _ => 2 := by
  refine ((SearchMarket.isEquilibrium_iff_monopoly (π := fun p => p - 1) (fun _ => rfl) hk
    Set.ordConnected_Iic (fun p _ q _ hpq => ?_) (Continuous.continuousOn (by fun_prop))
    (Set.mem_Iic.2 le_rfl) (fun p _ q _ hpq => ?_) (fun p hp hne => ?_) (by norm_num)).1 h).1
  · dsimp only
    linarith
  · dsimp only
    linarith
  · linarith [lt_of_le_of_ne (Set.mem_Iic.1 hp) hne]

-- If half of the buyers see two prices, then one third of the highest price is the lowest price.
example {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : IsPriceEquilibrium μ 0 1 (1 / 2)) :
    μ.real (Set.Ioi (1 / 3)) = 1 := by
  rw [(isPriceEquilibrium_iff one_pos (by norm_num) (by norm_num)).1 h,
    priceLaw_real_Ioi (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- This is an equilibrium for the buyers if a second price costs about a tenth of the highest price.
example : IsSampleEquilibrium (priceLaw 0 1 (1 / 2)) 0 1 (Real.log 3 - 1) (1 / 2) := by
  refine (isSampleEquilibrium_iff one_pos (by norm_num) (by norm_num)).2 ⟨rfl, ?_⟩
  norm_num [spreadGain]
  ring

-- A unit is worth `8` to a buyer, and a message costs `1`. Then one buyer out of `8` receives none.
example {A : Measure ℝ} [IsFiniteMeasure A] (h : IsAdEquilibrium A 8 1 0) :
    Real.exp (-A.real Set.univ) = 1 / 8 := by
  rw [h.exp_neg_measureReal_univ one_pos (by norm_num), sub_zero]

-- There are `log 2` messages per buyer with a price of at most `2`, and none below `1`.
example {A : Measure ℝ} [IsFiniteMeasure A] (h : IsAdEquilibrium A 8 1 0) :
    A.real (Set.Iic 2) = Real.log 2 ∧ A.real (Set.Iic 1) = 0 := by
  rw [(isAdEquilibrium_iff one_pos (by norm_num)).1 h, adLaw_real_Iic one_pos (by norm_num),
    adLaw_real_Iic one_pos (by norm_num)]
  norm_num
  exact Real.log_nonneg one_le_two

-- There are twice as many buyers as sellers, and offers follow quickly. Then sellers get two thirds.
example : Tendsto (fun δ => marketShare δ (fun i => if i then 1 / 10 else 1 / 20) true) (nhds 1)
    (nhds (2 / 3)) := by
  convert tendsto_marketShare (m := fun i => if i then 1 / 10 else 1 / 20)
    (fun i => by cases i <;> norm_num) true using 2
  norm_num

-- If all agents meet a new partner in each period, then both types get one half on average.
example {σ : MarketPlan} {w : Bool → ℝ} (h : IsMarketEquilibrium σ (1 / 2) 1 w) (i : Bool) :
    w i = 1 / 2 := by
  rw [(h.eq_marketShare (by norm_num) (by norm_num) (fun _ => one_pos) (fun _ => le_rfl) i).1]
  norm_num [marketShare]

end Search

section Implementation

open BayesianDomain

-- One good for three players: everybody always wants it. So only the two conditions matter.
example {T : Fin 3 → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {D : BayesianDomain (Fin 3) T (Fin 3)} (hD : D.IsDiffuse)
    (hu : ∀ t i a, D.utility t i a = if a = i then 1 else 0) {f : (∀ i, T i) → Fin 3}
    (h₁ : D.IsIncentiveCompatible f) (h₂ : D.IsBayesianMonotonic {f}) :
    ∃ M : Mechanism.{0, 0, 0} (Fin 3) (Fin 3), D.Implements M {f} := by
  refine ⟨_, h₂.implements_objectionMechanism (by simp) hD (fun i _ => ⟨i, fun t _ a => ?_⟩)
    (fun t i j hij a => ?_) h₁⟩
  · simp only [hu]
    split_ifs <;> simp_all
  · rcases eq_or_ne a i with rfl | ha
    · exact ⟨j, .inr (by simp [hu, hij])⟩
    · exact ⟨i, .inl (by simp [hu, ha])⟩

end Implementation

section Mediation

open BayesianGame Convexity

-- An equilibrium without communication is the case of a machine that says nothing. So it is
-- incentive compatible to let a mediator simulate it.
example {N : Type*} [Fintype N] [DecidableEq N] {T A : N → Type*} [∀ i, DecidableEq (T i)]
    (p : StdSimplex ℝ (∀ i, T i)) (u : (∀ i, T i) → (∀ i, A i) → N → ℝ)
    (σ : ∀ i, T i → StdSimplex ℝ (Unit × (Unit → A i)))
    (h : (withMachine p u fun _ => .single fun _ => ()).IsBayesianEquilibrium σ) :
    IsIncentiveCompatiblePlan p u (simulate (fun _ => .single fun _ => ()) σ) :=
  isIncentiveCompatiblePlan_simulate h

end Mediation

section EquilibriumConditions

open ActionBeliefs Convexity

-- If there is only one state, then two rational players play an equilibrium.
example {S : Fin 2 → Type*} (M : ActionBeliefs (Fin 2) S Unit) (h : ∀ i, M.IsRational i ()) :
    (M.game ()).IsNashEquilibrium (M.act ()) :=
  isNashEquilibrium_act h fun _ _ _ => rfl

-- Two players who know the game and the conjectures have an equilibrium in mind.
example {Y : Type*} {S : Fin 2 → Type*} (M : ActionBeliefs (Fin 2) S Y) (ω : Y)
    (hg : ∀ ω', M.payoff ω' = M.payoff ω) (hr : ∀ i ω', M.IsRational i ω')
    (hc : ∀ i ω', M.conjecture i ω' = M.conjecture i ω) :
    (M.game ω).mixedExtension.IsNashEquilibrium fun j => M.conjectureAbout (1 - j) ω j := by
  refine isNashEquilibrium_of_card_eq_two (by simp) (fun _ ω' _ => hg ω')
    (fun _ j ω' _ => hr j ω') (fun _ j ω' _ => hc j ω') fun i j hij => ?_
  rw [show i = 1 - j by omega]

end EquilibriumConditions

section Sales

open MeasureTheory Search Set

-- With random sales, no shop earns more than from its own buyers alone.
example {N : Type*} [Fintype N] [Nontrivial N] {c v u m p : ℝ} (hcv : c < v) (hu : 0 < u)
    (hm : 0 < m) (h₁ : c + u * (v - c) / (u + m) ≤ p) (h₂ : p ≤ v) :
    (p - c) * (u + m * (salesLaw N hcv.le u m : Measure (Icc c v)).real {x | p < (x : ℝ)} ^
      (Fintype.card N - 1)) ≤ (v - c) * u :=
  (mul_add_mul_salesLaw_pow hcv hu hm h₁ h₂).le.trans_eq (mul_comm _ _)

-- There is exactly one equilibrium with one law for all shops.
example {N : Type*} [Fintype N] [DecidableEq N] [Nontrivial N] {c v u m : ℝ} (hcv : c < v)
    (hu : 0 < u) (hm : 0 < m) : ∃! μ : ProbabilityMeasure (Icc c v),
      (salesGame N c v u m).measureExtension.IsNashEquilibrium fun _ => μ :=
  ⟨_, (isNashEquilibrium_salesGame_iff hcv hu hm _).2 rfl,
    fun μ h => (isNashEquilibrium_salesGame_iff hcv hu hm μ).1 h⟩

end Sales

section InformationErrors

open Convexity

-- A person with a partition never loses from more information.
example {Ω A : Type*} [Finite Ω] {r r' : Setoid Ω} (h : r ≤ r') {p : StdSimplex ℝ Ω}
    {u : A → Ω → ℝ} {f g : Ω → A} (hf : IsOptimalRule (fun ω => {ω' | r ω ω'}) p u f)
    (hg : ∀ ω ω', r' ω ω' → g ω = g ω') :
    (p.iConvexComb fun ω => u (g ω) ω) ≤ p.iConvexComb fun ω => u (f ω) ω :=
  hf.iConvexComb_le (isNondeluded_setoid r) (knowsThatKnows_setoid r) (isNested_setoid r)
    (fun _ _ h' => h h') hg

-- A person who excludes the true state can lose from information.
example : ∃ (p : StdSimplex ℝ Bool) (u : Bool → Bool → ℝ) (f g : Bool → Bool),
    IsOptimalRule (fun ω => {!ω}) p u f ∧ IsOptimalRule (fun _ => Set.univ) p u g ∧
      (p.iConvexComb fun ω => u (f ω) ω) < p.iConvexComb fun ω => u (g ω) ω := by
  obtain ⟨p, -, u, f, g, hf, hg, h⟩ := exists_isOptimalRule_lt (P := fun ω : Bool => {!ω})
    (r := ⊤) (fun _ _ _ => trivial) fun h => by simpa using h.1 true
  exact ⟨p, u, f, g, hf, by simpa using hg, h⟩

end InformationErrors

section GlobalGame

open MeasureTheory

-- With noise, two equilibria agree for all numbers, except at one half of the payoff.
example {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : Integrable id μ)
    (h0 : ∫ x, x ∂μ = 0) {κ : ℝ} (hκ : 0 < κ) {s t : Bool → ℝ → ℝ}
    (hs : IsNoisyEquilibrium μ κ s) (ht : IsNoisyEquilibrium μ κ t) (i : Bool) {y : ℝ}
    (hy : y ≠ κ / 2) : s i y = t i y := by
  rcases hy.lt_or_gt with h | h
  · rw [(hs.eq_one_and_eq_zero hμ h0 hκ i).1 y h, (ht.eq_one_and_eq_zero hμ h0 hκ i).1 y h]
  · rw [(hs.eq_one_and_eq_zero hμ h0 hκ i).2 y h, (ht.eq_one_and_eq_zero hμ h0 hκ i).2 y h]

end GlobalGame

section CommonActions

open Convexity

-- It cannot be common knowledge that one player accepts a bet and another one does not, if both
-- have the same prior.
example {N Ω : Type*} [Finite Ω] {F : N → Setoid Ω} {p : StdSimplex ℝ Ω} {x : Ω → ℝ}
    {a : N → Prop} {ω : Ω} (h : ∀ i, IsCommonKnowledge F
      {ω' | (0 < p.iConvexComb ({y | F i ω' y}.indicator x)) = a i} ω) (i j : N) : a i = a j :=
  (isSureThing_expectation_pos p x).eq_of_isCommonKnowledge h i j

end CommonActions

section CommonPBelief

open Convexity

-- If it is a common 99 %-belief what two players with the same prior expect, then their
-- expectations differ by at most one percent.
example {N Ω : Type*} {p : StdSimplex ℝ Ω} {F : N → Setoid Ω} {f : Ω → ℝ} {a : N → ℝ} {ω : Ω}
    (hω : 0 < p.weights ω) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    (h : IsCommonPBelief (99 / 100) (fun _ => p) F {x | ∀ i, posteriorMean p (F i) f x = a i} ω)
    (i j : N) : |a i - a j| ≤ 1 / 100 :=
  (h.abs_sub_le hω (by norm_num) hf₀ hf₁ i j).trans (by norm_num)

end CommonPBelief

section Jury

open Jury

-- With 101 sincere jurors whose signals are right in 80 % of the cases, the majority convicts less
-- than 2 % of the innocent defendants.
example : convictionProb (4 / 5) 51 (fun _ : Fin 101 => sincere) false ≤ 1 / 50 :=
  (errors_sincere_le (m := 50) (by norm_num) (by norm_num) (by simp)).1.trans (by norm_num)

end Jury

section JuryThreshold

open Jury

-- Two jurors, and one vote is enough. There is exactly one equilibrium that uses the signals.
example : ∃! x : Bool → unitInterval,
    (game (Fin 2) (3 / 4) 1).IsNashEquilibrium (fun _ => x) ∧ x true ≠ x false :=
  existsUnique_isNashEquilibrium_threshold (a := 0) (b := 1) (by norm_num) (by norm_num) (by simp)

end JuryThreshold

section Parliament

open Parliament

-- If the committee has the ideal outcome 1 / 2, then the parliament loses at least 1 / 12 under the
-- open rule. This is also the loss without any message.
example {M : Type*} {m : ℝ → M} {r : M → ℝ} (h : IsOpenRuleEquilibrium (1 / 2) m r) :
    1 / 12 ≤ floorLoss fun t => r (m t) :=
  (by norm_num : (1 / 12 : ℝ) ≤ (1 / 2 - (1 / 2) ^ 2) / 3).trans h.le_floorLoss

end Parliament

section IteratedExpectations

open BeliefSpace Convexity Filter Topology

-- With a common prior, two orders of the players lead to the same limit.
example {N Y : Type*} [Finite N] [Finite Y] {M : BeliefSpace N Y} {p : StdSimplex ℝ Y}
    (hp : M.IsConsistent p) (h : ∀ i ω, ω ∈ M.possible i ω)
    (hY : ∀ Z : Set Y, Z.Nonempty → M.IsSubspace Z → Z = Set.univ) {s t : ℕ → N}
    (hs : ∀ i, ∃ᶠ n in atTop, s n = i) (ht : ∀ i, ∃ᶠ n in atTop, t n = i) (y : Y → ℝ) (ω : Y) :
    Tendsto (fun n => M.iteratedExpectation s y n ω - M.iteratedExpectation t y n ω) atTop
      (𝓝 0) := by
  simpa using (hp.tendsto_iteratedExpectation h hY hs y ω).sub
    (hp.tendsto_iteratedExpectation h hY ht y ω)

end IteratedExpectations

section RegressionGame

open MeasureTheory in
-- The usual linear regression: the functions of `x` are `1` and `x`.
example {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (h : SameMoments (fun (i : Fin 2) (x : ℝ) => x ^ (i : ℕ)) ν ν) :
    ∃ a b r : ℝ, ∀ ν', SameMoments (fun (i : Fin 2) (x : ℝ) => x ^ (i : ℕ)) ν ν' →
      ∫ z, (a + b * z.1 - z.2) ^ 2 ∂ν' = r := by
  obtain ⟨c, r, hr, -⟩ := exists_minimax_regression (fun i => by fun_prop) h
  exact ⟨c 0, c 1, r, fun ν' h' => by simpa using hr ν' h'⟩

end RegressionGame
