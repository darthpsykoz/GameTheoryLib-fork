import GameTheoryLib.Information
import GameTheoryLib.Examples.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section BiasedAdvice

open GameTheoryLib.Examples.BiasedAdvice

-- The best experiment gives the sender at least as much as the advice.
example : (-79 / 150 : ℝ) ≤ concaveEnvelope game.senderValue prior := by
  rw [← sender_payoffs.1]
  refine le_of_eq_of_le ?_ isCheapTalkEquilibrium_advice.le_concaveEnvelope
  refine Convexity.iConvexComb_congr fun ω _ => ?_
  rw [Experiment.postprocess, ← Convexity.iConvexComb_assoc]
  simp only [Experiment.deterministic, Convexity.iConvexComb_single]

end BiasedAdvice

section BinarySensor

open GameTheoryLib.Examples.BinarySensor Experiment

variable (ε η : Set.Icc (0 : ℝ) (1 / 2))

example (θ : Bool) : (sensor ε θ).weights (!θ) = ε.val := by
  cases θ <;> simp

example (θ : Bool) : (sensor ε).risk loss (deterministic id) θ = ε.val :=
  risk_copy ε θ

-- This lower bound covers every randomized rule, including a biased coin.
example (δ : Experiment Bool Bool) : ε.val ≤ (sensor ε).avgRisk loss .barycenter δ := by
  rw [avgRisk_eq]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ε.property.2)
    (add_nonneg ((δ false).weights_nonneg _) ((δ true).weights_nonneg _)))

example : (sensor ε).bayesRisk loss .barycenter ≤
    ((sensor ε).postprocess (sensor η)).bayesRisk loss .barycenter := by
  rw [sensor_postprocess, bayesRisk_eq, bayesRisk_eq, EReal.coe_le_coe_iff]
  exact le_crossover ε η

example (hε : ε.val < 1 / 2) (hη : 0 < η.val) :
    (sensor ε).minimaxRisk loss < ((sensor ε).postprocess (sensor η)).minimaxRisk loss := by
  rw [sensor_postprocess, minimaxRisk_eq, minimaxRisk_eq, EReal.coe_lt_coe_iff]
  exact lt_crossover ε η hε hη

-- Two independent one-quarter flips give error three eighths.
example :
    let P := sensor ⟨1 / 4, by norm_num⟩
    (P.postprocess P).bayesRisk loss .barycenter = ((3 / 8 : ℝ) : EReal) := by
  dsimp only
  rw [sensor_postprocess, bayesRisk_eq, EReal.coe_eq_coe_iff]
  norm_num [crossover]

-- Even a perfect sensor becomes uninformative after a fair flip.
example : ((sensor ⟨0, by norm_num⟩).postprocess (sensor ⟨1 / 2, by norm_num⟩)).minimaxRisk loss =
    ((1 / 2 : ℝ) : EReal) := by
  rw [sensor_postprocess, minimaxRisk_eq, EReal.coe_eq_coe_iff]
  norm_num [crossover]

end BinarySensor

section BloodTest

open GameTheoryLib.Examples.BloodTest

-- The doctor would be better off without the tests.
example : (prior.iConvexComb fun ω => value (ω.1 || ω.2) ω) <
    prior.iConvexComb fun ω => value false ω := by
  rw [iConvexComb_goodNews]
  norm_num [value]

end BloodTest

section CarrierPigeon

open GameTheoryLib.Examples.CarrierPigeon

-- No channel, noisy or not, gives the sender more than `8 / 5` in the state `0`.
example {M M' : Type*} {κ : Experiment M M'} {σ : Experiment (Fin 2) M}
    {ρ : Experiment M' (Fin 3)} (h : game.IsNoisyTalkEquilibrium prior κ σ ρ) :
    ((σ.postprocess κ).postprocess ρ 0).iConvexComb (game.senderPayoff 0) ≤ 8 / 5 :=
  senderPayoff_le h.isMediated

end CarrierPigeon

section CautiousBidders

open GameTheoryLib.Examples.CautiousBidders GameTheoryLib.Examples.UniformAuction SealedBidAuction

-- With the square root as utility, the value 1 bids two thirds, and the seller earns 4 / 9.
example : powerBid (1 / 2) (fun _ : Fin 2 => uniform) 0 1 = 2 / 3 ∧
    (firstPrice equalTieRule).revenue (fun _ : Fin 2 => uniform)
      (powerBid (1 / 2) fun _ => uniform) = 4 / 9 := by
  rw [powerBid_eq (by norm_num) 0 (by simp), revenue_eq isHighestBidRule_equalTieRule (by norm_num)]
  norm_num

end CautiousBidders

section DoubleAuction

open MeasureTheory DoubleAuction UniformAuction

-- A seller with the value `0` offers `1 / 4`, and a buyer with the value `1` offers `3 / 4`.
example : sellerOffer 0 = 1 / 4 ∧ buyerOffer 1 = 3 / 4 := by
  norm_num [sellerOffer, buyerOffer]

-- Efficient trade has the mean gain `1 / 6`, so it is not possible.
example (hp : IsTradeRule (fun _ => 0) (fun _ => 1) (tradeAbove 0)) :
    ¬ IsPossibleTrade (fun _ => uniform) (fun _ => 0) (fun _ => 1) (tradeAbove 0) := by
  intro h
  have h₁ := integral_gain_le hp h
  rw [integral_gain_zero] at h₁
  norm_num at h₁

end DoubleAuction

section DoubleOrNothing

open GameTheoryLib.Examples.DoubleOrNothing

-- The split with the best average is not the best one for the long run.
example : ¬ IsLogOptimal coin payout (.single 0) := fun h =>
  (one_lt_growthFactor.trans_le (h coin)).not_ge (growthFactor_all_in.trans_le zero_le_one)

end DoubleOrNothing

section ElectronicMail

open GameTheoryLib.Examples.ElectronicMail

-- The numbers of the source with `M = 2` and `L = 3`. One message in a thousand is lost. After a
-- hundred messages, the players still choose `A`.
example (σ : Bool → ℕ → Convexity.StdSimplex ℝ Bool)
    (hσ : (game (mail (1 / 4) (1 / 1000)) (mail_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) 3 2 fun i u => if i = u then 0 else 1).IsBayesianEquilibrium σ)
    (i : Bool) : σ i 50 = .single true := by
  refine (isBayesianEquilibrium_iff_of_pos (by norm_num) (by norm_num)
    (fun i u => by split_ifs <;> norm_num) (by simp) (fun n => ?_) σ).1 hσ i 50
  have h := mail_succ_lt (p := 1 / 4) (ε := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) n
  have h' := mail_pos (p := 1 / 4) (ε := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) n
  linarith

end ElectronicMail

section ExtraMessage

open GameTheoryLib.Examples.ExtraMessage

-- By the general theorem, somebody can object to each wrong outcome.
example : domain.IsBayesianMonotonic {goal} := implements_rules.isBayesianMonotonic

end ExtraMessage

section IncompatibleBeliefs

open IncompatibleBeliefs

-- Both types of the first player expect a positive payoff.
example : 0 < game.interimPayoff profile 0 0 ∧ 0 < game.interimPayoff profile 0 1 := by
  rw [interimPayoff_profile, interimPayoff_profile]
  norm_num

end IncompatibleBeliefs

section KnownGain

open KnownGain

-- The values are between two and three. The seller gets two at once, also from patient buyers.
example : IsStationaryEquilibrium (law 2 3) 3 (99 / 100) (accept 2 (99 / 100)) (price 2)
    (profit 2 3) ∧ price 2 3 = 2 ∧ profit 2 3 3 = 2 :=
  ⟨isStationaryEquilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    price_eq (by norm_num), profit_eq (by norm_num)⟩

end KnownGain

section Lemons

open GameTheoryLib.Examples.Lemons UniformAuction MeasureTheory Set

-- A car is worth 50% more to the buyer, but the market still breaks down.
example {p x : ℝ → ℝ} (h : IsPossibleSale uniform 0 1 (fun s => 3 / 2 * s) p x) : p 1 = 0 :=
  eq_zero_of_lt_two (by norm_num) h 1 ⟨one_pos, le_rfl⟩

-- If a car is worth three times as much to the buyer, then all cars can be sold.
example : ∃ x, IsPossibleSale uniform 0 1 (fun s => 3 * s) (fun _ => 1) x :=
  exists_alwaysSell_iff.2 (by norm_num)

end Lemons

section LyingSensor

open GameTheoryLib.Examples.LyingSensor

-- If all good sensors see a danger, then all good sensors report an alarm after two rounds.
example (b : ℕ → Fin 4 → Fin 4 → (reportProtocol (Fin 4) false 1).Message) (i : Fin 4)
    (hi : i ≠ 3) :
    (reportProtocol (Fin 4) false 1).decide i ((reportProtocol (Fin 4) false 1).run {3}
      (fun j => Decidable.decide (j ≠ 3)) b 2 i) = true :=
  reachesAgreement_four.1.decide_eq (by simp) (fun j hj => by simpa using hj) (by simpa using hi)

end LyingSensor

section OneMessage

open GameTheoryLib.Examples.OneMessage

-- If it is ten times as bad to go alone as it is good to meet, then the friends do not meet.
example : ¬ IsInformationEquilibrium (fun i ω => {ω' | info i ω ω'}) (fun _ => prior) (payoff 10)
    fun ω i => if i then decide (ω ≠ 0) else decide (ω = 2) := by
  rw [OneMessage.isInformationEquilibrium_iff]
  norm_num

end OneMessage

section PatientBuyers

open GameTheoryLib.Examples.PatientBuyers UniformAuction MeasureTheory

-- For the discount factor `3 / 4`, the first price is `1 / 3` and the profit is `1 / 6`.
example : IsStationaryEquilibrium uniform 1 (3 / 4) (accept (1 / 2)) (price (1 / 2))
    (profit (1 / 2)) ∧ price (1 / 2) 1 = 1 / 3 ∧ profit (1 / 2) 1 = 1 / 6 := by
  have h₁ := isStationaryEquilibrium_sq (s := 1 / 2) (by norm_num) (by norm_num)
  have h₂ : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
  rw [h₂] at h₁
  exact ⟨h₁, by norm_num [price], by norm_num [profit]⟩

-- If nobody waits, then the seller gets the profit of the best fixed price.
example : profit 1 1 = 1 / 2 * uniform.real (Set.Ici (1 / 2)) := by
  rw [profit_half]
  norm_num [profit]

-- For very patient players, each simple equilibrium for uniform values has a low first price.
example : ∃ δ₀ < 1, ∀ δ ∈ Set.Ioo δ₀ 1, ∀ A σ V : ℝ → ℝ,
    IsStationaryEquilibrium uniform 1 δ A σ V → MonotoneOn A (Set.Icc 0 1) →
      (∀ w ∈ Set.Icc 0 1, 0 ≤ σ w) → σ 1 ≤ 1 / 100 := by
  have hlow : ∀ t > (0 : ℝ), 0 < uniform (Set.Iic t) := fun t ht =>
    (uniform_Ioo_pos 0 (by simp) (min t 1) ⟨le_min ht.le zero_le_one, min_le_right _ _⟩
      (lt_min ht zero_lt_one)).trans_le
        (measure_mono fun v hv => hv.2.le.trans (min_le_left _ _))
  obtain ⟨δ₀, h₁, -, h⟩ := coase_conjecture (ν := uniform) (b := 1) (l := 0) le_rfl
    (ae_restrict_mem measurableSet_Icc) hlow (ε := 1 / 100) (by norm_num)
  refine ⟨δ₀, h₁, fun δ hδ A σ V hE hA hσ => ?_⟩
  have h₂ := (h δ hδ A σ V hE hA hσ).1 1 ⟨by norm_num, le_rfl⟩
  linarith

end PatientBuyers

section PickySearcher

open Search PickySearcher

-- If each search costs one quarter, then the searcher only accepts offers of at least one half.
example {x : ℝ} (hx : expectedGain coin x = 1 / 4) : x = 1 / 2 := by
  have h := isReservationValue_coin (k := 1 / 4) (by norm_num) (by norm_num)
  have h₁ := isReservationValue_one_iff.1 h
  norm_num at h₁
  rcases lt_trichotomy x (1 / 2) with hlt | heq | hgt
  · have := expectedGain_lt integrable_coin hlt (by rw [h₁]; norm_num)
    linarith
  · exact heq
  · have := expectedGain_lt integrable_coin hgt (by rw [hx]; norm_num)
    linarith

end PickySearcher

section PricesWithSearch

open MeasureTheory PricesWithSearch

-- A tiny cost of the search does not make the price lower.
example {P : Unit → ℝ} {x : ℝ}
    (h : (market (fun _ : Unit => 0) (1 / 1000)).IsEquilibrium (Measure.dirac ()) P x) :
    P () = 1 / 2 := by
  have h₁ := ((isEquilibrium_equalSellers_iff (by norm_num)).1 h).1
  rw [Filter.EventuallyEq, ae_dirac_eq] at h₁
  exact h₁

end PricesWithSearch

section PrivateCost

open GameTheoryLib.Examples.PrivateCost

-- No firm loses on average if the cost becomes public.
example (i : TwoPlayer) : equilibriumPayoff costs i ≤
    (equilibriumPayoff (fun _ => costs true) i + equilibriumPayoff (fun _ => costs false) i) / 2 :=
  private_le_public (fun s => by cases s <;> norm_num [costs])
    (fun s => by cases s <;> norm_num [costs]) i

end PrivateCost

section PrivateMatrix

open GameTheoryLib.Examples.PrivateMatrix

-- The equilibria are not unique.
example : ∃ x x' y, x ≠ x' ∧ game.IsBayesianEquilibrium (BayesianGame.oneSidedProfile x y) ∧
    game.IsBayesianEquilibrium (BayesianGame.oneSidedProfile x' y) := by
  let x (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) : MixedStrategy Bool :=
    .duple true false hs ht h
  refine ⟨fun b => cond b (x (1 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num))
      (.single false), fun b => cond b (x (4 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num))
      (.single true), x (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num), fun h => ?_,
    isBayesianEquilibrium_iff.mpr ?_, isBayesianEquilibrium_iff.mpr ?_⟩
  · have h' := congrArg (fun f => (f false).weights true) h
    simp [Convexity.StdSimplex.weights_single] at h'
  · norm_num [x, Convexity.StdSimplex.duple]
  · norm_num [x, Convexity.StdSimplex.duple]

end PrivateMatrix

section Prosecutor

open GameTheoryLib.Examples.Prosecutor

-- Three of ten accused are guilty, and the judge convicts six of ten.
example (μ : Convexity.StdSimplex ℝ (Fin 2)) (h : μ.weights 1 = 3 / 10) :
    concaveEnvelope game.senderValue μ = 3 / 5 ∧ game.senderValue μ = 0 := by
  rw [concaveEnvelope_eq μ (by rw [h]; norm_num), senderValue_eq, h]
  norm_num

end Prosecutor

section ReservePrice

open GameTheoryLib.Examples.ReservePrice GameTheoryLib.Examples.UniformAuction SealedBidAuction

-- With three buyers, the fee 1 / 8 raises the revenue from 1 / 2 to 17 / 32.
example : (secondPriceFee (1 / 8) equalTieRule).revenue (fun _ : Fin 3 => uniform)
      (fun _ => feeBid (1 / 2)) = 17 / 32 ∧
    (secondPriceReserve 0 equalTieRule).revenue (fun _ : Fin 3 => uniform) (fun _ v => v) =
      1 / 2 := by
  have h := revenue_secondPriceFee_eq (N := Fin 3) isHighestBidRule_equalTieRule
  rw [Fintype.card_fin] at h
  rw [revenue_secondPriceReserve_eq isHighestBidRule_equalTieRule (by simp), Fintype.card_fin,
    show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, h]
  norm_num [revenueOf]

end ReservePrice

section SecretVeto

open GameTheoryLib.Examples.SecretVeto

-- One share alone is possible for all secrets.
example (i : Fin 3) (s : ZMod 5) :
    ∃ c : Fin 1 → ZMod 5, secretShare point s c i = secretShare point 4 (fun _ : Fin 1 => 2) i := by
  obtain ⟨c, hc⟩ := exists_secretShare_eq point_injective point_ne_zero (T := {i}) (t := 1)
    (by simp) s (secretShare point 4 (fun _ : Fin 1 => 2))
  exact ⟨c, hc i (Finset.mem_singleton_self i)⟩

end SecretVeto

section SharedMistake

open SharedMistake

-- If it is dry, then the states that matter for the two players are disjoint.
example : Disjoint (space.minimalFor true .dry) (space.minimalFor false .dry) := by
  rw [minimalFor_dry, minimalFor_dry, Set.disjoint_singleton]
  exact fun h => Weather.noConfusion h

end SharedMistake

section StationRing

open GameTheoryLib.Examples.StationRing

-- Two stations can always leave the dense network, and the others are still connected.
example {S : Finset (Fin 6)} (hS : S.card ≤ 2) : (dense.induce {i | i ∉ S}).Preconnected := by
  obtain ⟨P, hP, h⟩ := exists_dense
  exact h.preconnected hP (by simpa using hS)

end StationRing

section SuspiciousReading

open GameTheoryLib.Examples.SuspiciousReading InspectionPayoffs

-- The inspector does not gain from stricter tests, although violations occur.
example : ∃ φ q r, payoffs.IsEquilibrium legal illegal φ q r ∧ φ 1 < 1 ∧ 0 < q := by
  obtain ⟨φ, q, r, h⟩ := exists_isEquilibrium payoffs legal illegal
  obtain ⟨-, h₁, h₂⟩ := (isEquilibrium_iff_eq φ q r).mp h
  refine ⟨φ, q, r, h, Subtype.coe_lt_coe.mp ?_, Subtype.coe_lt_coe.mp ?_⟩
  · rw [h₁]
    norm_num
  · rw [h₂]
    norm_num

end SuspiciousReading

section Teams

open GameTheoryLib.Examples TeamEstimation

example (γ : Bool → Bool → ℝ) : 7 ≤ binary.expectedCost γ := by
  rw [← expectedCost_estimate]
  exact isMinOn_iff.mp estimate_isTeamOptimal.2 γ (fun _ => Set.mem_univ _)

example (γ : Bool → Bool → ℝ) (h : binary.IsTeamOptimal γ) (i : Bool) :
    γ i true = 2 := by
  rw [(binary_isTeamOptimal_iff γ).mp h]
  rfl

-- With only the low bit observed, the very same rule remains optimal for
-- a zero target. The high-bit contribution of two is entirely unconstrained.
example : (TeamEstimation.team (Y := fun _ => Bool) (.single ()) (fun _ _ => false)
    (fun _ => 0) 1).IsTeamOptimal estimate := by
  apply (TeamEstimation.isTeamOptimal_iff _ _ _ (fun _ => zero_le_one) estimate).mpr
  intro i y hy
  cases y
  · simp [conditionalMean, estimate]
  · simp [eventWeight, Set.indicator] at hy

example : NonconvexTeam.team.IsPersonByPersonOptimal 0 ∧
    ¬ NonconvexTeam.team.IsTeamOptimal 0 :=
  ⟨NonconvexTeam.zero_isPersonByPersonOptimal, NonconvexTeam.zero_not_isTeamOptimal⟩

example (γ : Bool → Unit → ℝ) (i : Bool) :
    ConvexOn ℝ Set.univ (fun δ => NonconvexTeam.team.expectedCost (Function.update γ i δ)) :=
  NonconvexTeam.convexOn_unilateral γ i

example : ¬ ConvexOn ℝ NonconvexTeam.team.feasible NonconvexTeam.team.expectedCost :=
  NonconvexTeam.not_convexOn_expectedCost

end Teams

section TwoAnnouncements

open GameTheoryLib.Examples.TwoAnnouncements

-- The announcements change the belief of the first player from one third to certainty.
example : posteriorMean prior (info 0) event 2 <
    posteriorMean prior ((announce prior event)^[2] info 0) event 2 := by
  rw [posteriorMean_info.1, posteriorMean_second]
  norm_num

end TwoAnnouncements

section TwoEnvelopes

open GameTheoryLib.Examples.TwoEnvelopes

-- To bet in all states is not an equilibrium.
example : ¬ IsInformationEquilibrium info (fun _ => prior) payoff fun _ _ => true := by
  rw [isInformationEquilibrium_iff]
  exact fun h => absurd (congrFun (congrFun h (0, true)) true) (by decide)

end TwoEnvelopes

section TwoPartners

open TwoPartners UniformAuction

-- Three quarters are not too much for one partner, but four fifths are.
example : IsEfficientTradePossible (shareChanges ![3 / 4, 1 - 3 / 4]) (fun _ => uniform)
      (fun _ => 0) (fun _ => 1) ∧
    ¬ IsEfficientTradePossible (shareChanges ![4 / 5, 1 - 4 / 5]) (fun _ => uniform)
      (fun _ => 0) (fun _ => 1) := by
  rw [isEfficientTradePossible_iff (by norm_num), isEfficientTradePossible_iff (by norm_num)]
  have h₁ : (3 / 2 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₂ : √3 < (9 / 5 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · rw [abs_of_nonneg (by norm_num)]
    linarith
  · rw [abs_of_nonneg (by norm_num)]
    linarith

end TwoPartners

section TwoProviders

open GameTheoryLib.Examples.TwoProviders

-- If both providers say yes, then both learn that their answers are not different.
example (r : ∀ i, tellAll.Choice i) (i : Fin 2) :
    tellAll.result i true (r i) (tellAll.received (fun _ => true) r tellAll.rounds i) = false :=
  computes_differ (fun _ => true) r i

end TwoProviders

section UniformAuction

open GameTheoryLib.Examples.UniformAuction SealedBidAuction

-- With equal chances for ties, a buyer with the value 1 bids one half and the seller earns 1 / 3.
example : (firstPrice equalTieRule).IsEquilibrium (fun _ : Fin 2 => uniform) (Set.Icc 0 1)
      (firstPriceBid fun _ => uniform) ∧ firstPriceBid (fun _ : Fin 2 => uniform) 0 1 = 1 / 2 ∧
    (firstPrice equalTieRule).revenue (fun _ : Fin 2 => uniform)
      (firstPriceBid fun _ => uniform) = 1 / 3 :=
  ⟨isEquilibrium_firstPrice isHighestBidRule_equalTieRule isValueSpace uniform_Ioo_pos,
    firstPriceBid_eq 0 (by simp), revenue_firstPrice_eq_third isHighestBidRule_equalTieRule⟩

end UniformAuction

section UnsharedNews

open GameTheoryLib.Examples.UnsharedNews

-- Not every sender with information to share benefits from persuasion.
example : ¬ ∀ (G : PersuasionGame (Fin 2) (Fin 3)) (μ : Convexity.StdSimplex ℝ (Fin 2)) (a : Fin 3),
    G.IsBestResponse μ a → (μ.iConvexComb fun ω => G.senderPayoff ω a) = G.senderValue μ →
    (∃ ν : Convexity.StdSimplex ℝ (Fin 2),
      (ν.iConvexComb fun ω => G.senderPayoff ω a) < G.senderValue ν) →
    ∃ P : Experiment (Fin 2) (Fin 3), G.IsOptimalRule μ P id ∧
      G.senderValue μ < G.expectedSenderPayoff μ P id := by
  intro H
  obtain ⟨P, hP, h⟩ := H game prior 1 isBestResponse_prior.2
    (by rw [senderValue_prior]; exact Convexity.iConvexComb_const prior _) exists_lt_senderValue
  exact h.not_ge (expectedSenderPayoff_le_senderValue hP)

end UnsharedNews

section Warranty

open GameTheoryLib GameTheoryLib.Examples.Warranty SignallingGame

-- If more than half of the cars are good, then the warranty is worse for the good cars too.
example (μ : Convexity.StdSimplex ℝ Bool) (h : 1 / 2 < μ.weights true) :
    (market quality cost).typePayoff (separatingRule 1) (separatingPrice quality 1) true <
      (market quality cost).typePayoff (fun _ => .single 0)
        (fun s => .single (if s = 0 then μ.iConvexComb quality else quality false)) true := by
  rw [typePayoff_separating.2, typePayoff_pooling]
  linarith

-- If two buyers make offers and more than half of the cars are good, then there is no equilibrium.
example (μ : Convexity.StdSimplex ℝ Bool) (hμ : ∀ t, 0 < μ.weights t) (h : 1 / 2 < μ.weights true) :
    ¬ ∃ (m : Fin 2 → Finset (NNReal × ℝ)) (χ : _), IsScreeningEquilibrium μ quality cost m χ :=
  fun he => h.not_ge ((exists_isScreeningEquilibrium_iff_le hμ).1 he)

end Warranty

section TwoBettors

open GameTheoryLib GameTheoryLib.Examples.TwoBettors

-- The conjectures of the bettors do not fit together, although they are common belief. So a common
-- prior would contradict the theorem.
example (P : Convexity.StdSimplex ℝ Bool) (ω : Bool) (hω : P.weights ω ≠ 0) :
    ¬ beliefs.IsConsistent P := fun h =>
  conjectureAbout_ne ω ((ActionBeliefs.conjectures_fit_of_isCommonBelief h hω
    (isCommonBelief_conjecture ω)).2 0 1 2 (by decide) (by decide))

end TwoBettors

section TwoBakeries

open GameTheoryLib GameTheoryLib.Examples.TwoBakeries

-- On one of four days, a bakery asks more than 3.
example : (law : MeasureTheory.Measure (Set.Icc (1 : ℝ) 4)).real {x | 3 < (x : ℝ)} = 1 / 4 := by
  rw [law_gt (by norm_num) (by norm_num)]
  norm_num

-- A bakery without costs asks 5 / 3.
example : Search.privatePrice 1 id 4 1 2 0 = 5 / 3 := by
  rw [privatePrice_eq]
  norm_num

end TwoBakeries

section ThreeJurors

open GameTheoryLib.Examples.ThreeJurors Jury

-- Three jurors make the wrong decision more often if they must agree.
example {x : Bool → unitInterval}
    (h : (game (Fin 3) (4 / 5) 3).IsNashEquilibrium (fun _ => x)) (hx : x true ≠ x false) :
    (game (Fin 3) (4 / 5) 3).payoff (fun _ => x) 0 <
      (game (Fin 3) (4 / 5) 2).payoff (fun _ => sincere) 0 := by
  obtain ⟨h₁, h₂⟩ := errors_unanimity h hx
  obtain ⟨-, h₃, h₄⟩ := errors_majority
  simp only [game]
  linarith

end ThreeJurors

section SixJurors

open GameTheoryLib.Examples.SixJurors Jury

-- If five of six votes are needed, then an innocent defendant gets a vote for conviction from each
-- juror with the probability 3 / 7 instead of 1 / 5.
example {x : Bool → unitInterval}
    (h : (game (Fin 6) (4 / 5) 5).IsNashEquilibrium (fun _ => x)) (hx : x true ≠ x false) :
    voteProb (4 / 5) x false = 3 / 7 := by
  obtain ⟨h₀, h₁⟩ := five_votes.1 ⟨h, hx⟩
  rw [voteProb_eq, Bool.not_false, h₀, h₁]
  norm_num

end SixJurors

section FishingRules

open GameTheoryLib.Examples.FishingRules Parliament

-- For every equilibrium under the open rule, the closed rule saves at least 11 / 750.
example {M : Type*} {m : ℝ → M} {r : M → ℝ} (h : IsOpenRuleEquilibrium (1 / 10) m r) :
    floorLoss (fun t => closedPolicy (-1 / 2) (accepted (1 / 10) (-1 / 2))
      (proposal (1 / 10) (-1 / 2) t)) + 11 / 750 ≤ floorLoss fun t => r (m t) := by
  rw [closed_rule.2]
  linarith [open_rule h]

end FishingRules

section OpenShop

open GameTheoryLib.Examples.OpenShop BeliefSpace

-- Ann gives the probability 2 / 3 to an open shop, and Bob gives 1 / 3 to it. After one hundred
-- steps, these numbers are still the same, and they depend on who begins.
example (ω : Fin 4) :
    (space (2 / 3) (by norm_num)).iteratedExpectation (takeTurns 0) isOpen 100 ω = 2 / 3 ∧
    (space (2 / 3) (by norm_num)).iteratedExpectation (takeTurns 1) isOpen 100 ω = 1 / 3 := by
  rw [iteratedExpectation_isOpen _ 99, iteratedExpectation_isOpen _ 99]
  norm_num [takeTurns]

-- So there is no common prior.
example : ¬ ∃ p, (space (2 / 3) (by norm_num)).IsConsistent p := by
  rw [OpenShop.exists_isConsistent_iff]
  norm_num

end OpenShop

section FourExperiments

open GameTheoryLib.Examples ProportionEstimate

-- After four failures, the estimate is still `1 / 6`.
example : shrinkage 4 0 = 1 / 6 := by
  rw [FourExperiments.shrinkage_four]
  norm_num

end FourExperiments
