import GameTheoryLib.Coalitional
import GameTheoryLib.Examples.Coalitional
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section CoreAxioms

open CoalitionalSolution

-- The other four properties do not give superadditivity.
example : ∃ σ : CoalitionalSolution (Fin 3), IsFeasible σ ∧ IsNonempty σ ∧
    IsIndividuallyRational σ ∧ IsWeaklyConsistent σ ∧ ¬ IsSuperadditive σ :=
  ⟨_, CoreAxioms.without_superadditive⟩

end CoreAxioms

section EdgeworthBox

open GameTheoryLib.Examples.EdgeworthBox

-- The equal prices are also stable for five traders of each kind.
example : (economy.replicate 5).IsStable fun i => share 2 i.1 :=
  (isCompetitive_equal.replicate 5).isStable

end EdgeworthBox

section ExpensivePair

open CoalitionalGame

-- The core of this game is empty, because one unit is missing.
example : ¬ ExpensivePair.game.core.Nonempty := by
  rw [core_nonempty_iff_stableWorth_eq, ExpensivePair.stableWorth_eq]
  simp +decide [ExpensivePair.game]

-- Its prenucleolus takes something from player `2`, so it is not an imputation.
example {x : Fin 3 → ℝ} (hx : x ∈ ExpensivePair.game.prenucleolus) : x 2 < 0 := by
  rw [ExpensivePair.apply_two_of_mem_leastCore (mem_leastCore_of_mem_prenucleolus hx)]
  norm_num

end ExpensivePair

section FixedShares

-- The third player gets nothing in each stable outcome.
example {x : Fin 3 → ℝ} (h : x ∈ FixedShares.game.core) : x 2 = 0 := by
  obtain rfl : x = _ := FixedShares.core_game ▸ h
  rfl

end FixedShares

section Glove

-- An equal division of the unit is not in the core of the glove game.
example : (fun _ => 1 / 3 : Fin 3 → ℚ) ∉ Glove.game.core := by
  rw [Glove.core_eq_singleton, Set.mem_singleton_iff]
  intro h
  have := congrFun h 1
  norm_num at this

-- The owner of the left glove receives four times as much as each other player.
example : Glove.game.shapleyValue 0 = 4 * Glove.game.shapleyValue (K := ℚ) 1 := by
  rw [Glove.shapleyValue_eq]
  norm_num

end Glove

section GloveMarket

-- One left glove and two right gloves, as in the glove game.
example : (GloveMarket.market fun i : Fin 3 => decide (i = 0)).game.core =
    {fun i => if decide (i = 0) then 1 else 0} :=
  GloveMarket.core_eq (by decide)

example : ¬ ∃ m : Market (Fin 3) (Fin 3), m.game = GloveMarket.pairsLose := fun h =>
  GloveMarket.pairsLose_core_nonempty_and_not_isTotallyBalanced.2
    (CoalitionalGame.isTotallyBalanced_iff_exists_market.2 h)

end GloveMarket

section Investment

-- Two players who invest one unit each, at no cost, receive one half each.
example (i : Fin 2) :
    (Investment.coalitionGame (fun _ _ => 0) fun _ => (1 : ℚ)).shapleyValue i = 1 / 2 := by
  rw [Investment.shapleyValue_eq]
  fin_cases i <;> simp [Investment.investmentGame, Finset.univ_fin2]

end Investment

section LimitedGain

open BargainingGame in
-- The Nash solution gives the second player one unit more than equal gains do.
example : LimitedGain.game.nashSolution 1 = LimitedGain.game.proportional 1 1 + 1 := by
  rw [LimitedGain.nashSolution_eq, LimitedGain.proportional_eq]
  norm_num

end LimitedGain

section Majority

-- Dividing the unit equally is an imputation, and any two players would do better alone.
example : (fun _ => 1 / 3 : Fin 3 → ℚ) ∈ Majority.game.imputations := by
  refine ⟨by norm_num [Majority.game], fun i => ?_⟩
  simp [Majority.game]

example (x : Fin 3 → ℝ) : x ∉ Majority.game.core := by
  simp [Majority.core_eq_empty]

end Majority

section ManyTraders

open GameTheoryLib.Examples.ManyTraders MeasureTheory

-- If everybody keeps the own goods, then this is not stable.
example : ¬ economy.IsStableOn traders economy.endowment := by
  intro h
  have h₁ : ∀ᵐ _t ∂traders, False := by
    filter_upwards [(isStableOn_iff.1 h).2] with t ht
    have h₂ := congrFun ht 0
    simp only [economy] at h₂
    split_ifs at h₂ <;> norm_num at h₂
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h₁
  have h₃ := congrArg (fun ν : Measure ℝ => ν Set.univ) h₁
  simp [traders] at h₃

end ManyTraders

section Middleman

open CoalitionalGame

-- Without the second link, the player in the middle receives less.
example : (Majority.game (U := ℝ)).myersonValue Middleman.oneLink 1 <
    (Majority.game (U := ℝ)).myersonValue Middleman.twoLinks 1 := by
  obtain ⟨h₁, h₂⟩ := Middleman.fair_eq ((isFairAllocation_iff _).2 rfl)
  rw [h₁, h₂]
  norm_num

end Middleman

section NashAxioms

open BargainingGame

-- The two players get different payoffs in some symmetric game.
example : ∃ G : BargainingGame (Fin 2), G.IsSymmetric ∧
    ∃ i j, G.weightedNashSolution ![1, 2] i ≠ G.weightedNashSolution ![1, 2] j := by
  have h := NashAxioms.without_symmetry.2
  push Not at h
  exact h

-- The disagreement point is not efficient in this game.
example : ¬ NashAxioms.game.IsEfficient NashAxioms.game.disagreement :=
  NashAxioms.without_efficiency.2.2.2.2

end NashAxioms

section NewFamily

open Assignment

-- The second house costs at most `3` before the new family comes, and at least `3` afterwards.
example {p p' : Fin 3 → ℝ} (h : IsCompetitive (withoutNew NewFamily.value) NewFamily.before p)
    (h' : IsCompetitive NewFamily.value NewFamily.after p') : p 1 ≤ 3 ∧ 3 ≤ p' 1 :=
  ⟨by simpa using (NewFamily.price_mem_Icc h h').1.2 1,
    by simpa using (NewFamily.price_mem_Icc h h').2.1 1⟩

end NewFamily

section OddPlayer

open GameTheoryLib.Examples.OddPlayer

-- With three players, a cost of one sixth for each player is enough.
example : ((pairs.replica (2 * 0 + 3)).weakEpsilonCore (1 / 6)).Nonempty :=
  (weakEpsilonCore_nonempty_iff 0).2 (by norm_num)

end OddPlayer

section PairGame

-- The majority game is the case in which every pair obtains everything.
example : ¬ (PairGame.game (1 : ℝ) 1 1).IsBalanced := by
  rw [PairGame.isBalanced_iff]
  norm_num

-- A pair can have a negative worth.
example : (PairGame.game (1 : ℚ) 1 (-5)).core.Nonempty := by
  rw [PairGame.core_nonempty_iff]
  norm_num

-- For this game, the vector `(2, -1, 0)` from Shapley's formula is not in the core.
example : ![2, -1, 0] ∉ (PairGame.game (0 : ℚ) 0 (-1)).core := by
  have h := PairGame.notMem_core_of_neg (a := (0 : ℚ)) (b := 0) (c := -1) (by norm_num)
  norm_num at h
  exact h

end PairGame

section Parliament

-- The nucleolus can describe a game although no weights are homogeneous.
example : ∃ x ∈ Parliament.six.nucleolus,
    Parliament.six.IsRepresentation (Parliament.six.quota x) x ∧ ¬ Parliament.six.IsHomogeneous x := by
  have h := CoalitionalGame.isRepresentation_majorityGame (q := 5) (by norm_num)
    ![2, 2, 2, 1, 1, 1]
  have hx := Parliament.nucleolus_six.ge rfl
  have h' := Parliament.isStrongVotingGame_six.isRepresentation_of_mem_nucleolus hx h
  exact ⟨_, hx, h', Parliament.not_isHomogeneous_six h'⟩

end Parliament

section Queue

open CoalitionalGame

-- There are two different ways to share the savings such that no coalition can do better.
example : (sequencingGame Queue.time Queue.loss).shapleyValue ∈
      (sequencingGame Queue.time Queue.loss).core ∧
    equalGainSplit Queue.time Queue.loss ∈ (sequencingGame Queue.time Queue.loss).core ∧
    (sequencingGame Queue.time Queue.loss).shapleyValue ≠ equalGainSplit Queue.time Queue.loss := by
  refine ⟨(isConvex_sequencingGame _ _).shapleyValue_mem_core, equalGainSplit_mem_core _ _,
    fun h => ?_⟩
  have := congrFun h 0
  rw [Queue.shapleyValue_eq, Queue.equalGainSplit_eq] at this
  norm_num at this

end Queue

section RandomOrders

open CoalitionalGame

-- The Banzhaf value does not share the worth of all players.
example : ¬ ∀ G : CoalitionalGame (Fin 3) ℝ, ∑ i, G.banzhafValue i = G.worth Finset.univ := by
  intro h
  have := h Majority.game
  simp only [RandomOrders.banzhafValue_majority] at this
  norm_num [Majority.game] at this

end RandomOrders

section RicherOffer

open BargainingGame

-- The Nash solution is not monotone, although both games have the same utopia point.
example : smallOffer.alternatives ⊆ richerOffer.alternatives ∧
    smallOffer.utopia = richerOffer.utopia ∧
    ¬ smallOffer.nashSolution ≤ richerOffer.nashSolution := by
  refine ⟨smallOffer_subset, utopia_offers.1.trans utopia_offers.2.symm, fun h => ?_⟩
  have := h 1
  rw [nashSolution_smallOffer, nashSolution_richerOffer] at this
  norm_num at this

end RicherOffer

section Runway

open CoalitionalGame

-- The two planes that need the whole runway pay 2500, which is less than its cost.
example : (costGame Runway.cost Runway.users).shapleyValue 6 +
    (costGame Runway.cost Runway.users).shapleyValue 7 = 2500 := by
  rw [Runway.shapleyValue_eq]
  change (1250 : ℝ) + 1250 = 2500
  norm_num

end Runway

section SecurityCouncil

-- After the reform, the ratio between the power of the two kinds of members is larger.
example (i : Fin 5) (j : Fin 6) (j' : Fin 10) :
    (SecurityCouncil.council 5 6 2).shapleyValue (.inl i) /
        (SecurityCouncil.council 5 6 2).shapleyValue (.inr j) <
      (SecurityCouncil.council 5 10 4).shapleyValue (.inl i) /
        (SecurityCouncil.council 5 10 4).shapleyValue (.inr j') := by
  rw [(SecurityCouncil.shapleyValue_before i j).1, (SecurityCouncil.shapleyValue_before i j).2,
    (SecurityCouncil.shapleyValue_after i j').1, (SecurityCouncil.shapleyValue_after i j').2]
  norm_num

end SecurityCouncil

section SquareGame

-- With equal weights, the vector depends on the order, and its average is (3, 3, 3).
example : (SquareGame.game fun _ : Fin 3 => (1 : ℚ)).marginalVector id = ![1, 3, 5] := by
  funext i
  rw [SquareGame.marginalVector_eq _ Function.injective_id]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases i <;> simp <;> norm_num

example (i : Fin 3) : (SquareGame.game fun _ : Fin 3 => (1 : ℚ)).shapleyValue i = 3 := by
  rw [SquareGame.shapleyValue_eq]
  simp

-- The four weights of Shapley's figure.
example : (fun i => ![1, 2, 3, 4] i * 10) ∈ (SquareGame.game ![1, 2, 3, (4 : ℚ)]).core := by
  have h := SquareGame.proportional_mem_core (m := ![1, 2, 3, (4 : ℚ)])
    fun i => by fin_cases i <;> simp
  convert h using 3
  simp [Fin.sum_univ_four]
  norm_num

-- Shapley's figure shows a strictly convex game: here for the coalitions `{0, 1}` and `{1, 2}`.
example : (SquareGame.game ![1, 2, 3, (4 : ℚ)]).worth {0, 1} +
    (SquareGame.game ![1, 2, 3, 4]).worth {1, 2} <
      (SquareGame.game ![1, 2, 3, 4]).worth ({0, 1} ∪ {1, 2}) +
        (SquareGame.game ![1, 2, 3, 4]).worth ({0, 1} ∩ {1, 2}) :=
  SquareGame.worth_add_worth_lt (fun i => by fin_cases i <;> simp) (by decide) (by decide)

end SquareGame

section Talmud

-- The first two widows divide their 125 as two people divide a garment.
example : contestedGarment (50 + 75) 100 200 = 50 := by norm_num [contestedGarment]

-- The division of 200 is neither equal nor proportional.
example : ![200 / 3, 200 / 3, 200 / 3] ∉ (Talmud.game 200 (by norm_num)).nucleolus := by
  rw [Talmud.nucleolus_200, Set.mem_singleton_iff]
  intro h
  have := congrFun h 0
  norm_num at this

end Talmud

section ThreeHouses

open Assignment

-- The first family never pays more than `5` for the second house.
example {M : Finset (Fin 3 × Fin 3)} {p : Fin 3 → ℝ} (h : IsCompetitive ThreeHouses.value M p) :
    p 1 ≤ 5 := by
  simpa using (ThreeHouses.price_mem_Icc h).2 1

end ThreeHouses

section ThreeTraders

open GameTheoryLib.Examples.ThreeTraders

-- The general bound for two goods and at most one unit of each.
example : ∃ p : Fin 2 → ℝ, 0 ≤ p ∧ ∑ l, p l = 1 ∧ ∑ i, economy.priceGap p swap i ≤ 8 := by
  obtain ⟨p, h₀, h₁, h⟩ :=
    isStable_swap.exists_sum_priceGap_le isMonotone (M := 1) fun _ _ => le_rfl
  exact ⟨p, h₀, h₁, h.trans (by norm_num)⟩

end ThreeTraders

section TollRoad

-- The owner of the smallest cut can get everything, or share it with player 1.
example : ![2, 0, 0] ∈ TollRoad.roads.game.core ∧ ![1, 1, 0] ∈ TollRoad.roads.game.core := by
  constructor <;> rw [TollRoad.mem_core_iff] <;> norm_num

end TollRoad

section TwoAllies

open CoalitionalGame

-- The game between the union and player `2` gives the whole unit to the union.
example : (unionGame TwoAllies.union (Majority.game : CoalitionalGame (Fin 3) ℚ)).shapleyValue 0 =
    1 := by
  rw [← sum_owenValue_eq_shapleyValue, TwoAllies.owenValue_majority]
  decide +kernel

end TwoAllies

section TwoCelebrities

-- The bargaining set can be a single vector while the core is empty.
example : TwoCelebrities.game.coreFor TwoCelebrities.structure01 = ∅ ∧
    ∃ x, TwoCelebrities.game.bargainingSet TwoCelebrities.structure01 = {x} :=
  ⟨TwoCelebrities.coreFor_eq_empty, _, TwoCelebrities.bargainingSet_eq⟩

end TwoCelebrities

section Undominated

-- The core can be smaller than the set of undominated imputations.
example : ∃ x ∈ Undominated.game.imputations, x ∉ (Undominated.game (U := ℚ)).core ∧
    ∀ y ∈ Undominated.game.imputations, ¬Undominated.game.Dominates y x :=
  ⟨_, Undominated.undominated.1, by simp [Undominated.core_eq_empty], Undominated.undominated.2⟩

end Undominated

section VotingCycle

open VotingCycle

-- Condorcet's paradox: with three voters, each of three options is defeated.
example (b : Fin 3) : ∃ a, (game 1).Defeats (value 1) a b := ⟨_, defeats_add_one 1 b⟩

end VotingCycle

section VotingPlane

open CoalitionalGame VotingPlane

-- The three voters can go from the first corner to a budget that all of them dislike.
example : Relation.TransGen ((game 3 2 two_pos).Defeats (spatialValue triangle))
    !₂[100, 100] !₂[0, 0] := transGen_triangle _ _

-- If the options are on a line, then a majority of three voters always has a stable option.
example (v : Fin 3 → ℝ) : ∃ x, (game 3 2 two_pos).IsStableOption v x :=
  (forall_exists_isStableOption_majorityGame_iff two_pos (by simp)).2 (by simp) v

end VotingPlane

section LastWord

-- Every voter who looks ahead prefers option `0` to the result.
example (i : Fin 3) : LastWord.value i (LastWord.agenda.result LastWord.game
    fun i => LastWord.agenda.lookAhead LastWord.game LastWord.value i) < LastWord.value i 0 := by
  rw [LastWord.result_agenda]
  exact LastWord.value_one_lt_value_zero i

-- If smaller numbers defeat larger numbers, then `0` wins for every agenda.
example (T : Agenda ℕ) (h : 0 ∈ T.options) : T.winner (· < ·) = 0 :=
  T.winner_eq_of_forall (fun _ _ => lt_asymm) (fun _ => Nat.pos_of_ne_zero) h

end LastWord

section StableSets

open CoalitionalGame

-- Three of five players win. The imputations with three equal parts are a stable set.
example : IsStableFor (majorityGame 3 three_pos fun _ : Fin 5 => 1).Dominates
    (majorityGame 3 three_pos fun _ : Fin 5 => 1).imputations
    {x | ∃ M, (majorityGame 3 three_pos fun _ : Fin 5 => 1).IsMinimalWinning M ∧
      x = prizes (fun _ => 1 / 3) M} := by
  refine isStableFor_mainSimple (isStrongVotingGame_majorityGame three_pos (by simp))
    (fun i => by simp [majorityGame]) (fun _ => by norm_num) fun M hM => ?_
  have hle : 3 ≤ M.card := by simpa [majorityGame] using hM.1
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hle
  have hwin : (majorityGame 3 three_pos fun _ : Fin 5 => 1).worth S = 1 := by
    simp [majorityGame, hcard]
  rw [← hS.antisymm (hM.2 hwin hS), Finset.sum_const, hcard]
  norm_num

-- With majority, it is not stable that one player always gets three quarters.
example (h : IsStableFor StandardsOfBehavior.game.Dominates StandardsOfBehavior.game.imputations
    {![3 / 4, 1 / 4, 0]}) : False := by
  have h₀ : StandardsOfBehavior.equalSplit 2 ∈ StandardsOfBehavior.game.imputations :=
    StandardsOfBehavior.isStableFor_equalSplit.subset ⟨2, rfl⟩
  have h₁ := h.subset rfl
  by_cases h₂ : StandardsOfBehavior.equalSplit 2 ∈ ({![3 / 4, 1 / 4, 0]} : Set (Fin 3 → ℝ))
  · have := congrFun (Set.mem_singleton_iff.1 h₂) 0
    norm_num [StandardsOfBehavior.equalSplit] at this
  · obtain ⟨y, rfl, hy⟩ := h.exists_dominates h₀ h₂
    obtain ⟨i, j, hij, hi, hj⟩ := (StandardsOfBehavior.dominates_iff h₁ h₀).1 hy
    revert hij hi hj
    fin_cases i <;> fin_cases j <;> norm_num [StandardsOfBehavior.equalSplit]

end StableSets

section WeightedGlove

open CoalitionalGame

-- With a very large weight for the owner of the left glove, the others receive almost nothing.
example : weightedShapleyValue ![98, 1, 1] Glove.game 0 > (0.98 : ℝ) := by
  rw [Glove.weightedShapleyValue_eq]
  norm_num

-- If everybody joins with probability one half, there is a pair of gloves in three of eight cases.
example : (Glove.game (U := ℝ)).multilinearExtension (fun _ => 1 / 2) = 3 / 8 := by
  rw [Glove.multilinearExtension_eq]
  norm_num

end WeightedGlove

section Windfall

-- The Shapley value does not always choose from the core, because it is monotone.
example : ¬ ∀ G : CoalitionalGame (Fin 5) ℝ, G.core.Nonempty → G.shapleyValue ∈ G.core := fun h =>
  Windfall.not_isCoalitionallyMonotone h
    CoalitionalGame.isMonotoneInMarginals_shapleyValue.isCoalitionallyMonotone

end Windfall

section OnePrice

-- Equal shares are not stable here, because the first player can make `4` alone.
example : ![3, 3] ∉ OnePrice.market.game.core := by
  rw [OnePrice.mem_core_iff]
  norm_num

end OnePrice

section UnequalPairs

-- Equal shares are not in the bargaining set, because the pairs are not equal.
example : ![5 / 3, 5 / 3, 5 / 3] ∉ UnequalPairs.game.bargainingSet ⊤ := by
  rw [UnequalPairs.bargainingSet_eq, Set.mem_singleton_iff]
  intro h
  have h₁ := congrFun h 0
  norm_num at h₁

end UnequalPairs

section MyAunt

-- Equal shares for all players are not in the kernel, because player 0 is stronger.
example : (fun _ => 7 / 5) ∉ MyAunt.game.kernel ⊤ := by
  rw [MyAunt.kernel_all, Set.mem_singleton_iff]
  intro h
  have h₁ := congrFun h 0
  norm_num at h₁

end MyAunt

section ThreeTowns

-- Along the river, equal shares are never stable.
example (P : Finpartition (Finset.univ : Finset (Fin 3))) :
    (fun _ => 1 / 3) ∉ ThreeTowns.riverGame.coreFor P := by
  intro h
  have h₁ := congrFun (ThreeTowns.eq_of_mem_coreFor_river h) 0
  norm_num at h₁

end ThreeTowns

section RestlessPartners

-- The game with fixed payoffs has no common ranking, since it has no stable partition.
example (w : Finset (Fin 3) → ℝ) : ¬ IsCommonRanking w RestlessPartners.payoff := fun h =>
  let ⟨P, hP⟩ := h.exists_isStablePartition
  RestlessPartners.not_isStablePartition P hP

-- The core is empty for each coalition structure.
example (P : Finpartition (Finset.univ : Finset (Fin 3))) :
    RestlessPartners.game.coreFor P = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => RestlessPartners.not_isIndividuallyStable P x
    (CoalitionalGame.isIndividuallyStable_of_mem_coreFor hx)

end RestlessPartners

section StreetLamps

-- One house alone gives the best amount.
example {z : Fin 1 → NNReal}
    (h : (giftGame fun (_ : Fin 1) y => 2 * √y).IsNashEquilibrium z) :
    IsMaxOn (fun y => ∑ _i : Fin 1, 2 * √y - y) (Set.Ici 0) (∑ i, (z i : ℝ)) := by
  rw [(StreetLamps.isNashEquilibrium_gifts_iff one_pos).1 h]
  simpa using StreetLamps.isMaxOn_square 1

end StreetLamps

section CautiousPartner

-- The seller gains at the Nash solution.
example : CautiousPartner.before.nashSolution 1 < CautiousPartner.after.nashSolution 1 := by
  rw [CautiousPartner.nashSolution_before, CautiousPartner.nashSolution_after]
  norm_num

end CautiousPartner

section ThreeGardens

-- The garden in the middle loses more at the Nash solution than at the Kalai–Smorodinsky solution.
example : ThreeGardens.row.nashSolution 1 < ThreeGardens.row.kalaiSmorodinsky 1 := by
  rw [ThreeGardens.nashSolution_row, ThreeGardens.kalaiSmorodinsky_row]
  norm_num

end ThreeGardens

section RejectedAmendment

-- Option `1` wins for some agenda, but not for votes on amendments.
example : (∃ T : Agenda (Fin 4), T.winner (LastWord.game.Defeats LastWord.value) = 1) ∧
    ¬ ∃ x l, (x :: l).Nodup ∧ (∀ b, b ∈ x :: l) ∧
      (Agenda.amendments x l).winner (LastWord.game.Defeats LastWord.value) = 1 :=
  ⟨(LastWord.exists_winner_eq 1).imp fun _ h => h.2.2,
    fun h => (RejectedAmendment.exists_winner_eq_iff 1).1 h rfl⟩

end RejectedAmendment

section Banker

-- Both players gain if they work with the banker, and the banker gains too.
example {x : Finset (Fin 3) → Fin 3 → ℝ}
    (h : Banker.game.IsEgalitarianSolution (fun _ => 1) x) :
    x {0, 1} 0 < Banker.game.egalitarianValue (fun _ => 1) 0 ∧
      0 < Banker.game.egalitarianValue (fun _ => 1) 2 := by
  rw [Banker.pair_eq h (by simp), Banker.egalitarianValue_eq]
  constructor
  · change (1 : ℝ) / 5 < 2 / 5
    norm_num
  · change (0 : ℝ) < 1 / 5
    norm_num

-- The egalitarian value is not a Shapley payoff here.
example : ¬ Banker.game.IsShapleyPayoff (Banker.game.egalitarianValue fun _ => 1) := by
  rw [Banker.isShapleyPayoff_iff, Banker.egalitarianValue_eq]
  intro h
  have := congrFun h 2
  norm_num at this

end Banker

section ThreeLinks

-- At the solution with equal gains, the last link does not gain from the other channel.
example {c : ℝ} (hc : 0 ≤ c) (hc' : c < 2) :
    (ThreeLinks.withFallback c hc hc').proportional (fun _ => 1) 2 ≤
      ThreeLinks.game.proportional (fun _ => 1) 2 := by
  refine (BargainingGame.proportional_moveDisagreement ThreeLinks.isComprehensive_game
    (fun _ => one_pos) (i := 0) hc fun j hj => ?_).2 2 (by decide)
  fin_cases j
  · exact absurd rfl hj
  · rfl
  · rfl

end ThreeLinks

section RoadsAndParks

-- If nobody proposes another option, then the two cheapest roads win.
example : (Agenda.amendments (Projects.cheapest 1) [Projects.nothing 1]).winner
    RoadsAndParks.roads.Defeats = Projects.cheapest 1 :=
  RoadsAndParks.winner_amendments (l := []) (by decide) (by simp)

end RoadsAndParks

section ManyTransmitters

-- Labor and land together get the whole output.
example : CoalitionalGame.diagonalValue ManyTransmitters.outputDeriv 1 = 1 := by
  rw [ManyTransmitters.diagonalValue_output]
  norm_num

end ManyTransmitters

section TimeAndRate

open GameTheoryLib.Examples.TimeAndRate BargainingGame

-- At the Nash solution, the slow link gets twice as much time.
example : (rates.dual isNormalized_rates).nashSolution 1 =
    2 * (rates.dual isNormalized_rates).nashSolution 0 := by
  rw [nashSolution_dual]
  norm_num

end TimeAndRate

section TwoHeirs

open GameTheoryLib.Examples.TwoHeirs BargainingGame

-- The Nash solution is not invariant under all increasing changes of the utilities.
example : ¬ IsOrdinallyInvariant (nashSolution (N := Fin 2)) := fun h =>
  no_ordinal_solution ⟨_, h, fun G _ =>
    ⟨G.isNashSolution_nashSolution.1, G.isNashSolution_nashSolution.lt⟩⟩

end TwoHeirs

section JobOffer

open GameTheoryLib.Examples.JobOffer Bargaining

-- The Nash solution of the business is not a directional solution.
example {f : (Fin 2 → ℝ) → Fin 2 → ℝ} (hf : IsNashRule f) :
    ¬ ∃ δ : Fin 2 → ℝ, 0 ≤ δ ∧ δ ≠ 0 ∧ ∀ d ∈ interior business, f d = directional business δ d :=
  fun h => not_isDisagreementConcave_nash hf
    (isFeasibleSet_business.isDisagreementConcave_iff_exists_directional.2 h).2

end JobOffer

section OneCake

open GameTheoryLib.Examples.OneCake OrdinalBargaining

-- With the utility `t ^ 3` for everybody, each player gets the utility 1 / 27.
example : ordinalSolution ((fun x i => x i ^ 3) '' cake) (fun _ => 0 ^ 3) = fun _ => 1 / 27 := by
  rw [equal_shares (k := fun _ t => t ^ 3) (fun _ => by fun_prop)
    fun _ => Odd.strictMono_pow (by decide)]
  norm_num

end OneCake

section SharedMachine

open GameTheoryLib.Examples.SharedMachine BargainingGame

-- So the Nash solution does not have equal losses.
example {φ : ∀ N : Type, BargainingGame N → N → ℝ}
    (hφ : ∀ (N : Type) [Fintype N] [Nonempty N] (G : BargainingGame N), φ N G = G.nashSolution) :
    ¬ HasRelativeGuarantee φ 1 := fun h => by
  have := le_half_of_nash h (hφ _ _) (hφ _ _)
  norm_num at this

end SharedMachine

section CoinExchange

open GameTheoryLib.Examples.CoinExchange HyperplaneGame

-- With the rates of the game, both players get the same.
example : coins.weight Finset.univ 0 * coins.consistentValue Finset.univ 0 =
    coins.weight Finset.univ 1 * coins.consistentValue Finset.univ 1 := by
  rw [consistentValue_coins.1, consistentValue_coins.2]
  norm_num [coins]

end CoinExchange

section SharedPark

open GameTheoryLib.Examples.SharedPark

-- If the second neighbour hardly cares about the park, then the neighbours should not merge.
example : ¬ (street (1 / 4) (by norm_num)).CanMerge Finset.univ := fun h => by
  have := (core_nonempty_iff (by norm_num)).mp (h.core_nonempty)
  norm_num at this

end SharedPark

section LaundryAndFactories

open GameTheoryLib.Examples.LaundryAndFactories

-- The law decides if there is a stable agreement.
example : ¬ freeSmoke.core.Nonempty ∧ fullDamages.core.Nonempty := by
  simp [core_freeSmoke, core_fullDamages]

end LaundryAndFactories

section SixPartners

open GameTheoryLib.Examples CoalitionalGame

-- The game is totally balanced, but it is not exact. So it is also not convex.
example : SixPartners.game.IsTotallyBalanced ∧ ¬ SixPartners.game.IsConvex :=
  ⟨isTotallyBalanced_iff_sees.2 fun S => (SixPartners.sees S).1,
    fun h => SixPartners.not_isExact h.isExact⟩

end SixPartners

section ThreeMinistries

open GameTheoryLib.Examples.ThreeMinistries GameTheoryLib.Ministries

-- The largest party does not get its ideal outcome.
example : ¬ IsStableAllocation ideal seats (ideal 0) := fun h =>
  middle_ne_ideal 0 ((isStableAllocation_iff _).1 h).symm

end ThreeMinistries

section SilentMember

open GameTheoryLib.Examples.SilentMember GameTheoryLib.RandomProposer

-- With a veto, there is an equilibrium in which the members do not all propose the same outcome.
example : veto.HasVeto 0 ∧ IsNoDelayEquilibrium veto (Set.Icc (-1) 1) utility (fun _ => 1) chance
    fun j => MeasureTheory.Measure.dirac (proposal j) :=
  ⟨hasVeto, isNoDelayEquilibrium isRule_veto⟩

end SilentMember

section ThreeHouseholds

open GameTheoryLib.Examples.ThreeHouseholds GameTheoryLib.IncomeTax

-- With the square root, the net incomes of the linear utility are not an income tax.
example : ¬ IsIncomeTax society (fun _ x => x ^ (1 / 2 : ℝ)) income ![15, 30, 45] 30 := fun h => by
  have := (eq_of_isIncomeTax h).1
  norm_num at this

end ThreeHouseholds

section EnoughBread

open GameTheoryLib.Examples.EnoughBread

-- The dividends are necessary in the first market.
example (c : ℝ) (h : ∃ q x, market.IsDividendEquilibrium q (fun _ => c) x) : c ≠ 0 := by
  rintro rfl
  obtain ⟨q, x, hx⟩ := h
  exact not_isDividendEquilibrium_zero q x hx

end EnoughBread

section OneCompany

open GameTheoryLib.Examples.OneCompany MeasureTheory

-- Not every stable allocation is a competitive equilibrium, for any probability space.
example {T : Type*} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] :
    ∃ f y, (market T).IsStable μ f y ∧ ∀ p, ¬ (market T).IsCompetitive μ p f y :=
  ⟨_, _, isStable, not_isCompetitive⟩

end OneCompany
