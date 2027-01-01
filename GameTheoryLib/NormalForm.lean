module

public import GameTheoryLib.NormalForm.AccidentLaw
public import GameTheoryLib.NormalForm.AdditiveIntegral
public import GameTheoryLib.NormalForm.ApprovalElection
public import GameTheoryLib.NormalForm.ApprovalLevels
public import GameTheoryLib.NormalForm.ApprovalVoting
public import GameTheoryLib.NormalForm.ApproximateNash
public import GameTheoryLib.NormalForm.BallotDominance
public import GameTheoryLib.NormalForm.Basic
public import GameTheoryLib.NormalForm.BestResponseEquivalence
public import GameTheoryLib.NormalForm.BetterReplySecure
public import GameTheoryLib.NormalForm.BuyingRights
public import GameTheoryLib.NormalForm.ChoiceFunctions
public import GameTheoryLib.NormalForm.ComparativeProbability
public import GameTheoryLib.NormalForm.ComparisonUtility
public import GameTheoryLib.NormalForm.ConcaveVI
public import GameTheoryLib.NormalForm.Constrained
public import GameTheoryLib.NormalForm.ConstrainedPiLp
public import GameTheoryLib.NormalForm.ContinuousGames
public import GameTheoryLib.NormalForm.Contract
public import GameTheoryLib.NormalForm.ContractDamages
public import GameTheoryLib.NormalForm.Correlated
public import GameTheoryLib.NormalForm.CorrelatedConcave
public import GameTheoryLib.NormalForm.CorrelatedRationalizable
public import GameTheoryLib.NormalForm.Decomposition
public import GameTheoryLib.NormalForm.DiscontinuousExistence
public import GameTheoryLib.NormalForm.DiscontinuousMixed
public import GameTheoryLib.NormalForm.Dominance
public import GameTheoryLib.NormalForm.EliminationOrder
public import GameTheoryLib.NormalForm.EquilibriumManifold
public import GameTheoryLib.NormalForm.Existence
public import GameTheoryLib.NormalForm.ExpectedUtility
public import GameTheoryLib.NormalForm.Experiments
public import GameTheoryLib.NormalForm.FavoriteLottery
public import GameTheoryLib.NormalForm.FineComparison
public import GameTheoryLib.NormalForm.FreeEntry
public import GameTheoryLib.NormalForm.HotellingLine
public import GameTheoryLib.NormalForm.Implementation
public import GameTheoryLib.NormalForm.Improvement
public import GameTheoryLib.NormalForm.IncentivePay
public import GameTheoryLib.NormalForm.LargeGames
public import GameTheoryLib.NormalForm.LawMaking
public import GameTheoryLib.NormalForm.LocationGame
public import GameTheoryLib.NormalForm.LogitEquilibrium
public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.NormalForm.MoreStrategies
public import GameTheoryLib.NormalForm.NondegenerateGames
public import GameTheoryLib.NormalForm.OrdinalUtility
public import GameTheoryLib.NormalForm.Pareto
public import GameTheoryLib.NormalForm.PartialPreference
public import GameTheoryLib.NormalForm.Partnership
public import GameTheoryLib.NormalForm.PartnershipShares
public import GameTheoryLib.NormalForm.Perfect
public import GameTheoryLib.NormalForm.PhantomVoters
public import GameTheoryLib.NormalForm.PlacesOnLine
public import GameTheoryLib.NormalForm.PlacesOnLineCount
public import GameTheoryLib.NormalForm.PlacesOnLineMarkets
public import GameTheoryLib.NormalForm.PlacesOnLineMixed
public import GameTheoryLib.NormalForm.Potential
public import GameTheoryLib.NormalForm.ProbabilisticVoting
public import GameTheoryLib.NormalForm.Proper
public import GameTheoryLib.NormalForm.Rationalizable
public import GameTheoryLib.NormalForm.RecursiveUpset
public import GameTheoryLib.NormalForm.Replicator
public import GameTheoryLib.NormalForm.ReplicatorAverages
public import GameTheoryLib.NormalForm.ReplicatorPaths
public import GameTheoryLib.NormalForm.ReplicatorRationalizable
public import GameTheoryLib.NormalForm.RiskDominance
public import GameTheoryLib.NormalForm.Satisfaction
public import GameTheoryLib.NormalForm.SavageCharacterization
public import GameTheoryLib.NormalForm.SavageIntegral
public import GameTheoryLib.NormalForm.SavagePreference
public import GameTheoryLib.NormalForm.SavageProbability
public import GameTheoryLib.NormalForm.SavageUtility
public import GameTheoryLib.NormalForm.SinglePeaked
public import GameTheoryLib.NormalForm.Smoothness
public import GameTheoryLib.NormalForm.SocialUtility
public import GameTheoryLib.NormalForm.Stackelberg
public import GameTheoryLib.NormalForm.StandardBestResponse
public import GameTheoryLib.NormalForm.StochasticDominance
public import GameTheoryLib.NormalForm.StrictlyPerfect
public import GameTheoryLib.NormalForm.StrongEquilibrium
public import GameTheoryLib.NormalForm.SubjectiveProbability
public import GameTheoryLib.NormalForm.Supermodular
public import GameTheoryLib.NormalForm.SupermodularRationalizable
public import GameTheoryLib.NormalForm.ThreeSellers
public import GameTheoryLib.NormalForm.ThresholdPreference
public import GameTheoryLib.NormalForm.TwoPlayer
public import GameTheoryLib.NormalForm.Undominated
public import GameTheoryLib.NormalForm.UtilityForms
public import GameTheoryLib.NormalForm.VariationalStability
public import GameTheoryLib.NormalForm.VetoPower
public import GameTheoryLib.NormalForm.VirtualImplementation
public import GameTheoryLib.NormalForm.VoluntaryGifts
public import GameTheoryLib.NormalForm.WeaklyAcyclic
public import GameTheoryLib.NormalForm.ZeroSum

/-!
# Normal-form games

Strategic, two-player, zero-sum, mixed, correlated, and constrained normal-form games, including
existence of equilibria, perfect and proper equilibria, rationalizable strategies, dominance and
its order, improvement dynamics, potential and congestion games, weakly acyclic games,
supermodular games, smoothness, Stackelberg commitment, variational inequalities, Hodge
decomposition, rules of a game that lead to a goal, votes over options on a line, parties with
free entry, elections with uncertain votes,
the veto power of groups, sellers who choose places and prices, many sellers on a line,
preferences over lotteries, expected utility, and beliefs from choices,
choice functions and preferences with a threshold, risk dominance,
when a number can describe a preference, utility for two things at once,
players who cannot compare all lotteries, when probabilities describe what is more likely,
Savage's theorem,
preferences that can go in a circle,
accident law and damages for broken contracts, bargains around a bad law, how laws are made,
voluntary gifts for a public good,
contracts and partnerships with hidden actions, players who only need a minimum payoff,
and minimax theory.
-/
