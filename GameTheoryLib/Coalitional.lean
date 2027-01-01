module

public import GameTheoryLib.Coalitional.Agenda
public import GameTheoryLib.Coalitional.AgendaVoting
public import GameTheoryLib.Coalitional.Amendments
public import GameTheoryLib.Coalitional.Assignment
public import GameTheoryLib.Coalitional.AssignmentEntrants
public import GameTheoryLib.Coalitional.AssignmentPrices
public import GameTheoryLib.Coalitional.AverageConsistency
public import GameTheoryLib.Coalitional.Balanced
public import GameTheoryLib.Coalitional.BalancedCover
public import GameTheoryLib.Coalitional.Bankruptcy
public import GameTheoryLib.Coalitional.Bargaining
public import GameTheoryLib.Coalitional.BargainingSet
public import GameTheoryLib.Coalitional.BatonGame
public import GameTheoryLib.Coalitional.CoalitionStructure
public import GameTheoryLib.Coalitional.CoinFlipping
public import GameTheoryLib.Coalitional.Committees
public import GameTheoryLib.Coalitional.ConsistentValue
public import GameTheoryLib.Coalitional.ContinuumEconomy
public import GameTheoryLib.Coalitional.Convex
public import GameTheoryLib.Coalitional.Core
public import GameTheoryLib.Coalitional.CoreAxioms
public import GameTheoryLib.Coalitional.CostSharing
public import GameTheoryLib.Coalitional.CoverDomination
public import GameTheoryLib.Coalitional.Defs
public import GameTheoryLib.Coalitional.DirectMarket
public import GameTheoryLib.Coalitional.Dividend
public import GameTheoryLib.Coalitional.Domination
public import GameTheoryLib.Coalitional.Dual
public import GameTheoryLib.Coalitional.Egalitarian
public import GameTheoryLib.Coalitional.EqualTreatment
public import GameTheoryLib.Coalitional.EqualityGame
public import GameTheoryLib.Coalitional.ExchangeEconomy
public import GameTheoryLib.Coalitional.FixedPayoffs
public import GameTheoryLib.Coalitional.Flow
public import GameTheoryLib.Coalitional.HardToRig
public import GameTheoryLib.Coalitional.HartMasColell
public import GameTheoryLib.Coalitional.IncomeTax
public import GameTheoryLib.Coalitional.Influence
public import GameTheoryLib.Coalitional.InfluenceBound
public import GameTheoryLib.Coalitional.InfluenceLogBound
public import GameTheoryLib.Coalitional.IssueByIssue
public import GameTheoryLib.Coalitional.IssueCommittees
public import GameTheoryLib.Coalitional.Kernel
public import GameTheoryLib.Coalitional.Kohlberg
public import GameTheoryLib.Coalitional.LargeMarket
public import GameTheoryLib.Coalitional.LeastCore
public import GameTheoryLib.Coalitional.LindahlPrices
public import GameTheoryLib.Coalitional.MarginalVector
public import GameTheoryLib.Coalitional.Market
public import GameTheoryLib.Coalitional.MarketCopies
public import GameTheoryLib.Coalitional.MarketPrices
public import GameTheoryLib.Coalitional.Ministries
public import GameTheoryLib.Coalitional.MixedMarket
public import GameTheoryLib.Coalitional.MultilinearExtension
public import GameTheoryLib.Coalitional.MyersonValue
public import GameTheoryLib.Coalitional.NTU
public import GameTheoryLib.Coalitional.NTUStructures
public import GameTheoryLib.Coalitional.Nakamura
public import GameTheoryLib.Coalitional.Nucleolus
public import GameTheoryLib.Coalitional.OwenValue
public import GameTheoryLib.Coalitional.PatientProposers
public import GameTheoryLib.Coalitional.PotentialGames
public import GameTheoryLib.Coalitional.PrekernelConsistency
public import GameTheoryLib.Coalitional.PriceGap
public import GameTheoryLib.Coalitional.ProbabilisticValue
public import GameTheoryLib.Coalitional.PublicGoods
public import GameTheoryLib.Coalitional.RandomProposer
public import GameTheoryLib.Coalitional.ReducedGame
public import GameTheoryLib.Coalitional.SatiatedMarket
public import GameTheoryLib.Coalitional.Seeing
public import GameTheoryLib.Coalitional.Sequencing
public import GameTheoryLib.Coalitional.ShapleyAxioms
public import GameTheoryLib.Coalitional.ShapleyConsistency
public import GameTheoryLib.Coalitional.ShapleyMarginal
public import GameTheoryLib.Coalitional.ShapleyNTU
public import GameTheoryLib.Coalitional.ShapleyNTUAxioms
public import GameTheoryLib.Coalitional.ShapleyValue
public import GameTheoryLib.Coalitional.SingleMoves
public import GameTheoryLib.Coalitional.SmallPlayers
public import GameTheoryLib.Coalitional.SpanningTree
public import GameTheoryLib.Coalitional.SpatialVoting
public import GameTheoryLib.Coalitional.StableSet
public import GameTheoryLib.Coalitional.StrongEpsilonCore
public import GameTheoryLib.Coalitional.TaxGame
public import GameTheoryLib.Coalitional.Teams
public import GameTheoryLib.Coalitional.Technology
public import GameTheoryLib.Coalitional.ThreePlayers
public import GameTheoryLib.Coalitional.TotallyBalanced
public import GameTheoryLib.Coalitional.Tribes
public import GameTheoryLib.Coalitional.VotingChaos
public import GameTheoryLib.Coalitional.VotingGame
public import GameTheoryLib.Coalitional.WeakEpsilonCore
public import GameTheoryLib.Coalitional.WeberSet
public import GameTheoryLib.Coalitional.WeightedMajority
public import GameTheoryLib.Coalitional.WeightedShapley

/-!
# Coalitional games

Games with transferable utility in coalitional form, their imputations, the core, domination, the
Shapley value, its link to exact potential games, convex games, balanced games and covers, the least
core, the nucleolus, bankruptcy problems, coalition structures, the bargaining set, reduced games,
market games, assignment games, flow games, spanning tree games, voting games, votes over several
options, weighted majority games, dual games, cost sharing, sequencing games, the Weber set,
weighted Shapley values, probabilistic values, the Owen value, and the Myerson value.
The Shapley value with many small players.
The influence of players and groups on a vote. Teams along a line or in a hierarchy.
Groups with fixed payoffs, and moves of single players between coalitions.
Public goods with personal prices. Exact games, and coalitions that see each other.
Committees and ministries that each decide one issue.
Bargaining in a parliament with a random proposer. An income tax and the fear of ruin.
Markets in which traders can have enough, with dividends.
Markets with many small traders and a few large traders.

Games without transferable utility, their core and their egalitarian value, and exchange economies.
Bargaining games, in which only all players together can reach an agreement, with the solutions of
Nash and of Kalai and Smorodinsky.
-/
