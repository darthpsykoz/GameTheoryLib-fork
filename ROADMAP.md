# GameTheoryLib · Library Roadmap

**GameTheoryLib** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, oriented around **representation-first pillars** with
emphasis on **normal-form theory, dynamic & control games, optimization,
information structures, and strategic communication**.

The library complements existing economics-focused Lean formalizations and is
anchored on two complementary textbook spines — Başar & Olsder
(*Dynamic Noncooperative Game Theory*, `[BO99]`) and Maschler, Solan & Zamir
(*Game Theory*, `[MSZ20]`) — together with focused satellite references
registered in [REFERENCES.md](REFERENCES.md). See
[ARCHITECTURE.md](ARCHITECTURE.md) for the target representation-first pillar
layout and canonical conventions.

The [research plan](PHASES.md) tracks the individual subphase checklists and
the completed [Architecture Refactor](plans/REFACTOR.md) milestone. Current
phase status is summarized in [Milestones & Status](#milestones--status) below.

## Design Principles

- **Representation-first pillars:** Top-level directories represent distinct
  mathematical game representations or orthogonal structural layers
  (`NormalForm/`, `Dynamic/`, `ExtensiveForm/`, `Information/`, `Repeated/`,
  `MeanField/`, `Coalitional/`, and `Population/`). Each representation owns its own
  zero-sum theory (`NormalForm/ZeroSum/`, `Dynamic/Minimax` and
  `ExtensiveForm/ZeroSum/`). The tree pillar imports the state-space and
  strategic pillars. All bridges follow the [acyclic graph](ARCHITECTURE.md).
- **Anchor-theorem driven:** New abstractions and subdirectories are created
  only when landing proved code for concrete landmark theorems, never as empty
  speculative stubs.
- **Finite and continuous actions:** Core definitions avoid baking in finiteness
  so the same framework supports discrete decision games, probability simplices,
  and continuous control spaces ($\mathbb{R}^n$).
- **Zero `sorry`, standard axioms only:** Every merged library module builds
  with `-EhasSorry` and passes the whole-package axiom sweep in
  [Audit.lean](Audit.lean). Planned theorems live here and in
  [PHASES.md](PHASES.md), never as `sorry` stubs in `GameTheoryLib/`.
- **Reuse Mathlib first:** Build on Mathlib's `Order.SaddlePoint`,
  `Topology.Sion`, `Convexity.StdSimplex`, `Topology.MetricSpace.Contracting`,
  `InformationTheory.KullbackLeibler`, and `Probability.Kernel` rather than
  duplicating general math.
- **Counterexamples alongside theorems:** Pair major results with worked games
  that show why hypotheses (move order, information availability, strict vs.
  weak dominance, payoff order) are necessary.
- **Examples outside the root import:** `import GameTheoryLib` brings in reusable
  theory only; worked benchmarks live under `GameTheoryLib/Examples/`.

## Module Architecture

Full conventions and planned files live in [ARCHITECTURE.md](ARCHITECTURE.md):

```text
GameTheoryLib/
  MathlibExtras/  General math lemmas with zero game semantics (staged for Mathlib)
  NormalForm/     Strategic, two-player, mixed & constrained games; dominance, improvement,
                  potential, congestion, smooth games, Stackelberg, concave VIs; ZeroSum/ & Decomposition/
  Dynamic/        Discrete-time state-space games, causal observations, invariance & covers, guarantees,
                  minimax DP, feedback Nash, reachability, coupled LQ Riccati equations & H∞ control
  Information/    Static teams, Radner optimality, Blackwell experiments, Bayesian persuasion, cheap talk,
                  Bayesian games, compression, investment, tests & inspection games
  Repeated/       Discounted repeated games, public and private monitoring, stochastic games & folk
                  theorems, approachability, incomplete information, no-regret and regularized learning
  ExtensiveForm/  Finite trees, chance, information sets, terminal laws, normal-form reduction,
                  behavioral strategies, perfect recall, Kuhn's theorem, backward induction,
                  subgame perfection, pure saddle values and the feedback Nash bridge
  MeanField/      Discrete-time mean field games, population flows and equilibria
  Coalitional/    Games with transferable utility, imputations, the core and the Shapley value
  Population/     Games in large populations, evolutionary stability and the replicator dynamics
  Examples/       Canonical games, control/info benchmarks, and counterexamples
```

## Milestones & Status

Status legend: **Proved** / **Done** (in `GameTheoryLib/` with zero `sorry`), **Next** (active target), **Planned**.

### Established foundations · **Proved**

| Module | Contents | Status |
|---|---|---|
| [`GameTheoryLib.NormalForm.Basic`](GameTheoryLib/NormalForm/Basic.lean) | `StrategicGame`, `Profile`, `deviate`, `IsBestResponse`, `IsNashEquilibrium`, `IsStrictNashEquilibrium` | Proved |
| [`GameTheoryLib.NormalForm.TwoPlayer`](GameTheoryLib/NormalForm/TwoPlayer.lean) | `TwoPlayer`, `TwoPlayerGame`, `ZeroSumGame`, saddle points & Nash equivalence | Proved |
| [`GameTheoryLib.NormalForm.Dominance`](GameTheoryLib/NormalForm/Dominance.lean) | Strict dominance, simultaneous elimination (`Survives`), uniqueness & existence of pure Nash | Proved |
| [`GameTheoryLib.NormalForm.Improvement`](GameTheoryLib/NormalForm/Improvement.lean) | Strict unilateral improvement (`Improves`), maximal paths & equilibrium = no outgoing improvement | Proved |
| [`GameTheoryLib.Examples.NormalForm.MatchingPenniesExit`](GameTheoryLib/Examples/NormalForm/MatchingPenniesExit.lean) | Six-outcome dominance-solvable game with an improvement cycle | Proved |

### Research phases & refactor milestone

The [subphase checklist](PHASES.md) tracks individual theorem targets, examples,
and references.

| Milestone / Phase | Main result | Status |
|---|---|---|
| **[Architecture Refactor & Rename](plans/REFACTOR.md)** | Rename `Lean4Games` → `GameTheoryLib`, migrate Phases 0–3 to representation-first pillars (`NormalForm/` + `NormalForm/ZeroSum/`, `Dynamic/{Observation,Invariance,InvariantCover}`), add directory umbrellas, and update checks/docs/blueprint | **Done** |
| [1. Zero-sum normal-form games](PHASES.md#1-zero-sum-games) | Characterize pure saddles and mixed best responses, prove mixed minimax via Sion, find the best random time for an inspection, and study games in which all actions or only a few of them are needed | **Proved** · 1A–1C, 1G–1M |
| [2. Non-zero-sum normal-form games](PHASES.md#2-static-non-zero-sum-games) | Potential/congestion convergence, Stackelberg commitment, concave VIs, harmonic Hodge decomposition (`[CMOP11]`), recognizing, building and maximizing potentials, the price of anarchy, existence of Nash equilibria, continuous games, monotone best responses, rationalizable strategies, perfect equilibria, the order of elimination, perfect equilibria of two-player games, weakly acyclic games, equilibria as the payoffs change, proper equilibria, rules of a game that lead to a goal, votes over options on a line, hidden actions, phantom voters, pay that increases with the output, shares that work, voting for several candidates, the veto power of groups, sellers who choose places and prices, many sellers on a line, random access to one channel, the choice between channels, prices for power, licenses for a patent, users who need a minimum quality, how they find it, users with a limited amount of energy, users who only disturb receivers near them, random access with regret, power allocation with relays, repeated water-filling, players who sometimes make mistakes, costs of changing the action, learning by experiments, political parties with free entry, expected utility, subjective probabilities, accident law, preferences with a threshold, risk dominance, when numbers can describe preferences and beliefs, and [elections with uncertain votes](GameTheoryLib/NormalForm/ProbabilisticVoting.lean) | **Proved** · 2A–2Z, 2AA–2AZ, 2BA–2BT |
| [3. Dynamic games & information](PHASES.md#3-dynamic-games) | Compare observations, verify minimax DP and feedback Nash policies, characterize safety/reachability & invariance codes, find equilibria between future selves, verify equilibria of differential games, solve bargaining with alternating offers, use a limited number of inspections, find winners of infinite games, and share a resource that runs out or grows back | **Proved** · 3A–3F, 3L–3Q |
| [4. Quadratic (LQ) & decentralized games](PHASES.md#4-quadratic-and-decentralized-games) | Quadratic saddles (4A), Riccati feedback laws & $H_\infty$ bounds (4B), non-zero-sum LQ feedback Nash (4C), and Radner team optimality (4D) | **Proved** · 4A–4D |
| [5. Repeated, stochastic & communication games](PHASES.md#5-stochastic-and-repeated-games) | Discounted and undiscounted stochastic values, Markov potential games, Blackwell approachability, repeated games with one informed player, no-regret bounds, regret matching, Blackwell experiments, strategic communication, signals that have a cost, buyers who offer contracts, agreement when some players lie, also in a network, private computation, Bayesian games, auctions, trade with private values, search, sales at random times, common knowledge, belief spaces, what players must know to reach an equilibrium, mistakes with information, no speculation, approximate common knowledge, voting in juries, parliaments and their committees, compression and investment games, [statistics as a game](GameTheoryLib/Information/Statistics/MinimaxRules.lean), inspection games and regularized learning | **Proved** · 5A–5H, 5K–5Z, 5AA–5AZ, 5BA–5BH |
| [6. Extensive-form games](PHASES.md#6-extensive-form-games) | Strategic reduction, Kuhn's theorem, backward induction, subgame perfection, sequential equilibria, pure saddle values, the value of information, the feedback Nash bridge, board games, rules in several steps that lead to a goal, voting by veto, power control with an order of moves and quasi-perfect equilibria | **Proved** · 6A–6L |
| [7. Mean field games](PHASES.md#7-mean-field-games) | [Model](GameTheoryLib/MeanField/Basic.lean) of a large population, flows and equilibria, with a [two-site example](GameTheoryLib/Examples/MeanField/TwoSites.lean), [equilibrium as a variational inequality](GameTheoryLib/MeanField/Variational.lean), [uniqueness and existence](GameTheoryLib/MeanField/Monotone.lean) for monotone payoffs, [potential games](GameTheoryLib/MeanField/Potential.lean), [ε-Nash bounds](GameTheoryLib/MeanField/FinitePopulation.lean) for finitely many players, [computed policies](GameTheoryLib/MeanField/BestReplyAveraging.lean), a [bridge to population games](GameTheoryLib/MeanField/Population.lean) for one decision time, and [existence](GameTheoryLib/MeanField/Existence.lean) for continuous payoffs and transitions | **Proved** · 7A–7G |
| [8. Coalitional games](PHASES.md#8-coalitional-games) | [Model](GameTheoryLib/Coalitional/Defs.lean), [imputations and a convex, compact core](GameTheoryLib/Coalitional/Core.lean), [domination](GameTheoryLib/Coalitional/Domination.lean), with an [empty core](GameTheoryLib/Examples/Coalitional/Majority.lean), and the [Shapley value](GameTheoryLib/Coalitional/ShapleyAxioms.lean), which can lie [outside the core](GameTheoryLib/Examples/Coalitional/Glove.lean) and [characterizes exact potential games](GameTheoryLib/Coalitional/PotentialGames.lean), [convex games](GameTheoryLib/Coalitional/Convex.lean), the [Bondareva–Shapley theorem](GameTheoryLib/Coalitional/Balanced.lean), the [least core](GameTheoryLib/Coalitional/LeastCore.lean), the [nucleolus](GameTheoryLib/Coalitional/Nucleolus.lean), and [bargaining](GameTheoryLib/Coalitional/Bargaining.lean) with the solutions of Nash, of Kalai and Smorodinsky, and with [fixed ratios](GameTheoryLib/Coalitional/Bargaining/Proportional.lean), the [bargaining set](GameTheoryLib/Coalitional/BargainingSet.lean) of a coalition structure, [market games](GameTheoryLib/Coalitional/Market.lean), [assignment games](GameTheoryLib/Coalitional/Assignment.lean), [exchange economies](GameTheoryLib/Coalitional/ExchangeEconomy.lean), [flow games](GameTheoryLib/Coalitional/Flow.lean) and [spanning tree games](GameTheoryLib/Coalitional/SpanningTree.lean), [voting games and power indices](GameTheoryLib/Coalitional/VotingGame.lean), [weights in majority games](GameTheoryLib/Coalitional/WeightedMajority.lean), [cost sharing](GameTheoryLib/Coalitional/CostSharing.lean), [queues](GameTheoryLib/Coalitional/Sequencing.lean), [random orders](GameTheoryLib/Coalitional/WeberSet.lean), [weighted Shapley values](GameTheoryLib/Coalitional/WeightedShapley.lean), [probabilistic values](GameTheoryLib/Coalitional/ProbabilisticValue.lean), [unions of players](GameTheoryLib/Coalitional/OwenValue.lean), [links between players](GameTheoryLib/Coalitional/MyersonValue.lean), [votes over several options](GameTheoryLib/Coalitional/Nakamura.lean), [votes in a space](GameTheoryLib/Coalitional/SpatialVoting.lean), [agendas](GameTheoryLib/Coalitional/Agenda.lean), [stable sets](GameTheoryLib/Coalitional/StableSet.lean), [teams](GameTheoryLib/Coalitional/Teams.lean), [partners](GameTheoryLib/Coalitional/FixedPayoffs.lean), [public goods](GameTheoryLib/Coalitional/PublicGoods.lean), [cautious bargainers](GameTheoryLib/Coalitional/Bargaining/RiskAversion.lean), [new players](GameTheoryLib/Coalitional/Bargaining/NewPlayers.lean) in a bargain, votes on [amendments](GameTheoryLib/Coalitional/Amendments.lean), the [egalitarian value](GameTheoryLib/Coalitional/Egalitarian.lean), new [disagreement points](GameTheoryLib/Coalitional/Bargaining/DisagreementPoint.lean), votes [issue by issue](GameTheoryLib/Coalitional/IssueByIssue.lean), the Shapley value of [many small players](GameTheoryLib/Coalitional/SmallPlayers.lean), [products](GameTheoryLib/Coalitional/Bargaining/Multiplication.lean) of bargaining games, and bargaining compared with a [coin toss](GameTheoryLib/Coalitional/Bargaining/RandomDictator.lean) or with [waiting](GameTheoryLib/Coalitional/Bargaining/Directional.lean), and for three players who [only rank the outcomes](GameTheoryLib/Coalitional/Bargaining/OrdinalSolution.lean), and with [equal losses](GameTheoryLib/Coalitional/Bargaining/RelativeGuarantees.lean) when new players arrive, and [fair shares](GameTheoryLib/Coalitional/AverageConsistency.lean) with fixed rates of exchange or [without any transfers](GameTheoryLib/Coalitional/ShapleyNTU.lean), groups that [pay the same tax](GameTheoryLib/Coalitional/TaxGame.lean), and [one picture](GameTheoryLib/Coalitional/Seeing.lean) for convex, totally balanced and exact games, and [committees](GameTheoryLib/Coalitional/IssueCommittees.lean) and [ministries](GameTheoryLib/Coalitional/Ministries.lean) that each decide one issue, and bargaining with [a random proposer](GameTheoryLib/Coalitional/RandomProposer.lean), and [an income tax](GameTheoryLib/Coalitional/IncomeTax.lean) from the fear of ruin, [markets](GameTheoryLib/Coalitional/SatiatedMarket.lean) in which traders can have enough, and [markets](GameTheoryLib/Coalitional/MixedMarket.lean) with small and large traders | **Proved** · 8A–8Z, 8AA–8AZ, 8BA–8BQ |
| [9. Population games](PHASES.md#9-population-games) | [Model](GameTheoryLib/Population/Defs.lean), [existence of equilibria](GameTheoryLib/Population/Equilibrium.lean), [evolutionary stability](GameTheoryLib/Population/Stability.lean), and the [replicator dynamics](GameTheoryLib/Population/Replicator.lean) with [global solutions](GameTheoryLib/Population/Existence.lean) and [convergence to stable states](GameTheoryLib/Population/Convergence.lean), [logit equilibria](GameTheoryLib/Population/Logit.lean), [conflicts with roles](GameTheoryLib/Population/Roles.lean), [averages over time](GameTheoryLib/Population/TimeAverage.lean), and [rules for changing the action](GameTheoryLib/Population/Revision.lean) | **Proved** · 9A–9C, 9E–9Z, 9AA–9AE |
| [10. Discounted repeated games](PHASES.md#10-discounted-repeated-games) | [One-shot deviations](GameTheoryLib/Repeated/Discounted/OneShot.lean), [Nash reversion](GameTheoryLib/Repeated/Discounted/NashReversion.lean), [optimal penal codes](GameTheoryLib/Repeated/Discounted/PenalCodes.lean), [pure](GameTheoryLib/Repeated/Discounted/PureFolk.lean) and [mixed-minmax folk theorems](GameTheoryLib/Repeated/Discounted/MixedFolk.lean), [public monitoring and self-generation](GameTheoryLib/Repeated/PublicMonitoring.lean), [public monitoring folk theorem](GameTheoryLib/Repeated/PublicMonitoring/FolkTheorem.lean), [belief-free equilibria and strong self-generation](GameTheoryLib/Repeated/PrivateMonitoring.lean), [stochastic-game folk theorems](GameTheoryLib/Repeated/StochasticFolk.lean), [folk theorems for a fixed](GameTheoryLib/Repeated/Finite/FolkTheorem.lean) and [an unknown number of rounds](GameTheoryLib/Repeated/LongRun/FolkTheorem.lean), [repeated power control](GameTheoryLib/Examples/Repeated/PowerCooperation.lean), [cooperation with a little irrationality](GameTheoryLib/Repeated/Finite/TriggerTypes.lean), [the theorem of Benoît and Krishna](GameTheoryLib/Repeated/Finite/MinmaxFolk.lean), [the infinite game as a limit of long games](GameTheoryLib/Repeated/Finite/LongHorizon.lean), [renegotiation](GameTheoryLib/Repeated/Discounted/Renegotiation.lean), also [for a fixed number of rounds](GameTheoryLib/Repeated/Finite/RenegotiationLimit.lean) | **Proved** · 10A, 10B1, 10B2, 10C, 10D, 10E1, 10E2, 10F, 10G, 10H, 10I, 10J, 10K, 10L, 10M, 10N, 10O, 10P, 10Q, 10R, 10S, 10T |

---

### Summary of Proved Results

In 1A, [`GameTheoryLib.NormalForm.ZeroSum.SaddlePoint`](GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean)
proves interchangeability under a preorder. For finite nonempty actions and
linearly ordered costs, the [two security values coincide exactly when a pure
saddle exists](GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean). In
[`GameTheoryLib.Examples.NormalForm.MatchingPennies`](GameTheoryLib/Examples/NormalForm/MatchingPennies.lean),
the lower value is 0 and the upper value is 1, so no pure saddle exists.

In 1B, [`MixedStrategy`](GameTheoryLib/NormalForm/MixedStrategy.lean) models finitely
supported probability distributions and [`G.mixedExtension`](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean)
uses the expected cost of independent draws. For [both players](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean),
a mixture is a best response exactly when all actions in its support are
best responses. In [mixed matching pennies](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean),
either uniform strategy forces cost $1/2$, so the uniform pair is a saddle.

In 1C, [Sion's theorem gives a saddle](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean)
for separately continuous convex–concave costs on nonempty compact convex
action sets. For finite nonempty games with real costs, [von Neumann's
theorem gives a mixed saddle](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean) and
equal security values.
[Matching pennies](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean)
has mixed value $1/2$. In the [quadratic game](GameTheoryLib/Examples/NormalForm/QuadraticMinimax.lean)
on $[-1,1]^2$ with $\gamma\ge0$, a saddle exists exactly when $\gamma\ge1$,
including the boundary where the maximizing player's cost is affine in $w$.

In 1G, both players choose [probability measures](GameTheoryLib/NormalForm/ZeroSum/MeasureExtension.lean) on infinite sets
of actions. For example, one hidden inspection at the [best random time](GameTheoryLib/NormalForm/ZeroSum/Timeliness.lean)
finds a violation after $1/e$ of the time.

In 1H, both players [need all actions](GameTheoryLib/NormalForm/ZeroSum/CompletelyMixed.lean). By Kaplansky's theorem, they have
the same number of actions and unique optimal mixtures. An application decides if
[radio links](GameTheoryLib/Examples/NormalForm/InterferingLinks.lean) that disturb each other can compensate all noise levels.

In 1I, the cost is convex in the choice of the minimizer. In dimension $n$, the other player then needs only
$n + 1$ actions in an optimal [random choice](GameTheoryLib/NormalForm/ZeroSum/FewActions.lean). For example, three users determine the best place
for [one antenna](GameTheoryLib/Examples/NormalForm/OneAntenna.lean) in the plane.

In 1J, the cost depends on only $n$ numbers of the minimizer, for example as a polynomial of degree $n$. Then
[both players](GameTheoryLib/NormalForm/ZeroSum/Separable.lean) have optimal random choices between $n + 1$ actions. For a sum of $n$ products
and connected sets of actions, $n$ actions are enough. An application is
[a jammer](GameTheoryLib/Examples/NormalForm/AntennaArray.lean) that disturbs an array of antennas.

In 1K, the [dimension theorem](GameTheoryLib/NormalForm/ZeroSum/OptimalDimension.lean) compares the optimal mixtures of both players in a matrix game.
The player with more useful actions has more freedom. For example, a transmitter can
[hop between two channels or use both](GameTheoryLib/Examples/NormalForm/ChannelHopping.lean), but the jammer has only one optimal mixture.

In 1L, the cost is an [analytic function of the difference](GameTheoryLib/NormalForm/ZeroSum/AnalyticCost.lean) of two numbers, for example a Gaussian
bell. Then the optimal random choices use only finitely many numbers, although each player can choose from an interval. An application is
[a sensor and an intruder](GameTheoryLib/Examples/NormalForm/SensorAndIntruder.lean).

In 1M, only one player has [finitely many actions](GameTheoryLib/NormalForm/ZeroSum/SemiInfinite.lean), for example the possible states of a
channel. The game still has a value. It also gives a proof that convex sets have a [common point](GameTheoryLib/NormalForm/ZeroSum/CommonPoint.lean),
and the best place for a relay between [three roads](GameTheoryLib/Examples/NormalForm/ThreeRoads.lean).

In 2A, [every maximal strict improvement path](GameTheoryLib/NormalForm/Potential/Basic.lean)
in a finite potential game with linearly ordered payoffs reaches a pure Nash
equilibrium in fewer moves than there are profiles. The proof only needs
[strict increase along improvement edges](GameTheoryLib/NormalForm/Potential/Basic.lean).
[Rosenthal's exact potential](GameTheoryLib/NormalForm/Potential/Congestion.lean) gives
pure equilibrium existence for unweighted congestion games with finite nonempty
profile spaces (without requiring a finite resource type). On
[two parallel roads](GameTheoryLib/Examples/NormalForm/TwoRoute.lean) the equilibria
split the drivers. In [matching pennies with an exit](GameTheoryLib/Examples/NormalForm/MatchingPenniesExit.lean),
a unique equilibrium coexists with a cycle that rules out every such potential.

In 2E, a game has an exact potential
[exactly when payoff changes cancel around every four-move cycle](GameTheoryLib/NormalForm/Potential/Exact.lean),
even with infinitely many players. With finitely many players, that potential is
unique up to a constant.
Every [symmetric two-by-two game](GameTheoryLib/Examples/NormalForm/PotentialPrisonersDilemma.lean)
passes this test and matching pennies fails it. An exact potential is also the same as
[a common payoff plus dummy terms](GameTheoryLib/NormalForm/Potential/Constructions.lean),
and symmetric pairwise interactions give one, as in the
[max-cut game](GameTheoryLib/Examples/NormalForm/MaxCut.lean).
A [weighted potential](GameTheoryLib/NormalForm/Potential/Weighted.lean) allows each
player their own payoff scale.

In 2F, a game has an ordinal potential with values in some linear order
[exactly when it has no weak improvement cycle](GameTheoryLib/NormalForm/Potential/Ordinal.lean).
For countably many profiles the potential can be real-valued. [Two small games](GameTheoryLib/Examples/NormalForm/PotentialClasses.lean)
separate exact, ordinal, and generalized ordinal potentials.
Finite games with a [pseudo-potential](GameTheoryLib/NormalForm/Potential/BestResponse.lean)
have a pure equilibrium. Best-response play stops when there is a best-response
potential. In a [two-by-three game](GameTheoryLib/Examples/NormalForm/PseudoPotentialCycle.lean)
with a pseudo-potential it can cycle.

In 2B, [pure Stackelberg equilibria exist](GameTheoryLib/NormalForm/Stackelberg.lean)
for finite nonempty actions and linearly ordered payoffs under both
optimistic and pessimistic tie-breaking.
The leader earns at least the pure Nash payoff
when the follower's best reply to the Nash row is unique. In a zero-sum
game the [minimizing leader pays the upper security value](GameTheoryLib/NormalForm/ZeroSum/Stackelberg.lean).
The [investment games](GameTheoryLib/Examples/NormalForm/Stackelberg.lean) show a strict gain
from commitment and distinct values under the two tie rules.

In 2C, finitely many players choose actions from convex sets in a
[constrained game](GameTheoryLib/NormalForm/Constrained.lean). Each payoff
is differentiable and concave in the player's own action. For any positive
weights on the [negative payoff gradients](GameTheoryLib/NormalForm/ConcaveVI.lean),
Nash equilibrium is equivalent to a variational inequality.
Strict monotonicity gives at most one equilibrium.
On nonempty closed action sets, strong monotonicity ($m>0$) and a Lipschitz bound
give existence and uniqueness
via a [contracting projected step](GameTheoryLib/MathlibExtras/VariationalInequality.lean).
The [projection characterization and nonexpansiveness](GameTheoryLib/MathlibExtras/MetricProjection.lean)
work on nonempty complete convex sets in real inner product spaces, and
[5B](PHASES.md#5b-approachability) uses them. In the
[coupled quadratic game](GameTheoryLib/Examples/NormalForm/CoupledQuadratic.lean),
the first player reaches the upper endpoint at the unique equilibrium $(1,1/2)$.
On compact sets, a continuous [monotone field](GameTheoryLib/MathlibExtras/MonotoneVI.lean)
is enough for existence. The [cyclic crowding example](GameTheoryLib/Examples/NormalForm/CyclicCrowding.lean)
is monotone but not strictly, and has no potential.

In 2G, a pure equilibrium exists on compact action spaces when a
potential is upper semicontinuous. For a
[concave differentiable potential](GameTheoryLib/NormalForm/Potential/Concave.lean),
equilibria are exactly its maximizers, so strict concavity leaves at most one.
[Cournot competition](GameTheoryLib/Examples/NormalForm/Cournot.lean) with linear demand is
the worked example. A [potential with a kink](GameTheoryLib/Examples/NormalForm/ConcavePotentialTies.lean)
is strictly concave and still has many equilibria. Games with smooth payoffs on open
convex sets have an exact potential
[exactly when their cross-derivatives agree](GameTheoryLib/NormalForm/Potential/CrossDerivative.lean).
If an exact potential is bounded above,
[all $`\varepsilon`$-improvements stop at an $`\varepsilon`$-equilibrium](GameTheoryLib/NormalForm/Potential/Approximate.lean).
Bounded payoffs with an [ordinal potential](GameTheoryLib/Examples/NormalForm/UnboundedPotential.lean)
do not suffice.

In 2H, a [smooth game](GameTheoryLib/NormalForm/Smoothness.lean) bounds the cost of
every pure, mixed or coarse correlated equilibrium by a constant times the optimum. The
same constant covers [repeated play](GameTheoryLib/Repeated/NoRegret/PriceOfAnarchy.lean) up to
the regrets of 5C. For [congestion games with nonnegative affine costs](GameTheoryLib/NormalForm/Potential/AffineCongestion.lean)
the constant is $5/2$, and the best equilibrium costs at most $8/5$ times the optimum. A
[game with three players](GameTheoryLib/Examples/NormalForm/CyclicCongestion.lean) attains $5/2$.

In 2I, every finite game has a [Nash equilibrium in mixed strategies](GameTheoryLib/NormalForm/Existence.lean).
Games with finitely many players also have a Nash equilibrium if their action sets are nonempty, compact and
convex in finite dimension, and payoffs are continuous and concave in the own action. The proof goes through [Brouwer's fixed-point theorem](GameTheoryLib/MathlibExtras/Brouwer.lean).
If two players [choose the largest number](GameTheoryLib/Examples/NormalForm/LargestNumber.lean), there is
no equilibrium in mixed strategies with finite support.

In 2J, every game with compact metrizable action spaces and continuous payoffs has a
[Nash equilibrium in mixed strategies](GameTheoryLib/NormalForm/ContinuousGames.lean), where mixed strategies
are probability measures. The proof uses Ky Fan's inequality in infinite dimension. This inequality also gives
the fixed-point theorems of [Kakutani–Fan–Glicksberg and Schauder–Tychonoff](GameTheoryLib/MathlibExtras/KakutaniFan.lean).
[Berge's maximum theorem](GameTheoryLib/MathlibExtras/Berge.lean) shows how best responses depend on parameters.

In 2K, monotone best responses replace concavity. A [supermodular game](GameTheoryLib/NormalForm/Supermodular.lean)
has a greatest and a least pure equilibrium. If best responses are monotone and scale by less than their argument,
there is [at most one equilibrium](GameTheoryLib/NormalForm/StandardBestResponse.lean), and best-response play
converges to it. Both apply to wireless networks, where users choose their
[transmit powers](GameTheoryLib/Examples/NormalForm/PowerControl.lean) or
[split a power budget](GameTheoryLib/Examples/NormalForm/PowerAllocation.lean) over channels.

In 2L, [rationalizable strategies](GameTheoryLib/NormalForm/Rationalizable.lean) are compared with the iterated elimination of
strategies that are strictly dominated by a mixed strategy. Both agree if beliefs can be correlated. Every finite game has a
[perfect equilibrium](GameTheoryLib/NormalForm/Perfect.lean), which never uses weakly dominated actions.

In 2M, the [order of elimination](GameTheoryLib/NormalForm/EliminationOrder.lean) does not matter for strict dominance. For
weak dominance it [can matter](GameTheoryLib/Examples/NormalForm/WeakDominance.lean), but no order creates new equilibria. In a
finite game that is solved by strict dominance, players who take turns with best replies reach the equilibrium.

In 2N, the perfect equilibria of a finite two-player game are the Nash equilibria
[without weakly dominated strategies](GameTheoryLib/NormalForm/Undominated.lean). With three players this
[fails](GameTheoryLib/Examples/NormalForm/TwoMistakes.lean).

In 2O, random improvements end in a pure Nash equilibrium with probability one if and only if the finite game is
[weakly acyclic](GameTheoryLib/NormalForm/WeaklyAcyclic.lean). For random best replies, the paths to the equilibrium have
to consist of best replies, which is [more](GameTheoryLib/Examples/NormalForm/SecondBest.lean).

In 2P, limits of equilibria are equilibria of the limit game. By the theorem of Kohlberg and Mertens, the
[pairs of a game and an equilibrium](GameTheoryLib/NormalForm/EquilibriumManifold.lean) form a space that is homeomorphic to
the space of games. Some equilibria [disappear](GameTheoryLib/Examples/NormalForm/TippingPoint.lean) after a small change
of the payoffs.

In 2Q, a [proper equilibrium](GameTheoryLib/NormalForm/Proper.lean) is a perfect equilibrium in which costly mistakes are
much less likely than others. Every finite game has one. Not every perfect equilibrium is
[proper](GameTheoryLib/Examples/NormalForm/CostlyMistake.lean).

In 2R, a planner writes the [rules of a game](GameTheoryLib/NormalForm/Implementation.lean) without knowing the payoffs. By
Maskin's theorem, the equilibria can lead to a goal only if the goal is monotonic. With three or more players and without a
veto, this is also enough. King Solomon has a goal that is [not monotonic](GameTheoryLib/Examples/NormalForm/TwoMothers.lean).

In 2S, voters choose between [options on a line](GameTheoryLib/NormalForm/SinglePeaked.lean). The median of their favorite options does
not lose any direct vote, invites no lies, and is the choice of two competing parties. The
[average](GameTheoryLib/Examples/NormalForm/AverageVote.lean) invites lies.

In 2T, only the output is visible, and not the action. A [contract](GameTheoryLib/NormalForm/Contract.lean) with an agent who is neutral to
risk can still be as good as with visible actions. [Partners](GameTheoryLib/NormalForm/Partnership.lean) who share the whole output do not
choose efficient efforts in general, for example [relays](GameTheoryLib/Examples/NormalForm/SharedRelays.lean) that share a reward.

In 2U, Moulin's theorem describes [all rules](GameTheoryLib/NormalForm/PhantomVoters.lean) for votes on a line that invite no lies and treat all
voters in the same way. They are medians with additional fixed votes. For example, the fixed votes can protect the
[present state](GameTheoryLib/Examples/NormalForm/StatusQuo.lean).

2V continues 2T. In the best contract, the [pay](GameTheoryLib/NormalForm/IncentivePay.lean) follows what the output says about the effort. It
increases with the output only under conditions on the probabilities. A [relay](GameTheoryLib/Examples/NormalForm/LuckyOutput.lean) shows what can
happen without them.

2W also continues 2T. If the efforts of two partners have different effects, then some [shares](GameTheoryLib/NormalForm/PartnershipShares.lean)
of the whole output make efficient efforts an equilibrium. For example, two senders each get the value of their own
[layer of a video](GameTheoryLib/Examples/NormalForm/LayeredVideo.lean).

In 2X, each voter names some candidates. If a voter can name [any number](GameTheoryLib/NormalForm/ApprovalVoting.lean) of them, then there are
good reasons to be [honest](GameTheoryLib/NormalForm/ApprovalLevels.lean). If the voters only have good and bad candidates, then the
[winners](GameTheoryLib/NormalForm/ApprovalElection.lean) do not lose any direct vote.

In 2Y, coalitions can [veto](GameTheoryLib/NormalForm/VetoPower.lean) some options. If this power is convex, then there is always a stable option. In
the [example](GameTheoryLib/Examples/NormalForm/PowerLevels.lean), ten users find a power level that respects a minority of four users.

In 2Z, two sellers choose [places](GameTheoryLib/NormalForm/LocationGame.lean) on a line, and then their prices. If the cost of the way grows with the
square of the distance, then they go to the two ends of the line. In [Hotelling's model](GameTheoryLib/NormalForm/HotellingLine.lean) with linear costs,
there may be no equilibrium of the prices. In the [example](GameTheoryLib/Examples/NormalForm/TwoStations.lean), the sellers are two radio providers.

In 2AA, many sellers only choose [places](GameTheoryLib/NormalForm/PlacesOnLine.lean) on a line. There is an equilibrium for all
[numbers of sellers](GameTheoryLib/NormalForm/PlacesOnLineCount.lean) except three. For [six stations](GameTheoryLib/Examples/NormalForm/SixStations.lean),
there are infinitely many.

In 2AB, transmitters share a channel [by chance](GameTheoryLib/Examples/NormalForm/RandomAccess.lean). For `K` equal users, there are
[`2 ^ K - 1`](GameTheoryLib/Examples/NormalForm/RandomAccessCount.lean) equilibria, but only
[one rate](GameTheoryLib/Examples/NormalForm/RandomAccessStability.lean) is evolutionarily stable.

In 2AC, each user chooses one of [several channels](GameTheoryLib/Examples/NormalForm/ChannelChoice.lean). For
[two channels](GameTheoryLib/Examples/NormalForm/TwoChannels.lean), we find all mixed equilibria.

In 2AD, the users of one channel [pay for their power](GameTheoryLib/Examples/NormalForm/PowerPricing.lean). There is exactly one equilibrium. With the
right prices, the users choose the powers that are best for all of them.

In 2AE, an inventor [sells licenses for a patent](GameTheoryLib/Examples/NormalForm/Licensing.lean) to firms that choose quantities. We find the best number
of licenses in an auction, and compare the auction with a fixed fee and with a payment for each unit.

In 2AF, each user of a network only needs a minimum quality. We say when all users can be satisfied, for [power control and random
access](GameTheoryLib/Examples/NormalForm/ServiceDemands.lean) and for the [choice of a channel](GameTheoryLib/Examples/NormalForm/ChannelLoads.lean).

In 2AG, users of a shared channel [adjust their probabilities](GameTheoryLib/Examples/NormalForm/AccessAdjustment.lean) step by step. They find the
smallest solution if they start low, but from a high start they can fail forever.

In 2AH, the users of a shared channel have a [limited amount of energy](GameTheoryLib/Examples/NormalForm/EnergyBudget.lean). If they take turns, then
no slot is lost, and no group of users wants to change this.

In 2AI, users only disturb the [receivers near them](GameTheoryLib/Examples/NormalForm/SpatialAccess.lean). With a price, the equilibria are the stable
sets of von Neumann and Morgenstern. Three users in a circle have no equilibrium with fixed actions.

In 2AJ, users who wait can have a [regret](GameTheoryLib/Examples/NormalForm/RandomAccessRegret.lean). It acts like a higher gain. If the users decide by
chance, then there is also an equilibrium for users in a circle.

In 2AK, users split their power over several channels, and each user has an [own receiver](GameTheoryLib/Examples/NormalForm/ParallelChannels.lean).
[Relays](GameTheoryLib/Examples/NormalForm/ChannelsWithRelays.lean) can help. For two users and
[two bands](GameTheoryLib/Examples/NormalForm/TwoBands.lean), there are one, two, three or infinitely many equilibria.

In 2AL, users repeat [water-filling](GameTheoryLib/Examples/NormalForm/WeakInterference.lean) in any order. For weak interference, this leads to the only
equilibrium.

In 2AM, all users have the same receiver. Then repeated [water-filling](GameTheoryLib/Examples/NormalForm/PowerAllocationPlay.lean) leads to the highest sum
rate for all gains. This is a case of [best replies in turns](GameTheoryLib/NormalForm/Potential/BestResponsePlay.lean) with a continuous potential.

In 2AN, this game has [only one equilibrium](GameTheoryLib/Examples/NormalForm/PowerAllocationUnique.lean) for almost all gains.

In 2AO, players [sometimes make mistakes](GameTheoryLib/NormalForm/Potential/LogitPlay.lean). In a finite game with an exact potential, few mistakes lead to
the profiles with the highest potential. When players [hunt together](GameTheoryLib/Examples/NormalForm/HuntTogether.lean), this is not always the best
equilibrium for them.

In 2AP, all players make mistakes at the same time. Such a [logit equilibrium](GameTheoryLib/NormalForm/LogitEquilibrium.lean) exists in each finite game,
and it is almost a Nash equilibrium.

In 2AQ, a player [pays for each change of the action](GameTheoryLib/NormalForm/Potential/MovingCosts.lean). In a game with an exact potential, the
total cost stays bounded, and the play comes close to profiles where no change is worth its cost. When two users
[fill a channel](GameTheoryLib/Examples/NormalForm/FillTheChannel.lean), such costs make their shares more equal.

In 2AR, the players know nothing about the game, but they sometimes [try another action](GameTheoryLib/NormalForm/Experiments.lean). In a finite weakly acyclic
game, rare experiments lead to a pure Nash equilibrium in almost all steps.

In 2AS, relays send [estimates of their signal](GameTheoryLib/Examples/NormalForm/RelaysWithEstimates.lean). This never hurts for given powers, and there is always
an equilibrium.

In 2AT, we ask [how long](GameTheoryLib/NormalForm/Potential/LogitTime.lean) players with mistakes need. With much noise, about $K\log K$ steps are enough for $K$ players.
With little noise, a [large hunt](GameTheoryLib/Examples/NormalForm/LargeHunt.lean) needs a time that is exponential in $K$.

In 2AU, users start on an [expensive channel](GameTheoryLib/Examples/NormalForm/ExpensiveChannel.lean). With any noise, most of them are still there while few users have been drawn.

In 2AV, a mediator cannot help the players of a concave game if [Rosen's condition](GameTheoryLib/NormalForm/CorrelatedConcave.lean) holds: the only correlated equilibrium is the pure one.

In 2AW, users and receivers have [several antennas](GameTheoryLib/Examples/NormalForm/MultipleAntennas.lean). There is one equilibrium with fast fading, for each order in which the receiver
decodes the users. If it decodes them one after the other, this also holds for [fixed channels](GameTheoryLib/Examples/NormalForm/MultipleAntennasFixed.lean).

In 2AX, these users [take turns](GameTheoryLib/Examples/NormalForm/MultipleAntennasPlay.lean), and each one chooses its best covariance matrix. For fixed channels, the sum rate converges to its
maximum from each start.

In 2AY, we return to the planner of 2R. If a small error is allowed, then [some rules](GameTheoryLib/NormalForm/VirtualImplementation.lean) lead to every goal, also if it is not monotonic. The players only need to remove strictly
dominated messages. This is the theorem of Abreu and Matsushima. An example is the choice of a [restaurant](GameTheoryLib/Examples/NormalForm/SecondChoice.lean).

In 2AZ, groups of players can change their actions together. A [strong equilibrium](GameTheoryLib/NormalForm/StrongEquilibrium.lean) is stable against all groups. If each player uses [one resource](GameTheoryLib/NormalForm/Potential/StrongCongestion.lean), for example one channel, then every Nash equilibrium is strong.

In 2BA, the payoffs can jump. [Reny's theorem](GameTheoryLib/NormalForm/DiscontinuousExistence.lean) still gives a pure equilibrium if some player can always secure a better payoff. For example, two [base stations on a street](GameTheoryLib/Examples/NormalForm/StationsOnStreet.lean) have an equilibrium.
[Tian's theorem](GameTheoryLib/NormalForm/RecursiveUpset.lean) gives an exact condition for all games with compact strategy sets.

In 2BB, the players choose at random, and the payoffs can jump. There is a [mixed equilibrium](GameTheoryLib/NormalForm/DiscontinuousMixed.lean) if some player can always secure a better payoff in the game with mixed strategies. So sellers on a line always have an equilibrium with [random places](GameTheoryLib/NormalForm/PlacesOnLineMixed.lean), also three sellers.
But the game of Sion and Wolfe has [no mixed equilibrium](GameTheoryLib/Examples/NormalForm/NoMixedEquilibrium.lean).

In 2BC, three sellers on a line get a [simple equilibrium](GameTheoryLib/NormalForm/ThreeSellers.lean): each takes a random place in the middle half of the line, and all places there have the same probability.

In 2BD, we count equilibria. Almost every finite game with two players has an [odd number of equilibria](GameTheoryLib/NormalForm/NondegenerateGames.lean). The proof walks along the edges of a polytope and does not use a fixed-point theorem.

In 2BE, there are [many players](GameTheoryLib/NormalForm/LargeGames.lean), and only the shares of the actions matter. Then there is a pure profile at which nobody can gain much, and the error is of order `1 / n` for `n` players. If one player becomes more and more sensitive as the number of players grows, then this is not true for [this player](GameTheoryLib/Examples/NormalForm/SensitivePlayer.lean).

In 2BF, political parties choose positions on a line, and each party with enough votes [survives](GameTheoryLib/NormalForm/FreeEntry.lean). There is always a set of parties that leaves no place for another one. If the number of seats is fixed instead, then [eight voters](GameTheoryLib/Examples/NormalForm/EightVoters.lean) are enough for a counterexample.

In 2BG, a player has preferences over lotteries, and not numbers. Von Neumann and Morgenstern say when the preferences come from an [expected utility](GameTheoryLib/NormalForm/ExpectedUtility.lean). By a theorem of Harsanyi, a planner who respects all players then maximizes a [sum of their utilities](GameTheoryLib/NormalForm/SocialUtility.lean). [Two natural choices](GameTheoryLib/Examples/NormalForm/LotteryChoices.lean) do not fit into this theory.

In 2BH, nobody knows the probabilities of the states. By the theorem of Anscombe and Aumann, a player with consistent choices still acts as if there were [probabilities](GameTheoryLib/NormalForm/SubjectiveProbability.lean), and the choices determine them. We also say when [all players who like money](GameTheoryLib/NormalForm/StochasticDominance.lean) agree on the better lottery. [Ellsberg's urn](GameTheoryLib/Examples/NormalForm/UnknownUrn.lean) shows natural choices that no probabilities explain.

In 2BI, the law decides who pays. After an [accident](GameTheoryLib/NormalForm/AccidentLaw.lean), a standard of care for one person is enough to make both careful. After a [broken contract](GameTheoryLib/NormalForm/ContractDamages.lean), damages protect the buyer, who then invests too much. [A road and a spare part](GameTheoryLib/Examples/NormalForm/SparePart.lean) are examples with numbers.

In 2BJ, we look at [choices from menus](GameTheoryLib/NormalForm/ChoiceFunctions.lean). Arrow's condition says exactly when they come from a utility function. A player who does not notice small differences needs a utility function with a [threshold](GameTheoryLib/NormalForm/ThresholdPreference.lean). The theorem of Scott and Suppes says when one constant threshold is enough. The example is [sugar in the coffee](GameTheoryLib/Examples/NormalForm/SugarInCoffee.lean).

In 2BK, two equilibria are possible, and we ask which one is [less risky](GameTheoryLib/NormalForm/RiskDominance.lean). Three axioms of Harsanyi and Selten determine the answer. If the players see the payoffs with a [small error](GameTheoryLib/Information/Bayesian/GlobalGame.lean), then only the less risky actions are left. The example is a [shared well](GameTheoryLib/Examples/NormalForm/SharedWell.lean).

In 2BL, we ask when [one number](GameTheoryLib/NormalForm/OrdinalUtility.lean) for each option can describe a preference. Countably many options must separate all others. For options with [two parts](GameTheoryLib/NormalForm/UtilityForms.lean), we also say when the payoff is a sum. In the example, three buyers [compare phones](GameTheoryLib/Examples/NormalForm/PhoneChoice.lean).

In 2BM, players [cannot compare all lotteries](GameTheoryLib/NormalForm/PartialPreference.lean), but there is still a linear utility function for their strict preferences. We also say when [probabilities](GameTheoryLib/NormalForm/ComparativeProbability.lean) describe which events are more likely. In the example, a fan compares [five teams](GameTheoryLib/Examples/NormalForm/FiveTeams.lean) without cycles, but no probabilities explain this.

In 2BN, preferences can [go in a circle](GameTheoryLib/NormalForm/ComparisonUtility.lean). There is still a best lottery, and each finite game still has a Nash equilibrium. In the example, a buyer compares [three laptops](GameTheoryLib/Examples/NormalForm/LaptopChoice.lean).

In 2BO, people [bargain around a bad law](GameTheoryLib/NormalForm/BuyingRights.lean). This works if all costs are known, but not if one side does not know the cost of the other side. With [three firms](GameTheoryLib/Examples/Coalitional/LaundryAndFactories.lean), the law matters even if all agreements are possible.

In 2BP, two houses and a President [make a law](GameTheoryLib/NormalForm/LawMaking.lean), or leave the decision to an agency. If nobody can reject the decision of the agency, then the policy is [much closer](GameTheoryLib/Examples/NormalForm/CleanAirAct.lean) to the President.

In 2BQ, [Savage's theorem](GameTheoryLib/NormalForm/SavageProbability.lean) gives a probability to a player who only says which of two events is more likely. The events must have small parts. One example is [a random whole number](GameTheoryLib/Examples/NormalForm/RandomNumber.lean).

In 2BR, a player chooses between [acts, which give an outcome in each state](GameTheoryLib/NormalForm/SavageUtility.lean). Under Savage's conditions, the player acts as if there were probabilities and utilities, and the choices show both. One example is [a prize for a random number](GameTheoryLib/Examples/NormalForm/NumberPrizes.lean).

In 2BS, [Savage's theorem](GameTheoryLib/NormalForm/SavageIntegral.lean) covers acts with infinitely many outcomes, and [its conditions describe exactly](GameTheoryLib/NormalForm/SavageCharacterization.lean) the players who maximize a bounded expected utility. One example is [a random waiting time](GameTheoryLib/Examples/NormalForm/RandomWait.lean) that is worse than each fixed one.

In 2BT, two candidates only know the [chances of each vote](GameTheoryLib/NormalForm/ProbabilisticVoting.lean). In an equilibrium, both choose the position with the largest sum or the largest product of the utilities. This needs a positive derivative, as [five voters](GameTheoryLib/Examples/NormalForm/CubicVoters.lean) show.

In 2D, [`PayoffSpace`](GameTheoryLib/NormalForm/Decomposition/PayoffSpace.lean)
and [`FlowGraph`](GameTheoryLib/NormalForm/Decomposition/FlowGraph.lean) equip
fixed-action finite games and skew-symmetric unilateral-deviation flows with
Hilbert-space inner products, proving adjointness between coboundary $\delta_0$
and divergence $`\delta_0^*`$. In
[`Subspaces`](GameTheoryLib/NormalForm/Decomposition/Subspaces.lean), own-action
averaging realizes the orthogonal projection onto non-strategic games
$\mathcal{N} = \ker D$, $D$ is an inner-product isometry on $\mathcal{N}^\perp$,
and normalized harmonic games satisfy $\sum_i |A_i| u_i(a) = 0$ at every profile.
Phase C1a aligns these inner products with `[CMOP11]` (8) and (44).
The [pseudoinverse](GameTheoryLib/MathlibExtras/Pseudoinverse.lean) and
[Helmholtz decomposition](GameTheoryLib/MathlibExtras/Helmholtz.lean) specialize
to the [game graph](GameTheoryLib/NormalForm/Decomposition/Helmholtz.lean),
where $`D^\dagger=D^*`$ and $\delta_1 D=0$.
In [`Harmonic`](GameTheoryLib/NormalForm/Decomposition/Harmonic.lean),
extending [`NormalForm/MixedStrategy`](GameTheoryLib/NormalForm/MixedStrategy.lean)
to general $N$-player mixed extensions, every finite harmonic game with nonempty
action sets admits the uniform profile as a mixed Nash equilibrium. In
[`Hodge`](GameTheoryLib/NormalForm/Decomposition/Hodge.lean), every finite game
decomposes uniquely and orthogonally as
$u = u_{\mathrm{pot}} + u_{\mathrm{harm}} + u_{\mathrm{nonstrat}}$
(`existsUnique_hodgeDecomposition`, `isInternal_hodgeSubspace`), preserving both
pure and mixed Nash equilibria under its strategic projection.
[`Examples/NormalForm/HodgeDecomposition`](GameTheoryLib/Examples/NormalForm/HodgeDecomposition.lean)
decomposes payoff-form matching pennies ($u_{\mathrm{pot}}=0$), two-route
congestion ($u_{\mathrm{harm}}=0$), and a composite $2\times 2$ benchmark with
all three components nonzero.

Phase C1b gives [explicit Hodge components](GameTheoryLib/NormalForm/Decomposition/Operators.lean)
from the scalar Laplacian and the [dimensions of all five game subspaces](GameTheoryLib/NormalForm/Decomposition/Dimensions.lean).
For $n$ profiles and $m$ players with nonempty action sets, the normalized
potential games have dimension $n-1$, and the full harmonic space has
dimension $(m-1)n+1$. The [square bimatrix formulas](GameTheoryLib/NormalForm/Decomposition/Bimatrix.lean)
apply after own-action centering. The [generalized rock-paper-scissors example](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
computes all three components for arbitrary real stakes.

Phase C2 adds [correlated equilibrium](GameTheoryLib/NormalForm/Correlated.lean)
and proves that every pure or mixed Nash equilibrium of a harmonic game
makes each player indifferent across all actions. With two active players,
the games with a pure equilibrium form a closed, nowhere dense,
[Haar-null set](GameTheoryLib/NormalForm/Decomposition/HarmonicCE.lean).
For two players with $m\ge n\ge 1$ actions,
[almost every harmonic game](GameTheoryLib/NormalForm/Decomposition/GenericRank.lean)
has a correlated equilibrium set of affine dimension $m-n$ consisting of
independent mixed equilibria. For larger games, a
[size bound](plans/CMOP11-C2.md) guarantees a correlated equilibrium
with uniform marginals that independent play cannot produce.

Phase C3 computes the [zero-sum and identical-interest intersections](GameTheoryLib/NormalForm/Decomposition/ZeroSum.lean)
with the potential and harmonic spaces. The unique
[nearest potential game](GameTheoryLib/NormalForm/Decomposition/NearPotential.lean)
discards the harmonic component. Between any two games at weighted distance
$\alpha$, a pure or mixed $\varepsilon$-equilibrium transfers with tolerance
$\varepsilon+2\alpha/\sqrt{h_i}$ for player $i$ with $h_i$ actions.
The [Table 6 example](GameTheoryLib/Examples/NormalForm/CMOP11.lean) shows
why averaging both players' payoffs can miss the nearest potential game.
On a finite nonempty profile space, [a nonstrategic shift](GameTheoryLib/NormalForm/Decomposition/Efficiency.lean)
can make the pure Nash and Pareto sets coincide exactly when a pure
equilibrium exists.

Phase C4 completes the [journal map](GameTheoryLib/Papers/Candogan2011.lean).
The [road-sharing cube](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
exhibits a curl-free flow with both gradient and harmonic components.
The same module verifies the four improving edges and two pure equilibria
of Battle of the Sexes. The [papers page](https://gametheorylib.org/papers.html#CMOP11)
separates the published numbering from the Pareto companion and links the
[edition checks](plans/CMOP11-errata.md).

In 3A, a [finite-horizon game](GameTheoryLib/Dynamic/Defs.lean)
records past states and joint actions. When a finer signal determines a
coarser one, [composing the policy with the decoder](GameTheoryLib/Dynamic/Observation.lean)
preserves [every trajectory and every worst-case cost bound](GameTheoryLib/Dynamic/Guarantees.lean).
For finite nonempty policy spaces, the upper value cannot increase.
In [sign cancellation](GameTheoryLib/Examples/Dynamic/SignCancellation.lean)
it drops from 1 for open-loop plans to 0 for state feedback.
The [adversary observation](GameTheoryLib/Dynamic/Guarantees.lean)
distinguishes simultaneous moves from controller-first play.

In 3B, the [minimax recursion](GameTheoryLib/Dynamic/Minimax.lean)
uses 1A's upper value at each state. For finite nonempty actions, linearly
ordered costs and monotone addition, one state policy
secures the value after every history, and a disturbance observing the control
forces the matching lower bound, characterizing achievable bounds
even for infinitely many states. With simultaneous moves, stage saddles
give a feedback saddle (`IsFeedbackSaddle`) against history-dependent deviations
from every history on arbitrary action spaces. In [one-stage matching pennies](GameTheoryLib/Examples/Dynamic/Minimax.lean),
the value is 1 when the controller moves first and 0 when it moves second.

In 3C, the [cost to go from any history](GameTheoryLib/Dynamic/Defs.lean)
records each player's remaining cost. Players move simultaneously. If a
state-feedback profile is Nash in each [stage game](GameTheoryLib/Dynamic/FeedbackNash.lean)
and realizes the proposed costs with the correct terminal condition, it
is Nash after every history (`IsFeedbackNash`).
The deviation bound allows a player to use the entire past and applies to
unbounded action spaces, including those in [4C](PHASES.md#4c-non-zero-sum-lq-games).
In [backup power](GameTheoryLib/Examples/Dynamic/BackupPower.lean), the
initial open-loop equilibrium fails after an outage, while the feedback
equilibrium prescribes the same maintenance and adds a repair if both users skip it.

In 3D, the controller sees the state before choosing an action. The
disturbance sees that action and the full history. With nonempty action
types, the [controlled predecessor](GameTheoryLib/Dynamic/Invariance.lean)
determines which starts allow [safety through the deadline (`CanStaySafe`)
or safe arrival at a target by then (`CanReachSafely`)](GameTheoryLib/Dynamic/Reachability.lean).
For finite $S$, at most $|S|$ rounds give its greatest controlled invariant subset.
A memoryless encoder with $k\ge1$ messages suffices exactly when
the safe regions of $k$ actions [cover](GameTheoryLib/Dynamic/InvariantCover.lean) $S$,
and reusing the code [keeps every trajectory](GameTheoryLib/Dynamic/Reachability.lean) in $S$.
In the [integer sign example](GameTheoryLib/Examples/Dynamic/SignInvariance.lean),
one message fails and two suffice.

In 3E, a person plays against their [future selves](GameTheoryLib/Dynamic/FutureSelves/Defs.lean), who
judge the future differently. [Equilibria exist](GameTheoryLib/Dynamic/FutureSelves/Equilibrium.lean) for
finitely many actions. If the selves agree up to a factor, an equilibrium is best for all of them. A
[task with a deadline](GameTheoryLib/Examples/Dynamic/Deadline.lean) shows a self that cannot carry out
its best plan.

In 3F, time is continuous. A smooth solution of the
[equation of Isaacs](GameTheoryLib/Dynamic/Differential/Isaacs.lean) gives optimal feedback rules for both
players, and coupled equations give a [feedback Nash equilibrium](GameTheoryLib/Dynamic/Differential/FeedbackNash.lean)
of many players. [Linear-quadratic games](GameTheoryLib/Dynamic/Differential/LQ.lean) reduce to a Riccati
differential equation, which [has a solution](GameTheoryLib/Dynamic/Differential/LQExistence.lean) if the
effect of the disturbance is costly enough. A [tug of war](GameTheoryLib/Examples/Dynamic/TugOfWar.lean) has an explicit solution.

In 3L, two players [make offers in turn](GameTheoryLib/Dynamic/AlternatingOffers.lean) until one is accepted.
Exactly one subgame-perfect equilibrium exists, and the first offer is accepted. For equally patient players
and quick offers, the [shares](GameTheoryLib/Examples/Dynamic/SplitTheUnit.lean) tend to the Nash bargaining
solution.

In 3M, an inspector can [inspect only a few times](GameTheoryLib/Dynamic/SequentialInspection.lean). The best
probability of an inspection has an explicit formula. It does not depend on what happened without an inspection.

In 3N, a detected violation is also bad for the inspector. Then it helps to
[announce the inspection strategy](GameTheoryLib/Dynamic/AnnouncedInspection.lean): the inspectee behaves legally as
long as inspections are left.

In 3O, two players choose elements of a set forever. If the target of the first player is
[open or closed](GameTheoryLib/Dynamic/InfiniteGame.lean), then one of the players can always win. For
[some other targets](GameTheoryLib/Dynamic/UndeterminedGame.lean), no player can.

In 3P, several players use up [a common resource](GameTheoryLib/Dynamic/Differential/CommonResource.lean). In an
equilibrium, each player always extracts a fixed share of the stock. This is faster than what is best for all.

In 3Q, the [resource grows back](GameTheoryLib/Dynamic/Differential/RenewableResource.lean), like the fish in a lake. Again,
fixed shares are an equilibrium, and the players catch too much.

In 4A, [`MathlibExtras/SchurComplement`](GameTheoryLib/MathlibExtras/SchurComplement.lean)
and [`MathlibExtras/QuadraticOptimization`](GameTheoryLib/MathlibExtras/QuadraticOptimization.lean)
provide `IsUnit`-based Schur-complement block inverses, positive definiteness of
saddle-block Schur complements, symmetric-matrix extensionality via polarization,
and completing-the-square global minimization/maximization characterizations on
`m → ℝ`. In [`NormalForm/ZeroSum/Quadratic`](GameTheoryLib/NormalForm/ZeroSum/Quadratic.lean),
`QuadraticGame` characterizes pure saddles by linear stationarity for positive
semidefinite curvatures (`isSaddlePoint_iff_stationarity`) and proves block
invertibility, unique saddle existence (`existsUnique_isSaddlePoint`),
Schur-complement elimination formulas, and closed-form saddle values when
$R, S \succ 0$; in [`NormalForm/ZeroSum/StateQuadratic`](GameTheoryLib/NormalForm/ZeroSum/StateQuadratic.lean),
`StateQuadraticGame` packages linear state-feedback gains
(`isSaddlePoint_gains`), the symmetric quadratic value form
(`cost_gains_eq_toQuadraticForm'`, `isSymm_valueMatrix`), and positive
semidefiniteness preservation (`posSemidef_valueMatrix_of_nonneg_zero`) for
4B's Riccati recursion. In
[`Examples/NormalForm/QuadraticSaddle`](GameTheoryLib/Examples/NormalForm/QuadraticSaddle.lean),
the unconstrained scalar game $(x+u+w)^2 + \rho u^2 - \gamma^2 w^2$ ($\rho > 0$)
admits a saddle iff $1 \le \gamma^2$, with a unique closed-form saddle for
$\gamma^2 > 1$, the unique affine-boundary saddle $(-x, \rho x)$ at
$\gamma^2 = 1$, and unbounded rows for $\gamma^2 < 1$.

In 4B, [`ZeroSumLQGame`](GameTheoryLib/Dynamic/LQ/ZeroSum/Defs.lean) specializes
3B to linear dynamics with time-varying quadratic weights. The
[Riccati proof](GameTheoryLib/Dynamic/LQ/ZeroSum/Riccati.lean) assumes nonnegative
state weights, positive definite control weights and strict disturbance
concavity at every step. It derives invertibility of $\Lambda_t$,
positive semidefinite value matrices and explicit linear feedback gains.
[Verification](GameTheoryLib/Dynamic/LQ/ZeroSum/Verification.lean) proves a saddle
after every history and bounds output plus terminal energy by
$`\gamma^2\sum_t\|w_t\|^2+x_0^\top P_0x_0`$. The strict concavity
[holds](GameTheoryLib/Dynamic/LQ/ZeroSum/Existence.lean) for all large $\gamma$. The
[two-stage scalar example](GameTheoryLib/Examples/Dynamic/ScalarLQ.lean) has
sharp gain $\sqrt{1+\sqrt{2}/2}$ including terminal energy. The boundary
saddle survives zero first-stage disturbance curvature. Below the threshold
the total cost is unbounded against every history-dependent controller.

In 4C, [`NashLQGame`](GameTheoryLib/Dynamic/LQ/Nash/Defs.lean) allows
different control dimensions and separate costs on the state and both
efforts. The [coupled Riccati equations](GameTheoryLib/Dynamic/LQ/Nash/CoupledRiccati.lean)
preserve symmetry of the cost matrices. With symmetric weights, strict
own-action convexity and joint invertibility at each step, the gains
give the unique Nash action pair in each continuation game.
[Feedback verification](GameTheoryLib/Dynamic/LQ/Nash/Verification.lean)
gives both quadratic costs and rules out profitable history-dependent
unilateral deviations after every history. In the [scalar example](GameTheoryLib/Examples/Dynamic/ScalarLQNash.lean),
effort prices $(1,2)$ give controls $(-2x/5,-x/5)$ and costs
$(8x^2/25,6x^2/25)$. Assume positive semidefinite state and cross-effort weights
and positive definite weights on each player's own effort. The recursion is
[solvable](GameTheoryLib/Dynamic/LQ/Nash/Existence.lean) if the state is scalar, if the players
have identical costs, or if all effort weights are multiplied by a sufficiently large common factor.
The [4C plan](plans/4C.md) records the conventions.

In 4D, [static teams](GameTheoryLib/Information/Teams/Defs.lean) minimize
a common cost under private signals. [Radner optimality](GameTheoryLib/Information/Teams/Radner.lean)
turns unilateral optimality into a global minimum under joint convexity and
differentiability within the feasible product at the candidate. In
[two-agent estimation](GameTheoryLib/Examples/Information/TeamEstimation.lean) this gives
coupled conditional equations and a unique two-bit solution of cost $7$.
The [nonconvex example](GameTheoryLib/Examples/Information/NonconvexTeam.lean) separates
the two optimality notions even with smooth, convex unilateral objectives.

In 5A, the [Shapley operator](GameTheoryLib/Repeated/Stochastic/Shapley.lean) contracts
in the sup norm with factor $\beta$. Its unique fixed point is the value
of the unnormalized discounted game. The [trajectory measure](GameTheoryLib/MathlibExtras/TrajectoryMeasure.lean)
and [explicit tail estimates](GameTheoryLib/Repeated/Stochastic/Discounted.lean)
show that [stationary mixed strategies](GameTheoryLib/Repeated/Stochastic/Optimality.lean)
secure that value against every behavioral deviation. In the
[two-state example](GameTheoryLib/Examples/Repeated/TwoState.lean), the greedy
policy costs $1/(2(1-\beta))$ while the value is $\min(1/(2(1-\beta)),1)$.
5B uses the same path law, as planned in [5A](plans/5A.md).

In 5K, the players care about the average cost of long games. The normalized discounted values
[converge](GameTheoryLib/Repeated/Stochastic/Asymptotic.lean) as the discount vanishes, and the limit is the
[uniform value](GameTheoryLib/Repeated/Stochastic/Undiscounted.lean). Each player has one strategy that is almost
optimal in all long games. It follows a discount rate that [adapts to the past
payoffs](GameTheoryLib/Repeated/Stochastic/AdaptiveRate.lean). The [Big Match](GameTheoryLib/Examples/Repeated/BigMatch.lean)
shows that stationary strategies are not enough.

In 5G, any number of players maximize their own discounted payoffs. The
[value of stationary policies](GameTheoryLib/Repeated/Stochastic/NPlayer/Value.lean)
is the only solution of the one-step equations and equals the
[expected discounted sum over paths](GameTheoryLib/Repeated/Stochastic/NPlayer/Paths.lean).
Both rest on [discounted sums along a finite Markov chain](GameTheoryLib/MathlibExtras/DiscountedSum.lean).
When [two players prefer opposite states](GameTheoryLib/Examples/Repeated/OpposingStates.lean),
either one can fix all values by mixing equally.

A player has a [deterministic best response](GameTheoryLib/Repeated/Stochastic/NPlayer/BestResponse.lean)
to stationary opponents, even among strategies that remember the past. By Fink's theorem, every
finite game has a [Nash policy](GameTheoryLib/Repeated/Stochastic/NPlayer/Existence.lean) in
stationary mixed actions. Finite
[Markov potential games](GameTheoryLib/Repeated/Stochastic/NPlayer/MarkovPotential.lean)
have a deterministic Nash policy. In every stochastic game, a policy with small
[linearized gains](GameTheoryLib/Repeated/Stochastic/NPlayer/PolicyGradient.lean) is an
approximate Nash policy. In a Markov potential game,
[independent gradient play](GameTheoryLib/Repeated/Stochastic/NPlayer/GradientPlay.lean) reaches an
$\varepsilon$-Nash policy within a number of rounds of order $1/\varepsilon^2$. This rate is known
(`[ZRL24]`, Theorem 3). It is for the best round. That the gains tend to zero is not proved here. The constants of
`[LOPP22]` are [corrected](plans/LOPP22-errata.md), and small games show that the corrections are needed.

In 5B, a convex target is [approachable](GameTheoryLib/Repeated/Approachability/Basic.lean) if and
only if every opponent mixture has a
[response in the target](GameTheoryLib/Repeated/Approachability/Response.lean). A
[steering strategy](GameTheoryLib/Repeated/Approachability/Steering.lean) then keeps the expected squared
distance of the average vector payoff from the target below $4M^2/T$. Targets that are not convex
are approachable if they are [B-sets](GameTheoryLib/Repeated/Approachability/BSet.lean).

In 5H, a state is drawn once and only one player knows it. The lower and the upper [value of the repeated
game](GameTheoryLib/Repeated/IncompleteInformation/Value.lean) converge to the
[concave envelope](GameTheoryLib/MathlibExtras/ConcaveEnvelope.lean) of the value of the average game. The
uninformed player steers the costs of all states at once, by 5B. The informed player reveals part of
their information by a [private lottery](GameTheoryLib/Repeated/IncompleteInformation/Lottery.lean). The
[example](GameTheoryLib/Examples/Repeated/HiddenState.lean) shows when it is best to hide the information.
The same envelope appears in Bayesian persuasion (5E).

In 5C, [Hedge](GameTheoryLib/Repeated/NoRegret/Hedge.lean) uses only past losses.
For unit-interval losses, [Hoeffding's lemma for simplex averages](GameTheoryLib/MathlibExtras/Hoeffding.lean)
gives the regret bound $\log |A|/\eta+\eta T/8$.
In finite strategic games the average of the round-by-round product laws
is an [approximate coarse correlated equilibrium](GameTheoryLib/NormalForm/Correlated.lean)
[exactly when](GameTheoryLib/Repeated/NoRegret/CoarseCorrelated.lean) each player's average regret meets the same tolerance.
In [zero-sum play](GameTheoryLib/Repeated/NoRegret/ZeroSum.lean), the empirical
saddle gap equals the sum of the two average regrets. Given bounds
$\varepsilon_1,\varepsilon_2$, the cost at the empirical marginals is within
$\varepsilon_1+\varepsilon_2$ of minimax and the mean stage cost is within
$\max(\varepsilon_1,\varepsilon_2)$. In the [matching-pennies cycle](GameTheoryLib/Examples/Repeated/NoRegret.lean)
every last pair has gap one while complete periods give the exact fair saddle.
The [5C notes](plans/5C.md) cover one-step bounds for 5B and independent resampling.

In 5M, the players use [regret matching](GameTheoryLib/Repeated/NoRegret/RegretMatching.lean). The probability of an
action is proportional to its positive regret. A variant controls the regrets for all switches between two actions. If
all players use it, the [empirical law of play](GameTheoryLib/Repeated/NoRegret/CorrelatedPlay.lean) converges to the set
of correlated equilibria. The [simplest procedure](GameTheoryLib/Repeated/NoRegret/Inertia.lean) only looks at switches
from the last action. It has the same limit if all players follow it. Its [proof](plans/5M.md#the-proof-for-the-procedure-with-inertia)
compares play in short blocks with independent Markov chains.

In 5D, a [statistical experiment](GameTheoryLib/Information/Experiments/Defs.lean)
assigns a finitely supported signal law to each state. A decision maker can
simulate a garbling before applying any randomized rule, recovering its
entire action law. [Blackwell comparison](GameTheoryLib/Information/Experiments/Blackwell.lean)
therefore orders the attainable risk sets, optimal Bayes risks and minimax
risks. With finitely many states and signals, the
[converse](GameTheoryLib/Information/Experiments/BlackwellConverse.lean) holds: an
experiment that is at least as good for every loss can simulate the other. For a [binary symmetric sensor](GameTheoryLib/Examples/Information/BinarySensor.lean)
with equal priors and zero-one loss, both optimal errors equal the crossover
probability up to one half. Two successive one-quarter flips give error $3/8$.

In 5E, a sender commits to an experiment and a receiver then chooses a best action, with ties in favor
of the sender. The best payoff of the sender is the [concave envelope](GameTheoryLib/Information/Communication/Persuasion.lean) of their
payoff as a function of the receiver's belief. Recommendations of actions are enough, and at most as
many as there are states. Without commitment, every
[cheap talk equilibrium](GameTheoryLib/Information/Communication/CheapTalk.lean) gives the sender at most
this value. A [prosecutor](GameTheoryLib/Examples/Information/Prosecutor.lean) can double the
probability of a conviction.

In 5L, every player has a private type, drawn from a common prior. The
[Bayesian equilibria](GameTheoryLib/Information/Bayesian/Defs.lean) are the Nash equilibria of the game before the
types are drawn. They [exist](GameTheoryLib/Information/Bayesian/Existence.lean) for finitely many types and actions,
because every type can be treated as a player. If the types are only signals, the equilibria are
[correlated equilibria](GameTheoryLib/Information/Bayesian/Correlated.lean). In
[quantity competition](GameTheoryLib/Examples/Information/PrivateCost.lean), no firm loses on average if a private
cost becomes public.

In 5N, some problems of information theory and statistics become games. A
[code](GameTheoryLib/Information/Statistics/Redundancy.lean) for an unknown source plays against nature, and the value
is the capacity of a channel. [Investing](GameTheoryLib/Information/Statistics/Investment.lean) for the long run
means to [bet the probabilities](GameTheoryLib/Information/Statistics/HorseRace.lean), and this is also optimal in a
[contest](GameTheoryLib/Information/Statistics/InvestmentContest.lean) over one period. An inspector uses a
[likelihood ratio test](GameTheoryLib/Information/Statistics/HypothesisTest.lean), and its threshold determines how
often the other side [breaks the rules](GameTheoryLib/Information/Statistics/Inspection.lean).

In 5O, every player knows only the cell of a partition. An event is
[common knowledge](GameTheoryLib/Information/Knowledge/CommonKnowledge.lean) if it contains every state that can be
reached by steps that some player cannot notice. Players with the same prior
[cannot agree to disagree](GameTheoryLib/Information/Knowledge/Agreement.lean). If they announce their expectations
[often enough](GameTheoryLib/Examples/Information/TwoAnnouncements.lean), they agree in the end.

In 5P, the players can have [wrong beliefs](GameTheoryLib/Information/Knowledge/BeliefSpace.lean) about the state and about
each other. The beliefs come from a [common prior](GameTheoryLib/Information/Knowledge/Consistency.lean) if some distribution is the average
belief of every player. Players can [share a mistake](GameTheoryLib/Examples/Information/SharedMistake.lean) about this.

In 5Q, there is no common prior if and only if the players can find a [bet](GameTheoryLib/Information/Knowledge/Betting.lean) that always
looks good to all of them. Finite games have a [Bayesian equilibrium](GameTheoryLib/Information/Bayesian/Subjective.lean) also without a
common prior.

In 5R, buyers bid for one object. If the highest value wins in equilibrium, then the rules for the payments do not change
the [expected revenue](GameTheoryLib/Information/Auctions/RevenueEquivalence.lean). The
[equilibria](GameTheoryLib/Information/Auctions/Symmetric.lean) of first-price, second-price and all-pay auctions are found.

In 5S, the buyers [avoid risk](GameTheoryLib/Information/Auctions/RiskAversion.lean). They bid more in first-price auctions, so the seller earns
more than with second prices.

In 5T, the seller sets a [reserve price](GameTheoryLib/Information/Auctions/Reserve.lean) or an
[entry fee](GameTheoryLib/Information/Auctions/EntryFee.lean). Both change the payments in the same way. With uniform values, the best
reserve price is [one half](GameTheoryLib/Examples/Information/ReservePrice.lean) for every number of buyers.

In 5U, a sender chooses a [signal with a cost](GameTheoryLib/Information/Communication/Signalling.lean). With
[two qualities](GameTheoryLib/Information/Communication/MarketSignalling.lean) of a good, only one outcome passes the intuitive criterion, and it
shows the quality. For example, a [warranty](GameTheoryLib/Examples/Information/Warranty.lean) shows that a used car is good.

In 5V, the buyers move first and offer [contracts](GameTheoryLib/Information/Communication/Screening.lean) to the seller. The same outcome is the only
possible one, but it is not always an equilibrium. For [used cars](GameTheoryLib/Examples/Information/WarrantyOffers.lean), it is an equilibrium only
if at most half of the cars are good.

In 5W, players want to agree on a value, but some of them [lie](GameTheoryLib/Information/Communication/RoundProtocol.lean). This is possible if and
only if [fewer than a third](GameTheoryLib/Information/Communication/ByzantineAgreement.lean) of the players are bad. For example, four
[sensors](GameTheoryLib/Examples/Information/LyingSensor.lean) can agree if one of them is broken.

In 5X, only neighbors in a [network](GameTheoryLib/Information/Communication/MessageRelay.lean) can send messages to each other. Then agreement also
needs enough links. For example, six [stations](GameTheoryLib/Examples/Information/StationRing.lean) in a ring cannot agree if one of them can be broken.

In 5Y, players [share secrets](GameTheoryLib/Information/Communication/SecretSharing.lean) and
[compute](GameTheoryLib/Information/Communication/PrivateComputation.lean) with them. If fewer than half of the players are curious, then the players do
not need a mediator for this. For example, three [providers](GameTheoryLib/Examples/Information/SecretVeto.lean) can find out if all of them agree, and
nobody knows who said no.

In 5Z, players [trade](GameTheoryLib/Information/Trade/Efficient.lean) and know only their own values. One seller and
[one buyer](GameTheoryLib/Information/Trade/TwoTraders.lean) cannot always trade when they should.
[Partners](GameTheoryLib/Information/Trade/Partnership.lean) who split up can give the good to the right person, if their shares are not too different.

In 5AA, we find the [best possible trade](GameTheoryLib/Information/Trade/SecondBest.lean) of a seller and a buyer. For uniform values, this is the
outcome of a [double auction](GameTheoryLib/Examples/Information/DoubleAuction.lean).

In 5AB, only the seller knows the [quality of the good](GameTheoryLib/Information/Trade/AdverseSelection.lean). If no fixed price leads to trade, then
no other mechanism does.

In 5AC, a seller who fixes all offers in advance needs only [one price](GameTheoryLib/Information/Trade/FixedPrice.lean). A seller who can always change
the price [loses power](GameTheoryLib/Examples/Information/PatientBuyers.lean) if the buyers are patient.

In 5AD, we prove this [Coase conjecture](GameTheoryLib/Information/Trade/CoaseConjecture.lean) for each law of the values without atoms. In an example, the seller
[sells at once](GameTheoryLib/Examples/Information/KnownGain.lean) for the lowest value.

In 5AE, two users [ask the same server](GameTheoryLib/Examples/Repeated/ServerRequests.lean) and do not know if it waits for them. A good plan has to
remember the last two actions, and this is enough.

In 5AF, two players learn [to share](GameTheoryLib/Repeated/Learning/SharingGame.lean) by watching the demands of each other. In the end, they play the better one of two
agreements that depend on the first demands. This is not always the Nash solution.

In 5AG, players only know [their own payoffs](GameTheoryLib/Repeated/Learning/Reinforcement.lean). They repeat actions with good results and leave the others.
In the end, they settle at a profile in which nobody is disappointed. Two radio links with [high aspirations](GameTheoryLib/Examples/Repeated/SatisfiedLinks.lean)
find the low powers, which are better for both.

In 5AH, the steps of cross learning are small. For a fixed time, the players stay close to the [replicator dynamics](GameTheoryLib/NormalForm/Replicator.lean). If an action is
always better, then they [learn it](GameTheoryLib/Repeated/Learning/SmallSteps.lean). The two links now find the high powers, which are the equilibrium.

In 5AI, the [paths of the replicator dynamics](GameTheoryLib/NormalForm/ReplicatorPaths.lean) that use all actions
converge to an equilibrium or do not converge at all. In [matching pennies](GameTheoryLib/Examples/Repeated/CirclingPennies.lean), they do not converge, but cross learning does.

In 5AJ, the [averages over time](GameTheoryLib/NormalForm/ReplicatorAverages.lean) of these paths are better. Nobody has regret in the long run, so the average joint play goes to
the coarse correlated equilibria. For two players with opposite interests, the average strategies are almost an equilibrium. In matching pennies, they converge to it.

In 5AK, [fictitious play](GameTheoryLib/Repeated/Learning/FictitiousPlayZeroSum.lean) solves each finite zero-sum game: the past choices are nearly optimal strategies after
enough rounds. In [rock, paper, scissors](GameTheoryLib/Examples/Repeated/RockPaperScissorsPlay.lean), each player uses each action one third of the time in the long run.

In 5AL, each limit of fictitious play is an equilibrium. But in [Shapley's game](GameTheoryLib/Examples/Repeated/ShapleyCycle.lean), there is no limit if the players start well.
They always earn more together than in the equilibrium, so the frequencies of their actions stay away from it.

In 5AM, fictitious play [only keeps rationalizable actions](GameTheoryLib/Repeated/Learning/FictitiousPlayRationalizable.lean). So it ends at the equilibrium if iterated strict dominance
leaves only one profile, or if the game is supermodular with only one pure equilibrium. Two links find their [power levels](GameTheoryLib/Examples/Repeated/PowerSteps.lean) in this way.

In 5AN, [correlated equilibria](GameTheoryLib/NormalForm/CorrelatedRationalizable.lean) only use rationalizable actions. So in the same games, there is only one correlated equilibrium, and
[regret matching](GameTheoryLib/Repeated/NoRegret/RationalizablePlay.lean) finds it.

In 5AO, the replicator dynamics with several players also [only keep rationalizable actions](GameTheoryLib/NormalForm/ReplicatorRationalizable.lean). So in these games, each path that uses
all actions at the start converges to the equilibrium.

In 5AP, a searcher pays for each new offer. The best rule [accepts the first offer above a fixed value](GameTheoryLib/Information/Search/StoppingRule.lean). If buyers have to search for a low price, then
[equal sellers ask the monopoly price](GameTheoryLib/Information/Search/Market.lean), also if the search is almost free. Sellers with different costs can ask different prices.

In 5AQ, some buyers see one price and some [compare two prices](GameTheoryLib/Information/Search/SeveralPrices.lean). Then equal sellers ask different prices. If it costs little to see a second price, then
there are [at least two such equilibria](GameTheoryLib/Information/Search/SampleSize.lean), and a third one in which nobody compares prices.

In 5AR, sellers [advertise their prices](GameTheoryLib/Information/Search/Advertising.lean) to random buyers. There is exactly one equilibrium, with many different prices, and the sellers send as many messages as
is best for society.

In 5AS, a seller and a buyer [bargain while they can find other partners](GameTheoryLib/Information/Search/Bargaining.lean). The smaller side of the market gets more, but not all.

In 5AT, the bound from 5Y is [necessary](GameTheoryLib/Information/Communication/PrivacyLimit.lean): if half of the players can work together, then nobody can compute "or" in private. For example,
[two providers](GameTheoryLib/Examples/Information/TwoProviders.lean) cannot find out in private if both agree.

In 5AU, we show that agreement against t liars [needs t + 1 rounds](GameTheoryLib/Information/Communication/RoundBound.lean). So the protocol from 5W has the smallest number of rounds.

In 5AV, we return to the planner of 2R, but now each player has [private information](GameTheoryLib/Information/Bayesian/Implementation.lean). Two conditions are necessary, and for three or more players they are often enough: honest reports are an equilibrium, and somebody can object to wrong outcomes. An [example](GameTheoryLib/Examples/Information/ExtraMessage.lean) shows how one extra message removes a bad equilibrium.

In 5AW, two players confirm each message by [electronic mail](GameTheoryLib/Examples/Information/ElectronicMail.lean). After many messages, something is almost common knowledge, but the players still act as if no message had been sent.

In 5AX, players with private information can communicate in any way before they choose. An honest [mediator](GameTheoryLib/Information/Bayesian/Mediation.lean) can always give the same result. In an example, a [carrier pigeon](GameTheoryLib/Examples/Information/CarrierPigeon.lean) that often gets lost is better than a perfect message.

In 5AY, rational players know enough about each other to reach an [equilibrium](GameTheoryLib/Information/Knowledge/EquilibriumConditions.lean). With two players, it is enough to know the game, the conjectures, and that both are rational. With more players, a common prior helps. Without it, [two bettors](GameTheoryLib/Examples/Information/TwoBettors.lean) can disagree about a third player.

In 5AZ, shops have [sales at random times](GameTheoryLib/Information/Search/Sales.lean), because some buyers compare prices and others do not. If each shop has a [private cost](GameTheoryLib/Information/Search/PrivateCosts.lean), then the prices only look random.

In 5BA, people make [mistakes with their information](GameTheoryLib/Information/Knowledge/InformationErrors.lean). We prove which mistakes can make more information harmful. Fewer conditions are enough to exclude public bets and disagreement. For example, a [doctor](GameTheoryLib/Examples/Information/BloodTest.lean) who only notices good news should do no tests.

In 5BB, we show that private information alone is [no reason to bet or trade](GameTheoryLib/Information/Knowledge/CommonActions.lean). If the actions are common knowledge, then the differences of information do not matter. And if safe actions are efficient, then nobody speculates. The example is the puzzle of the [two envelopes](GameTheoryLib/Examples/Information/TwoEnvelopes.lean).

In 5BC, something is only [almost common knowledge](GameTheoryLib/Information/Knowledge/CommonPBelief.lean), because messages can get lost. Then players with the same prior only disagree a little, and equilibria almost do not change. In the example, [one message](GameTheoryLib/Examples/Information/OneMessage.lean) is enough for two friends to meet.

In 5BD, [jurors vote](GameTheoryLib/Information/Bayesian/Jury.lean) on a verdict. With the majority rule, a large jury is almost always right. If [all jurors must agree](GameTheoryLib/Information/Bayesian/JuryUnanimity.lean), then this is not true, and innocent defendants are convicted even by large juries. In the example, there are [three jurors](GameTheoryLib/Examples/Information/ThreeJurors.lean).

In 5BE, we show that unanimity is special. If a [fixed share of the votes](GameTheoryLib/Information/Bayesian/JuryThreshold.lean) is enough, then a large jury is almost always right. The jurors correct a rule that is too strict or too weak, as [six jurors](GameTheoryLib/Examples/Information/SixJurors.lean) show in the example.

In 5BF, a [parliament](GameTheoryLib/Information/Communication/ClosedRule.lean) asks a committee that knows more. If both want similar outcomes, then the parliament gains if it gives up the right to change the proposals. We compare one equilibrium under this rule with all equilibria without it. The example is about [fishing](GameTheoryLib/Examples/Information/FishingRules.lean).

In 5BG, Ann has an expectation of [what Bob expects](GameTheoryLib/Information/Knowledge/IteratedExpectations.lean), and so on. In the limit, this is the same in all states. There is a common prior if and only if the order of the players never changes the limit. In the example, two customers do not know if a [shop is open](GameTheoryLib/Examples/Information/OpenShop.lean).

In 5BH, a statistician plays [against nature](GameTheoryLib/Information/Statistics/MinimaxRules.lean). We find the minimax estimate of a [probability](GameTheoryLib/Information/Statistics/ProportionEstimate.lean) for the squared error. If only some moments are known, then the [linear regression](GameTheoryLib/Information/Statistics/RegressionGame.lean) is a minimax prediction.

In 5F, [dual averaging](GameTheoryLib/Repeated/NoRegret/DualAveraging.lean) has bounded
regret for any strongly convex regularizer, and
[Hedge](GameTheoryLib/Repeated/NoRegret/EntropicHedge.lean) is the entropic case. With
square-summable steps of infinite sum, the
[play itself approaches](GameTheoryLib/Repeated/Learning/Convergence.lean) every
variationally stable set, not only its average. Stability for
[unknown player weights](GameTheoryLib/Repeated/Learning/Decentralized.lean) is enough.
This covers strictly monotone games and
[concave potentials](GameTheoryLib/Repeated/Learning/Potential.lean), including
[Cournot competition](GameTheoryLib/Examples/Repeated/CournotLearning.lean).
[A bilinear game](GameTheoryLib/Examples/Repeated/BilinearDualAveraging.lean) shows that monotonicity
alone is not enough. In finite games with a potential, the beliefs of
[fictitious play](GameTheoryLib/Repeated/Learning/FictitiousPlay/Potential.lean) are eventually
approximate mixed equilibria for every positive tolerance.
The [5F notes](plans/5F.md) explain the step size argument shared by both proofs.

In 6A, [finite trees](GameTheoryLib/ExtensiveForm/Basic.lean) distinguish
terminal histories even when their payoffs agree. Drawing a complete plan
once per player gives the mixed terminal distribution. The
[normal-form reduction](GameTheoryLib/ExtensiveForm/NormalForm.lean) preserves
expected payoffs under every unilateral deviation, hence pure and mixed Nash
equilibria. In [entry deterrence](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
the threat to fight supports a Nash equilibrium even though the incumbent
strictly prefers accommodation after entry.

In 6B, the [terminal law of a behavioral profile](GameTheoryLib/ExtensiveForm/Behavioral.lean)
factors into chance weights and one realization weight per player. Under
[perfect recall](GameTheoryLib/ExtensiveForm/PerfectRecall.lean),
[Kuhn's theorem](GameTheoryLib/ExtensiveForm/Kuhn.lean) replaces every mixed
strategy by a behavioral strategy with the same realization weights, hence
the same terminal law against all opponents. Information sets that the mixed
strategy excludes may carry any local lottery. The product of the local
lotteries gives the converse whenever no history meets an information set
twice. A [player who forgets an earlier choice](GameTheoryLib/Examples/ExtensiveForm/ImperfectRecall.lean)
can correlate two actions with a mixed strategy but with no behavioral one.

In 6C, [backward induction](GameTheoryLib/ExtensiveForm/BackwardInduction.lean)
selects a pure profile in a finite perfect-information tree with chance.
It is Nash after every history and attains the recursively computed payoffs
even off path. In [zero-sum trees](GameTheoryLib/ExtensiveForm/ZeroSum/SaddlePoint.lean)
it attains both security values. [Entry deterrence](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
and a [short centipede](GameTheoryLib/Examples/ExtensiveForm/Centipede.lean) each have a
unique SPE and a pure Nash equilibrium that fails a continuation test.
The [feedback bridge](GameTheoryLib/ExtensiveForm/FeedbackNash.lean) unfolds
each history into a tree with simultaneous rounds. Its SPE condition tests
reachable continuations. Taking all starting histories gives exactly
Phase 3C's feedback Nash criterion.

In 6D, two sides move in turn between the positions of a
[board game](GameTheoryLib/ExtensiveForm/BoardGame/Defs.lean), and positions can repeat. From every
position, one side can force a win or [both can force at least a draw](GameTheoryLib/ExtensiveForm/BoardGame/Zermelo.lean),
with positional strategies. A [pile of stones](GameTheoryLib/Examples/ExtensiveForm/TakeAway.lean) is
solved completely, and an [endless game](GameTheoryLib/Examples/ExtensiveForm/EndlessPlay.lean) has no
forced win although no end is a draw.

In 6E, every finite game with perfect recall has a [sequential equilibrium](GameTheoryLib/ExtensiveForm/Sequential.lean),
in which the players also have beliefs at the information sets that are not reached. It is enough to check deviations in one
move. This rules out [empty threats](GameTheoryLib/Examples/ExtensiveForm/HiddenEntry.lean) that no subgame reveals.

In 6F, [two cases](GameTheoryLib/ExtensiveForm/SequentialSubgame.lean) need no new concept. With perfect information, sequential
equilibria are the subgame-perfect ones. With perfect recall, a Nash equilibrium that reaches all information sets is part of a
sequential equilibrium. A sequential equilibrium [is not always perfect](GameTheoryLib/Examples/ExtensiveForm/TwoButtons.lean).

In 6G, one player [gets more information](GameTheoryLib/ExtensiveForm/AddedInformation.lean). This does not lower what they can
guarantee, or their equilibrium payoff in a two-player zero-sum game. In other games it
[can hurt them](GameTheoryLib/Examples/ExtensiveForm/UnwelcomeInformation.lean) in every equilibrium.

In 6H, a planner asks one player after another. These [rules](GameTheoryLib/ExtensiveForm/Implementation.lean) can lead to goals that are not
monotonic, for example in a [committee](GameTheoryLib/Examples/ExtensiveForm/Committee.lean). King Solomon can
[find the mother](GameTheoryLib/Examples/ExtensiveForm/SolomonPays.lean) with two questions if the women can pay, but not without payments.

In 6I, voters [strike out options](GameTheoryLib/ExtensiveForm/VetoVoting.lean) in turn. If they look ahead, then the outcome is the same as for sincere
voters in the reverse order. If they work together, then the possible outcomes are the options in the
[veto core](GameTheoryLib/ExtensiveForm/VetoCore.lean). In the [example](GameTheoryLib/Examples/ExtensiveForm/ChannelVeto.lean), users strike out
channels.

In 6J, transmitters choose their [powers](GameTheoryLib/Examples/ExtensiveForm/PowerHierarchy.lean) one after the other. Each user gets at least as
much as without an order, and later users have an advantage. There can be an equilibrium even if there is none
[without an order](GameTheoryLib/Examples/ExtensiveForm/PowerHierarchyOutage.lean).

In 6K, we return to sequential equilibria. With perfect recall, they are also Nash equilibria [in every subgame](GameTheoryLib/ExtensiveForm/SubgameBeliefs.lean). So each finite game with perfect
recall has a subgame-perfect equilibrium in behavioral strategies.

In 6L, each proper equilibrium of the normal form leads to a [quasi-perfect equilibrium](GameTheoryLib/ExtensiveForm/QuasiPerfect.lean). There, players fear the mistakes of the others, but not [their own](GameTheoryLib/Examples/ExtensiveForm/MountainPath.lean).

In 7A–7C, a policy of a [mean field game](GameTheoryLib/MeanField/Basic.lean) generates a flow
of population laws. It is an equilibrium if it is a best reply to this flow. The results on
equilibria assume that transitions do not depend on the population. With finite states and
actions, the [flows of a player](GameTheoryLib/MeanField/Flow.lean) then form a convex compact set,
and equilibria solve a [variational inequality](GameTheoryLib/MeanField/Variational.lean) on it.
[Monotone continuous payoffs](GameTheoryLib/MeanField/Monotone.lean) give existence, and strict
monotonicity gives a unique flow. Maximizers of a
[potential](GameTheoryLib/MeanField/Potential.lean) are equilibria, and the converse holds if it is
concave. In the [pushing game](GameTheoryLib/Examples/MeanField/PushingCost.lean), transitions
depend on the population, and the maximizer is not an equilibrium.

In 7D, the empirical law [of $`N`$ players](GameTheoryLib/MeanField/FinitePopulation.lean) replaces
the population law. If all players use a mean field equilibrium, no player gains much by
deviating, even with their whole own history. For Lipschitz payoffs the gain is at most of order
$1/\sqrt N$, by a bound on the [error of an empirical law](GameTheoryLib/MathlibExtras/EmpiricalLaw.lean).
For payoffs that are affine in the population law it is of order $1/N$. In the
[two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) with $0<c<\kappa$, the best
deviation gains exactly $c(1-c/\kappa)/(2N)$.

In 7E, each round [mixes the flow of a best reply](GameTheoryLib/MeanField/BestReplyAveraging.lean)
into the population flow. This is [Frank–Wolfe](GameTheoryLib/MathlibExtras/FrankWolfe.lean) on the
flows. The gain of the best reply is known in each round, and it is the error of the current policy.
With a potential and Lipschitz payoffs, the total potential has bounded curvature. If the potential
is concave, suitable weights bound the error of the last of $K$ rounds by order $1/\sqrt K$, and
other weights bound the smallest error by order $1/K$. Without concavity, constant weights bound the
smallest error by order $1/\sqrt K$. With $N$ players, the error from 7D is added. In the
[two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) with $c=1/2$ and $\kappa=1$, two
rounds from "nobody moves" leave a gain of exactly $1/18+1/(9N)$.

In 7F, a mean field game with one decision time is a
[population game](GameTheoryLib/MeanField/Population.lean). Its actions are plans, which choose an
action for every initial state. Conversely, a population game is a mean field game with one decision
time and one state, and it is contractive exactly when the mean field game is monotone. In the
[game of owners and intruders](GameTheoryLib/Examples/MeanField/OwnersAndIntruders.lean), hawks and doves
who know their role earn $5$ on average instead of $12/5$.

In 7G, a mean field game with finitely many states and actions has an
[equilibrium](GameTheoryLib/MeanField/Existence.lean) if payoffs and transitions are continuous in the
population law. The mixed action of the policy maximizes the action value at every time and in every
state. The [notes on Phase 7](plans/7.md) explain the proofs.

In 8A, a [coalitional game](GameTheoryLib/Coalitional/Defs.lean) assigns a worth to every finite
set of players. An [imputation](GameTheoryLib/Coalitional/Core.lean) exists exactly when the players
are worth at least as much together as alone. The core is a convex and compact set of imputations.
It is empty in the [majority game](GameTheoryLib/Examples/Coalitional/Majority.lean) and has one vector in the
[glove game](GameTheoryLib/Examples/Coalitional/Glove.lean). It is the set of
[undominated imputations](GameTheoryLib/Coalitional/Domination.lean) under an assumption on the
worth, but not [in general](GameTheoryLib/Examples/Coalitional/Undominated.lean).

In 8B, the [potential of Hart and Mas-Colell](GameTheoryLib/Coalitional/HartMasColell.lean) gives a
number to every coalition. It is the only function, zero at the empty coalition, for which the
marginal contributions of the members add up to the worth. These contributions are the
[Shapley values](GameTheoryLib/Coalitional/ShapleyValue.lean). The Shapley value is also the only
rule that satisfies [four axioms](GameTheoryLib/Coalitional/ShapleyAxioms.lean): efficiency,
symmetry, null players and additivity. In the glove game it is $(2/3,1/6,1/6)$, outside the core.

In 8C, a strategic game with finitely many players has an exact potential if and only if its payoffs
are the [Shapley values of coalitional games](GameTheoryLib/Coalitional/PotentialGames.lean), one for
each profile, where a coalition's worth depends only on its members' actions. Equivalently, each
payoff is a sum of [terms of the coalitions](GameTheoryLib/NormalForm/Potential/Interaction.lean) that
contain the player. If players choose whether to join a coalition and its members share its worth, an
exact potential exists exactly when they share by the Shapley value. The
[investment game](GameTheoryLib/Examples/Coalitional/Investment.lean) is an example. With
[infinitely many players](GameTheoryLib/Examples/NormalForm/InfiniteLine.lean), local terms still give
an exact potential.

In 8D, a game is [convex](GameTheoryLib/Coalitional/Convex.lean) if players add more to larger
coalitions. This holds if and only if, for every order of the players, their
[marginal contributions](GameTheoryLib/Coalitional/MarginalVector.lean) form a vector in the core. The
Shapley value is the average of these vectors, so it is in the core of a convex game. This core is
also the only stable set. The
[square game](GameTheoryLib/Examples/Coalitional/SquareGame.lean) is an example.

In 8E, the [Bondareva–Shapley theorem](GameTheoryLib/Coalitional/Balanced.lean) says when the core is not
empty: for all balanced weights, the weighted sum of the worths is at most the worth of all players.
It is enough to check finitely many weights.
The [pair game](GameTheoryLib/Examples/Coalitional/PairGame.lean) shows the condition for three players.

In 8F, the [nucleolus](GameTheoryLib/Coalitional/Nucleolus.lean) makes the largest complaint of a coalition as small
as possible, then the second largest, and so on. It is unique, and it lies in the core if the core is not empty.
[Kohlberg's theorem](GameTheoryLib/Coalitional/Kohlberg.lean) recognizes the prenucleolus by balanced collections,
without comparing it with other vectors. For [bankruptcy problems](GameTheoryLib/Coalitional/Bankruptcy.lean), the
nucleolus is the only division in which every two creditors follow the contested garment rule. It gives the three
divisions for the [widows](GameTheoryLib/Examples/Coalitional/Talmud.lean) in the Talmud.

In 8G, only all players together can reach an [agreement](GameTheoryLib/Coalitional/Bargaining/Defs.lean). The
[Nash solution](GameTheoryLib/Coalitional/Bargaining/Nash.lean) maximizes the product of the gains, and four properties
characterize it for any finite number of players. For two players, the
[Kalai–Smorodinsky solution](GameTheoryLib/Coalitional/Bargaining/KalaiSmorodinsky.lean) replaces the independence of
irrelevant alternatives by monotonicity. The Nash solution is
[not monotone](GameTheoryLib/Examples/Coalitional/RicherOffer.lean).

In 8H, the players form a [coalition structure](GameTheoryLib/Coalitional/CoalitionStructure.lean). Its core can be empty, but
the [bargaining set](GameTheoryLib/Coalitional/BargainingSet.lean) contains the nucleolus, so it is not empty if there are
imputations. For all players together, it is the core if the game is convex or if there is a veto player. The core and
the prenucleolus are consistent for the [reduced games](GameTheoryLib/Coalitional/ReducedGame.lean) of Davis and Maschler.

In 8I, coalitions exchange goods in a [market](GameTheoryLib/Coalitional/Market.lean). By the theorem of Shapley and Shubik,
the games of markets are the [totally balanced](GameTheoryLib/Coalitional/TotallyBalanced.lean) games: every coalition on its
own has a nonempty core. In a [market for gloves](GameTheoryLib/Examples/Coalitional/GloveMarket.lean), the scarce side gets
everything.

In 8J, the players own the edges of a network. The largest flow is the smallest cut, and the
[flow games](GameTheoryLib/Coalitional/Flow.lean) are the totally balanced games without negative worths. Players can also
share the cost of a [spanning tree](GameTheoryLib/Coalitional/SpanningTree.lean) such that no coalition wants to leave.

In 8K, the gains of different players are compared. If more alternatives never hurt anybody, then the
[ratios of the gains](GameTheoryLib/Coalitional/Bargaining/Proportional.lean) are the same in all games. The Nash solution
instead uses [weights](GameTheoryLib/Coalitional/Bargaining/Weights.lean) that depend on the game. It does not change if
[some players bargain again](GameTheoryLib/Coalitional/Bargaining/Consistency.lean).

In 8L, one property of the Nash solution is dropped at a time. Without symmetry, the only solutions with a gain for everybody
are the Nash solutions with [unequal weights](GameTheoryLib/Coalitional/Bargaining/WeightedNash.lean). For the other properties,
there are [examples](GameTheoryLib/Examples/Coalitional/NashAxioms.lean).

8M measures how far a coalitional game is from a nonempty core. One can
[pay more to all players](GameTheoryLib/Coalitional/BalancedCover.lean), or
[make it costly to leave](GameTheoryLib/Coalitional/LeastCore.lean). The prenucleolus is stable for the smallest such cost.

In 8N, [buyers and sellers](GameTheoryLib/Coalitional/Assignment.lean) form pairs. The core is not empty, and it gives
[competitive prices](GameTheoryLib/Coalitional/AssignmentPrices.lean). At the lowest of these prices, no buyer gains from a false
report of the own values.

In 8O, players [cannot transfer utility](GameTheoryLib/Coalitional/NTU.lean) to each other. By Scarf's theorem, balanced games
still have a nonempty core. So an [exchange economy](GameTheoryLib/Coalitional/ExchangeEconomy.lean) has a stable allocation.

In 8P, a [new buyer](GameTheoryLib/Coalitional/AssignmentEntrants.lean) comes to an assignment game. This cannot hurt the
sellers or help the old buyers in the best outcome of either group. For some players, this holds in all stable outcomes.

In 8Q, Peleg's theorem [singles out the core](GameTheoryLib/Coalitional/CoreAxioms.lean) by its properties. One of them compares
a game with the reduced games of one or two players. [None of the properties](GameTheoryLib/Examples/Coalitional/CoreAxioms.lean)
follows from the others.

In 8R, two more theorems single out the Shapley value. One of them uses only [marginal
contributions](GameTheoryLib/Coalitional/ShapleyMarginal.lean), and the other one [reduced
games](GameTheoryLib/Coalitional/ShapleyConsistency.lean) in which some players leave with their payoffs.

In 8S, the coalitions of a [voting game](GameTheoryLib/Coalitional/VotingGame.lean) win or lose. The Shapley value is
the power index of Shapley and Shubik, and Dubey's theorem singles it out among all rules for voting
games. A similar theorem holds for the index of Banzhaf. The [Security
Council](GameTheoryLib/Examples/Coalitional/SecurityCouncil.lean) is the example.

In 8T, a coalition wins if its [weights](GameTheoryLib/Coalitional/WeightedMajority.lean) reach a quota. The
nucleolus chooses one vector among all weights that describe the game. If some weights are the same for all
minimal winning coalitions, then the nucleolus has this property too.

In 8U, players [share costs](GameTheoryLib/Coalitional/CostSharing.lean) of a runway or of roads. With the Shapley
value, the users of each part pay equal shares of its cost. A similar formula holds for customers who
[change their places in a queue](GameTheoryLib/Coalitional/Sequencing.lean) and share the savings.

In 8V, the players arrive in a [random order](GameTheoryLib/Coalitional/WeberSet.lean). All vectors in the core are
expected contributions for some random order. With independent times of arrival, one gets the
[weighted Shapley values](GameTheoryLib/Coalitional/WeightedShapley.lean).

In 8W, each player joins a random coalition of the others, with [any probabilities](GameTheoryLib/Coalitional/ProbabilisticValue.lean).
If the payoffs share the worth of all players, then one random order gives all these probabilities.

In 8X, some players form [unions](GameTheoryLib/Coalitional/OwenValue.lean) and enter together. The Owen value then shares the
worth of all players in two steps: first between the unions, and then inside each union.

In 8Y, players can only work together if they are [connected by links](GameTheoryLib/Coalitional/MyersonValue.lean). The Myerson
value is the only fair way to share the worth of each connected group.

In 8Z, a group [votes over several options](GameTheoryLib/Coalitional/Nakamura.lean). By Nakamura's theorem, too many options can lead
to a [cycle](GameTheoryLib/Examples/Coalitional/VotingCycle.lean) in which each option is defeated by the next one.

In 8AA, the options are the points of a [space](GameTheoryLib/Coalitional/SpatialVoting.lean). The Nakamura number says how many dimensions
are safe. If no option is stable, then McKelvey's theorem says that [votes can lead](GameTheoryLib/Coalitional/VotingChaos.lean) from each
option to each other option.

In 8AB, a group decides by a [sequence of votes](GameTheoryLib/Coalitional/Agenda.lean). We find all options that can win for some
agenda. Voters who [look ahead](GameTheoryLib/Coalitional/AgendaVoting.lean) can get a result that is
[bad for everybody](GameTheoryLib/Examples/Coalitional/LastWord.lean).

In 8AC, we study the [stable sets](GameTheoryLib/Coalitional/StableSet.lean) of von Neumann and Morgenstern. We find all of them for
[three players with majority](GameTheoryLib/Examples/Coalitional/StandardsOfBehavior.lean), and for
[one seller and two buyers](GameTheoryLib/Examples/Coalitional/SellerAndTwoBuyers.lean).

In 8AD, we study the [influence](GameTheoryLib/Coalitional/Influence.lean) of groups that vote last. The influences of all players
[cannot all be small](GameTheoryLib/Coalitional/InfluenceBound.lean) if yes and no are both likely.

In 8AE, we prove the theorem of Kahn, Kalai and Linial: some player always has an influence
[of the order log n / n](GameTheoryLib/Coalitional/InfluenceLogBound.lean). So a small part of the players can have almost all
influence. The proof uses an inequality for [functions on a cube](GameTheoryLib/MathlibExtras/CubeVariance.lean).

In 8AF, the players belong to [tribes](GameTheoryLib/Coalitional/Tribes.lean), and one unanimous tribe is enough for yes. This rule
shows that the order log n / n cannot be better.

In 8AG, the players [flip coins one after the other](GameTheoryLib/Coalitional/CoinFlipping.lean) to find a random answer. In each
such game, groups of k of the n players have on average an influence of at least the order k / n.

In 8AH, the voters belong to [committees of committees](GameTheoryLib/Coalitional/Committees.lean). This rule treats both answers in
the same way, and a group needs about n^0.63 of the n voters for a large influence.

In 8AI, we return to the exchange of goods. We prove the theorem of Debreu and Scarf: with many copies of each player, only allocations with
[market prices](GameTheoryLib/Coalitional/MarketPrices.lean) are stable. It follows that [market prices exist](GameTheoryLib/Coalitional/EqualTreatment.lean). For
[two traders](GameTheoryLib/Examples/Coalitional/EdgeworthBox.lean), there are also other stable allocations.

In 8AJ, the players do not need to like mixtures of bundles. Then market prices may not exist, as for [three traders](GameTheoryLib/Examples/Coalitional/ThreeTraders.lean).
But each stable allocation [almost has market prices](GameTheoryLib/Coalitional/PriceGap.lean), and the total error does not depend on the number of players. The proof uses the
[Shapley–Folkman theorem](GameTheoryLib/MathlibExtras/ShapleyFolkman.lean).

In 8AK, there is a [continuum of traders](GameTheoryLib/Coalitional/ContinuumEconomy.lean), and one trader alone has no weight. We prove Aumann's theorem: exactly the allocations with market prices are stable.
The proof uses that a measure without atoms can be [cut into parts of any size](GameTheoryLib/MathlibExtras/DivisibleMeasure.lean). In an
[example](GameTheoryLib/Examples/Coalitional/ManyTraders.lean), exactly one allocation is stable.

In 8AL, players can pay each other again, but nothing is concave. The core of a [large game](GameTheoryLib/Coalitional/Technology.lean) is then almost not empty: it is enough that each member of a coalition has a small cost.
This is the theorem of Wooders. It also holds for [large markets](GameTheoryLib/Coalitional/LargeMarket.lean) with indivisible goods. An [example](GameTheoryLib/Examples/Coalitional/OddPlayer.lean) with an odd number of players shows how small the cost can be.

In 8AM, a small group wants to rig a random election. If the players pass a [baton](GameTheoryLib/Coalitional/BatonGame.lean) and the last holder wins, then a small group has only a small chance. Two players can also [compare random numbers](GameTheoryLib/Coalitional/EqualityGame.lean) such that cheating helps as little as possible.

In 8AN, we look for the best protection against small groups. For each number of players, there is an [election](GameTheoryLib/Coalitional/HardToRig.lean) in which each group with at most, for example, 30% of the players wins with a probability of at most a constant times its share. This is the best possible order. The proof chooses the election at random.

In 8AO, we return to the large games of 8AL. Now the cost is for a whole coalition, for any number of members. In a [large market with smooth utilities](GameTheoryLib/Coalitional/StrongEpsilonCore.lean), any small cost is still enough. This is a theorem of Shapley and Shubik. If the utility has kinks, then one [odd player](GameTheoryLib/Examples/Coalitional/OddPlayer.lean) can make every agreement unstable.

In 8AP, we compare the core with prices in markets with money. Every game has a [direct market](GameTheoryLib/Coalitional/DirectMarket.lean), where the players sell their working hours. If the core of the game is not empty, then it consists of the wages for which this market clears. This is another theorem of Shapley and Shubik. In [other markets](GameTheoryLib/Examples/Coalitional/OnePrice.lean), the core can contain more than prices can give.

In 8AQ, the markets with money get [many copies of each player](GameTheoryLib/Coalitional/MarketCopies.lean). In the core, copies get the same payoff. The payoffs that stay in the core for every number of copies are exactly the ones that come from prices. This is the theorem of Debreu and Scarf with money.

In 8AR, we compute the [bargaining set with three players](GameTheoryLib/Coalitional/ThreePlayers.lean). If a coalition never loses when a player joins it, then the bargaining set is the core, or it has only one element if the core is empty.

In 8AS, we add the [kernel](GameTheoryLib/Coalitional/Kernel.lean), which is between the nucleolus and the bargaining set. Its version with equations is the [only solution with six simple properties](GameTheoryLib/Coalitional/PrekernelConsistency.lean).

In 8AT, the players stand in a line or in a hierarchy, and only [teams](GameTheoryLib/Coalitional/Teams.lean) can form. Then there is always a stable way to split the players. In the example, [three towns](GameTheoryLib/Examples/Coalitional/ThreeTowns.lean) agree if they lie along a river, but not if all pairs can trade.

In 8AU, [partners](GameTheoryLib/Coalitional/FixedPayoffs.lean) share their output equally. If all players rank the coalitions in the same way, then there is a stable partition. If only [one player at a time](GameTheoryLib/Coalitional/SingleMoves.lean) can change the coalition, and the old partners must agree, then there is always a stable structure. Without these conditions, [three players](GameTheoryLib/Examples/Coalitional/RestlessPartners.lean) may never settle.

In 8AV, all players use the same [public good](GameTheoryLib/Coalitional/PublicGoods.lean). If each player pays a personal price, then no coalition can do better. Such [prices exist](GameTheoryLib/Coalitional/LindahlPrices.lean) for each efficient amount. But [voluntary gifts](GameTheoryLib/NormalForm/VoluntaryGifts.lean) are too small. The houses in a [dark street](GameTheoryLib/Examples/Coalitional/StreetLamps.lean) show how large the difference can be.

In 8AW, one player in a bargaining game becomes [more cautious](GameTheoryLib/Coalitional/Bargaining/RiskAversion.lean). This is not good for this player at the Nash solution, and good for a single opponent. But a [partner](GameTheoryLib/Examples/Coalitional/CautiousPartner.lean) can lose too. At the Kalai–Smorodinsky solution, no other player loses.

In 8AX, [new players](GameTheoryLib/Coalitional/Bargaining/NewPlayers.lean) arrive in a bargaining game. At the Kalai–Smorodinsky solution, none of the first players gains, and the [losses](GameTheoryLib/Coalitional/Bargaining/Guarantees.lean) have the best possible bound. At the Nash solution, a player can gain, for example the first of [three gardens](GameTheoryLib/Examples/Coalitional/ThreeGardens.lean) in a row.

In 8AY, a group votes on [amendments](GameTheoryLib/Coalitional/Amendments.lean), one after the other. The possible winners are the Banks set. Then a [bad option](GameTheoryLib/Examples/Coalitional/RejectedAmendment.lean) cannot win, although it can win for other agendas.

In 8AZ, the [egalitarian value](GameTheoryLib/Coalitional/Egalitarian.lean) gives fair shares to players who cannot pay each other. It includes the weighted Shapley values and the proportional solution of bargaining games. For example, a [banker](GameTheoryLib/Examples/Coalitional/Banker.lean) who moves money without a loss gets a share of it.

In 8BA, the [disagreement point](GameTheoryLib/Coalitional/Bargaining/DisagreementPoint.lean) of a bargain changes. A player with a better fallback position does not lose. At the Nash solution, this can also help somebody else, as for three [radio links](GameTheoryLib/Examples/Coalitional/ThreeLinks.lean) in a row. We also show that solutions which are [sensitive to risk](GameTheoryLib/Coalitional/Bargaining/RiskSensitivity.lean) do not depend on the units of the utilities.

In 8BB, we look at votes whose [order does not matter](GameTheoryLib/Coalitional/IssueByIssue.lean). One case is a vote on each issue, if the medians are the status quo. Another case is a choice of projects with shared costs. There, votes on amendments and votes project by project have different results, as for [three roads](GameTheoryLib/Examples/Coalitional/RoadsAndParks.lean).

In 8BC, there are [many small players](GameTheoryLib/Coalitional/SmallPlayers.lean). Then the Shapley value is close to a simple integral, the diagonal formula. For example, [many transmitters](GameTheoryLib/Examples/Coalitional/ManyTransmitters.lean) share a rate in proportion to their powers.

In 8BD, the payoffs are [products](GameTheoryLib/Coalitional/Bargaining/Multiplication.lean), such as time and rate. The Nash solution is the only efficient and symmetric solution for which the order of the bargaining does not matter. In the example, [two links](GameTheoryLib/Examples/Coalitional/TimeAndRate.lean) bargain.

In 8BE, the players can also [toss a coin](GameTheoryLib/Coalitional/Bargaining/RandomDictator.lean). The Nash solution is the only solution that is never worse than this and that ignores irrelevant alternatives. We also show that two players [must measure utility](GameTheoryLib/Coalitional/Bargaining/OrdinalInvariance.lean) if both want to gain. In the example, [two heirs](GameTheoryLib/Examples/Coalitional/TwoHeirs.lean) share a painting.

In 8BF, the disagreement point is uncertain. The [directional solutions](GameTheoryLib/Coalitional/Bargaining/Directional.lean) are the only ones for which nobody ever wants to wait until it is known. In the example, a partner [waits for a job offer](GameTheoryLib/Examples/Coalitional/JobOffer.lean) if the partners use the Nash solution.

In 8BG, three players only rank the outcomes. There is still an efficient [solution](GameTheoryLib/Coalitional/Bargaining/OrdinalSolution.lean) in which all of them gain. This is impossible for two players. If they share [one cake](GameTheoryLib/Examples/Coalitional/OneCake.lean), then everybody gets a third.

In 8BH, new players arrive, and the first players should all lose the same percentage. With a few standard properties, only the Kalai–Smorodinsky solution and the egalitarian solution [do this](GameTheoryLib/Coalitional/Bargaining/RelativeGuarantees.lean). If the new player only needs [the machine of one player](GameTheoryLib/Examples/Coalitional/SharedMachine.lean), then equal losses can be a waste.

In 8BI, the members of a coalition exchange payoffs at fixed rates. The [consistent value](GameTheoryLib/Coalitional/ConsistentValue.lean) extends the Shapley value to these games. It is the only fair rule that does not change [on average](GameTheoryLib/Coalitional/AverageConsistency.lean) if some players leave with their payoffs. For example, two players can share [different coins](GameTheoryLib/Examples/Coalitional/CoinExchange.lean).

In 8BJ, the players cannot pay each other. The [Shapley payoffs](GameTheoryLib/Coalitional/ShapleyNTU.lean) include the Shapley value and the Nash bargaining solution. Aumann describes them with [axioms](GameTheoryLib/Coalitional/ShapleyNTUAxioms.lean). In the example of the [banker](GameTheoryLib/Examples/Coalitional/Banker.lean), this solution differs from the egalitarian value.

In 8BK, a group pays for a public good with [one tax rate](GameTheoryLib/Coalitional/TaxGame.lean). To see if groups should merge, it is enough to look at pairs of players. If all groups can merge, then the core is not empty. In the example, two neighbours pay for a [park](GameTheoryLib/Examples/Coalitional/SharedPark.lean).

In 8BL, we draw the worth of each coalition above a corner of a cube. Then [one picture](GameTheoryLib/Coalitional/Seeing.lean) describes convex and totally balanced games. For exact games, the printed description is false. [Six partners](GameTheoryLib/Examples/Coalitional/SixPartners.lean) are a counterexample, and we prove a corrected version. The [covers](GameTheoryLib/Coalitional/CoverDomination.lean) of a game have the same domination.

In 8BM, each issue belongs to one [committee](GameTheoryLib/Coalitional/IssueCommittees.lean) or to one [minister](GameTheoryLib/Coalitional/Ministries.lean). Then stable outcomes exist for any number of issues. [Three parties](GameTheoryLib/Examples/Coalitional/ThreeMinistries.lean) show a government of two parties.

In 8BN, a parliament bargains, and [chance selects the proposer](GameTheoryLib/Coalitional/RandomProposer.lean). An equilibrium always exists. If all members are [patient](GameTheoryLib/Coalitional/PatientProposers.lean), then the equilibria are the outcomes of the core in two important cases. [A silent member](GameTheoryLib/Examples/Coalitional/SilentMember.lean) shows that the source needs one more assumption.

In 8BO, each agent pays an [income tax](GameTheoryLib/Coalitional/IncomeTax.lean) that is the fear of ruin minus a credit. There is exactly one such tax, and at least half of each additional income is taxed. We take the equation of this tax from the source. To derive it from a majority game with a continuum of agents is a possible next step.

In 8BP, [traders can have enough](GameTheoryLib/Coalitional/SatiatedMarket.lean), so a competitive equilibrium may not exist. An equilibrium with equal dividends exists, and we prove the welfare theorems for dividends. That limits of values are such equilibria is a possible next step.

In 8BQ, a market has [small and large traders](GameTheoryLib/Coalitional/MixedMarket.lean). In a stable allocation, the small traders do not gain at the efficiency prices. That several large traders of the same type lose this advantage is a possible next step.

In 9A, a [population game](GameTheoryLib/Population/Defs.lean) gives the payoff of every action as a
function of the population state. A state is
[evolutionarily stable](GameTheoryLib/Population/Stability.lean) if it earns more than the average in
every other nearby state. This holds if and only if there is one invasion barrier for all mutants. For
Lipschitz payoffs it is enough that a Nash equilibrium beats the nearby alternative best replies. This
is [false for continuous payoffs](GameTheoryLib/Examples/Population/RootPayoffs.lean), which corrects a
theorem of `[San15]`. For continuous payoffs,
[contractive games](GameTheoryLib/Population/Contractive.lean) have a Nash equilibrium, and strictly
contractive games have exactly one.

In 9B, the [replicator dynamics](GameTheoryLib/Population/Replicator.lean) let the share of an action
grow with its payoff. For Lipschitz payoffs, exactly one path
[starts at every state](GameTheoryLib/Population/Existence.lean).
[Strictly dominated actions](GameTheoryLib/Population/Dominance.lean) vanish if the actions that
dominate them are in use. If all actions are in use, this extends to iterated elimination.
[Evolutionarily stable states](GameTheoryLib/Population/Convergence.lean) attract all paths that start
nearby. In a strictly contractive game with continuous payoffs, all paths that use every action converge to the only Nash
equilibrium. In [rock, paper, scissors](GameTheoryLib/Examples/Population/RockPaperScissors.lean) the
dynamics converge to the equilibrium only if a win is worth more than a loss costs.

In 9C, the payoffs contain an entropy reward. The only best reply is the
[Gibbs distribution](GameTheoryLib/MathlibExtras/Gibbs.lean) of the payoffs. For continuous payoffs, a
[logit equilibrium](GameTheoryLib/Population/Logit.lean) exists, and a contractive game has exactly one.

In 9E, the members of a population have [roles](GameTheoryLib/Population/Roles.lean), such as owner and intruder. If two members in the same role never
meet, then no role mixes its choices in a stable behavior. This is Selten's theorem. We also prove
[Haigh's test](GameTheoryLib/Population/Carrier.lean) for stability. The example is about
[hawks and doves with roles](GameTheoryLib/Examples/Population/HawksWithRoles.lean).

In 9F, the replicator dynamics do not have to converge. If no action almost disappears, then the
[averages over time](GameTheoryLib/Population/TimeAverage.lean) still converge to the equilibrium that uses all actions. An example is
[rock, paper, scissors](GameTheoryLib/Examples/Population/RockPaperScissors.lean). [Jansen's test](GameTheoryLib/Population/Permanence.lean) shows from
the rest points at the border that no action almost disappears. An example is [help in a circle](GameTheoryLib/Examples/Population/HelpInACircle.lean).

In 9G, agents follow different [rules for changing the action](GameTheoryLib/Population/Revision.lean). In [potential
games](GameTheoryLib/Population/Potential.lean), rules that compare payoffs lead to equilibria from each start. The example is
[two channels with different capacities](GameTheoryLib/Examples/Population/ChannelLearning.lean).

In 9H, rules that compare payoffs also lead to equilibria in [contractive games](GameTheoryLib/Population/ContractiveLearning.lean). In rock, paper,
scissors, they converge although imitation does not.

In 9I, agents make mistakes. With the [logit rule](GameTheoryLib/Population/LogitRule.lean), the population rests only at states that are almost equilibria. In
potential and contractive games, [the rule leads there](GameTheoryLib/Population/LogitLearning.lean) from each start.

In 9J, [tolls](GameTheoryLib/Population/Tolls.lean) make any state the only equilibrium, if payoffs fall with the load. The example is the choice of a
[base station](GameTheoryLib/Examples/Population/BaseStations.lean).

In 9K, the [total rate at the equilibrium](GameTheoryLib/Population/PriceOfAnarchy.lean) is at least half of the best one. With
[many stations](GameTheoryLib/Examples/Population/ManyBaseStations.lean), no better factor is possible.

In 9L, users [leave crowded places](GameTheoryLib/Population/CrowdedPlaces.lean) without knowing the other loads. If they are careful, then everybody has enough
in the end. If too many users leave at once, then they can [go back and forth](GameTheoryLib/Examples/Population/CrowdedChannels.lean) forever.

In 9M, the population has [several classes](GameTheoryLib/Population/Classes.lean). There is an equilibrium for continuous payoffs, and in many load games,
the loads are unique. For users with [different powers](GameTheoryLib/Examples/Population/PowerClasses.lean), the powers at the base stations fill water over the noise.

In 9N, the classes [follow the replicator dynamics](GameTheoryLib/Population/ClassReplicator.lean). In these load games, the loads converge to the loads of the
equilibria. Users who pay for their power [learn to use their own station](GameTheoryLib/Examples/Population/OwnStations.lean). If each
[player of a finite game](GameTheoryLib/Population/Players.lean) is a class, then exactly the strict equilibria resist mutants, and they attract all paths that start nearby.

In 9O, each class uses [another rule for changing the action](GameTheoryLib/Population/ClassRevision.lean). If users compare the payoffs, then the loads converge from
each start. With the replicator dynamics, users can stay at a wrong station forever.

In 9P, users [always change to a best action](GameTheoryLib/Population/BestResponse.lean). There is a path from each start. In
[finite potential games](GameTheoryLib/Population/PlayersPotential.lean) with any number of players, all limit points of these paths are equilibria.

In 9Q, two players have opposite interests, and they use [fictitious play in continuous time](GameTheoryLib/Population/PlayersFictitiousPlay.lean). At the time $t$, their profile
is an equilibrium up to an error of a constant divided by $t$. So [best responses](GameTheoryLib/Population/BestResponseRate.lean) find an equilibrium in games where the
replicator dynamics go around forever.

In 9R, users [sometimes make mistakes](GameTheoryLib/Population/ClassLogit.lean), but better actions are more likely. In the choice of a base station, there is one state
where this ends, and each path converges to it. The same holds for [two players with opposite interests](GameTheoryLib/Population/PlayersLogit.lean).

In 9S, exactly [one path](GameTheoryLib/Population/ClassAttraction.lean) of the replicator dynamics starts at each state, and it depends continuously on the start. In 9T, we ask which profiles of a
finite game attract all paths that start close to them. These are [only the strict equilibria](GameTheoryLib/Population/PlayersAttraction.lean).

In 9U, we look at the [average](GameTheoryLib/Population/ReplicatorAverage.lean) of a path over time. It follows best responses with an error that disappears, and it finds equilibria in contractive
games and in potential games. In 9V, the same is true for [fictitious play in rounds](GameTheoryLib/Population/RoundPlay.lean).

In 9W, the shares move to the [nearest law](GameTheoryLib/Population/TargetProjection.lean) after a step in the direction of the payoffs. This finds equilibria in potential games and in strictly
contractive games. But in matching pennies, the path can go around in a circle.

In 9X, mobiles choose [power levels](GameTheoryLib/Examples/Population/PowerCapture.lean), and the strongest signal wins. If power has a cost, then there is one symmetric equilibrium, and the
mobiles pay for power as much as they gain.

In 9Y, the replicator dynamics run in [rounds](GameTheoryLib/Population/Rounds.lean). If two agents always get the same payoff, then the average payoff grows in each round, except at the rest
points.

In 9Z, the [payoffs change a little](GameTheoryLib/Population/Essential.lean). A stable state that uses all its best replies moves only a little. It also survives
[small mistakes](GameTheoryLib/Population/RegularRefinements.lean) of the players.

In 9AA, agents can use [mixed strategies](GameTheoryLib/Population/MixedTypes.lean). A state is evolutionarily stable if and only if the replicator dynamics lead to it for all sets of mixed
strategies in the population. With pure actions only, a state can [attract all paths](GameTheoryLib/Examples/Population/StableWithoutBarrier.lean) without being evolutionarily stable.

In 9AB, agents [compete with the whole population](GameTheoryLib/Population/PlayingTheField.lean), and strategies are numbers or vectors. If the payoffs are smooth and a condition on the first and second
derivatives holds, then small groups of mutants cannot enter at a strict equilibrium. The example is the number of [seeds that fly away](GameTheoryLib/Examples/Population/SeedDispersal.lean).

In 9AC, small mutations [move a population to a strategy](GameTheoryLib/Population/ContinuousStability.lean), also if the payoffs change a little. This is not the same as evolutionary stability, as
[an example](GameTheoryLib/Examples/Population/MovingTarget.lean) shows.

In 9AD, we ask when there is [one bound for all mutants](GameTheoryLib/Population/CommonBarrier.lean). This holds for strict equilibria and for two pure strategies. It is false in general, also with
[polynomial payoffs](GameTheoryLib/Examples/Population/NoCommonBarrier.lean).

In 9AE, [genes determine the strategies](GameTheoryLib/Population/Genes.lean). An evolutionarily stable strategy is also stable against new genes, if only the number of mutant genes matters for the strategy.
In other cases, the [share of the mutants can grow](GameTheoryLib/Examples/Population/DriftAway.lean) for some time.

In 10A, [one-shot deviations](GameTheoryLib/Repeated/Discounted/OneShot.lean) test subgame
perfection under perfect monitoring and bounded stage payoffs, even with continuous
action spaces. If all players strictly prefer a
constant target to a given stage Nash equilibrium, [permanent Nash reversion](GameTheoryLib/Repeated/Discounted/NashReversion.lean)
sustains the target for sufficiently patient players when the player set is finite.
The exact cutoffs are $(T-R)/(T-P)$ in the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/PrisonersDilemma.lean)
and $(n+1)^2/((n+1)^2+4n)$ for [Cournot collusion](GameTheoryLib/Examples/Repeated/CournotCollusion.lean)
with $n\ge2$ firms and enough capacity for the best deviation.

In 10B1, one [optimal penal code](GameTheoryLib/Repeated/Discounted/PenalCodes.lean)
supports every pure SPE path when actions are compact, payoffs continuous and
an equilibrium exists. For bounded games with finitely many players,
[deterministic paths](GameTheoryLib/Repeated/Discounted/Convexification.lean)
realize feasible targets exactly with a uniform $O(1-δ)$ error on tails.
[Fixed-length punishments](GameTheoryLib/Repeated/Discounted/PureFolk.lean)
sustain every target strictly above pure minmax for sufficiently patient
players in two-player games or under
[non-equivalent utilities](GameTheoryLib/Repeated/Discounted/NonEquivalentUtilities.lean).
The [three-player unanimity game](GameTheoryLib/Examples/Repeated/MinimaxVsNashReversion.lean)
shows why the unrestricted many-player claim fails.

In 10B2, [behavioral strategies](GameTheoryLib/Repeated/Discounted/Behavioral.lean)
condition independent mixtures on realized actions. Every behavioral SPE pays at
least the [independent mixed minmax](GameTheoryLib/Repeated/Discounted/MixedMinmax.lean).
For a finite game whose feasible hull has nonempty interior, the
[mixed-minmax folk theorem](GameTheoryLib/Repeated/Discounted/MixedFolk.lean)
sustains every feasible target strictly above that bound at all sufficiently
high discounts. One fixed punishment length suffices. Adjusting continuation
payoffs after each realized action keeps the punishers indifferent.
The [examples](GameTheoryLib/Examples/Repeated/MixedMinimaxPunishment.lean)
separate behavioral from pure SPE and show how privately correlated opponents
can enforce a lower value than independent opponents.

In 10C, a [public best reply](GameTheoryLib/Repeated/PublicMonitoring/BestReply.lean)
is optimal even against alternatives that remember private actions.
[Self-generation](GameTheoryLib/Repeated/PublicMonitoring/SelfGeneration.lean)
characterizes perfect public equilibrium payoffs with and without a public
lottery. With public correlation, [more informative signals](GameTheoryLib/Repeated/PublicMonitoring/BlackwellOrder.lean)
can only enlarge the payoff set, holding expected stage payoffs fixed.
In the [noisy prisoners' dilemma](GameTheoryLib/Examples/Repeated/NoisyPrisonersDilemma.lean),
suppressing one fifth of good reports raises the grim-trigger threshold
from $10/23$ to $25/46$. Replacing reports by a fair coin strictly shrinks
the correlated payoff set at $δ=1/2$.

In 10D, [directional scores](GameTheoryLib/Repeated/PublicMonitoring/HalfSpace.lean)
bound perfect public equilibrium payoffs at every discount. With nonempty
interior the intersection of maximal half-spaces is the
[Hausdorff limit](GameTheoryLib/Repeated/PublicMonitoring/Limit.lean) with or
without a public lottery. [Pairwise full rank](GameTheoryLib/Repeated/PublicMonitoring/Rank.lean)
at extreme feasible payoffs and individual full rank for each target's
opponents at its minmax profile identify the limit with the feasible, weakly
individually rational region. The target may mix among best replies.
The [public monitoring folk theorem](GameTheoryLib/Repeated/PublicMonitoring/FolkTheorem.lean)
also gives exact implementation of every interior target for patient players.
In the [noisy dilemma](GameTheoryLib/Examples/Repeated/NoisyPrisonersDilemma.lean),
naming the inspected player after failure makes common payoffs between one
and two attainable. Pooling failures rules them out at every discount.

In 10E1, each player sees only their own action and private report.
[Belief-free equilibria](GameTheoryLib/Repeated/PrivateMonitoring/BeliefFree.lean)
pass a one-shot test at every tuple of same-date histories. For two players,
[bounded sequences of payoff menus](GameTheoryLib/Repeated/PrivateMonitoring/Factorization.lean)
characterize the payoffs without public lotteries.
A [three-player example](GameTheoryLib/Examples/Repeated/PrivatePayoffRange.lean)
shows why the product argument stops at two players.
[Improving each marginal experiment](GameTheoryLib/Repeated/PrivateMonitoring/BlackwellOrder.lean)
can only enlarge the two-player payoff set. In the [private dilemma](GameTheoryLib/Examples/Repeated/PrivatePrisonersDilemma.lean),
good reports have probabilities $p>q$ after cooperation and defection
respectively. A nonempty bounded menu making both moves optimal exists
exactly when $3δ(p-q) ≥ 1$. For $p=0.9$, $q=0.1$ and $δ=1/2$, each
player's payoff can be chosen independently in $[1/8,15/8]$.

In 10E2, states and actions are public. A deviation can change the next state,
so [one-shot verification](GameTheoryLib/Repeated/StochasticFolk/Verification.lean)
uses the transition law at the changed action. [Pure self-generation](GameTheoryLib/Repeated/StochasticFolk/SelfGeneration.lean)
assigns promises to each next state. The [pure minmax converges](GameTheoryLib/Repeated/StochasticFolk/SecurityLimit.lean)
even when the game has several closed classes. With public correlation,
[player-specific punishment gaps](GameTheoryLib/Repeated/StochasticFolk/Limits.lean)
suffice for stationary targets or targets feasible from every state.
[Communication](GameTheoryLib/Repeated/StochasticFolk/Communication.lean)
makes feasibility independent of the initial state. Under irreducibility,
interior feasibility and strict individual rationality at a single state suffice.
In a [two-state dilemma](GameTheoryLib/Examples/Repeated/StochasticPrisonersDilemma.lean),
patient players sustain the exact cooperative payoff from a boom or a slump.
Both values approach $11/4$, while the pure minmax approaches $1/4$.

In 10F, the game ends after `T` rounds, and all players know this. Nobody can be punished after the
last round. So in the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/FixedHorizon.lean) nobody
cooperates at all. This changes if each player has an equilibrium of the stage game that is better than
the minmax value. In the last rounds, the players take turns with these equilibria, and whoever
deviates before loses this reward. The [folk theorem](GameTheoryLib/Repeated/Finite/FolkTheorem.lean)
follows, up to a small error in the payoffs. The players there use pure actions. If mixed actions can be
observed, take the mixed extension as the stage game.

In 10G, the players do not know when the game ends, and only [the average over many rounds](GameTheoryLib/Repeated/LongRun/Defs.lean)
matters. Now no reward at the end is needed, and [every feasible payoff that gives everybody at least
the minmax value](GameTheoryLib/Repeated/LongRun/FolkTheorem.lean) can be reached exactly. The same strategies are
almost an equilibrium in all long games, and for all patient players. This is not true for every
equilibrium in the limit. If [punishments come later and later](GameTheoryLib/Examples/Repeated/LatePunishment.lean), then for
each number of rounds there is a good moment to deviate.

In 10H, [one plan](GameTheoryLib/Repeated/LongRun/ExactEquilibrium.lean) is exactly an equilibrium for all patient
players. This works for all feasible payoffs above the minmax values. For all long games, it only works for
mixtures of the equilibrium payoffs of the stage game.

In 10I, transmitters use [lower powers](GameTheoryLib/Examples/Repeated/PowerCooperation.lean) because they meet again. They
only see the total power, and this is enough to find a deviation. But they must
[remember it](GameTheoryLib/Examples/Repeated/PowerForgiveness.lean).

In 10J, the [channels change](GameTheoryLib/Examples/Repeated/PowerFading.lean) from round to round. Then a user can gain most when its channel is good now
and bad later. This is a case of repeated games with [changing stakes](GameTheoryLib/Repeated/Discounted/ChangingStakes.lean).

In 10K, we return to a fixed number of rounds and ask if the players would [carry out their threats](GameTheoryLib/Repeated/Finite/SubgamePerfect.lean). If each player has a good and a bad equilibrium of the stage game, then the
[folk theorem](GameTheoryLib/Repeated/Finite/CredibleFolk.lean) still holds, but with the bad equilibria instead of the minmax values. If there is only one equilibrium, then no threat is credible.

In 10L, a patient player has a [reputation](GameTheoryLib/Repeated/IncompleteInformation/Reputation.lean). The opponents think that this player may be committed to one action, even if this is very unlikely. Then the player gets almost as much as with a real commitment, in each equilibrium. So a [shop](GameTheoryLib/Examples/Repeated/HonestShop.lean) that may be honest does not get stuck with a bad equilibrium.

In 10M, a [chain store](GameTheoryLib/Examples/Repeated/ChainStore.lean) meets a fixed number of possible competitors. Without doubts, it can never keep them out. If it may be strong, even with a small probability, then nobody enters until the last few periods.

In 10N, the opponents only see [noisy signals](GameTheoryLib/Repeated/IncompleteInformation/NoisyReputation.lean). Relative entropies measure how fast they learn to predict them, and a reputation still works. In the example, the customers of a shop only read [reviews](GameTheoryLib/Examples/Repeated/ShopReviews.lean).

In 10O, some players can be [irrational](GameTheoryLib/Repeated/Finite/TriggerTypes.lean). They cooperate until somebody stops. Then it can be an equilibrium that all players cooperate until the last round. In the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/StubbornPrisoners.lean) of the example, this needs a probability of at least one fifth.

In 10P, the [threats are as strong as possible](GameTheoryLib/Repeated/Finite/MinmaxFolk.lean) in a fixed number of rounds. All others hold a player down to the minmax value, and they get a better path afterwards. So the players can get [less than in each equilibrium](GameTheoryLib/Examples/Repeated/SevereThreats.lean) of the stage game, with credible plans.

In 10Q, [small gains do not matter](GameTheoryLib/Repeated/Finite/AlmostPerfect.lean). Then players can cooperate in a long game with a fixed number of rounds, as in the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/LastRoundTemptation.lean). With discounting, the infinite game is a [limit of long games](GameTheoryLib/Repeated/Finite/LongHorizon.lean) in this sense.

In 10R, the players can [renegotiate](GameTheoryLib/Repeated/Discounted/Renegotiation.lean). Then a punishment must not be bad for everybody. For two players, this gives a condition that is almost necessary and sufficient. In the [examples](GameTheoryLib/Examples/Repeated/PaidPenance.lean), a penance saves the cooperation in the prisoners' dilemma, but not in a game between a firm and a customer.

In 10S, the players renegotiate in each round of a [game with a fixed number of rounds](GameTheoryLib/Repeated/Finite/Renegotiation.lean). If the average payoffs have a limit with at least two points, then [the limit is efficient](GameTheoryLib/Repeated/Finite/RenegotiationLimit.lean). A limit with one point can be [inefficient](GameTheoryLib/Examples/Repeated/OscillatingHorizon.lean).

In 10T, the players can also agree on a completely new plan. If the punishments end with [efficient agreements](GameTheoryLib/Repeated/Discounted/StrongRenegotiation.lean), then some plans survive this. But in some games, [no plan survives](GameTheoryLib/Examples/Repeated/NoLastingAgreement.lean).

### How the Upcoming Tracks Connect

* **Information structures.** [5E](plans/5E.md) mixes the rows of an experiment
  from [5D](plans/5D.md) under the common prior and finds the posterior belief after
  each signal. The concave envelope that it needs also gives the value in 5H.
* **Phase 5 (Repeated, stochastic & communication)** reuses finite minimax
  ([1C](PHASES.md#1c-minimax-theorems)) and metric projection
  ([2C](PHASES.md#2c-continuous-games-and-variational-inequalities)), while
  [5E (strategic communication)](PHASES.md#5e-strategic-communication-games)
  uses the experiments of [5D](PHASES.md#5d-information-theoretic-games). A sender who commits is a
  leader as in [2B](PHASES.md#2b-stackelberg-games), but the two models are not linked in Lean.

### Further Directions

- **Optimization foundations.** [Farkas' lemma and linear programming duality](GameTheoryLib/MathlibExtras/LinearProgramming.lean),
  [Lagrangian duality under Slater's condition](GameTheoryLib/MathlibExtras/ConvexDuality.lean), and the
  [KKT theorem](GameTheoryLib/MathlibExtras/KKT.lean) are proved. Use them for games with shared
  constraints and for power allocation.
- **Equilibrium dynamics.** In a dominance-solvable game, best replies reach the
  equilibrium ([2M](PHASES.md#2m-the-order-of-elimination)). Bound the number of steps
  of a path in which every move is a best reply and a strict improvement.
- **Differential games without smooth values.** After [3F](PHASES.md#3f-differential-games), study viscosity
  solutions, pursuit games that end when a target is reached, and random disturbances (`[Isa65]`, `[BO99]`).
- **Channel capacity and jamming.** After comparison of experiments in
  [5D](PHASES.md#5d-information-theoretic-games), develop finite-channel
  relative entropy, information radius, and adversarial channel models (`[PW25]`).

## Claiming an Item

Want to formalize one of the planned theorems above? Open a **Propose or claim a theorem** issue with your target Lean statement and textbook reference from [REFERENCES.md](REFERENCES.md), and see [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow.
