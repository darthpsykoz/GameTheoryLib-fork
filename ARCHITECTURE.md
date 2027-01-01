# GameTheoryLib · Architecture & Conventions

> **Authority & Status.** Local Lean source files and passing `node check.mjs`
> runs define **current** repository state under the package name
> `GameTheoryLib`. This document defines the library's representation-first
> architecture and canonical mathematical/Lean conventions (completed from the
> earlier Phase 0–3 layout in [plans/REFACTOR.md](plans/REFACTOR.md)).

---

## 1. Core Architectural Principle: Representation-First Pillars

Game theory has two orthogonal axes:

1. **Mathematical representation / structural layer:** normal form (strategic
   games), state-space dynamic form, extensive form (game trees), repeated /
   stochastic play, coalitional (characteristic-function) form, population
   games, mean field games, and information structures.
2. **Payoff / equilibrium properties:** zero-sum vs. non-zero-sum, potential /
   harmonic, Stackelberg commitment, Nash / minimax / feedback equilibria.

A directory tree is one-dimensional, so mixing both axes at the top level
creates collisions. `GameTheoryLib` therefore follows three strict structural rules:

1. **Top-level pillars correspond to representations and orthogonal layers, not
   payoff properties.**
   Zero-sum is a *payoff property*, not a representation, so each representation
   owns its own zero-sum theory: `NormalForm/ZeroSum/`, `Dynamic/Minimax`, and
   `ExtensiveForm/ZeroSum/`.
2. **One-way bridge rule.**
   Imports flow strictly upward from simpler to richer representations. Whenever
   a richer representation induces a normal-form game (such as `policyGame` in
   `Dynamic/Guarantees` or `ExtensiveGame.toNormalForm` in `ExtensiveForm/NormalForm`), that
   bridge lives in the **richer** representation's pillar and imports
   `NormalForm/`.
3. **Leaf-only cross-pillar bridges & emergent DAG depth.**
   Cross-pillar bridges must live in dedicated leaf modules (such as
   `ExtensiveForm/FeedbackNash.lean`, `MeanField/Population.lean`,
   `Population/NormalForm.lean`, or future `MeanField/LQ/`), never in a pillar's
   `Defs.lean` or `Basic.lean`, so core definitions stay low-coupling. Pillar
   layers (`L0`/`L1`/`L2`/`L3+` on the dependency graph) are emergent
   longest-path depths in the acyclic import DAG. The bridges from
   `Information/Experiments` to `Repeated/{PublicMonitoring, PrivateMonitoring}` leave the core
   `RepeatedGame` independent of experiments. Planned bridges include
   `Information ──► Dynamic` and `Dynamic/LQ ──► MeanField`.

Create a new top-level pillar or subdirectory **only** when landing proved,
`sorry`-free Lean code for it — never commit empty placeholder directories.

---

## 2. Module Layout

Active modules (see [PHASES.md](PHASES.md) for current phase status) and planned extensions follow
the tree below. Umbrella `.lean` files marked *(umbrella)* are import-only
and own zero declarations.

```text
GameTheoryLib.lean                      (umbrella) exports all reusable theory pillars
GameTheoryLib/
├── MathlibExtras.lean                  (umbrella)
├── MathlibExtras/                      general math with ZERO game semantics (staged for Mathlib; sorted)
│   ├── AbelAverage.lean                  long averages & discounted averages
│   ├── AbsorbingChain.lean               random walks that end in a sink
│   ├── AnalyticIntegral.lean             averages of translations of an analytic function
│   ├── Atomless.lean                     measures on the line without atoms (Phase 5AR)
│   ├── AverageTracking.lean              sequences in which each object has a given frequency
│   ├── Berge.lean                        Berge's maximum theorem
│   ├── Brouwer.lean                      Brouwer's fixed-point theorem
│   ├── ClampedAffine.lean                fixed points of increasing affine functions with bounds
│   ├── ConcaveEnvelope.lean              concave envelopes & optimal splittings on the simplex
│   ├── ConnectedHull.lean                mixtures of points in a connected set (Fenchel & Bunt)
│   ├── ConvexApproximation.lean          Euclidean balls and Hausdorff approximation from within
│   ├── ConvexDuality.lean                Slater's condition, strong duality & convex KKT conditions
│   ├── CoordinateSeparation.lean         opposite rankings and strict coordinate minima
│   ├── CubeVariance.lean                 small effects of single coordinates on a cube (Phase 8AE)
│   ├── DiscountedChain.lean              discounted sums as expectations over paths
│   ├── DiscountedComparison.lean         bounded gaps and Markov averages on arbitrary memory spaces
│   ├── DiscountedExpectation.lean        bounded Bellman values with arbitrary states and finite draws
│   ├── DiscountedOptimum.lean            optimal selectors after observing a random label
│   ├── DiscountedStream.lean             normalized averages and Bellman inequalities for sequences
│   ├── DiscountedSum.lean                discounted sums and occupancies of a finite Markov chain
│   ├── DiscountedTrajectory.lean         bounds and identities for history-dependent discounted rewards
│   ├── Dissipation.lean                  functions that lose energy, Barbalat's lemma
│   ├── DivisibleMeasure.lean             measures that can be cut into parts of any size
│   ├── EmpiricalLaw.lean                 expected ℓ¹ error of independent draws
│   ├── DriftBound.lean                   long-run averages from a function that goes down (Phase 2AR)
│   ├── Entropy.lean                      Shannon entropy of finitely supported laws
│   ├── FiniteMixture.lean                averages of finitely many measures
│   ├── FinsetInversion.lean              inversion of sums over subsets
│   ├── FirstOrder.lean                   first-order optimality on convex sets and coordinate minima
│   ├── FrankWolfe.lean                   curvature bounds & Frank–Wolfe rates for value and gap
│   ├── FrozenChain.lean                  slowly changing chains and chains with fixed transitions
│   ├── GenericMatrix.lean                Haar-null singular sets in linear matrix families
│   ├── GenericProducts.lean              almost all matrices agree with products only on few places
│   ├── Gibbs.lean                        Gibbs distributions & their variational principle
│   ├── GibbsLaw.lean                     laws with exponential weights & their limits
│   ├── GlobalSolution.lean               global solutions of bounded Lipschitz differential equations
│   ├── GrowthRate.lean                   functions with a growth rate, relative entropy
│   ├── GrowthTransform.lean              a quadratic form grows with its weights (Phase 9Y)
│   ├── Helmholtz.lean                    three-term complexes and finite simple graph flows
│   ├── Hoeffding.lean                    exponential moment bounds for real simplex averages
│   ├── InjectiveChoice.lean              different elements from large sets
│   ├── KKMS.lean                         closed covers of a simplex & balanced collections
│   ├── KKT.lean                          Karush–Kuhn–Tucker theorem without convexity
│   ├── KakutaniFan.lean                  Kakutani–Fan–Glicksberg & Schauder–Tychonoff fixed points
│   ├── KyFan.lean                        Ky Fan's inequality & VIs without monotonicity
│   ├── LazyChain.lean                    powers of a contraction that stays put with positive weight
│   ├── LazyProduct.lean                  independent chains with one lazy coordinate
│   ├── LinearProgramming.lean            Farkas' lemma & linear programming duality
│   ├── LipschitzODE.lean                 differential equations on a whole interval
│   ├── LogDet.lean                       log det is concave, an inequality for traces (Phase 2AW)
│   ├── LogDetIntegral.lean               averages of log det & their slopes (Phase 2AW)
│   ├── MarkovLimit.lean                  harmonic decomposition and limits of finite Markov rewards
│   ├── MaxFlow.lean                      maximal flows & minimal cuts
│   ├── MetricProjection.lean             Hilbert metric projection & nonexpansiveness
│   ├── MirrorMap.lean                    mirror maps, Fenchel coupling & products of regularizers
│   ├── MixingChain.lean                  finite Markov chains that forget the start
│   ├── Mixture.lean                      mixtures of two laws as paths in the simplex
│   ├── MonotoneVI.lean                   Minty's lemma & monotone existence on compact sets
│   ├── MultiAffine.lean                  first-order expansion of averages over players
│   ├── NegEntropy.lean                   negative entropy on the simplex & its mirror map softmax
│   ├── OrthantDrift.lean                 random sums that stay close to the nonpositive orthant
│   ├── OrthantSeparation.lean            weights that separate a set from the negative vectors
│   ├── PiL2.lean                         feasible displacements in finite Hilbert products
│   ├── PolynomialBranch.lean             limits of continuous roots of a polynomial in two variables
│   ├── PolytopeEdges.lean                edges of simple polytopes & the parity argument of Lemke and Howson
│   ├── ProbabilityMeasureFixedPoint.lean fixed points & maximizers for probability measures
│   ├── ProductLaw.lean                   changing the factors of a product law
│   ├── ProductMeasure.lean               changing one factor of a product measure
│   ├── Projection.lean                   nearest point characterization of a subspace projection
│   ├── Pseudoinverse.lean                Moore–Penrose equations and orthogonal projections
│   ├── QuadraticOptimization.lean        completing the square & quadratic minimization
│   ├── RelativeEntropy.lean              relative entropy of finite distributions
│   ├── Riccati.lean                      existence for the Riccati differential equation
│   ├── SchurComplement.lean              block-matrix Schur complements & invertibility
│   ├── ShapleyFolkman.lean               the Shapley–Folkman theorem: large sums are almost convex
│   ├── ShearFlow.lean                    motions that cannot shrink volume (Phase 9T)
│   ├── SignalInterpolation.lean          interpolation under independent probability rows
│   ├── SimplexProjection.lean            nearest law to a vector on a finite set
│   ├── SimplexFlow.lean                  differential equations on products of simplices
│   ├── SimplexFlowStart.lean             one path from each start, continuity in the start (Phase 9S)
│   ├── SimplexProduct.lean               simultaneous maximizers on products of simplices
│   ├── SimplexSlice.lean                 mass-preserving perturbations & affine dimension
│   ├── SimplexTopology.lean              neighborhoods in the simplex
│   ├── SimplexTracking.lean              exact discounted frequencies and uniform tail bounds
│   ├── SlowChain.lean                    finite Markov chains that need a long time (Phase 2AT)
│   ├── SmallIncrements.lean              functions with small increments are constant
│   ├── SmallSupport.lean                 nonnegative combinations with few terms
│   ├── SortedValues.lean                 values in decreasing order, compared lexicographically
│   ├── StandardFunction.lean             monotone scalable maps, unique fixed points & convergence
│   ├── StationaryLaw.lean                stationary laws and balanced flows on finite sets
│   ├── StdSimplex.lean                   weighted averages, simplex convexity & extrema
│   ├── StdSimplexPMF.lean                PMF conversion & Bochner integral for real simplices
│   ├── StepSizes.lean                    limits along steps with infinite sum
│   ├── StrongConvexity.lean              quadratic growth at minimizers
│   ├── SumRule.lean                      prices for a sum of concave functions
│   ├── Supergradient.lean                slopes of concave functions & prices from convex sets
│   ├── TakingTurns.lean                  errors that shrink when their owners take turns
│   ├── Tilt.lean                         exponential weights & their derivative
│   ├── TimeMean.lean                     averages of distributions over time
│   ├── TrajectoryMeasure.lean            Ionescu–Tulcea laws and integration over finite prefixes
│   ├── VariationalInequality.lean        VIs, monotonicity, stable sets & contracting projected steps
│   ├── WaterFilling.lean                 optimal split of a budget over logarithmic returns
│   └── WeakLowerBound.lean               integrals if the measure and the function change (Phase 2BB)
│
├── NormalForm.lean                     (umbrella)
├── NormalForm/                         normal-form representation & general normal-form theory
│   ├── ApprovalElection.lean             elections with approval voting & majority winners
│   ├── ApprovalLevels.lean               honest ballots & the number of levels
│   ├── ApprovalVoting.lean               ballots with several names that are not dominated (Phase 2X)
│   ├── BallotDominance.lean              when one ballot is better than another one (Phase 2X)
│   ├── Basic.lean                        StrategicGame, Profile, deviate, BestResponse, Nash
│   ├── TwoPlayer.lean                    TwoPlayer, TwoPlayerGame, ZeroSumGame (def) & bridges
│   ├── MixedStrategy.lean                mixed extensions, expectations & two-player payoff formulas
│   ├── NondegenerateGames.lean           an odd number of equilibria in almost all games (Phase 2BD)
│   ├── LargeGames.lean                   almost-equilibria in pure actions for many players (Phase 2BE)
│   ├── ApproximateNash.lean              ε-equilibria, ε-improvements & payoff perturbations
│   ├── BestResponseEquivalence.lean      mixed best responses & transfer of approximate equilibria
│   ├── Constrained.lean                  ConstrainedGame & toStrategicGame
│   ├── ConstrainedPiLp.lean              PiLp 2 product feasibility & profile equivalence
│   ├── ContinuousGames.lean              mixed equilibria of continuous games
│   ├── Contract.lean                     contracts with an agent whose action is hidden
│   ├── Correlated.lean                   departure functions, CE, CCE, product laws & perturbations
│   ├── CorrelatedConcave.lean            concave games with only one correlated equilibrium (Phase 2AV)
│   ├── CorrelatedRationalizable.lean     correlated equilibria use rationalizable actions (Phase 5AN)
│   ├── DiscontinuousExistence.lean       pure equilibria without continuous payoffs (Phase 2BA)
│   ├── DiscontinuousMixed.lean           mixed equilibria without continuous payoffs (Phase 2BB)
│   ├── Dominance.lean                    strict dominance, IESDS, dominance-solvable uniqueness
│   ├── EliminationOrder.lean             orders of elimination & paths of best replies
│   ├── EquilibriumManifold.lean          all pairs of a game & an equilibrium (Kohlberg–Mertens)
│   ├── Existence.lean                    Nash equilibria of concave games & finite games
│   ├── FavoriteLottery.lean             a choice between lotteries that reveals the preferences
│   ├── Implementation.lean               rules of a game that lead to a goal (Maskin)
│   ├── Improvement.lean                  Improves, maximal paths, existence & Nash ↔ no improvement
│   ├── IncentivePay.lean                 best contracts & pay that increases with the output
│   ├── MoreStrategies.lean               maxmin & minmax with more strategies for one player
│   ├── Pareto.lean                       Pareto dominance, existence & payoff-sum maximizers
│   ├── Partnership.lean                  partners with hidden efforts who share the output
│   ├── PartnershipShares.lean            shares that make efficient efforts an equilibrium
│   ├── Perfect.lean                      perturbed games & existence of perfect equilibria
│   ├── LogitEquilibrium.lean             equilibria of players who make small mistakes (Phase 2AP)
│   ├── PhantomVoters.lean                all votes on a line without a reason to lie (Moulin)
│   ├── Proper.lean                       equilibria in which costly mistakes are less likely
│   ├── Rationalizable.lean               rationalizable strategies & dominance by mixed strategies
│   ├── Replicator.lean                   replicator dynamics for several players (Phase 5AH)
│   ├── ReplicatorAverages.lean           averages over time of these paths (Phase 5AJ)
│   ├── ReplicatorPaths.lean              where these paths end, zero-sum games (Phase 5AI)
│   ├── ReplicatorRationalizable.lean     these paths only keep rationalizable actions (Phase 5AO)
│   ├── SinglePeaked.lean                 votes over options on a line & the median voter
│   ├── FreeEntry.lean                    parties that survive with enough votes (Phase 2BF)
│   ├── ExpectedUtility.lean              preferences over lotteries: von Neumann & Morgenstern (Phase 2BG)
│   ├── SocialUtility.lean                a planner who respects all players: Harsanyi's theorem (Phase 2BG)
│   ├── SubjectiveProbability.lean        beliefs from choices: the theorem of Anscombe & Aumann (Phase 2BH)
│   ├── StochasticDominance.lean          lotteries that all players prefer, and risk aversion (Phase 2BH)
│   ├── ChoiceFunctions.lean              utility functions and Arrow's condition on choices (Phase 2BJ)
│   ├── ThresholdPreference.lean          interval orders, and the theorem of Scott & Suppes (Phase 2BJ)
│   ├── RiskDominance.lean                which of two equilibria is less risky (Phase 2BK)
│   ├── OrdinalUtility.lean               when a number can describe a preference (Phase 2BL)
│   ├── UtilityForms.lean                 utility for two things at once (Phase 2BL)
│   ├── PartialPreference.lean            players who cannot compare all lotteries (Phase 2BM)
│   ├── ComparativeProbability.lean       when probabilities describe what is more likely (Phase 2BM)
│   ├── ComparisonUtility.lean            preferences that can go in a circle (Phase 2BN)
│   ├── BuyingRights.lean                 can people bargain around a bad law? (Phase 2BO)
│   ├── LawMaking.lean                    laws, vetoes and agencies (Phase 2BP)
│   ├── FineComparison.lean               events that can be split into small parts (Phase 2BQ)
│   ├── SavageProbability.lean            Savage's theorem: probabilities from comparisons (Phase 2BQ)
│   ├── SavagePreference.lean             Savage's conditions for choices between acts (Phase 2BR)
│   ├── SavageUtility.lean                Savage's theorem: subjective expected utility (Phase 2BR)
│   ├── AdditiveIntegral.lean             expected values for additive probabilities (Phase 2BS)
│   ├── SavageIntegral.lean               Savage's theorem for all acts (Phase 2BS)
│   ├── SavageCharacterization.lean       the converse of Savage's theorem (Phase 2BS)
│   ├── ProbabilisticVoting.lean          two candidates who do not know the votes (Phase 2BT)
│   ├── AccidentLaw.lean                  standards of care for an injurer and a victim (Phase 2BI)
│   ├── ContractDamages.lean              expectation and reliance damages for a broken contract (Phase 2BI)
│   ├── VoluntaryGifts.lean               gifts for a public good are too small (Phase 8AV)
│   ├── RecursiveUpset.lean               an exact condition for pure equilibria (Phase 2BA)
│   ├── Satisfaction.lean                 players who only need a minimum payoff
│   ├── Smoothness.lean                   smooth games & price of anarchy bounds
│   ├── Stackelberg.lean                  leader–follower commitment, tie-breaking & value bounds
│   ├── StandardBestResponse.lean         unique equilibria & convergence for standard best responses
│   ├── StrictlyPerfect.lean              equilibria that survive all small mistakes (Phase 9Z)
│   ├── StrongEquilibrium.lean            equilibria that no group can break (Phase 2AZ)
│   ├── Supermodular.lean                 greatest & least pure equilibria, two-player submodular games
│   ├── SupermodularRationalizable.lean   rationalizable actions lie between two equilibria (Phase 5AM)
│   ├── BetterReplySecure.lean            games in which payoffs can jump (Phase 2BA)
│   ├── ConcaveVI.lean                    Hilbert-space concave games & variational inequalities
│   ├── Undominated.lean                  perfect equilibria of two-player games
│   ├── VariationalStability.lean         stable sets, Nash equilibria & concave potentials
│   ├── VetoPower.lean                    options that no group can veto (Phase 2Y)
│   ├── LocationGame.lean                 two sellers on a line, quadratic costs (Phase 2Z)
│   ├── HotellingLine.lean                two sellers on a line, linear costs (Phase 2Z)
│   ├── PlacesOnLine.lean                 many sellers who only choose a place (Phase 2AA)
│   ├── PlacesOnLineCount.lean            numbers of sellers with stable places (Phase 2AA)
│   ├── PlacesOnLineMarkets.lean          left and right markets of these sellers (Phase 2AA)
│   ├── PlacesOnLineMixed.lean            sellers with random places (Phase 2BB)
│   ├── ThreeSellers.lean                 the random places of three sellers (Phase 2BC)
│   ├── VirtualImplementation.lean       rules that lead almost always to a goal (Phase 2AY)
│   ├── WeaklyAcyclic.lean                weakly acyclic games & random improvements
│   ├── Experiments.lean                  players who learn by trying other actions (Phase 2AR)
│   ├── Potential.lean                  (umbrella)
│   ├── Potential/                        potential and congestion games (Phases 2A, 2E–2H, 8C)
│   │   ├── Basic.lean                      exact / ordinal / generalized potentials & convergence
│   │   ├── Exact.lean                      uniqueness, four-cycle & closed-path tests
│   │   ├── Constructions.lean              dummy terms, symmetric interactions, sums & restrictions
│   │   ├── Interaction.lean                exact potentials as sums of terms of groups of players
│   │   ├── Weighted.lean                   one payoff scale per player, reduction to exact potentials
│   │   ├── Ordinal.lean                    weak improvement cycles & existence of ordinal potentials
│   │   ├── BestResponse.lean               best-response & pseudo-potentials, best-response play
│   │   ├── BestResponsePlay.lean           best replies in turns with a continuous potential
│   │   ├── MovingCosts.lean                players who pay for each change of their action (Phase 2AQ)
│   │   ├── LogitPlay.lean                  players who sometimes make mistakes (Phase 2AO)
│   │   ├── LogitTime.lean                  how long such players need (Phase 2AT)
│   │   ├── Congestion.lean                 unweighted congestion games & Rosenthal's potential
│   │   ├── AffineCongestion.lean           social cost & equilibrium bounds for affine congestion games
│   │   ├── StrongCongestion.lean           strong equilibria if each player uses one resource (Phase 2AZ)
│   │   ├── Concave.lean                    compact existence, Nash = maximizer for concave potentials
│   │   ├── Mixed.lean                      potentials of mixed extensions
│   │   ├── CrossDerivative.lean            equal cross-derivatives ↔ exact potential
│   │   └── Approximate.lean                bounded potential paths & re-export of ApproximateNash
│   ├── ZeroSum.lean                    (umbrella)
│   ├── ZeroSum/                          zero-sum normal-form theory
│   │   ├── SaddlePoint.lean                pure saddles, security values & interchangeability
│   │   ├── MixedStrategy.lean              expected cost, mixedExtension & support optimality
│   │   ├── MeasureExtension.lean           probability measures on infinite sets of actions
│   │   ├── Minimax.lean                    Sion continuous minimax & von Neumann finite minimax
│   │   ├── MatrixValue.lean                the value of a matrix game as a ratio of determinants
│   │   ├── AnalyticCost.lean               costs that depend on the distance (Phase 1L)
│   │   ├── CommonPoint.lean                common points of convex sets & Berge's theorem
│   │   ├── CompletelyMixed.lean            games in which all actions are needed (Phase 1H)
│   │   ├── FewActions.lean                 convex costs & few random actions (Phase 1I)
│   │   ├── OptimalDimension.lean           how many optimal mixtures there are (Phase 1K)
│   │   ├── SemiInfinite.lean               finitely many actions of only one player (Phase 1M)
│   │   ├── Separable.lean                  costs that depend on a few numbers (Phase 1J)
│   │   ├── Stackelberg.lean                minimizing leader & upper security value
│   │   ├── Quadratic.lean                  convex–concave quadratic saddles & Schur complements
│   │   ├── StateQuadratic.lean             state-parameterized feedback gains & quadratic value matrices
│   │   └── Timeliness.lean                 the time until an inspection finds a violation (Phase 1G)
│   ├── Decomposition.lean              (umbrella)
│   └── Decomposition/                    Candogan–Menache–Ozdaglar–Parrilo decomposition (2D, C1–3)
│       ├── PayoffSpace.lean                fixed-action PayoffSpace A ℝ & StrategicGame.ofPayoff
│       ├── FlowGraph.lean                  unilateral-deviation graph & coboundary operator δ₀
│       ├── Helmholtz.lean                  game triangles, curl, Laplacians & orthogonal flow splitting
│       ├── Subspaces.lean                  potential, harmonic & non-strategic subspaces & isometry
│       ├── Harmonic.lean                   pure & mixed Nash, indifference, cut sums & genericity
│       ├── Hodge.lean                      unique orthogonal decomposition G = G_pot + G_harm + G_nonstrat
│       ├── Operators.lean                  player gradients, pseudoinverses & explicit Hodge components
│       ├── Dimensions.lean                 kernel bases, constant potentials & subspace dimensions
│       ├── Bimatrix.lean                   square formulas & rectangular checkerboard basis
│       ├── ZeroSum.lean                    zero-sum and identical-interest intersections
│       ├── NearPotential.lean              nearest potential and harmonic games & equilibrium bounds
│       ├── Efficiency.lean                 negative regret and Pareto optimality of pure equilibria
│       ├── HarmonicCE.lean                 Haar-null pure equilibria, CE equations & dimension bounds
│       ├── BimatrixCE.lean                 matrix kernels, independence & affine dimension
│       └── GenericRank.lean                generic rank & two-player equilibrium theorems
│
├── Dynamic.lean                        (umbrella)
├── Dynamic/                            state-space multi-stage & control games
│   ├── AlternatingOffers.lean            bargaining with alternating offers (Phase 3L)
│   ├── AnnouncedInspection.lean          inspections with a loss for both players (Phase 3N)
│   ├── Defs.lean                         DynamicGame, History, JointRule, trajectory, totalCost, costToGo
│   ├── Observation.lean                  causal observations, policies & refinement decoders
│   ├── InfiniteGame.lean                 infinite games of perfect information & open targets (Phase 3O)
│   ├── Invariance.lean                   stationary controlledPre, IsControlledInvariant, safetySet, reachSet (`Invariance` ns)
│   ├── InvariantCover.lean               noiseless memoryless invariance covers (`Invariance` ns)
│   ├── Differential.lean               (umbrella)
│   ├── Differential/                     differential games in continuous time (Phases 3F, 3P & 3Q)
│   │   ├── Defs.lean                       DifferentialGame, plays, cost & cost rate
│   │   ├── Basic.lean                      bounds on the cost of a play
│   │   ├── CommonResource.lean             players who share a resource that runs out (Phase 3P)
│   │   ├── Isaacs.lean                     Hamilton–Jacobi–Isaacs equation & feedback saddles
│   │   ├── FeedbackNash.lean               coupled Hamilton–Jacobi–Bellman equations
│   │   ├── RenewableResource.lean          players who share a resource that grows back (Phase 3Q)
│   │   ├── Trajectory.lean                 plays under Lipschitz feedback rules
│   │   ├── LQ.lean                         Riccati differential equation & disturbance attenuation
│   │   └── LQExistence.lean                Riccati solutions, saddles & plays exist
│   ├── FutureSelves.lean               (umbrella)
│   ├── FutureSelves/                     games against future selves (Phase 3E)
│   │   ├── Defs.lean                       FutureSelvesGame, costs of each self & agent game
│   │   └── Equilibrium.lean                existence, time consistency & quasi-hyperbolic discounting
│   ├── Guarantees.lean                   AdversaryObservation, policyGame bridge & observation monotonicity
│   ├── Minimax.lean                      minimax DP, continuationGame & feedback saddles
│   ├── FeedbackNash.lean                 stage games, subgames & feedback Nash verification
│   ├── Existence.lean                    feedback equilibria from equilibria of the stage games
│   ├── Reachability.lean                 CanStaySafe, CanReachSafely & invariant-code trajectories
│   ├── SequentialInspection.lean         a limited number of inspections (Phase 3M)
│   ├── UndeterminedGame.lean             a game in which no player can always win (Phase 3O)
│   ├── LQ.lean                         (umbrella)
│   └── LQ/                               finite-horizon linear-quadratic games
│       ├── ZeroSum.lean                  (umbrella)
│       ├── ZeroSum/                        zero-sum LQ games & disturbance attenuation (Phase 4B)
│       │   ├── Defs.lean                     ZeroSumLQGame, stageGame, riccati, WellPosed & feedback gains
│       │   ├── Riccati.lean                  invertibility, positive semidefiniteness & closed forms
│       │   ├── Verification.lean             feedback saddles, cost to go & H∞ energy bounds
│       │   └── Existence.lean                solvability for large attenuation levels
│       ├── Nash.lean                     (umbrella)
│       └── Nash/                           non-zero-sum LQ feedback Nash games (Phase 4C)
│           ├── Defs.lean                     NashLQGame, joint response matrix & coupled recursion
│           ├── CoupledRiccati.lean           symmetry, stationarity & unique stage Nash profiles
│           ├── Verification.lean             cost identities, unilateral bounds & feedback Nash
│           └── Existence.lean                solvability for scalar states, equal costs & large effort weights
│
├── Information.lean                    (umbrella)
├── Information/                        information structures and decentralized decisions
│   ├── Auctions.lean                   (umbrella)
│   ├── Auctions/                         sealed bids for one object (Phases 5R–5T)
│   │   ├── Defs.lean                       auctions, payoffs, equilibria & revenue
│   │   ├── Rivals.lean                     the highest value of the other buyers
│   │   ├── RevenueEquivalence.lean         payments & revenue in efficient equilibria
│   │   ├── Winning.lean                    the probability to win if all buyers use one strategy
│   │   ├── Symmetric.lean                  equilibria of first-price, second-price & all-pay auctions
│   │   ├── RiskAversion.lean               buyers who avoid risk bid more
│   │   ├── Reserve.lean                    first-price & second-price auctions with a reserve price
│   │   └── EntryFee.lean                   an entry fee does the same as a reserve price
│   ├── Bayesian.lean                   (umbrella)
│   ├── Bayesian/                         games with incomplete information (Phases 5L, 5Q, 5AV, 5AX, 5BD, 5BE)
│   │   ├── Defs.lean                       BayesianGame, Bayesian equilibria & Harsanyi's equivalence
│   │   ├── Existence.lean                  agent form & existence for finite games
│   │   ├── Correlated.lean                 signals and recommendations as correlated equilibria
│   │   ├── OneSided.lean                   two players, only one of whom knows the state
│   │   ├── Subjective.lean                 beliefs without a common prior
│   │   ├── GlobalGame.lean                 a little noise selects one equilibrium (Phase 2BK)
│   │   ├── Mediation.lean                  communication before the game & the revelation principle (Phase 5AX)
│   │   ├── Implementation.lean             rules that lead to a goal with private information
│   │   ├── Jury.lean                       votes of a jury & Condorcet's jury theorem (Phase 5BD)
│   │   ├── JuryThreshold.lean              juries where a share of the votes is enough (Phase 5BE)
│   │   └── JuryUnanimity.lean              juries that must agree (Phase 5BD)
│   ├── Knowledge.lean                  (umbrella)
│   ├── Knowledge/                        what players know about each other (Phases 5O–5Q, 5AY, 5BA–5BC, 5BG)
│   │   ├── CommonKnowledge.lean            knowledge from partitions & common knowledge
│   │   ├── Agreement.lean                  the agreement theorem & announcements
│   │   ├── BeliefSpace.lean                belief spaces, common belief & belief subspaces
│   │   ├── Consistency.lean                consistent distributions & common priors
│   │   ├── Betting.lean                    bets that look good to all players
│   │   ├── IteratedExpectations.lean       what Ann expects Bob to expect (Phase 5BG)
│   │   ├── EquilibriumConditions.lean      what players must know to reach an equilibrium (Phase 5AY)
│   │   ├── InformationErrors.lean          information sets that are not a partition (Phase 5BA)
│   │   ├── CommonActions.lean              common knowledge of actions & no speculation (Phase 5BB)
│   │   └── CommonPBelief.lean              approximate common knowledge (Phase 5BC)
│   ├── Statistics.lean                 (umbrella)
│   ├── Statistics/                       games from information theory & statistics (Phases 5N & 5BH)
│   │   ├── Redundancy.lean                 codes against nature, minimax redundancy & capacity
│   │   ├── Investment.lean                 splits with the best growth & their Kuhn–Tucker conditions
│   │   ├── HorseRace.lean                  proportional betting & the value of side information
│   │   ├── InvestmentContest.lean          who is ahead after one period
│   │   ├── HypothesisTest.lean             the lemma of Neyman and Pearson & a strategic violator
│   │   ├── MinimaxRules.lean               statistics as a game against nature (Phase 5BH)
│   │   ├── ProportionEstimate.lean         the minimax estimate of a probability (Phase 5BH)
│   │   ├── RegressionGame.lean             linear regression as a minimax rule (Phase 5BH)
│   │   └── Inspection.lean                 equilibria between an inspector and an inspectee
│   ├── Search.lean                     (umbrella)
│   ├── Search/                           when to stop the search for a good offer (Phases 5AP–5AS, 5AZ)
│   │   ├── Advertising.lean                prices in messages to random buyers (Butters)
│   │   ├── Bargaining.lean                 bargaining if both sides can find others
│   │   ├── ReservationValue.lean           the value that makes a searcher indifferent
│   │   ├── StoppingRule.lean               accept the first good offer; recall is worth nothing
│   │   ├── Market.lean                     Diamond's paradox & sellers with different costs
│   │   ├── SeveralPrices.lean              prices if some buyers see one price and some see two
│   │   ├── SampleSize.lean                 how many prices buyers want to see (Burdett–Judd)
│   │   ├── SalesProfit.lean                shops with some informed buyers: no stable fixed prices (Phase 5AZ)
│   │   ├── Sales.lean                      the only law of random prices (Varian, Phase 5AZ)
│   │   └── PrivateCosts.lean               private costs instead of random choices (Phase 5AZ)
│   ├── Teams.lean                      (umbrella)
│   ├── Teams/                            decentralized teams (Phase 4D)
│   │   ├── Defs.lean                       StaticTeam, expected cost, policy game and optimality
│   │   └── Radner.lean                     convexity, differentiability and Radner optimality
│   ├── Trade.lean                      (umbrella)
│   ├── Trade/                            trade with private values (Phases 5Z, 5AA–5AD)
│   │   ├── Defs.lean                       mechanisms, honest reports & payoffs up to a constant
│   │   ├── Efficient.lean                  when efficient trade is possible & balanced payments
│   │   ├── TwoTraders.lean                 one seller and one buyer (Myerson–Satterthwaite)
│   │   ├── Partnership.lean                partners who split up
│   │   ├── Possible.lean                   which rules for trade are possible
│   │   ├── SecondBest.lean                 virtual values & the best possible trade of two traders
│   │   ├── BestTrade.lean                  the best possible trade exists
│   │   ├── AdverseSelection.lean           only the seller knows the quality; when a market breaks down
│   │   ├── FixedPrice.lean                 no offer fixed in advance is better than one price
│   │   ├── RepeatedOffers.lean             a seller who can always name a new price
│   │   ├── CoaseBounds.lean                bounds for the profit of a seller who changes the price
│   │   └── CoaseConjecture.lean            this seller has no power if the players are very patient
│   ├── Experiments.lean                (umbrella)
│   ├── Experiments/                      comparison of experiments (Phase 5D)
│   │   ├── Defs.lean                       channels, randomized rules, garbling and risk
│   │   ├── Posterior.lean                  Bayes' rule & splittings of the prior
│   │   ├── Blackwell.lean                  simulation, risk-set inclusion and optimal risks
│   │   └── BlackwellConverse.lean          garbling from Bayes risks, finite states and signals
│   ├── Communication.lean              (umbrella)
│   └── Communication/                    strategic communication (Phases 5E, 5U–5Y, 5AT, 5AU, 5BF)
│       ├── Persuasion.lean                 PersuasionGame, optimal experiments & their value
│       ├── CheapTalk.lean                  equilibria without commitment & babbling
│       ├── Mediator.lean                   a mediator or a noisy channel between two players (Phase 5AX)
│       ├── OpenRule.lean                   a committee that knows more, messages about intervals (Phase 5BF)
│       ├── ClosedRule.lean                 a parliament that only accepts or rejects (Phase 5BF)
│       ├── Signalling.lean                 signals with a cost & the intuitive criterion
│       ├── MarketSignalling.lean           two qualities & the unique outcome
│       ├── Screening.lean                  buyers who offer contracts to the informed seller
│       ├── RoundProtocol.lean              private messages in rounds & players who lie
│       ├── ByzantineAgreement.lean         agreement if fewer than a third of the players lie
│       ├── RoundBound.lean                 agreement needs t + 1 rounds
│       ├── MessageRelay.lean               agreement in networks with enough links
│       ├── SecretSharing.lean              shares of a secret (Shamir)
│       ├── PrivateComputation.lean         sums and products of shared secrets
│       └── PrivacyLimit.lean               no private "or" if half of the players are curious
├── Repeated.lean                       (umbrella)
├── Repeated/                           stochastic games and repeated play
│   ├── Approachability.lean            (umbrella)
│   ├── Approachability/                  repeated games with vector payoffs (Phase 5B)
│   │   ├── Defs.lean                       VectorGame, strategies, path law & average payoff
│   │   ├── Response.lean                   responses in a target & half-spaces that contain it
│   │   ├── Steering.lean                   Blackwell's strategy & its mean-square rate
│   │   ├── Basic.lean                      approachable convex targets (Blackwell's theorem)
│   │   └── BSet.lean                       approachable targets that need not be convex
│   ├── Discounted.lean                 (umbrella)
│   ├── Discounted/                       pure and behavioral play with perfect monitoring
│   │   ├── Defs.lean                       histories, strategies, paths and normalized payoffs
│   │   ├── OneShot.lean                    subgame perfection via one-shot deviations
│   │   ├── NashReversion.lean              credible punishment and discount thresholds
│   │   ├── Automaton.lean                  public states, continuation and accessible-state tests
│   │   ├── ChangingStakes.lean             grim plans if the stakes change (Phase 10J)
│   │   ├── SelfGeneration.lean             promises and compactness of pure SPE payoffs
│   │   ├── PenalCodes.lean                 simple strategies and optimal penal codes
│   │   ├── Convexification.lean            deterministic paths for feasible payoffs
│   │   ├── PureMinmax.lean                 pure individual rationality and attainment
│   │   ├── PureFolk.lean                   fixed-length punishments and pure folk theorems
│   │   ├── NonEquivalentUtilities.lean     NEU and full-dimensional games
│   │   ├── Renegotiation.lean              punishments that the others like (Phase 10R)
│   │   ├── StrongRenegotiation.lean        agreements that no other agreement can replace (Phase 10T)
│   │   ├── Behavioral.lean                 expected payoffs, one-shot deviations and pure embedding
│   │   ├── BehavioralGeneration.lean       indifference on support and self-generation
│   │   ├── MixedMinmax.lean                independent punishments and two-player security values
│   │   ├── MixedIncentives.lean            restart after unsupported actions and the minmax bound
│   │   ├── MixedBlock.lean                 compensation for realized payoffs during punishments
│   │   └── MixedFolk.lean                  mixed-minmax folk theorem with a fixed punishment length
│   ├── Finite.lean                     (umbrella)
│   ├── Finite/                           a fixed number of rounds (Phases 10F, 10K, 10O–10Q & 10S)
│   │   ├── AlmostPerfect.lean              small gains do not matter, from the start or from now on
│   │   ├── CredibleFolk.lean               folk theorem with credible threats
│   │   ├── Defs.lean                       average payoffs, plans with punishments & the minmax bound
│   │   ├── FolkTheorem.lean                folk theorem with rewards in the last rounds
│   │   ├── LongHorizon.lean                the infinite game as a limit of long games
│   │   ├── MinmaxFolk.lean                 the theorem of Benoît and Krishna with minmax values
│   │   ├── PenalCodes.lean                 main path and punishment paths for each number of rounds
│   │   ├── Renegotiation.lean              the players renegotiate in each round
│   │   ├── RenegotiationLimit.lean         when renegotiation leads to efficient payoffs
│   │   ├── SubgamePerfect.lean             plans that are equilibria after each history
│   │   └── TriggerTypes.lean               cooperation if some players can be irrational
│   ├── IncompleteInformation.lean      (umbrella)
│   ├── IncompleteInformation/            one informed player, zero-sum or with a reputation (Phases 5H, 10L & 10N)
│   │   ├── Defs.lean                       IncompleteInfoGame, average game & expected average cost
│   │   ├── Lottery.lean                    private lotteries as strategies (Kuhn's theorem)
│   │   ├── Informed.lean                   splitting strategies of the informed player
│   │   ├── Reputation.lean                 a patient player who may be committed to an action
│   │   ├── NoisyReputation.lean            reputation with noisy signals & mixed actions
│   │   ├── Uninformed.lean                 steering strategies of the uninformed player
│   │   └── Value.lean                      finite and uniform values (Aumann–Maschler)
│   ├── LongRun.lean                    (umbrella)
│   ├── LongRun/                          average payoffs without a known end (Phases 10G & 10H)
│   │   ├── Defs.lean                       long-run & uniform equilibria, link to long & discounted games
│   │   ├── ExactEquilibrium.lean           one plan for all patient players or for all long games
│   │   └── FolkTheorem.lean                folk theorem & all equilibrium payoffs
│   ├── PublicMonitoring.lean           (umbrella)
│   ├── PublicMonitoring/                 repeated games with public signals
│   │   ├── Defs.lean                       PublicGame, signal promises and the generating operator
│   │   ├── Strategies.lean                 public plans, trajectories and payoff verification
│   │   ├── Deviation.lean                  perfect public equilibrium and private deviations
│   │   ├── BestReply.lean                  simultaneous deterministic public best replies
│   │   ├── SelfGeneration.lean             factorization with and without public correlation
│   │   ├── Perfect.lean                    identity experiment and behavioral SPE
│   │   ├── Compact.lean                    compact decompositions and payoff sets
│   │   ├── Iteration.lean                  decreasing iteration from the feasible hull
│   │   ├── Discount.lean                   patience and local self-generation
│   │   ├── BlackwellOrder.lean             comparison of public experiments
│   │   ├── HalfSpace.lean                  normalized transfers, scores and outer bounds
│   │   ├── Limit.lean                      local self-generation on balls and Hausdorff convergence
│   │   ├── Rank.lean                       deviation laws, rank and orthogonal transfers
│   │   └── FolkTheorem.lean                stage Nash and mixed minmax threats under public monitoring
│   ├── PrivateMonitoring.lean          (umbrella)
│   ├── PrivateMonitoring/                repeated games with private signals
│   │   ├── Strategies.lean                 joint report law, private histories and discounted payoffs
│   │   ├── Automaton.lean                  dated local states and belief-free profiles
│   │   ├── BeliefFree.lean                 one-shot verification and bounded payoff certificates
│   │   ├── Decomposition.lean              two-player regimes and strong decompositions
│   │   ├── SelfGeneration.lean             implementation by local promise states
│   │   ├── Factorization.lean              product menus, stationary converse and dated characterization
│   │   └── BlackwellOrder.lean             convexification and marginal experiment comparison
│   ├── Stochastic.lean                 (umbrella)
│   ├── Stochastic/                       stochastic games (zero-sum: Phases 5A and 5K)
│   │   ├── Defs.lean                       ZeroSumStochasticGame, behavioral strategies and auxiliary games
│   │   ├── Shapley.lean                    Bellman contraction and unique fixed point
│   │   ├── Discounted.lean                 path measures, discounted costs and truncation bounds
│   │   ├── Optimality.lean                 verification and stationary mixed saddles
│   │   ├── Determinant.lean                the discounted value as a root of a polynomial
│   │   ├── Asymptotic.lean                 limit of the normalized values, with a power rate
│   │   ├── AdaptiveRate.lean               discount rates that depend on the past payoffs
│   │   ├── Undiscounted.lean               average costs and the uniform value
│   │   ├── NPlayer.lean                    (umbrella)
│   │   └── NPlayer/                        any number of payoff-maximizing players (Phase 5G)
│   │       ├── Defs.lean                     StochasticGame, stationary policies and auxiliary games
│   │       ├── Value.lean                    values and one-step equations
│   │       ├── Paths.lean                    history-dependent strategies and path expectations
│   │       ├── BestResponse.lean             deterministic best responses and Nash policies
│   │       ├── Existence.lean                Nash policies of finite games (Fink's theorem)
│   │       ├── MarkovPotential.lean          Markov potentials and deterministic Nash policies
│   │       ├── PolicyGradient.lean           visits, policy gradients and stationary policies
│   │       ├── Smoothness.lean               quadratic bound for Markov potentials
│   │       └── GradientPlay.lean             independent projected gradient play and its rate
│   ├── StochasticFolk.lean             (umbrella)
│   ├── StochasticFolk/                   public plans in observed stochastic games
│   │   ├── Plan.lean                       public memory and normalized payoffs
│   │   ├── Verification.lean               behavioral replies and one-shot deviations
│   │   ├── Pure.lean                       pure histories, stationary policies and statewise minmax
│   │   ├── SelfGeneration.lean             greatest bounded family of pure equilibrium payoffs
│   │   ├── Minmax.lean                     stationary threat and response certificates
│   │   ├── Renewal.lean                    geometric stopping and renewal values
│   │   ├── Punishment.lean                 public punishment and reward blocks
│   │   ├── Patience.lean                   discount limits and stopping probabilities
│   │   ├── SecurityLimit.lean              convergence of pure minmax values
│   │   ├── Implementation.lean             release lotteries and implementation
│   │   ├── Limits.lean                     feasible payoffs and strict cross-state gaps
│   │   ├── FolkTheorem.lean                stationary and commonly feasible targets
│   │   └── Communication.lean              reachability, security and irreducible games
│   ├── NoRegret.lean                   (umbrella)
│   ├── NoRegret/                         learning from repeated play
│   │   ├── Defs.lean                       external regret and empirical distributions
│   │   ├── Hedge.lean                      exponential weights and finite-time bounds
│   │   ├── DualAveraging.lean              scores, mirror steps and linear regret
│   │   ├── EntropicHedge.lean              Hedge as dual averaging with negative entropy
│   │   ├── CoarseCorrelated.lean           fixed deviations and empirical joint play
│   │   ├── PriceOfAnarchy.lean             price of anarchy of no-regret play
│   │   ├── RegretMatching.lean             regrets of actions and of switches (Phase 5M)
│   │   ├── CorrelatedPlay.lean             from vanishing regrets to correlated equilibria
│   │   ├── Inertia.lean                    regret matching that starts from the last action
│   │   ├── RationalizablePlay.lean         play when only one outcome is rationalizable (Phase 5AN)
│   │   └── ZeroSum.lean                    empirical marginal gap and minimax errors
│   ├── Learning.lean                   (umbrella)
│   └── Learning/                         convergence of play to equilibria (Phase 5F)
│       ├── Convergence.lean                dual averaging & variationally stable sets
│       ├── Decentralized.lean              own gradients, unknown player weights
│       ├── Potential.lean                  equilibria of concave potential games
│       ├── FictitiousPlay.lean          (umbrella)
│       ├── FictitiousPlay/
│       │   ├── Basic.lean                  beliefs, existence, convergence criteria & tie-breaking
│       │   ├── Cesaro.lean                 equivalence with Cesàro convergence in beliefs
│       │   ├── Equivalence.lean            transfer under mixed best-response equivalence
│       │   ├── LimitPoints.lean            limits of the beliefs are equilibria
│       │   └── Potential.lean              weighted potentials & identical interests
│       ├── FictitiousPlayRationalizable.lean  only rationalizable actions remain (Phase 5AM)
│       ├── FictitiousPlayTwoPlayer.lean (umbrella, also re-exports FictitiousPlay)
│       ├── FictitiousPlayTwoPlayer/
│       │   ├── Switching.lean              improvement principle & eventual constancy
│       │   ├── Classification.lean         nondegenerate 2×2 games under best-response equivalence
│       │   ├── Interior.lean               sublinear deviations for interior switching thresholds
│       │   ├── Gaps.lean                   vanishing gains for all thresholds
│       │   └── Miyasawa.lean               convergence in nondegenerate 2×2 games
│       ├── FictitiousPlayZeroSum.lean      fictitious play with opposite interests (Phase 5AK)
│       ├── Reinforcement.lean              players who only know their own payoffs (Phase 5AG)
│       ├── ReinforcementSettling.lean      these players settle at a profile (Phase 5AG)
│       ├── SharingGame.lean                two players learn to share (Phase 5AF)
│       ├── SmallSteps.lean                 small steps in cross learning (Phase 5AH)
│       └── ZeroSumPlay.lean                Robinson's theorem for matrix games (Phase 5AK)
├── ExtensiveForm.lean                  (umbrella)
├── ExtensiveForm/                      finite trees, strategic reduction, Kuhn's theorem and subgames
│   ├── Basic.lean                        InformationSets, GameTree, terminal histories & ExtensiveGame
│   ├── NormalForm.lean                   toNormalForm, mixed outcomes & Nash correspondence
│   ├── Behavioral.lean                   behavioral strategies, terminal laws & realization weights
│   ├── PerfectRecall.lean                own-move records, perfect recall & plans reaching an information set
│   ├── Kuhn.lean                         realization equivalence & Kuhn's theorem
│   ├── MovesInOrder.lean                 players who move once, in a fixed order (Phase 6J)
│   ├── VetoCore.lean                     voters who strike out options and work together (Phase 6I)
│   ├── VetoVoting.lean                   voters who strike out options in turn (Phase 6I)
│   ├── Visits.lean                       probabilities of nodes & the value of a deviation
│   ├── Sequential.lean                   beliefs, consistency & sequential equilibria
│   ├── AddedInformation.lean             splitting information sets & the value of information
│   ├── AgentForm.lean                    the agent form & existence of sequential equilibria
│   ├── Subgame.lean                      paths, whole information sets, perfect information & pure SPE
│   ├── BackwardInduction.lean            maximizing plans, continuation payoffs & pure SPE existence
│   ├── SequentialSubgame.lean            sequential equilibria with perfect information or full reach
│   ├── SubgameBeliefs.lean               sequential equilibria are subgame perfect (Phase 6K)
│   ├── PlanChanges.lean                  changes of a plan after an information set (Phase 6L)
│   ├── QuasiPerfect.lean                 proper equilibria lead to quasi-perfect equilibria (Phase 6L)
│   ├── Simultaneous.lean                 shared labels within rounds & subgames after joint actions
│   ├── BoardGame.lean                  (umbrella)
│   ├── BoardGame/                        games on positions such as chess and Go (Phase 6D)
│   │   ├── Defs.lean                       BoardGame, plays, strategies & forced results
│   │   └── Zermelo.lean                    winning positions, positional strategies & determinacy
│   ├── FeedbackNash.lean                 history trees and the feedback Nash correspondence
│   ├── Implementation.lean               rules in several steps that lead to a goal (Phase 6H)
│   ├── ZeroSum.lean                    (umbrella)
│   └── ZeroSum/
│       └── SaddlePoint.lean              pure continuation saddles & security values
├── MeanField.lean                      (umbrella)
├── MeanField/                          large populations of identical players
│   ├── BestReplyAveraging.lean           computed policies: Frank–Wolfe on flows & N-player error
│   ├── Basic.lean                        MeanFieldGame, flows, exact and approximate equilibria
│   ├── Existence.lean                    existence for continuous payoffs & transitions, action values
│   ├── FinitePopulation.lean             N-player game & ε-Nash bounds against own-history deviations
│   ├── Flow.lean                         feasible flows & the policies that generate them
│   ├── Monotone.lean                     monotone payoffs: uniqueness & existence
│   ├── Population.lean                   one decision time: bridge to population games
│   ├── Potential.lean                    potentials on laws: maximizers are equilibria
│   └── Variational.lean                  convex compact flow set & the variational inequality
├── Coalitional.lean                    (umbrella)
├── Coalitional/                        games in coalitional form, with and without transferable utility
│   ├── Assignment.lean                   pairs of buyers and sellers, the core & its best payoffs
│   ├── AssignmentEntrants.lean           new buyers & sellers in an assignment game
│   ├── AssignmentPrices.lean             competitive prices & marginal contributions
│   ├── Balanced.lean                     balanced weights & the Bondareva–Shapley theorem
│   ├── BalancedCover.lean                the smallest worths for a nonempty core
│   ├── Bankruptcy.lean                   the contested garment rule & the nucleolus
│   ├── Bargaining.lean                 (umbrella)
│   ├── Bargaining/                       agreements of all players (Phases 8G, 8K, 8L, 8AW, 8AX, 8BA & 8BD–8BH)
│   │   ├── Consistency.lean                renegotiation among some of the players
│   │   ├── Defs.lean                       BargainingGame, symmetry, efficiency & units of utility
│   │   ├── KalaiSmorodinsky.lean           equal shares of the utopia point & monotonicity
│   │   ├── Multiplication.lean             products of games, and the theorem of Binmore (Phase 8BD)
│   │   ├── RandomDictator.lean             bargaining or tossing a coin: the theorem of Moulin (Phase 8BE)
│   │   ├── OrdinalInvariance.lean          two players must measure utility: the theorem of Shapley (Phase 8BE)
│   │   ├── Nash.lean                       the largest product of the gains & Nash's axioms
│   │   ├── Proportional.lean               fixed ratios of the gains & Kalai's axioms
│   │   ├── NewPlayers.lean                 new players arrive, and nobody should gain (Phase 8AX)
│   │   ├── Guarantees.lean                 how much the first players can lose (Phase 8AX)
│   │   ├── RiskAversion.lean               one player becomes more cautious (Phase 8AW)
│   │   ├── RiskSensitivity.lean            risk sensitivity implies scale invariance (Phase 8BA)
│   │   ├── DisagreementPoint.lean          better, uncertain or closer disagreement points (Phase 8BA)
│   │   ├── Directional.lean                nobody waits for the disagreement point: the theorem of Chun and Thomson (Phase 8BF)
│   │   ├── OrdinalSolution.lean            three players who only rank the outcomes: the solution of Shapley (Phase 8BG)
│   │   ├── RelativeGuarantees.lean         all first players lose the same percentage (Phase 8BH)
│   │   ├── WeightedNash.lean               unequal weights & Nash's axioms without symmetry
│   │   ├── Weights.lean                    equal gains with the largest sum, for some weights
│   │   └── Welfare.lean                    agreements with the largest welfare
│   ├── BargainingSet.lean                objections, the nucleolus & convex games
│   ├── ThreePlayers.lean                 the bargaining set with three players (Phase 8AR)
│   ├── Kernel.lean                       equal surpluses of two players & the prekernel (Phase 8AS)
│   ├── PrekernelConsistency.lean         the only solution with the properties of the prekernel
│   ├── CoalitionStructure.lean           cores of partitions & the superadditive cover
│   ├── Teams.lean                        stable teams along a line or in a hierarchy (Phase 8AT)
│   ├── FixedPayoffs.lean                 partners with one ranking of all coalitions (Phase 8AU)
│   ├── SingleMoves.lean                  one player at a time changes the coalition (Phase 8AU)
│   ├── PublicGoods.lean                  Lindahl equilibria are stable (Phase 8AV)
│   ├── LindahlPrices.lean                personal prices for public goods exist (Phase 8AV)
│   ├── NTUStructures.lean                several coalitions side by side, without transfers (Phase 8BK)
│   ├── CoverDomination.lean              covers of a game have the same domination (Phase 8BL)
│   ├── Seeing.lean                       convex, totally balanced & exact games in one picture (Phase 8BL)
│   ├── IssueCommittees.lean              an equilibrium of committees that each decide one issue (Phase 8BM)
│   ├── Ministries.lean                   three parties that share the ministries (Phase 8BM)
│   ├── RandomProposer.lean               bargaining with a random proposer: an equilibrium exists (Phase 8BN)
│   ├── PatientProposers.lean             random proposers who are patient, and the core (Phase 8BN)
│   ├── IncomeTax.lean                    an income tax from the fear of ruin (Phase 8BO)
│   ├── SatiatedMarket.lean               dividends in markets in which traders can have enough (Phase 8BP)
│   ├── MixedMarket.lean                  small and large traders, and Shitovitz's theorem (Phase 8BQ)
│   ├── TaxGame.lean                      a public good that is paid by one tax (Phase 8BK)
│   ├── Convex.lean                       convex games & their cores
│   ├── Core.lean                         imputations, the core, convexity & compactness
│   ├── CoreAxioms.lean                   the only solution with the properties of the core
│   ├── Defs.lean                         CoalitionalGame & the module of games
│   ├── Dividend.lean                     dividends & unanimity games
│   ├── Domination.lean                   undominated imputations & stable sets
│   ├── ExchangeEconomy.lean              stable allocations of goods without money
│   ├── MarketPrices.lean                 market prices & the theorem of Debreu and Scarf (Phase 8AI)
│   ├── EqualTreatment.lean               equal bundles for equal players & market prices exist (Phase 8AI)
│   ├── PriceGap.lean                     stable allocations almost have market prices (Phase 8AJ)
│   ├── ContinuumEconomy.lean             a continuum of traders & Aumann's theorem (Phase 8AK)
│   ├── Flow.lean                         flows through the edges of a coalition
│   ├── HartMasColell.lean                Hart–Mas-Colell potential of a coalition
│   ├── Kohlberg.lean                     the prenucleolus by balanced collections, null players
│   ├── LeastCore.lean                    ε-cores, the least core & the nucleolus
│   ├── WeakEpsilonCore.lean              coalitions with a cost for each member (Phase 8AL)
│   ├── Technology.lean                   large games almost have a core: Wooders' theorem (Phase 8AL)
│   ├── LargeMarket.lean                  large markets with any utilities (Phase 8AL)
│   ├── StrongEpsilonCore.lean            large markets with smooth utilities (Phase 8AO)
│   ├── MarginalVector.lean               orders of the players & the Shapley value as an average
│   ├── Market.lean                       games of markets are totally balanced, and conversely
│   ├── DirectMarket.lean                 the core as competitive payoffs of the direct market (Phase 8AP)
│   ├── MarketCopies.lean                 only prices stay in the core of many copies (Phase 8AQ)
│   ├── NTU.lean                          games without transferable utility & Scarf's theorem
│   ├── Egalitarian.lean                  the egalitarian value without transferable utility (Phase 8AZ)
│   ├── ConsistentValue.lean              the value of Maschler and Owen for fixed rates of exchange (Phase 8BI)
│   ├── AverageConsistency.lean           it is the only rule that is consistent on average (Phase 8BI)
│   ├── ShapleyNTU.lean                   the Shapley value without transferable utility (Phase 8BJ)
│   ├── ShapleyNTUAxioms.lean             the theorem of Aumann about this value (Phase 8BJ)
│   ├── Nucleolus.lean                    lexicographically smallest excesses, existence & uniqueness
│   ├── PotentialGames.lean               Shapley values & exact potential games
│   ├── ReducedGame.lean                  consistency of the core & the prenucleolus
│   ├── ShapleyAxioms.lean                the four axioms characterize the Shapley value
│   ├── ShapleyConsistency.lean           balanced contributions & the reduced game of Hart and Mas-Colell
│   ├── ShapleyMarginal.lean              Young's theorem on marginal contributions
│   ├── ShapleyValue.lean                 values of a game & its subgames, efficiency
│   ├── SpanningTree.lean                 sharing the cost of a network
│   ├── TotallyBalanced.lean              cores of all subgames & minima of additive games
│   ├── Dual.lean                         dual games & the core of a cost game
│   ├── CostSharing.lean                  sharing the cost of runways, roads & other facilities
│   ├── Sequencing.lean                   savings of customers who change places in a queue
│   ├── WeberSet.lean                     random orders of the players & the core
│   ├── MultilinearExtension.lean         the expected worth of a random coalition
│   ├── SmallPlayers.lean                 the Shapley value with many small players (Phase 8BC)
│   ├── WeightedShapley.lean              weighted Shapley values & the theorem of Kalai and Samet
│   ├── ProbabilisticValue.lean           expected contributions, Weber's theorem & semivalues
│   ├── OwenValue.lean                    the Shapley value for players in unions
│   ├── MyersonValue.lean                 the Shapley value for players in a network
│   ├── VotingGame.lean                   winning coalitions, vetoes & power indices
│   ├── Nakamura.lean                     votes over several options & Nakamura's theorem
│   ├── SpatialVoting.lean                votes in a space & the number of safe dimensions (Phase 8AA)
│   ├── VotingChaos.lean                  McKelvey's theorem on chains of votes (Phase 8AA)
│   ├── Agenda.lean                       sequences of votes & the top cycle (Phase 8AB)
│   ├── AgendaVoting.lean                 voters who look ahead (Phase 8AB)
│   ├── Amendments.lean                   votes on amendments & the Banks set (Phase 8AY)
│   ├── IssueByIssue.lean                 votes whose order does not matter & shared costs (Phase 8BB)
│   ├── StableSet.lean                    the stable sets of von Neumann & Morgenstern (Phase 8AC)
│   ├── Influence.lean                    how often a group can decide a vote (Phase 8AD)
│   ├── InfluenceBound.lean               not all influences are small (Hart, Phase 8AD)
│   ├── InfluenceLogBound.lean            some influence is of the order log n / n (Phase 8AE)
│   ├── Tribes.lean                       a rule for which all influences have this order (Phase 8AF)
│   ├── CoinFlipping.lean                 groups that change the result of a coin-flipping game (Phase 8AG)
│   ├── BatonGame.lean                    a random election in which the last holder wins (Phase 8AM)
│   ├── EqualityGame.lean                 two players who compare random numbers (Phase 8AM)
│   ├── HardToRig.lean                    elections that no small group can rig (Phase 8AN)
│   ├── Committees.lean                   votes in committees of committees (Phase 8AH)
│   └── WeightedMajority.lean             the nucleolus as weights of the players
├── Population.lean                     (umbrella)
├── Population/                         games in large populations
│   ├── AlmostBestResponse.lean           limit points of almost best responses (Phase 9V)
│   ├── BestResponse.lean                 best response dynamics with several classes (Phase 9P)
│   ├── BestResponseRate.lean             best responses in contractive & zero-sum games (Phase 9Q)
│   ├── Carrier.lean                      Haigh's test, finitely many stable states (Phase 9E)
│   ├── ClassAttraction.lean              which states attract the replicator dynamics (Phases 9S, 9T)
│   ├── ClassLogit.lean                   the logit rule with several classes (Phase 9R)
│   ├── ClassReplicator.lean              replicator dynamics with several classes (Phase 9N)
│   ├── ClassRevision.lean                rules for changing the action with several classes (Phase 9O)
│   ├── ClassStability.lean               stable states with several classes (Phase 9N)
│   ├── Classes.lean                      several classes of agents (Phase 9M)
│   ├── CommonBarrier.lean                one bound for all mutants (Phase 9AD)
│   ├── ContinuousStability.lean          small mutations lead to a strategy (Phase 9AC)
│   ├── Contractive.lean                  existence & uniqueness of equilibria in contractive games
│   ├── ContractiveLearning.lean          learning rules in contractive games (Phase 9H)
│   ├── Convergence.lean                  stable states attract the replicator dynamics
│   ├── CrowdedPlaces.lean                users who leave crowded places (Phase 9L)
│   ├── Defs.lean                         PopulationGame, Nash equilibrium & random-matching payoffs
│   ├── Dominance.lean                    dominated actions & iterated elimination
│   ├── Equilibrium.lean                  existence of Nash equilibria for continuous payoffs
│   ├── Essential.lean                    stable states after small changes of the payoffs (Phase 9Z)
│   ├── Existence.lean                    global solutions of the replicator dynamics, uniqueness
│   ├── FictitiousPlay.lean               fictitious play in continuous time (Phase 9Q)
│   ├── Gain.lean                         the highest payoff & the possible gain (Phase 9Q)
│   ├── Genes.lean                        strategies that depend on genes (Phase 9AE)
│   ├── Logit.lean                        logit equilibria: Gibbs best replies, existence & uniqueness
│   ├── LogitLearning.lean                the logit rule in potential & contractive games (Phase 9I)
│   ├── LogitRule.lean                    the logit rule, rest points as almost equilibria (Phase 9I)
│   ├── LongRun.lean                      functions that increase along a path (Phase 9H)
│   ├── MixedTypes.lean                   replicator dynamics of agents with mixed strategies (Phase 9AA)
│   ├── NormalForm.lean                   random-matching equilibrium bridge to symmetric two-player games
│   ├── Permanence.lean                   Jansen's test for permanent dynamics (Phase 9F)
│   ├── Players.lean                      the players of a game as classes, folk theorem (Phase 9N)
│   ├── PlayersAttraction.lean            only strict equilibria attract all close paths (Phase 9T)
│   ├── PlayersAverage.lean               average strategies of two players (Phase 9U)
│   ├── PlayersFictitiousPlay.lean        fictitious play in finite games (Phase 9Q)
│   ├── PlayersLogit.lean                 the logit dynamics in finite games (Phase 9R)
│   ├── PlayersPotential.lean             learning in finite potential games (Phase 9P)
│   ├── PlayingTheField.lean              competition with the whole population (Phase 9AB)
│   ├── Potential.lean                    potential games & learning in the long run (Phase 9G)
│   ├── PriceOfAnarchy.lean               the total payoff at an equilibrium of a load game (Phase 9K)
│   ├── RegularRefinements.lean           regular stable states are proper & strictly perfect (Phase 9Z)
│   ├── Replicator.lean                   replicator dynamics, rest points & limits
│   ├── ReplicatorAverage.lean            averages over time with several classes (Phase 9U)
│   ├── Revision.lean                     rules for changing the action & their mixtures (Phase 9G)
│   ├── RevisionExistence.lean            paths of these rules exist for all times (Phase 9G)
│   ├── Roles.lean                        conflicts with roles, Selten's theorem (Phase 9E)
│   ├── RoundPlay.lean                    fictitious play in rounds (Phase 9V)
│   ├── Rounds.lean                       replicator dynamics in rounds (Phase 9Y)
│   ├── ScaledColumns.lean                attraction after a change of the columns (Phase 9AA)
│   ├── Stability.lean                    evolutionary stability & contractive games
│   ├── TargetProjection.lean             move to the nearest law, projection gap (Phase 9W)
│   ├── TimeAverage.lean                  averages over time, permanent dynamics (Phase 9F)
│   └── Tolls.lean                        tolls that lead to any state, total payoffs (Phase 9J)
│
├── Papers.lean                         (opt-in umbrella) legacy paper maps
├── Papers/                             frozen to two maps, maintained for compatibility
│   ├── Candogan2011.lean                 journal statements, then a separate Pareto companion
│   └── MondererShapley1996b.lean         fictitious play paper map (Lemma 1, Theorem A, Remarks 1–3)
├── Examples.lean                       (umbrella) exports all worked examples (NOT in GameTheoryLib.lean)
└── Examples/                           canonical games, control/info benchmarks & counterexamples
    ├── NormalForm.lean                 (umbrella)
    ├── NormalForm/                       normal-form benchmarks & counterexamples
    ├── Dynamic.lean                    (umbrella)
    ├── Dynamic/                          dynamic & LQ control benchmarks
    ├── ExtensiveForm.lean              (umbrella)
    ├── ExtensiveForm/                    extensive-form tree benchmarks
    ├── Information.lean                (umbrella)
    ├── Information/                      team, experiment, Bayesian game, auction & inspection benchmarks
    ├── MeanField.lean                  (umbrella)
    ├── MeanField/                        mean field game benchmarks
    ├── Coalitional.lean                (umbrella)
    ├── Coalitional/                      coalitional benchmarks & counterexamples
    ├── Population.lean                 (umbrella)
    ├── Population/                       population benchmarks & counterexamples
    ├── Repeated.lean                   (umbrella)
    └── Repeated/                         repeated and stochastic games, learning & counterexamples
```

### Dependency Flow (Acyclic at Both Pillar and Module Level)

```text
Active pillars (strictly acyclic):
  MathlibExtras ──► NormalForm ──► Dynamic
                         │            │
                         │            ▼
                         ├─────► ExtensiveForm
                         ├──► Information
                         ├──► Population ──► MeanField
                         ├──► Coalitional
                         └──► Repeated
  Each game pillar also uses MathlibExtras directly, and MeanField uses NormalForm directly.

Active module flow:
  MathlibExtras ──► NormalForm/ConcaveVI
                └──► NormalForm/ZeroSum/{MixedStrategy, Minimax}
  NormalForm/Basic ──► Dynamic/FeedbackNash
  NormalForm/Basic ──► Dynamic/FutureSelves/Defs ──► Dynamic/FutureSelves/Equilibrium
  Dynamic/AlternatingOffers + Coalitional/Bargaining/WeightedNash ──► Examples/Dynamic/SplitTheUnit
  Dynamic/Differential/CommonResource ──► Examples/Dynamic/TwoOilFirms
  Dynamic/Differential/RenewableResource ──► Examples/Dynamic/TwoFishers
  Dynamic/Differential/Defs ──► Dynamic/Differential/Basic
  Dynamic/Differential/Basic + NormalForm/TwoPlayer ──► Dynamic/Differential/Isaacs
  Dynamic/Differential/Isaacs + MathlibExtras/QuadraticOptimization ──► Dynamic/Differential/LQ
  MathlibExtras/LipschitzODE + Dynamic/Differential/Defs ──► Dynamic/Differential/Trajectory
  MathlibExtras/LipschitzODE ──► MathlibExtras/Riccati
  MathlibExtras/Riccati + Dynamic/Differential/{LQ, Trajectory} ──► Dynamic/Differential/LQExistence
  Dynamic/Differential/Basic + NormalForm/Basic ──► Dynamic/Differential/FeedbackNash
  NormalForm/Constrained ──► NormalForm/ConstrainedPiLp ──► NormalForm/{ConcaveVI, Potential/Concave}
  MathlibExtras/MonotoneVI ──► NormalForm/ConcaveVI
  MathlibExtras/MetricProjection ──► MathlibExtras/Brouwer
  MathlibExtras/{Brouwer, VariationalInequality} ──► MathlibExtras/KyFan
  MathlibExtras/KyFan + NormalForm/{Constrained, MixedStrategy} ──► NormalForm/Existence
  NormalForm/Constrained ──► NormalForm/BetterReplySecure
  NormalForm/{BetterReplySecure, Existence} ──► NormalForm/DiscontinuousExistence
  NormalForm/Basic ──► NormalForm/RecursiveUpset
  MathlibExtras/KyFan ──► MathlibExtras/KakutaniFan ──► MathlibExtras/ProbabilityMeasureFixedPoint
  MathlibExtras/{ProbabilityMeasureFixedPoint, ProductMeasure} + NormalForm/Basic ──► NormalForm/ContinuousGames
  MathlibExtras/{ProbabilityMeasureFixedPoint, ProductMeasure, WeakLowerBound}
    + NormalForm/{ContinuousGames, DiscontinuousExistence} ──► NormalForm/DiscontinuousMixed
  NormalForm/{DiscontinuousMixed, PlacesOnLineMarkets} ──► NormalForm/PlacesOnLineMixed
  MathlibExtras/ProductMeasure + NormalForm/{PlacesOnLine, PlacesOnLineMixed} ──► NormalForm/ThreeSellers
  MathlibExtras/{GenericMatrix, PolytopeEdges} + NormalForm/MixedStrategy ──► NormalForm/NondegenerateGames
  MathlibExtras/{EmpiricalLaw, ShapleyFolkman, SimplexProduct} + NormalForm/ApproximateNash ──► NormalForm/LargeGames
  MathlibExtras/{KyFan, StdSimplex} ──► MathlibExtras/SimplexProduct
  MathlibExtras/SimplexProduct + MeanField/Basic ──► MeanField/Existence
  NormalForm/ConcaveVI ──► NormalForm/VariationalStability
  NormalForm/{ConcaveVI, Correlated, Potential/Concave} ──► NormalForm/CorrelatedConcave
  MathlibExtras/LogDet ──► MathlibExtras/LogDetIntegral
  MathlibExtras/StandardFunction + NormalForm/Basic ──► NormalForm/StandardBestResponse
  NormalForm/TwoPlayer ──► NormalForm/Supermodular
  NormalForm/Basic ──► NormalForm/Dominance ──► NormalForm/EliminationOrder
  NormalForm/Basic ──► NormalForm/Implementation
  NormalForm/{Implementation, TwoPlayer} ──► NormalForm/SinglePeaked ──► NormalForm/PhantomVoters
  NormalForm/SinglePeaked ──► NormalForm/FreeEntry
  NormalForm/ExpectedUtility ──► NormalForm/SocialUtility
  NormalForm/SocialUtility ──► NormalForm/SubjectiveProbability
  NormalForm/ExpectedUtility ──► NormalForm/StochasticDominance
  NormalForm/ExpectedUtility ──► NormalForm/UtilityForms
  NormalForm/ExpectedUtility ──► NormalForm/PartialPreference
  MathlibExtras/LinearProgramming + NormalForm/ExpectedUtility ──► NormalForm/ComparativeProbability
  NormalForm/FineComparison ──► NormalForm/SavageProbability
  NormalForm/ZeroSum/Minimax ──► NormalForm/ProbabilisticVoting ──► Examples/NormalForm/CubicVoters
  NormalForm/SavageProbability ──► NormalForm/SavagePreference ──► NormalForm/SavageUtility
  NormalForm/SavageUtility ──► NormalForm/AdditiveIntegral ──► NormalForm/SavageIntegral ──► NormalForm/SavageCharacterization
  MathlibExtras/SimplexProduct + NormalForm/{ExpectedUtility, MixedStrategy} ──► NormalForm/ComparisonUtility
  NormalForm/ChoiceFunctions ──► NormalForm/ThresholdPreference
  NormalForm/BestResponseEquivalence ──► NormalForm/RiskDominance
  MathlibExtras/Atomless ──► Information/Bayesian/GlobalGame
  NormalForm/TwoPlayer ──► NormalForm/AccidentLaw
  NormalForm/TwoPlayer ──► NormalForm/ContractDamages
  NormalForm/Basic ──► NormalForm/VoluntaryGifts
  NormalForm/Implementation ──► NormalForm/VetoPower
  NormalForm/{Implementation, FavoriteLottery, EliminationOrder, CorrelatedRationalizable} ──► NormalForm/VirtualImplementation
  NormalForm/TwoPlayer ──► NormalForm/LocationGame ──► NormalForm/HotellingLine
  NormalForm/Basic ──► NormalForm/PlacesOnLineMarkets ──► NormalForm/PlacesOnLine ──► NormalForm/PlacesOnLineCount
  NormalForm/BallotDominance           (only uses Mathlib) ──► NormalForm/ApprovalVoting ──► NormalForm/ApprovalLevels
  NormalForm/{ApprovalLevels, SinglePeaked} ──► NormalForm/ApprovalElection
  NormalForm/Constrained ──► NormalForm/Partnership ──► NormalForm/PartnershipShares
  NormalForm/Contract ──► NormalForm/IncentivePay
  MathlibExtras/SimplexProjection + NormalForm/MixedStrategy ──► NormalForm/EquilibriumManifold
  NormalForm/{Existence, MixedStrategy} ──► NormalForm/Perfect
  MathlibExtras/{Brouwer, GibbsLaw} + NormalForm/Potential/Mixed ──► NormalForm/LogitEquilibrium
  MathlibExtras/KakutaniFan + NormalForm/Perfect ──► NormalForm/Proper
  NormalForm/Perfect ──► NormalForm/StrictlyPerfect
  MathlibExtras/LinearProgramming + NormalForm/{EliminationOrder, Perfect} ──► NormalForm/Undominated
  MathlibExtras/{DiscountedChain, StationaryLaw} ──► MathlibExtras/AbsorbingChain
  MathlibExtras/AbsorbingChain + NormalForm/Potential/BestResponse ──► NormalForm/WeaklyAcyclic
  MathlibExtras/{DriftBound, EmpiricalLaw, Mixture} + NormalForm/WeaklyAcyclic ──► NormalForm/Experiments
  NormalForm/Potential/BestResponse ──► NormalForm/Potential/BestResponsePlay
  NormalForm/{Constrained, Potential/Approximate} ──► NormalForm/Potential/MovingCosts
  MathlibExtras/{Entropy, RelativeEntropy} ──► MathlibExtras/Gibbs ──► MathlibExtras/GibbsLaw
  MathlibExtras/{GibbsLaw, MixingChain} + NormalForm/Potential/Basic ──► NormalForm/Potential/LogitPlay
  MathlibExtras/{SlowChain, StationaryLaw} + NormalForm/Potential/LogitPlay ──► NormalForm/Potential/LogitTime
  NormalForm/Improvement ──► NormalForm/Satisfaction
  NormalForm/TwoPlayer ──► NormalForm/ZeroSum/MeasureExtension ──► NormalForm/ZeroSum/Timeliness
  NormalForm/{Dominance, Existence, MixedStrategy, ZeroSum/Minimax} ──► NormalForm/Rationalizable
  NormalForm/{Rationalizable, Supermodular} ──► NormalForm/SupermodularRationalizable
  NormalForm/{Correlated, SupermodularRationalizable} ──► NormalForm/CorrelatedRationalizable
  MathlibExtras/VariationalInequality + MeanField/Flow ──► MeanField/Variational
  MathlibExtras/MonotoneVI + MeanField/Variational ──► MeanField/Monotone
  MathlibExtras/Mixture + MeanField/Monotone ──► MeanField/Potential
  Population/Defs + MeanField/Monotone ──► MeanField/Population
  {MathlibExtras/EmpiricalLaw, NormalForm/ApproximateNash} + MeanField/Flow ──► MeanField/FinitePopulation
  MathlibExtras/FrankWolfe + MeanField/{Potential, FinitePopulation} ──► MeanField/BestReplyAveraging
  Information/Auctions/Defs ──► Information/Auctions/Rivals
  MathlibExtras/{ProductMeasure, SmallIncrements} + Information/Auctions/Rivals ──► Information/Auctions/RevenueEquivalence
  MathlibExtras/ProductMeasure + Information/Auctions/Rivals ──► Information/Auctions/Winning
  Information/Auctions/{RevenueEquivalence, Winning} ──► Information/Auctions/Symmetric
  MathlibExtras/SmallIncrements + Information/Auctions/Symmetric ──► Information/Auctions/RiskAversion
  MathlibExtras/SmallIncrements + Information/Auctions/{RevenueEquivalence, Winning} ──► Information/Auctions/Reserve
  Information/Auctions/{RevenueEquivalence, Reserve} ──► Information/Auctions/EntryFee
  MathlibExtras/SmallIncrements ──► Information/Trade/Defs
  MathlibExtras/ProductMeasure + Information/Trade/Defs ──► Information/Trade/Efficient ──► Information/Trade/TwoTraders
  MathlibExtras/ProductMeasure + Information/{Auctions/Winning, Trade/Efficient} ──► Information/Trade/Partnership
  MathlibExtras/{ProductMeasure, SmallIncrements} + Information/Trade/Efficient ──► Information/Trade/Possible
  MathlibExtras/ProductMeasure + Information/Trade/{Possible, TwoTraders} ──► Information/Trade/SecondBest
  Information/Trade/SecondBest ──► Information/Trade/BestTrade
  MathlibExtras/SmallIncrements + Information/Trade/BestTrade ──► Information/Trade/AdverseSelection
  MathlibExtras/SmallIncrements ──► Information/Trade/FixedPrice
  Information/Trade/RepeatedOffers         (only uses Mathlib) ──► Information/Trade/CoaseBounds ──► Information/Trade/CoaseConjecture
  Information/Search/ReservationValue      (only uses Mathlib) ──► Information/Search/{Market, StoppingRule}
  Information/Search/{ReservationValue, SeveralPrices} ──► Information/Search/SampleSize
  MathlibExtras/Atomless ──► Information/Search/{Advertising, SeveralPrices}
  NormalForm/ContinuousGames ──► Information/Search/SalesProfit
  Information/Search/{SalesProfit, SeveralPrices} ──► Information/Search/Sales ──► Information/Search/PrivateCosts
  MathlibExtras/Atomless ──► Information/Search/PrivateCosts
  Information/Search/Bargaining            (only uses Mathlib)
  MathlibExtras/StdSimplex + NormalForm/MixedStrategy ──► Information/Bayesian/Defs
  MathlibExtras/ProductLaw + NormalForm/Existence + Information/Bayesian/Defs ──► Information/Bayesian/Existence
  MathlibExtras/EmpiricalLaw + NormalForm/Correlated + Information/Bayesian/Defs ──► Information/Bayesian/Correlated
  MathlibExtras/ProductLaw + NormalForm/Correlated + Information/Bayesian/Defs ──► Information/Bayesian/Mediation
  NormalForm/TwoPlayer + Information/Bayesian/Defs ──► Information/Bayesian/OneSided
  NormalForm/Implementation ──► Information/Bayesian/Implementation
  NormalForm/Basic ──► Information/Bayesian/Jury ──► Information/Bayesian/{JuryThreshold, JuryUnanimity}
  NormalForm/Constrained ──► Information/Teams/Defs
  MathlibExtras/{Mixture, RelativeEntropy} + NormalForm/TwoPlayer + Information/Experiments/Defs ──► Information/Statistics/Redundancy
  MathlibExtras/Mixture ──► Information/Statistics/Investment
  Information/Statistics/{Investment, Redundancy} ──► Information/Statistics/HorseRace
  NormalForm/TwoPlayer + Information/Statistics/Investment ──► Information/Statistics/InvestmentContest
  NormalForm/ZeroSum/Minimax + Information/Experiments/Defs ──► Information/Statistics/HypothesisTest
  MathlibExtras/KyFan + Information/Statistics/HypothesisTest ──► Information/Statistics/Inspection
  Information/Statistics/MinimaxRules ──► Information/Statistics/ProportionEstimate
  MathlibExtras/StdSimplex + Information/Knowledge/CommonKnowledge ──► Information/Knowledge/Agreement
  MathlibExtras/StdSimplex + Information/Knowledge/CommonKnowledge ──► Information/Knowledge/BeliefSpace
  Information/Knowledge/BeliefSpace ──► Information/Knowledge/Consistency
  MathlibExtras/LinearProgramming + Information/Knowledge/Consistency ──► Information/Knowledge/Betting
  Information/Knowledge/Consistency ──► Information/Knowledge/IteratedExpectations
  NormalForm/MixedStrategy + Information/Knowledge/Consistency ──► Information/Knowledge/EquilibriumConditions
  MathlibExtras/StdSimplex ──► Information/Knowledge/InformationErrors
  Information/Knowledge/{CommonKnowledge, InformationErrors} ──► Information/Knowledge/CommonActions
  Information/Knowledge/{Agreement, CommonActions} + NormalForm/Existence ──► Information/Knowledge/CommonPBelief
  Information/Bayesian/Existence + Information/Knowledge/Consistency ──► Information/Bayesian/Subjective
  MathlibExtras/FirstOrder + Information/Teams/Defs ──► Information/Teams/Radner
  MathlibExtras/StdSimplex ──► Information/Experiments/Defs ──► Information/Experiments/{Blackwell, Posterior}
  MathlibExtras/StdSimplex + Information/Experiments/Blackwell ──► Information/Experiments/BlackwellConverse
  MathlibExtras/{ConcaveEnvelope, SmallSupport} + Information/Experiments/Posterior ──► Information/Communication/Persuasion
  Information/Experiments/Blackwell + Information/Communication/Persuasion ──► Information/Communication/CheapTalk
  Information/Bayesian/Mediation + Information/Communication/CheapTalk ──► Information/Communication/Mediator
  Information/Experiments/Posterior ──► Information/Communication/Signalling ──► Information/Communication/MarketSignalling
  Information/Communication/MarketSignalling ──► Information/Communication/Screening
  Information/Communication/RoundProtocol ──► Information/Communication/ByzantineAgreement
  Information/Communication/ByzantineAgreement ──► Information/Communication/{MessageRelay, RoundBound}
  Information/Communication/SecretSharing ──► Information/Communication/PrivateComputation
  Information/Communication/PrivacyLimit   (only uses Mathlib)
  Information/Communication/OpenRule ──► Information/Communication/ClosedRule
  NormalForm/MixedStrategy + ExtensiveForm/Basic ──► ExtensiveForm/NormalForm
  ExtensiveForm/NormalForm ──► ExtensiveForm/Behavioral ──► ExtensiveForm/Kuhn
  NormalForm/MixedStrategy ──► NormalForm/MoreStrategies
  ExtensiveForm/NormalForm + NormalForm/MoreStrategies ──► ExtensiveForm/AddedInformation
  ExtensiveForm/Basic ──► ExtensiveForm/PerfectRecall ──► ExtensiveForm/Kuhn
  ExtensiveForm/{NormalForm, PerfectRecall} ──► ExtensiveForm/Subgame
  ExtensiveForm/Subgame ──► ExtensiveForm/{BackwardInduction, Simultaneous}
  ExtensiveForm/{Behavioral, Subgame} ──► ExtensiveForm/Visits
  ExtensiveForm/{Kuhn, Visits} ──► ExtensiveForm/Sequential
  ExtensiveForm/Sequential + NormalForm/Perfect ──► ExtensiveForm/AgentForm
  ExtensiveForm/{AgentForm, BackwardInduction} ──► ExtensiveForm/SequentialSubgame ──► ExtensiveForm/SubgameBeliefs
  ExtensiveForm/Sequential ──► ExtensiveForm/PlanChanges
  NormalForm/Proper + ExtensiveForm/{AgentForm, PlanChanges} ──► ExtensiveForm/QuasiPerfect
  NormalForm/ZeroSum/SaddlePoint + ExtensiveForm/BackwardInduction ──► ExtensiveForm/ZeroSum/SaddlePoint
  ExtensiveForm/BoardGame/Defs ──► ExtensiveForm/BoardGame/Zermelo
  Dynamic/FeedbackNash + ExtensiveForm/Simultaneous ──► ExtensiveForm/FeedbackNash
  NormalForm/Implementation ──► ExtensiveForm/Implementation ──► ExtensiveForm/VetoVoting
  NormalForm/VetoPower + ExtensiveForm/VetoVoting ──► ExtensiveForm/VetoCore
  MathlibExtras/DiscountedStream + MathlibExtras/TrajectoryMeasure ──► MathlibExtras/DiscountedTrajectory
  MathlibExtras/DiscountedStream + NormalForm/Basic ──► Repeated/Discounted/Defs ──► OneShot ──► NashReversion
  Repeated/Discounted/OneShot ──► Automaton ──► SelfGeneration ──► PenalCodes
  Repeated/Discounted/Automaton ──► ChangingStakes
  MathlibExtras/{DiscountedStream, EmpiricalLaw} ──► MathlibExtras/SimplexTracking
  MathlibExtras/{SimplexTracking, ProductLaw} + Repeated/Discounted/PenalCodes
      ──► Repeated/Discounted/Convexification ──► PureMinmax ──► PureFolk
  MathlibExtras/CoordinateSeparation + Repeated/Discounted/PureFolk ──► NonEquivalentUtilities
  Repeated/Discounted/{NashReversion, PureFolk} ──► Repeated/Discounted/Renegotiation
  Repeated/Discounted/Renegotiation ──► Repeated/Discounted/StrongRenegotiation
  Repeated/Discounted/{OneShot, PureMinmax} ──► Repeated/Finite/Defs
  MathlibExtras/AverageTracking + Repeated/Finite/Defs ──► Repeated/Finite/FolkTheorem
  Repeated/Finite/Defs ──► Repeated/Finite/SubgamePerfect
  Repeated/Finite/{FolkTheorem, SubgamePerfect} ──► Repeated/Finite/CredibleFolk
  Repeated/Finite/SubgamePerfect ──► Repeated/Finite/PenalCodes
  Repeated/Discounted/SelfGeneration + Repeated/Finite/SubgamePerfect ──► Repeated/Finite/Renegotiation
  Repeated/Finite/{FolkTheorem, Renegotiation} ──► Repeated/Finite/RenegotiationLimit
  Repeated/Discounted/OneShot + Repeated/Finite/SubgamePerfect ──► Repeated/Finite/AlmostPerfect
      ──► Repeated/Finite/LongHorizon
  Repeated/Finite/{CredibleFolk, FolkTheorem, PenalCodes} + Repeated/Discounted/NonEquivalentUtilities ──► Repeated/Finite/MinmaxFolk
  Information/Bayesian/Defs + Repeated/Finite/Defs ──► Repeated/Finite/TriggerTypes
  MathlibExtras/DiscountedStream ──► MathlibExtras/AbelAverage
  MathlibExtras/AbelAverage + Repeated/Finite/Defs ──► Repeated/LongRun/Defs
  Repeated/{LongRun/Defs, Finite/FolkTheorem, Discounted/MixedBlock} ──► Repeated/LongRun/{ExactEquilibrium, FolkTheorem}
  MathlibExtras/{DiscountedExpectation, DiscountedTrajectory, ProductLaw} + NormalForm/MixedStrategy
      + Repeated/Discounted/OneShot ──► Behavioral ──► BehavioralGeneration
  NormalForm/ZeroSum/Minimax + Repeated/Discounted/PureMinmax ──► MixedMinmax
  Repeated/Discounted/{BehavioralGeneration, MixedMinmax} ──► MixedIncentives ──► MixedBlock
  Repeated/Discounted/{MixedBlock, NonEquivalentUtilities} ──► MixedFolk
  Information/Experiments/Defs + Repeated/Discounted/BehavioralGeneration
      ──► Repeated/PublicMonitoring/Defs ──► Strategies ──► Deviation ──► SelfGeneration
  MathlibExtras/DiscountedOptimum + Repeated/PublicMonitoring/Deviation ──► BestReply
  Repeated/PublicMonitoring/SelfGeneration ──► Perfect, Discount, Compact
  Repeated/PublicMonitoring/Compact ──► Iteration, BlackwellOrder, HalfSpace
  MathlibExtras/ConvexApproximation + Repeated/PublicMonitoring/{HalfSpace, Discount} ──► Limit
  MathlibExtras/{ProductLaw, SignalInterpolation} + Repeated/PublicMonitoring/HalfSpace ──► Rank
  Repeated/PublicMonitoring/{Limit, Rank} ──► Repeated/PublicMonitoring/FolkTheorem
  Information/Experiments/Defs + Repeated/Discounted/BehavioralGeneration
      ──► Repeated/PrivateMonitoring/Strategies ──► Automaton ──► BeliefFree
  Repeated/PrivateMonitoring/Strategies ──► Repeated/PrivateMonitoring/Decomposition
  Repeated/PrivateMonitoring/{BeliefFree, Decomposition} ──► SelfGeneration ──► Factorization
  Information/Experiments/{Blackwell, Posterior} + Repeated/PrivateMonitoring/Factorization
      ──► Repeated/PrivateMonitoring/BlackwellOrder
  NormalForm/ZeroSum/MixedStrategy ──► Repeated/Stochastic/Defs ──► Repeated/Stochastic/{Shapley, Discounted}
  NormalForm/ZeroSum/Minimax ──► Repeated/Stochastic/Shapley ──► Repeated/Stochastic/Optimality
  MathlibExtras/StdSimplexPMF ──► MathlibExtras/{TrajectoryMeasure, Hoeffding}
  MathlibExtras/TrajectoryMeasure ──► Repeated/Stochastic/Discounted ──► Repeated/Stochastic/Optimality
  NormalForm/ZeroSum/Minimax ──► NormalForm/ZeroSum/MatrixValue ──► Repeated/Stochastic/Determinant
  NormalForm/ZeroSum/MatrixValue ──► NormalForm/ZeroSum/CompletelyMixed
  MathlibExtras/LinearProgramming + NormalForm/ZeroSum/CompletelyMixed ──► NormalForm/ZeroSum/OptimalDimension
  NormalForm/ZeroSum/MixedStrategy ──► NormalForm/ZeroSum/SemiInfinite ──► NormalForm/ZeroSum/CommonPoint
  MathlibExtras/AnalyticIntegral + NormalForm/ContinuousGames + NormalForm/ZeroSum/MeasureExtension ──► NormalForm/ZeroSum/AnalyticCost
  NormalForm/ZeroSum/Minimax ──► NormalForm/ZeroSum/FewActions
  MathlibExtras/{ConcaveEnvelope, ConnectedHull} + NormalForm/ZeroSum/{FewActions, MeasureExtension} ──► NormalForm/ZeroSum/Separable
  MathlibExtras/PolynomialBranch + Repeated/Stochastic/{Determinant, Shapley} ──► Repeated/Stochastic/Asymptotic
  MathlibExtras/TrajectoryMeasure ──► Repeated/Stochastic/AdaptiveRate
  Repeated/Stochastic/{Asymptotic, AdaptiveRate, Discounted} ──► Repeated/Stochastic/Undiscounted
  MathlibExtras/StdSimplex ──► MathlibExtras/DiscountedSum
  MathlibExtras/{DiscountedSum, TrajectoryMeasure} ──► MathlibExtras/DiscountedChain
  NormalForm/MixedStrategy ──► Repeated/Stochastic/NPlayer/Defs
  MathlibExtras/DiscountedSum + Repeated/Stochastic/NPlayer/Defs ──► Repeated/Stochastic/NPlayer/Value
  MathlibExtras/TrajectoryMeasure + Repeated/Stochastic/NPlayer/Value ──► Repeated/Stochastic/NPlayer/Paths
  MathlibExtras/{DiscountedSum, TrajectoryMeasure} ──► MathlibExtras/DiscountedTrajectory
  MathlibExtras/EmpiricalLaw ──► MathlibExtras/ProductLaw
  MathlibExtras/{MetricProjection, NegEntropy} ──► MathlibExtras/SimplexProjection
  {MathlibExtras/DiscountedTrajectory, NormalForm/ApproximateNash} + Repeated/Stochastic/NPlayer/Paths
      ──► Repeated/Stochastic/NPlayer/BestResponse
  NormalForm/Potential/Mixed + Repeated/Stochastic/NPlayer/BestResponse ──► Repeated/Stochastic/NPlayer/MarkovPotential
  MathlibExtras/{Mixture, ProductLaw} + Repeated/Stochastic/NPlayer/MarkovPotential
      ──► Repeated/Stochastic/NPlayer/PolicyGradient ──► Repeated/Stochastic/NPlayer/Smoothness
  MathlibExtras/SimplexProduct + Repeated/Stochastic/NPlayer/Smoothness ──► Repeated/Stochastic/NPlayer/Existence
  MathlibExtras/SimplexProjection + Repeated/Stochastic/NPlayer/Smoothness ──► Repeated/Stochastic/NPlayer/GradientPlay
  MathlibExtras/{DiscountedExpectation, DiscountedSum} ──► DiscountedComparison ──► MarkovLimit
  MathlibExtras/DiscountedComparison + Repeated/Stochastic/NPlayer/Value ──► Repeated/StochasticFolk/Plan
  Repeated/StochasticFolk/Plan + Repeated/Discounted/PureMinmax ──► Pure ──► Minmax
  Repeated/StochasticFolk/{Pure, Verification} ──► SelfGeneration
  Repeated/StochasticFolk/{Minmax, Verification, Renewal} ──► Punishment ──► Patience ──► Implementation
  MathlibExtras/MarkovLimit + Repeated/StochasticFolk/Patience ──► SecurityLimit
  Repeated/StochasticFolk/{SecurityLimit, Implementation} ──► Limits ──► FolkTheorem ──► Communication
  MathlibExtras/Hoeffding ──► Repeated/NoRegret/Hedge
  NormalForm/MixedStrategy ──► NormalForm/ApproximateNash ──► NormalForm/{Correlated, BestResponseEquivalence}
  NormalForm/{ApproximateNash, Potential/Basic} ──► NormalForm/Potential/Approximate
  NormalForm/Correlated ──► NormalForm/Smoothness
  NormalForm/Correlated + Decomposition/Harmonic ──► Decomposition/HarmonicCE
  Decomposition/{Bimatrix,HarmonicCE} ──► Decomposition/BimatrixCE ──► Decomposition/GenericRank
  Decomposition/{Bimatrix,Dimensions} ──► Decomposition/ZeroSum
  NormalForm/Pareto + Decomposition/Hodge ──► Decomposition/Efficiency
  MathlibExtras/Projection + NormalForm/ApproximateNash + Decomposition/Operators ──► Decomposition/NearPotential
  NormalForm/Correlated ──► Repeated/NoRegret/CoarseCorrelated
  NormalForm/MixedStrategy ──► Repeated/NoRegret/Defs ──► Repeated/NoRegret/{Hedge, CoarseCorrelated, ZeroSum}
  NormalForm/ZeroSum/Minimax ──► Repeated/NoRegret/ZeroSum
  MathlibExtras/TrajectoryMeasure ──► MathlibExtras/{OrthantDrift, FrozenChain}
  MathlibExtras/{FrozenChain, LazyChain, ProductLaw} ──► MathlibExtras/LazyProduct
  MathlibExtras/{OrthantDrift, StationaryLaw} + NormalForm/MixedStrategy ──► Repeated/NoRegret/RegretMatching
  NormalForm/Correlated + Repeated/NoRegret/{Defs, RegretMatching} ──► Repeated/NoRegret/CorrelatedPlay
  MathlibExtras/LazyProduct + Repeated/NoRegret/CorrelatedPlay ──► Repeated/NoRegret/Inertia
  NormalForm/CorrelatedRationalizable + Repeated/NoRegret/Inertia ──► Repeated/NoRegret/RationalizablePlay
  NormalForm/MixedStrategy + MathlibExtras/TrajectoryMeasure ──► Repeated/Approachability/Defs
  NormalForm/ZeroSum/Minimax + Repeated/Approachability/Defs ──► Repeated/Approachability/Response
  MathlibExtras/MetricProjection + Repeated/Approachability/Response ──► Repeated/Approachability/Steering ──► Basic ──► BSet
  MathlibExtras/ConcaveEnvelope + NormalForm/ZeroSum/Minimax + Repeated/Approachability/Defs ──► Repeated/IncompleteInformation/Defs
  Repeated/Approachability/Defs ──► Repeated/IncompleteInformation/Lottery
  MathlibExtras/DiscountedTrajectory + Repeated/Approachability/Defs ──► Repeated/IncompleteInformation/Reputation
  MathlibExtras/RelativeEntropy + Repeated/IncompleteInformation/Reputation ──► Repeated/IncompleteInformation/NoisyReputation
  Repeated/Approachability/Steering + Repeated/IncompleteInformation/Defs ──► Repeated/IncompleteInformation/Uninformed
  Repeated/IncompleteInformation/{Defs, Lottery} ──► Repeated/IncompleteInformation/Informed
  Repeated/IncompleteInformation/{Informed, Uninformed} ──► Repeated/IncompleteInformation/Value
  MathlibExtras/VariationalInequality + Repeated/NoRegret/DualAveraging ──► Repeated/Learning/Convergence
  NormalForm/VariationalStability + Repeated/Learning/Convergence ──► Repeated/Learning/Decentralized ──► Repeated/Learning/Potential
  NormalForm/ApproximateNash + Repeated/NoRegret/Defs ──► Repeated/Learning/FictitiousPlay/Basic
  FictitiousPlay/Basic ──► {FictitiousPlay/Cesaro, FictitiousPlay/LimitPoints} + FictitiousPlayTwoPlayer/Switching
  NormalForm/BestResponseEquivalence + FictitiousPlay/Basic ──► FictitiousPlay/Equivalence
  NormalForm/Potential/Mixed + FictitiousPlay/Equivalence ──► FictitiousPlay/Potential
  NormalForm/BestResponseEquivalence ──► FictitiousPlayTwoPlayer/Classification
  FictitiousPlayTwoPlayer/Interior ──► FictitiousPlayTwoPlayer/Gaps
  {FictitiousPlay/Potential, FictitiousPlayZeroSum} + FictitiousPlayTwoPlayer/Classification ──► FictitiousPlayTwoPlayer/Miyasawa
  NormalForm/{ReplicatorPaths, ZeroSum/MatrixValue} + Repeated/Learning/{FictitiousPlay/LimitPoints, ZeroSumPlay}
      ──► Repeated/Learning/FictitiousPlayZeroSum
  NormalForm/SupermodularRationalizable + Repeated/Learning/FictitiousPlay/LimitPoints
      ──► Repeated/Learning/FictitiousPlayRationalizable
  Repeated/Learning/FictitiousPlayTwoPlayer/Switching ──► Repeated/Learning/SharingGame
  MathlibExtras/Mixture + NormalForm/MixedStrategy ──► Repeated/Learning/ReinforcementSettling ──► Repeated/Learning/Reinforcement
  MathlibExtras/{GlobalSolution, Tilt} + NormalForm/MixedStrategy ──► NormalForm/Replicator
  NormalForm/Replicator + Repeated/Learning/Reinforcement ──► Repeated/Learning/SmallSteps
  MathlibExtras/RelativeEntropy ──► MathlibExtras/GrowthRate
  MathlibExtras/GrowthRate + NormalForm/Replicator ──► NormalForm/ReplicatorPaths
  NormalForm/{CorrelatedRationalizable, ReplicatorPaths} ──► NormalForm/ReplicatorRationalizable
  MathlibExtras/TimeMean + NormalForm/{Correlated, ReplicatorPaths} ──► NormalForm/ReplicatorAverages
  MathlibExtras/MirrorMap ──► Repeated/NoRegret/DualAveraging ──► Repeated/NoRegret/EntropicHedge
  MathlibExtras/MirrorMap ──► MathlibExtras/NegEntropy ──► Repeated/NoRegret/EntropicHedge
  NormalForm/Smoothness + NormalForm/Potential/{Congestion, Concave} ──► NormalForm/Potential/AffineCongestion
  NormalForm/Pareto ──► NormalForm/StrongEquilibrium
  NormalForm/StrongEquilibrium + NormalForm/Potential/Congestion ──► NormalForm/Potential/StrongCongestion
  NormalForm/Smoothness + Repeated/NoRegret/CoarseCorrelated ──► Repeated/NoRegret/PriceOfAnarchy
  NormalForm/ZeroSum/SaddlePoint ──► Dynamic/Guarantees
  NormalForm/TwoPlayer ──► Dynamic/SequentialInspection
  Dynamic/SequentialInspection + NormalForm/Stackelberg ──► Dynamic/AnnouncedInspection
  MathlibExtras/InjectiveChoice + Dynamic/InfiniteGame ──► Dynamic/UndeterminedGame
  Dynamic/Defs ──► Dynamic/Observation ──► Dynamic/{Guarantees, FeedbackNash}
  Dynamic/Guarantees ──► Dynamic/{Minimax, Reachability}
  Dynamic/{FeedbackNash, Minimax} ──► Dynamic/Existence
  NormalForm/ZeroSum/Quadratic ──► NormalForm/ZeroSum/StateQuadratic
  NormalForm/ZeroSum/StateQuadratic + Dynamic/Defs ──► Dynamic/LQ/ZeroSum/Defs
  MathlibExtras/SchurComplement + Dynamic/Minimax + Dynamic/LQ/ZeroSum/Defs
      ──► Dynamic/LQ/ZeroSum/Riccati ──► Dynamic/LQ/ZeroSum/Verification
      ──► Dynamic/LQ/ZeroSum/Existence
  NormalForm/TwoPlayer + Dynamic/Defs ──► Dynamic/LQ/Nash/Defs
  MathlibExtras/QuadraticOptimization + Dynamic/FeedbackNash + Dynamic/LQ/Nash/Defs
      ──► Dynamic/LQ/Nash/CoupledRiccati ──► Dynamic/LQ/Nash/Verification ──► Dynamic/LQ/Nash/Existence
  Dynamic/Invariance ──► Dynamic/{InvariantCover, Reachability}
  Coalitional/Defs ──► Coalitional/Core ──► Coalitional/Domination
  MathlibExtras/FinsetInversion + Coalitional/Defs ──► Coalitional/Dividend ──► Coalitional/HartMasColell
  Coalitional/HartMasColell ──► Coalitional/ShapleyValue ──► Coalitional/ShapleyAxioms
  NormalForm/Potential/{Constructions, Exact} ──► NormalForm/Potential/Interaction
  NormalForm/Potential/Interaction + Coalitional/ShapleyValue ──► Coalitional/PotentialGames
  Coalitional/ShapleyAxioms ──► Coalitional/MarginalVector
  Coalitional/{Core, MarginalVector} ──► Coalitional/VotingGame
  Coalitional/ShapleyAxioms ──► Coalitional/ShapleyMarginal ──► Coalitional/ShapleyConsistency
  Coalitional/{Domination, MarginalVector} ──► Coalitional/Convex
  NormalForm/ZeroSum/Minimax + Coalitional/Core ──► Coalitional/Balanced
  MathlibExtras/SortedValues + Coalitional/MarginalVector ──► Coalitional/Nucleolus
  MathlibExtras/LinearProgramming + Coalitional/{Balanced, Nucleolus} ──► Coalitional/Kohlberg ──► Coalitional/Bankruptcy
  Coalitional/{Kohlberg, LeastCore, VotingGame} ──► Coalitional/WeightedMajority
  Coalitional/WeightedMajority ──► Coalitional/Nakamura ──► Coalitional/SpatialVoting ──► Coalitional/VotingChaos
  Coalitional/Nakamura ──► Coalitional/Agenda ──► Coalitional/AgendaVoting ──► Coalitional/Amendments
  Coalitional/{Amendments, WeightedMajority} + NormalForm/SinglePeaked ──► Coalitional/IssueByIssue
  Coalitional/{Domination, WeightedMajority} ──► Coalitional/StableSet
  Coalitional/VotingGame ──► Coalitional/Influence ──► Coalitional/InfluenceBound
  MathlibExtras/CubeVariance + Coalitional/InfluenceBound ──► Coalitional/InfluenceLogBound
  Coalitional/Influence ──► Coalitional/Tribes ──► Coalitional/Committees
  Coalitional/CoinFlipping                 (only uses Mathlib)
  Coalitional/CoinFlipping ──► Coalitional/{EqualityGame, HardToRig}
  Coalitional/BatonGame                    (only uses Mathlib)
  Coalitional/Convex ──► Coalitional/Dual ──► Coalitional/CostSharing ──► Coalitional/Sequencing
  MathlibExtras/StdSimplex + Coalitional/Convex ──► Coalitional/WeberSet
  Coalitional/VotingGame ──► Coalitional/MultilinearExtension ──► Coalitional/WeightedShapley
  Coalitional/MultilinearExtension ──► Coalitional/SmallPlayers
  Coalitional/{WeberSet, WeightedShapley} ──► Coalitional/ProbabilisticValue
  Coalitional/WeberSet ──► Coalitional/OwenValue
  Coalitional/{CoalitionStructure, ShapleyConsistency} ──► Coalitional/MyersonValue
  Coalitional/Convex ──► Coalitional/CoalitionStructure
  Coalitional/{CoalitionStructure, NTU} ──► Coalitional/Teams
  Coalitional/CoalitionStructure ──► Coalitional/{FixedPayoffs, SingleMoves}
  MathlibExtras/SumRule + Coalitional/PublicGoods ──► Coalitional/LindahlPrices
  Coalitional/{CoalitionStructure, Nucleolus} ──► Coalitional/BargainingSet ──► Coalitional/ThreePlayers ──► Coalitional/Kernel
  Coalitional/Kohlberg ──► Coalitional/ReducedGame ──► Coalitional/CoreAxioms
  Coalitional/{CoreAxioms, Kernel, ShapleyConsistency} ──► Coalitional/PrekernelConsistency
  Coalitional/Convex ──► Coalitional/TotallyBalanced
  Coalitional/{Balanced, TotallyBalanced} ──► Coalitional/Market ──► Coalitional/DirectMarket
  MathlibExtras/LinearProgramming + Coalitional/TotallyBalanced ──► Coalitional/Assignment ──► Coalitional/AssignmentPrices ──► Coalitional/AssignmentEntrants
  MathlibExtras/MaxFlow + Coalitional/TotallyBalanced ──► Coalitional/Flow
  MathlibExtras/KakutaniFan ──► MathlibExtras/KKMS
  MathlibExtras/KKMS + Coalitional/Balanced ──► Coalitional/NTU
  Coalitional/{NTU, WeightedShapley} ──► Coalitional/Egalitarian
  Coalitional/{NTU, ShapleyConsistency} ──► Coalitional/ConsistentValue ──► Coalitional/AverageConsistency
  Coalitional/{Egalitarian, ShapleyConsistency, Bargaining/Nash} ──► Coalitional/ShapleyNTU
  Coalitional/{ShapleyNTU, Bargaining/Proportional} ──► Coalitional/ShapleyNTUAxioms
  Coalitional/NTU ──► Coalitional/NTUStructures ──► Coalitional/TaxGame
  Coalitional/{Market, NTU} ──► Coalitional/ExchangeEconomy ──► Coalitional/MarketPrices ──► Coalitional/EqualTreatment
  MathlibExtras/{OrthantSeparation, ShapleyFolkman} + Coalitional/MarketPrices ──► Coalitional/PriceGap
  MathlibExtras/Atomless ──► MathlibExtras/DivisibleMeasure
  MathlibExtras/{DivisibleMeasure, OrthantSeparation} + Coalitional/PriceGap ──► Coalitional/ContinuumEconomy
  Coalitional/{Balanced, CoalitionStructure, TotallyBalanced} ──► Coalitional/BalancedCover
  Coalitional/{BalancedCover, Domination} ──► Coalitional/CoverDomination
  Coalitional/{Balanced, Convex, TotallyBalanced} ──► Coalitional/Seeing ──► Examples/Coalitional/SixPartners
  MathlibExtras/Brouwer ──► Coalitional/IssueCommittees
  Coalitional/{IssueCommittees, Ministries} ──► Examples/Coalitional/ThreeMinistries
  MathlibExtras/{ConcaveEnvelope, FiniteMixture, KakutaniFan} + Coalitional/Nakamura ──► Coalitional/RandomProposer
  Coalitional/{RandomProposer, VotingGame} ──► Coalitional/PatientProposers ──► Examples/Coalitional/SilentMember
  Coalitional/IncomeTax + MathlibExtras/FiniteMixture ──► Examples/Coalitional/ThreeHouseholds
  MathlibExtras/KakutaniFan ──► Coalitional/SatiatedMarket ──► Examples/Coalitional/EnoughBread
  MathlibExtras/{DivisibleMeasure, OrthantSeparation} + Coalitional/ContinuumEconomy ──► Coalitional/MixedMarket
  Coalitional/MixedMarket ──► Examples/Coalitional/OneCompany
  Coalitional/Nucleolus ──► Coalitional/LeastCore
  Coalitional/{BalancedCover, LeastCore} ──► Coalitional/WeakEpsilonCore
  MathlibExtras/OrthantSeparation + Coalitional/WeakEpsilonCore ──► Coalitional/Technology ──► Coalitional/LargeMarket
  MathlibExtras/Supergradient + Coalitional/DirectMarket ──► Coalitional/MarketCopies
  MathlibExtras/Supergradient + Coalitional/LargeMarket ──► Coalitional/StrongEpsilonCore
  Coalitional/Core ──► Coalitional/SpanningTree
  Coalitional/Bargaining/Defs ──► Coalitional/Bargaining/{KalaiSmorodinsky, Nash}
  Coalitional/Bargaining/KalaiSmorodinsky ──► Coalitional/Bargaining/Proportional
  Coalitional/Bargaining/Nash ──► Coalitional/Bargaining/Weights
  Coalitional/Bargaining/{KalaiSmorodinsky, Nash} ──► Coalitional/Bargaining/RiskAversion
  Coalitional/Bargaining/Proportional ──► Coalitional/Bargaining/NewPlayers
  Coalitional/Bargaining/{Nash, NewPlayers} ──► Coalitional/Bargaining/Guarantees
  Coalitional/Bargaining/NewPlayers ──► Coalitional/Bargaining/RelativeGuarantees
  Coalitional/Bargaining/{Nash, NewPlayers} ──► Coalitional/Bargaining/DisagreementPoint
  Coalitional/Bargaining/{RiskAversion, NewPlayers} ──► Coalitional/Bargaining/RiskSensitivity
  Coalitional/Bargaining/Defs ──► Coalitional/Bargaining/Welfare
  Coalitional/Bargaining/{Nash, Welfare} ──► Coalitional/Bargaining/WeightedNash
  Coalitional/Bargaining/{KalaiSmorodinsky, WeightedNash} ──► Coalitional/Bargaining/Multiplication
  Coalitional/Bargaining/Multiplication ──► Coalitional/Bargaining/{OrdinalInvariance, RandomDictator}
  Coalitional/Bargaining/OrdinalSolution   (only uses Mathlib)
  Coalitional/Bargaining/{KalaiSmorodinsky, Nash} ──► Coalitional/Bargaining/Consistency
  MathlibExtras/{EmpiricalLaw, StdSimplex} ──► Population/Defs ──► Population/{Stability, Replicator}
  NormalForm/MixedStrategy + Population/Defs ──► Population/NormalForm
  MathlibExtras/SimplexProduct + Population/Defs ──► Population/Equilibrium
  MathlibExtras/{Brouwer, Gibbs} + Population/Defs ──► Population/Logit
  MathlibExtras/{GlobalSolution, Tilt} + Population/Replicator ──► Population/Existence
  MathlibExtras/MonotoneVI + Population/Stability ──► Population/Contractive
  MathlibExtras/GrowthRate ──► Population/Replicator ──► Population/Dominance
  Population/{Contractive, Existence, Replicator, Stability} ──► Population/Convergence
  Population/{Convergence, Existence} ──► Population/MixedTypes
  Population/Convergence ──► Population/ScaledColumns
  Population/Existence ──► Population/TimeAverage ──► Population/Permanence
  Population/Replicator ──► Population/Revision
  MathlibExtras/{EmpiricalLaw, GlobalSolution} ──► MathlibExtras/SimplexFlow
  MathlibExtras/{SimplexFlow, SimplexTopology} ──► MathlibExtras/SimplexFlowStart
  MathlibExtras/SimplexFlow + Population/Revision ──► Population/RevisionExistence
  Population/Revision ──► Population/LongRun
  MathlibExtras/GrowthTransform + Population/Revision ──► Population/Rounds
  Population/{Equilibrium, LongRun, Stability} ──► Population/Potential
  Population/{LongRun, Potential} ──► Population/ContractiveLearning
  Population/Potential ──► Population/Tolls ──► Population/PriceOfAnarchy
  MathlibExtras/SimplexProjection + Population/{BestResponseRate, ClassRevision}
      ──► Population/TargetProjection
  MathlibExtras/SimplexProduct + Population/Potential ──► Population/Classes
  MathlibExtras/{Dissipation, GlobalSolution, GrowthRate, Tilt} + Population/Classes ──► Population/ClassReplicator
  MathlibExtras/{Dissipation, SimplexFlow, SimplexFlowStart} + Population/ClassReplicator
      ──► Population/ClassRevision
  MathlibExtras/SimplexFlow + Population/ClassReplicator ──► Population/Gain
  MathlibExtras/Dissipation + Population/{ClassRevision, Gain} ──► Population/BestResponse
  MathlibExtras/Dissipation + Population/BestResponse ──► Population/FictitiousPlay
  MathlibExtras/Dissipation + Population/FictitiousPlay ──► Population/BestResponseRate
  MathlibExtras/Dissipation + Population/BestResponseRate ──► Population/AlmostBestResponse
  MathlibExtras/{GibbsLaw, Tilt, TimeMean} + Population/AlmostBestResponse ──► Population/ReplicatorAverage
  Population/AlmostBestResponse ──► Population/RoundPlay
  Population/ClassReplicator ──► Population/ClassStability
  MathlibExtras/{ShearFlow, SimplexFlowStart, Tilt} + Population/ClassStability ──► Population/ClassAttraction
  NormalForm/Replicator + Population/ClassStability ──► Population/Players
  NormalForm/Potential/Mixed + Population/{BestResponse, Players} ──► Population/PlayersPotential
  Population/{ClassAttraction, PlayersPotential} ──► Population/PlayersAttraction
  NormalForm/{Potential/Approximate, ReplicatorPaths} + Population/{BestResponseRate, PlayersPotential}
      ──► Population/PlayersFictitiousPlay
  NormalForm/ReplicatorAverages + Population/{PlayersFictitiousPlay, ReplicatorAverage}
      ──► Population/PlayersAverage
  NormalForm/LogitEquilibrium + Population/{ClassLogit, PlayersFictitiousPlay} ──► Population/PlayersLogit
  MathlibExtras/{Brouwer, GibbsLaw} + Population/{Logit, RevisionExistence} ──► Population/LogitRule
  Population/{BestResponseRate, ClassRevision, LogitRule} ──► Population/ClassLogit
  Population/{Contractive, LogitRule, LongRun, Potential} ──► Population/LogitLearning
  Population/Stability ──► Population/{Carrier, Genes}
  Population/{Carrier, Equilibrium} ──► Population/Essential
  NormalForm/{Proper, StrictlyPerfect} + Population/{Essential, NormalForm}
      ──► Population/RegularRefinements
  NormalForm/TwoPlayer + Population/Stability ──► Population/Roles
  Population/PlayingTheField               (only uses Mathlib)
  Population/PlayingTheField ──► Population/{CommonBarrier, ContinuousStability}
```

Four choices keep the pillar and module graphs acyclic and low-coupling as the
library grows.

1. **`Dynamic/` owns causal observations and invariance covers.** These operate
   on `DynamicGame.History` or stationary control systems. Static teams observe
   functions of a state of nature. Experiments allow a random signal given
   the state. Neither imports histories. The [Information consumer](tests/InformationConsumer.lean)
   instantiates a deterministic garbling with a 3A decoder at one time,
   leaving `Information ──► Dynamic` open for future imperfect-state games.
2. **`Dynamic/Invariance.lean` is separated from `Dynamic/Defs.lean` under
   `namespace GameTheoryLib.Invariance`:** `controlledPre`,
   `IsControlledInvariant`, `safetySet`, and `reachSet` (and `safeRegion` /
   `CanMaintainWith` in `Dynamic/InvariantCover.lean`) depend only on a
   stationary transition `f : X → U → W → X` (Mathlib only, with no
   `DynamicGame` or `NormalForm` import), so they stay decoupled from
   `DynamicGame` and carry their own `Invariance` sub-namespace.
3. **`ExtensiveForm/` owns the history-tree expansion.** Its
   [feedback bridge](GameTheoryLib/ExtensiveForm/FeedbackNash.lean) imports
   [Phase 3C](GameTheoryLib/Dynamic/FeedbackNash.lean). The state-space
   definitions remain independent of trees. Full-history policies curry
   the time and history arguments of a plan. The tree from one history
   tests its reachable continuations. The family of all starting histories
   matches the quantifiers in `DynamicGame.IsFeedbackNash`.
4. **Future `Learning/` split and higher-layer directions.** Inside `Repeated/`,
   `NoRegret/` and `Learning/` study discrete-time adaptive dynamics on static
   normal-form games and have zero imports to or from `{Stochastic,
   Approachability, IncompleteInformation}`. Splitting `NoRegret/` + `Learning/`
   into a standalone `Learning/` pillar (keeping
   `Repeated/Stochastic/NPlayer/GradientPlay.lean` inside `Repeated/Stochastic/`)
   remains a separate structural change. Static-game learning has no
   dependency on the experiments used by public and private monitoring. Longer-term directions such as
   `MechanismDesign/` (on top of `Information/Bayesian/`) and `Matching/` will be added to
   the active tree only when proved code lands.

---

## 3. Canonical Mathematical & Lean Conventions

### Core Game Structures
* **[`CoalitionalGame N U`](GameTheoryLib/Coalitional/Defs.lean)** assigns a
  worth to every `Finset N`, and nothing to the empty coalition. Players can form
  an infinite type. The core assumes `[Fintype N]`, because it uses the coalition
  of all players. A subgame is given by a finite set of players, not by a new
  player type (`shapleyValueOn`).
* **[`NTUGame N`](GameTheoryLib/Coalitional/NTU.lean)** assigns a set of payoffs
  to every `Finset N`. Such a set contains vectors for all players, but only the
  payoffs of the members matter. `CoalitionalGame.toNTUGame` is the bridge from
  games with transferable utility.
* **Two kinds of convexity.** `CoalitionalGame.IsConvex` says that the worth is
  a supermodular function of the coalition. `CoalitionalGame.convex_core` says
  that the core is a convex set, which holds for every game.
* **Two kinds of potential.** `StrategicGame.IsExactPotential` is about a function
  of the action profile. `CoalitionalGame.hartMasColellPotential` is a function of
  the coalition, for one coalitional game. Never shorten the second name to
  `potential`. [Phase 8C](PHASES.md#8c-shapley-values-and-potential-games)
  relates them.
* **[`PopulationGame A`](GameTheoryLib/Population/Defs.lean)** assigns a payoff to
  every action in every population state, which is a `Convexity.StdSimplex ℝ A`.
  Payoffs can be any function of the state. Results assume continuous or
  Lipschitz payoffs where they need them. `PopulationGame.matching u` gives
  random-matching payoffs, and [`Population/NormalForm.lean`](GameTheoryLib/Population/NormalForm.lean)
  bridges its equilibria to symmetric two-player `MixedStrategy` profiles.
* **`StrategicGame (N : Type*) (U : Type*)`** keeps `strategy : N → Type*` as a
  field (bundled style). This keeps signatures concise across general game
  theory.
* **Fixed-action algebraic structure (e.g., Hodge decomposition):** For theorems
  requiring vector-space or inner-product structure over fixed action sets
  `A : N → Type*`, use `PayoffSpace A ℝ`. This structure wraps the pointwise
  payoff function `(∀ i, A i) → N → ℝ`. Each player block has weight `|A i|`
  in the real inner product of finite games ([CMOP11], eq. (44)). The edge
  inner product counts each unoriented edge once. Construct games with
  `PayoffSpace.ofFun` and use `StrategicGame.ofPayoff A` for equilibrium results.
  For a two-player payoff array use `TwoPlayerGame.toPayoffSpace`.
  `PayoffSpace.payoffBlocks` gives the ordinary product of player payoff
  functions used in [CMOP11] §4.1. This linear change of coordinates preserves
  the pseudoinverse blocks, while the weighted product determines the adjoint.
* **`ZeroSumGame U W C`** stays defined in `NormalForm/TwoPlayer.lean` right
  beside `TwoPlayerGame` and its `StrategicGame` bridges. Saddle-point
  theory lives under `NormalForm/ZeroSum/`. The linear subspace of
  payoff arrays with zero total payoff and its intersections with the
  Hodge subspaces live in `NormalForm/Decomposition/ZeroSum.lean`.
* **Linear-quadratic games** share zero-based `Fin.reverseInduction` indexing.
  `ZeroSumLQGame` uses a control–disturbance pair and one saddle cost.
  [`NashLQGame`](GameTheoryLib/Dynamic/LQ/Nash/Defs.lean) uses a dependent
  `TwoPlayer` profile so 3C can update just one policy. Both players minimize
  their own costs. The index of `R₁` or `R₂` identifies the payer and the
  subscript identifies the control. Stack the two gains with row first and
  apply the negative gains to the state. The resulting block system can be
  nonsymmetric, so `WellPosed.joint` records invertibility separately.
* **`ConstrainedGame N E U`** keeps ambient spaces `E : N → Type*` as a type
  parameter so Fréchet differentiation works cleanly even when feasible-set
  constraints bind.
* **`MixedStrategy A`** is `abbrev MixedStrategy (A : Type*) := Convexity.StdSimplex ℝ A`
  in `NormalForm/MixedStrategy.lean`, reserved strictly for players' randomized
  strategies. Non-strategy finite probability distributions (priors, Nature's
  chance lotteries, terminal leaf laws, correlated joint distributions,
  population laws, and Markov state transitions) use Mathlib's
  `Convexity.StdSimplex ℝ` directly.
  Its $N$-player `StrategicGame.mixedExtension` also evaluates independent draws
  of complete plans in extensive games.
* **[`StaticTeam N Ω Y E`](GameTheoryLib/Information/Teams/Defs.lean)** uses
  a common `Convexity.StdSimplex ℝ Ω` prior and private observations
  `signal i : Ω → Y i`. The policy type is `∀ i, Y i → E i`. Independent
  constraints apply to whole rules. Both optimality predicates require
  feasibility. The constrained `policyGame` pays each agent `-expectedCost`.
  For finite agents and signals with real normed action spaces, the Radner
  theorem assumes joint convexity of expected cost on the feasible product
  and differentiability within it at the candidate. The state space may
  be infinite because the prior has finite support.
* **[`Experiment Θ Y`](GameTheoryLib/Information/Experiments/Defs.lean)** abbreviates
  `Θ → Convexity.StdSimplex ℝ Y`. A randomized rule is an `Experiment Y A`.
  `P.postprocess K` runs `P` first and mixes the rows of `K` using the
  resulting signal law. A single such `K` witnesses `Q.IsGarblingOf P`.
  Finite support suffices for real statewise risk and prior averages.
  `bayesRisk` and `minimaxRisk` take extrema in `EReal` to cover unbounded
  losses and empty rule spaces. No measurable structure or enumeration
  of states, signals or actions is required.
* **`ZeroSumStochasticGame S U W`** uses `Convexity.StdSimplex ℝ` for
  transition probabilities and `MixedStrategy` for player actions. A history
  contains the initial state and a finite sequence of observed triples
  `(row, col, next)`. The generic `MathlibExtras.Trajectory.law` samples these
  triples from the distributions assigned to successive prefixes.
* **`RepeatedGame N`** wraps a `StrategicGame N ℝ` with common discount
  $0\le δ<1$. Players choose simultaneously, observe the entire action profile
  and condition their next actions on the history `Fin t → G.stage.Profile`.
  The normalized payoff $(1-δ)\sum_{t\ge0}δ^t u_i(a_t)$ keeps constant streams
  on the stage payoff scale. Stationary stochastic values use unnormalized sums.
  Per-player bounds `S.BoundedPayoff i` follow from finite profiles or compact
  actions with continuous payoffs. `G.BoundedPayoff i` uses that same predicate on `G.stage`.
  `payoffAt` and `IsOptimalAt` also accept individual discounts. The deterministic
  path and the one-shot test require no probability model. The stage game owns
  `feasiblePayoffs`, the convex hull of pure payoff vectors, and `pureIR`, its
  subset strictly above pure minmax. The repeated game owns `spePayoffs` at
  a fixed discount. `S.IsPatientSPEPayoff v` quantifies over all sufficiently
  high admissible discounts for one fixed target. Simple profiles restart
  only after a unilateral action change. In finite games a `BehavioralProfile`
  draws independently at each history. Its `behavioralPayoff` integrates
  normalized rewards against `Trajectory.law`. The stage game's `mixedIR`
  uses independent mixed minmax and the repeated game's `behavioralSPEPayoffs`
  allows arbitrary unilateral behavioral deviations. `Enforces` tests pure
  moves against continuations indexed by realized profiles. A state may also
  record a punishment target and the number of periods left.
* **`PublicGame N Y`** pairs a `RepeatedGame N` with an experiment from
  realized action profiles to public signals in `Y`. A `Plan Ω W` chooses a
  public lottery in each state, prescribes independent mixed actions after
  the draw and updates the state using the draw and signal. The state can
  be the entire public history. `Plan.IsPPE` tests deviations that also
  remember the player's own actions. Averaging signal promises conditional
  on the profile reuses `RepeatedGame.Enforces`. A singleton draw gives
  `ppePayoffs`. A fixed alphabet of player count plus one suffices for
  `correlatedPayoffs` with arbitrary finite public lotteries.
  `EnforcesTransfer` measures changes in promises in units of current payoff.
  The resulting `maxScore` and `boundingSet` depend only on the stage game
  and experiment. The stage game's `weakMixedIR` includes the minmax boundary.
  The limit argument uses closed Euclidean balls in the product topology on
  `N → ℝ`. Hausdorff distance uses the ambient sup norm.
* **`PrivateGame N Z`** pairs a `RepeatedGame N` with a joint experiment
  over `∀ i, Z i`. An outcome records the profile and all reports for
  payoff integration. Player `i` observes only their action and report.
  A `Plan W` gives each player a state in `W t i` and a local transition.
  Storing the full private history recovers every behavioral strategy.
  `Plan.IsBeliefFree` tests best replies at every tuple of same-date
  states. For two players, a state can store the payoff promised to
  the opponent. In `strongB two R j U`, player `j` makes the promise
  and `U` is the opponent's continuation menu.
* **`StochasticGame N S A`** has one payoff per player and a menu `A i` that does
  not depend on the state. A stationary policy is `∀ i, S → MixedStrategy (A i)`.
  Its `value` is a `MathlibExtras.discountedSum` over states, which needs no
  measure theory. For history-dependent strategies, `discountedPayoff` is an
  expectation over paths of steps `(action, next)`, whose law comes from
  `MathlibExtras.Trajectory.law`. Under perfect observation, `StochasticGame.Plan`
  carries a separate public memory, with a finite lottery after observing the
  realized actions and next state. Its `value` uses normalized rewards.
  `Plan.value_ofPolicy` recovers the stationary value multiplied by $1-δ$.
  The one-shot test checks every pair of memory and physical state.
* **`ExtensiveGame N`** bundles finite information sets and menus with a rooted
  `GameTree` and a proof that every label occurs. The same label may occur in
  multiple branches or repeatedly along a path. A subtree accepts the original
  plans, and its dependent leaf type records every edge on the terminal history.
  `GameTree.Path` distinguishes occurrences of equal subtrees. A subgame
  keeps every label it meets wholly inside. `expectedPayoff_congr` lets us
  ignore unused plan coordinates without rebuilding label types. Under
  perfect information, backward induction gives one unambiguous prescription
  per label. Simultaneous rounds instead pool nodes at each public history.

### Integrals, Sums and Suprema That Do Not Exist
* **Mathlib's convention:** every function in Lean has a value everywhere. An
  integral `∫`, an infinite sum `∑'`, a real supremum `⨆` or infimum `⨅`, and a
  derivative `deriv` are `0` if they do not exist. Division by zero also gives `0`.
* **What this means for a definition:** expected payoffs, discounted sums and
  values that are defined this way have their usual meaning only if the integral,
  sum or extreme exists. The definition itself does not say so.
* **What a theorem has to do:** prove existence, or have a hypothesis that gives it
  (a finite type, `Integrable`, `Summable`, `BddAbove`, or a discount factor below
  one). Do not state an equality that is true only because both sides are `0`.
* **Existence of plays is part of an equilibrium.** If a definition compares
  only the plays that exist, then rules without any play satisfy it trivially.
  `DifferentialGame.IsFeedbackNash` and `DifferentialGame.IsFeedbackSaddle`
  therefore ask for a play from each time and state.

### Payoff vs. Cost Sign Convention
* **Field names carry the convention:** Every game structure's objective field
  must be named `payoff` (higher is better) or `cost` / `loss` / `risk` (lower
  is better) — never a neutral `u` or `value` on a structure — so the
  direction of `≤` is readable from the field name alone. (Derived quantities
  such as `minimaxValue` or `stackelbergValue` remain unambiguous.)
* **Payoff-maximizing (higher is better):** `StrategicGame`, `RepeatedGame`, `PublicGame`,
  `PrivateGame`, `StochasticGame`, `TwoPlayerGame`,
  `ConstrainedGame` (`ConcaveVI`), `Stackelberg`, `Potential`,
  `NormalForm/Decomposition/`, `ExtensiveForm/`, and
  `Information/Communication/`.
  The tree reduction `GameTree.toZeroSum` uses Column's expected payoff
  as Row's cost. `DynamicGame.historyTree` negates accumulated costs.
* **Cost/loss/risk-minimizing (lower is better):** `ZeroSumGame` and `ZeroSumStochasticGame` (row minimizes
  `cost`, column maximizes `cost`), `DynamicGame` (`stageCost`, `terminalCost`
  — controller minimizes cost in `Minimax`; each player minimizes cost in
  `FeedbackNash`), `Repeated/NoRegret`, `Information/Teams/` and
  `Information/Experiments/`. Online learners minimize losses. For strategic
  games use negative payoff. For zero-sum games use row cost and its
  complement for the column, preserving unit-interval bounds.
  The regret bound of dual averaging is the exception. Its payoff vectors are maximized.
  In `Repeated/Learning/` the field is the negative payoff gradient.
* **`CongestionGame` exception inside `NormalForm/`:** Although
  `CongestionGame` lives under `NormalForm/`, resource latencies are naturally
  costs (`cost`). Keep `CongestionGame` cost-native with `toStrategicGame` as
  its bridge to `StrategicGame`, and state this explicitly in its module
  docstring. `StrategicGame.socialCost` sums the negative payoffs, so it agrees
  with `CongestionGame.socialCost` along this bridge.
* **`CoalitionalGame` exception:** the objective field is `worth` (higher is
  better), the usual word for the value of a coalition. A cost game is the
  negative of a game.
* **Explicit bridges, not forced uniformity:** Do **not** force a single sign
  across the whole library or add a `minimize | maximize` flag to
  `StrategicGame`. Keep bridges localized (`OrderDual` `Cᵒᵈ` or negation) and
  expose convention-native public lemmas so `toDual` does not leak into
  downstream proof goals; state the sign convention in each pillar's module
  docstrings.

### Module & File Hygiene
* **Lean 4 module system & selective `@[expose]`:** Every file under
  `GameTheoryLib/` starts with `module`, uses `public import` only for
  dependencies needed in public signatures, carries a `/-! # Title ... -/`
  module docstring, and places declarations in either `public section` or
  `@[expose] public section` inside `namespace GameTheoryLib` (or
  sub-namespaces). Prefer plain `public section` on theorem-only modules and on
  modules with heavy `noncomputable def`s whose bodies should stay opaque
  downstream (adding explicit `@[expose]` only on `abbrev`s, structures, and
  defs meant to unfold), reserving `@[expose] public section` for lightweight
  definition and example modules.
* **`Defs.lean` vs. `Basic.lean` convention:** For multi-file subfolders, follow
  Mathlib's convention: name the entry module `Defs.lean` when it holds minimal
  core structures/definitions and trivial `rfl` lemmas, and `Basic.lean` when it
  pairs core definitions with initial API theorems.
* **Umbrella modules are import-only (with heading + summary docstring):**
  `GameTheoryLib.lean`, `Examples.lean`, `Papers.lean`, and every directory umbrella (`D.lean`
  paired with subdirectory `D/`) contain only
  `module`, exact `public import` statements for their immediate children, and
  a `/-! # Title` + one-sentence body summary docstring (zero mathematical
  declarations, `namespace`, or `section` blocks) so `doc-gen4` `(file)` pages
  and the website module graph render meaningful summaries. Leaf modules under
  `GameTheoryLib/` never import umbrella barrels (publicly or privately) — they
  import only the specific leaf modules they need.
* **`MathlibExtras/` boundary & namespace.** Each result should make sense
  without game-theoretic definitions or terminology and be a candidate for
  Mathlib. Within this package, these files may import only other
  `GameTheoryLib.MathlibExtras.*` leaves. A specialization to a game model
  belongs in the pillar that owns the model. Declarations in `MathlibExtras/` live
  under `namespace GameTheoryLib.MathlibExtras` (with `TrajectoryMeasure.lean`
  under `namespace GameTheoryLib.MathlibExtras.Trajectory`), keeping the
  `GameTheoryLib` prefix required by `website/Inspect.lean` while keeping the
  top-level `GameTheoryLib` namespace dedicated to game-theoretic concepts.
* **Import direction.** The root exports reusable theory. Theory never imports
  examples or paper maps. Worked games and counterexamples use the separate
  `GameTheoryLib.Examples` umbrella. The legacy `GameTheoryLib.Papers` maps may
  import theory and example leaves. Neither layer imports the maps.
* **Module sizing:** Keep individual modules cohesive (typically ~50–500 lines).
  Split a module into a subfolder (`Foo/Defs.lean`, `Foo/...`) once it exceeds
  ~600 lines or introduces heavier mathematical dependencies (e.g., topology,
  Hilbert spaces, measure theory). Both modes of `node check.mjs` reject
  library modules over 650 lines, including comments and blank lines.
* **Fictitious play imports.** The two-player umbrella keeps its original
  public import of `GameTheoryLib.Repeated.Learning.FictitiousPlay`, including
  the Cesàro criterion. For that criterion alone, import
  `GameTheoryLib.Repeated.Learning.FictitiousPlay.Cesaro`. Clients that used
  bimatrix decomposition through the old two-player module should import
  `GameTheoryLib.NormalForm.Decomposition.Bimatrix` directly.
* **General statements & zero `sorry`:** Prefer `Finite` over `Fintype` and
  `Preorder` over `LinearOrder` when the proof permits; split `∧`-bundles of 3+
  facts; ban `@`-plumbing in public signatures; reject `sorry`/`admit` via
  `-EhasSorry`; restrict all declarations to `{propext, Classical.choice,
  Quot.sound}` via [Audit.lean](Audit.lean).
* **No empty statements:** hypotheses that can never hold, and structures that
  do not exist, pass the axiom audit. [check-examples.mjs](scripts/check-examples.mjs)
  and [soundness.mjs](scripts/soundness.mjs) look for them, see
  [CONTRIBUTING.md](CONTRIBUTING.md#verify-and-submit).

### Paper formalizations

**Every new paper, including a foundational one, starts in a downstream Lean
project.** Pin a GameTheoryLib commit, import its public API and build the
paper independently. Use an author repository or a project in
[GameTheoryLib/papers](https://github.com/GameTheoryLib/papers). A paper can
motivate a library result and be its primary citation without determining the
library's module names, notation or scope.

| What the formalization needs | Where it belongs |
|---|---|
| An existing definition or theorem | Reuse Mathlib or GameTheoryLib. Prove any translation from the paper's conventions downstream. |
| A reusable mathematical lemma independent of games | Propose it separately under `MathlibExtras/` if Mathlib lacks it. |
| A reusable game model, property or theorem | Propose a separate library PR in the owning pillar with a descriptive name, source citation and consumer test. |
| A worked game or counterexample useful beyond this paper | Put it under `Examples/` and test it through the examples API. |
| A paper-specific model, notation, auxiliary proof, numbered result, table or correction | Keep it in the paper project with the edition, source location and scope notes. |
| A premise needed by a proof but left unproved | Expose it as an explicit Lean hypothesis. Label the result conditional and identify the remaining obligation. Never add an axiom or a proof gap. |
| Material outside the claim being proved | List it as excluded with a reason. If a conclusion depends on it, prove the dependency or state it as a hypothesis. |

For example, a paper about learning in a duopoly might use convergence of a
specific opinion process. Keep that process downstream. A general theorem on
best responses may warrant a library PR. Until convergence is proved, state
it as a hypothesis of the application. Simulations unused by the proof can
be excluded. After a library PR merges, update the downstream pin and use the
public result in the proof of the paper's independently stated claim.

**Frozen legacy maps.** The opt-in [Papers umbrella](GameTheoryLib/Papers.lean)
retains exactly [Candogan2011](GameTheoryLib/Papers/Candogan2011.lean) and
[MondererShapley1996b](GameTheoryLib/Papers/MondererShapley1996b.lean).
Maintain existing wrappers, citations and corrections for compatibility.
Add no maps or numbered results. Both stay in the consumer tests, axiom audit,
API and proof graphs, counted separately from theory. CMOP11 stays in place
with no downstream rebuild. See the [listing workflow](website/README.md#adding-a-formalized-paper).

---

## 4. Source Authority Hierarchy

When sources disagree during planning or implementation, resolve conflicts in
this strict order:

1. **Local Lean source and passing `node check.mjs` builds** determine current
   implementation facts.
2. **`ARCHITECTURE.md`, [ROADMAP.md](ROADMAP.md), [PHASES.md](PHASES.md), and
   active `plans/*.md` files** determine approved target architecture and
   research intent.
3. **Exact cited sections of sources in [REFERENCES.md](REFERENCES.md)**
   determine target mathematical statements, adapted to the conventions above.
4. **Git history and `archive/`** explain historical rationale only.

Never treat a planned theorem or refactor as already implemented, and never
guess an existing Lean declaration without inspecting its source file.
