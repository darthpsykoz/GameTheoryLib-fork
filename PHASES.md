# GameTheoryLib · Research Plan

The library is organized around **representation-first pillars**
([ARCHITECTURE.md](ARCHITECTURE.md)) and anchored on canonical textbook and
paper references ([REFERENCES.md](REFERENCES.md)). In each model, specify the
representation, who moves first, what each player observes, and whether the
players share an objective.

Each subphase checklist below is the canonical record of completion (`[x]` vs.
`[ ]`). See [ROADMAP.md](ROADMAP.md) for high-level milestones and summaries of
proved results.

| Milestone / Phase | Subphases | Main question | Target pillar(s) |
|---|---|---|---|
| [0. Architecture Refactor & Rename](#0-architecture-refactor) | Refactor | Rename `Lean4Games` → `GameTheoryLib`, align Phases 0–3 with representation-first pillars & pillar umbrellas | All active pillars |
| [1. Zero-sum normal-form games](#1-zero-sum-games) | 1A–1C, 1G–1M | When can both players guarantee the same value? | `NormalForm/ZeroSum/` |
| [2. Non-zero-sum normal-form games](#2-static-non-zero-sum-games) | 2A–2Z, 2AA–2AZ, 2BA–2BT | How do incentives, commitment, convexity & Hodge decomposition shape equilibrium, how costly is it, and does it exist? | `NormalForm/` |
| [3. Dynamic games & information](#3-dynamic-games) | 3A–3F, 3L–3Q | When do local decisions and observations certify optimal or safe behavior over a horizon? | `Dynamic/` |
| [4. Quadratic and decentralized games](#4-quadratic-and-decentralized-games) | 4A–4D | How do we construct LQ feedback laws or certify a team's joint decision? | `Dynamic/LQ/`, `Information/Teams/` |
| [5. Repeated, stochastic & communication games](#5-stochastic-and-repeated-games) | 5A–5H, 5K–5Z, 5AA–5AZ, 5BA–5BH | What can players guarantee under uncertainty, repeated play, or strategic information design? | `Repeated/`, `Information/` |
| [6. Extensive-form games](#6-extensive-form-games) | 6A–6L | How do game trees, information sets & perfect recall relate to normal-form equilibria? | `ExtensiveForm/` |
| [7. Mean field games](#7-mean-field-games) | 7A–7G | When is a common policy optimal against the population flow that it generates? | `MeanField/` |
| [8. Coalitional games](#8-coalitional-games) | 8A–8Z, 8AA–8AZ, 8BA–8BQ | How can a group share its joint worth, and which shares can no coalition improve on? | `Coalitional/` |
| [9. Population games](#9-population-games) | 9A–9C, 9E–9Z, 9AA–9AE | Which population states are stable, and does the population reach them? | `Population/` |
| [10. Discounted repeated games](#10-discounted-repeated-games) | 10A–10T | Which paths can credible punishments sustain, and how does monitoring matter? | `Repeated/` |

## Working one subphase at a time

At the start of a subphase, inspect [ARCHITECTURE.md](ARCHITECTURE.md),
[REFERENCES.md](REFERENCES.md), existing Lean definitions, and the subphase's
readings. Write a short Markdown plan under `plans/` with the precise
statement, hypotheses, proof steps, worked example, and target module paths. A
large subphase may take several sessions. Record the first unfinished proof
when pausing and use the [completion checks](#completion-checks) when it is
done.

---

## 0 Architecture refactor

- [x] **Rename to `GameTheoryLib` and migrate Phases 0–3 to the
  representation-first layout.** Execute [plans/REFACTOR.md](plans/REFACTOR.md)
  as a pure structural PR (zero new theorems, zero `sorry`, unchanged axioms):
  1. Rename the Lake package, `[[lean_lib]]`, root directory/file, namespace,
     citation metadata, and site URLs from `Lean4Games` to `GameTheoryLib`.
  2. Consolidate `Core/` + `Dynamics/` into `NormalForm/` and move `ZeroSum/`
     to `NormalForm/ZeroSum/` (keeping `ZeroSumGame` defined in
     `NormalForm/TwoPlayer.lean`, `StrategicGame` bundled as-is, and
     `CongestionGame` cost-native with `toStrategicGame` as its bridge).
  3. Merge `Dynamics/Defs` + `Dynamics/Improvement` into
     `NormalForm/Improvement.lean` (including `exists_maximalImprovementPath`)
     and `NormalForm/Potential.lean`.
  4. Move `Information/Observation.lean` and `Information/InvariantCover.lean`
     into `Dynamic/` (deferring `Information/` until Phase 4D/5D so future
     `Information ──► Dynamic` stays acyclic) and extract stationary winning-set
     definitions and pure set-theoretic lemmas into `Dynamic/Invariance.lean`,
     placing `Invariance.lean` and `InvariantCover.lean` in
     `namespace GameTheoryLib.Invariance`.
  5. Add import-only (with heading + summary docstring) directory umbrella files
     (`MathlibExtras.lean`, `NormalForm.lean`, `NormalForm/ZeroSum.lean`,
     `Dynamic.lean`), enforced recursively with exact import sets and a
     no-umbrella-import rule for leaf modules in `check.mjs`.
  6. Update `lakefile.toml`, `lake-manifest.json`, `check.mjs`, `Audit.lean`,
     `tests/` (standalone consumer suite per umbrella, keeping `Consumer.lean`
     concise for `start.html`), `website/` (including `assets/graph.js`,
     `pillarOrder`, `pillarArt`, `notes.mjs`, and `\leanmod` validation in
     `test.mjs`), `serve.bat`, `docbuild/`, `blueprint/` (including
     `macros/print.tex`, `\leanmod` normalization, and the `$H^\infty$` table
     rendering fix), `CITATION.cff` (including `preferred-citation`),
     `.github/`, `README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `ROADMAP.md`,
     and `PHASES.md`.

---

## 1 Zero-sum games

Start from [`ZeroSumGame`](GameTheoryLib/NormalForm/TwoPlayer.lean) (theory in
`NormalForm/ZeroSum/`). The controller minimizes cost and the adversary
maximizes it. Keep order arguments separate from assumptions that guarantee
extrema.

### 1A Saddle points and values

- [x] **Characterize pure saddle points by the value gap.** Under a preorder,
  [`G.IsSaddlePoint` is equivalent](GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean)
  to Mathlib's [`IsSaddlePointOn`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Order/SaddlePoint.lean)
  on the full action sets. The interchange theorem (`IsSaddlePoint.interchange`)
  pairs either saddle's row with the other saddle's column.

For finite nonempty action types and linearly ordered costs, the
`lowerValue` and `upperValue` satisfy

$$
L = \max_w\min_u c(u,w) \le \min_u\max_w c(u,w) = H.
$$

The main theorem (`lowerValue_eq_upperValue_iff`) states that
$L=H$ exactly when a pure saddle exists. Every saddle has that cost (`IsSaddlePoint.values_eq`).
When the values agree, the security bounds (`exists_cost_le_upperValue`, `exists_lowerValue_le_cost`)
give a saddle by pairing a row that guarantees at most $H$ with a column
that guarantees at least $L$.

**Example.** [Matching pennies](GameTheoryLib/Examples/NormalForm/MatchingPennies.lean)
costs 1 for equal signs and 0 otherwise. Every column contains a zero and
every row contains a one, so $L=0$ and $H=1$ and there is no pure saddle.
The cost type is a parameter, so 1B and 1C can reuse `MatchingPennies.game ℝ`.

**Plan & Read.** [Implementation plan](plans/1A.md). `[BO99]` §§2.2–2.3 and `[LaV06]` §9.3.2.

### 1B Mixed strategies

- [x] **Characterize mixed best responses by their support.** Against a fixed
  opponent, a mixture is optimal exactly when every action with positive
  probability is optimal. In [`NormalForm/ZeroSum/MixedStrategy.lean`](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean),
  the row player minimizes expected cost (`minimizes_expectedCost_iff`)
  and the column player maximizes it (`maximizes_expectedCost_iff`).

[`MixedStrategy`](GameTheoryLib/NormalForm/MixedStrategy.lean) wraps `Convexity.StdSimplex ℝ`, and the
`mixedExtension` of a real-cost game uses independent draws. Point masses recover the pure cost
(`expectedCost_single_single`). For finite action types the double-sum formula (`expectedCost_eq_sum`) gives

$$
M(p,q)=\sum_u\sum_w p(u)q(w)c(u,w).
$$

The [support proof](GameTheoryLib/MathlibExtras/StdSimplex.lean) works for
arbitrary action types and ordered semirings because [`Convexity.StdSimplex`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean)
gives each mixture finite support. Only the displayed sum needs `Fintype`
instances. The type of mixtures can be infinite even for two actions.

**Example.** In [mixed matching pennies](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean), a uniform row
or a uniform column forces expected cost $1/2$ against every opposing distribution.
Together they form a mixed saddle (`uniform_saddle`).

**Plan & Read.** [Implementation plan](plans/1B.md). `[LaV06]` §9.3.3 and `[BO99]` §2.4.

### 1C Minimax theorems

- [x] **Prove von Neumann's finite minimax theorem via Sion.** For finite
  nonempty action types and real costs, the [mixed extension has a saddle](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean)
  (`exists_mixed_saddlePoint`). Its strategies $p^\star,q^\star$ satisfy
  $M(p^\star,q)\le M(p^\star,q^\star)\le M(p,q^\star)$ for every $p,q$.

The continuous theorem (`exists_isSaddlePointOn`) applies
[`Sion.exists_isSaddlePointOn`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Topology/Sion.lean)
to nonempty compact convex action sets in real topological vector spaces.
The cost must be continuous in each action, convex in the minimizing action
and concave in the maximizing action.

Expected cost is [affine in each mixture](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean).
For finite action types it is jointly continuous (`continuous_expectedCost`).
The weight vectors form [convex sets](GameTheoryLib/MathlibExtras/StdSimplex.lean)
and inherit compactness from [Mathlib's simplex](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Geometry/Convex/ConvexSpace/CompactSpaceStdSimplex.lean).
Applying the continuous theorem to the bilinear cost on these sets gives a
mixed saddle. Both security values equal its cost (`mixed_values_eq`),
which proves the minimax equality (`mixed_minimax`).

**Examples.** In [matching pennies](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean)
both mixed values are $1/2$. For $(u+w)^2-\gamma^2w^2$ on $[-1,1]^2$ in
[`Examples/NormalForm/QuadraticMinimax.lean`](GameTheoryLib/Examples/NormalForm/QuadraticMinimax.lean),
a saddle exists exactly when $\gamma^2\ge1$ (`exists_saddle_iff`), and for $\gamma\ge0$
the origin is a saddle exactly when $\gamma\ge1$ (`zero_saddle_iff`).

**Plan & Read.** [Implementation plan](plans/1C.md). `[BO99]` Theorem 2.4, §4.3 Theorem 4.6 (historical: `[Sio58]` Theorem 3.4).

### 1G Random actions and the timing of inspections

- [x] **Check random actions in infinite games.** For a bounded measurable cost, two probability measures are a
  [saddle point](GameTheoryLib/NormalForm/ZeroSum/MeasureExtension.lean) with the value $v$ if and only if the first one
  costs at most $v$ and the second one brings at least $v$ against each fixed action of the other player
  (`isSaddlePoint_measureExtension_iff`).
- [x] **Find a violation as fast as possible.** An inspectee breaks the rules at some time in $[0,1]$. The
  [next inspection](GameTheoryLib/NormalForm/ZeroSum/Timeliness.lean) finds the violation, and the last inspection is at
  time $1$.
  - With one more inspection that the inspectee does not see, the value is $1/e$ (`isSaddlePoint_hiddenGame`). Both optimal
    distributions are explicit (`inspection_Iic`, `violation_Iic`). There is no solution without random choices
    (`not_isSaddlePoint_hiddenGame`).
  - With $m$ visible inspections, the value is $1/m$, and equal distances are optimal (`isSaddlePoint_visibleGame`).

**Example.** A guard makes [one round](GameTheoryLib/Examples/NormalForm/NightRound.lean) in a night of eight hours. If the
thief sees the guard, then a theft is noticed after four hours. A uniformly random time is not better. With the best
random time, it takes less than three hours on average.

**Plan & Read.** [Implementation plan](plans/1G.md). `[ASZ02]` §4.2. Historical: `[Dia82]`.

### 1H Games in which all actions are needed

- [x] **Kaplansky's theorem.** A game is [completely mixed](GameTheoryLib/NormalForm/ZeroSum/CompletelyMixed.lean) if all optimal mixtures of
  both players use all actions. Then both players have the same number of actions and only one optimal mixture each
  (`IsCompletelyMixed.card_eq`, `IsCompletelyMixed.column_unique`). The value follows from the determinant and the cofactors
  (`IsCompletelyMixed.mul_sum_adjugate`).
- [x] **One player is enough.** If both players have the same number of actions and one of them needs all actions, then the other one
  does too (`IsValue.isCompletelyMixed`).
- [x] **When do suitable powers exist?** Let only the diagonal of the matrix $M$ be positive. The value is positive if and only if $M p = s$ has a
  solution $p \ge 0$ for each $s \ge 0$ (`IsValue.pos_iff_forall_exists_mulVec_eq`).

**Example.** Several [radio links](GameTheoryLib/Examples/NormalForm/InterferingLinks.lean) disturb each other. If each transmitter reaches the
$n$ other receivers with the share $g$ of its power, then there are suitable powers for all noise levels if and only if $n g < 1$.

**Plan & Read.** [Implementation plan](plans/1H.md). `[Rag94]`, pages 745–746. Historical: `[Kap45]`.

### 1I A few random actions are enough

- [x] **Convex costs.** The minimizer chooses a point in a compact convex set of dimension $n$, and the cost is
  [convex](GameTheoryLib/NormalForm/ZeroSum/FewActions.lean) in this point. The other player can have infinitely many actions. If this player can
  always answer with a cost above $r$, then a fixed mixture of $n + 1$ actions also costs more than $r$ (`exists_mixture_lt`).
- [x] **Optimal actions.** If the other player also has a compact set of actions, then the minimizer has an optimal point, and the other player
  has an optimal mixture of $n + 1$ actions (`exists_optimal_mixture`).

**Example.** [One antenna](GameTheoryLib/Examples/NormalForm/OneAntenna.lean) has to reach all users, with the smallest possible range. In the
plane, some three users already need the same range as all users together.

**Plan & Read.** [Implementation plan](plans/1I.md). `[Rag94]`, pages 755–756.

### 1J Costs that depend on a few numbers

- [x] **A few actions for both players.** The sets of actions are compact and can be infinite. The cost is an
  [affine function](GameTheoryLib/NormalForm/ZeroSum/Separable.lean) of $n$ numbers that depend on the action of the minimizer. For example, it is a
  polynomial of degree $n$. Then both players have optimal mixtures of $n + 1$ actions (`exists_optimal_mixtures`).
- [x] **Saddle points.** These mixtures are a saddle point of the game with all random choices (`exists_isSaddlePoint_measureExtension`).
- [x] **Connected sets.** Let the cost be a sum of $n$ products of a function of $u$ and a function of $w$. If the sets of actions are connected,
  for example intervals, then $n$ actions are enough for each player (`exists_optimal_mixtures_of_connected`). This uses
  [a theorem of Fenchel and Bunt](GameTheoryLib/MathlibExtras/ConnectedHull.lean): in dimension $n$, each point in the convex hull of a connected
  set is a mixture of $n$ points of the set.

**Example.** A receiver has [an array](GameTheoryLib/Examples/NormalForm/AntennaArray.lean) of $m + 1$ antennas, and a jammer disturbs it from some
direction. If all directions are possible, then both choose between $m + 1$ directions at equal distances. If only some directions are possible,
then $2 m + 1$ directions are enough for each of them.

**Plan & Read.** [Implementation plan](plans/1J.md). `[Rag94]`, page 755.

### 1K How many optimal mixtures there are

- [x] **Useful actions.** An action is [useful](GameTheoryLib/NormalForm/ZeroSum/OptimalDimension.lean) if some optimal mixture uses it. This holds if
  and only if the action gives the value against each optimal mixture of the other player (`mem_usefulColumns_iff`, `mem_usefulRows_iff`).
- [x] **Dimension theorem.** The number of useful actions minus the dimension of the span of the optimal mixtures is the same for both players
  (`IsValue.ncard_add_finrank_eq`).
- [x] **Unique optimal mixtures.** If both players have only one optimal mixture, then these use the same number of actions
  (`IsValue.ncard_eq_of_unique`). If both players have the same number of useful actions, then uniqueness for one player gives uniqueness for the
  other one (`IsValue.unique_column_iff_unique_row`).

**Example.** A jammer blocks one of two channels. The transmitter chooses [a channel, or splits the power](GameTheoryLib/Examples/NormalForm/ChannelHopping.lean)
between both. The optimal mixture of the jammer is unique, and the transmitter has many of them.

**Plan & Read.** [Implementation plan](plans/1K.md). `[Rag94]`, pages 740–741 and 746.

### 1L Costs that depend on the distance

- [x] **Ville's theorem.** If the sets of actions are compact and the cost is continuous, then the game has a
  [saddle point](GameTheoryLib/NormalForm/ZeroSum/AnalyticCost.lean) in random actions (`exists_isSaddlePoint_measureExtension_of_continuous`).
- [x] **Finitely many actions.** Let the actions be numbers in compact sets, and let the cost be $\varphi(u - w)$, where $\varphi$ is analytic and
  positive with the limit zero, for example a Gaussian bell. Then all optimal random choices of both players use only finitely many actions
  (`exists_isSaddlePoint_difference`).

**Example.** [An intruder](GameTheoryLib/Examples/NormalForm/SensorAndIntruder.lean) crosses a border, and a sensor notices the intruder with the
probability $e^{-(u - w)^2}$. On a short border, the sensor is in the middle, and the intruder uses both ends with the same probability.

**Plan & Read.** [Implementation plan](plans/1L.md). `[Rag94]`, pages 749–750 and 757.

### 1M Only one player has finitely many actions

- [x] **The value.** Let the maximizer have $m$ actions, and let the minimizer have [any set of actions](GameTheoryLib/NormalForm/ZeroSum/SemiInfinite.lean).
  If the costs are bounded below, then the game has a value (`exists_value_of_bddBelow`). If the convex hull of the cost vectors is also closed, then
  the minimizer has an optimal random choice of at most $m$ actions (`exists_isSaddlePoint_card_support_le`).
- [x] **Common points of convex sets.** One player chooses a point, and the other one chooses a set. This game proves
  [Berge's theorem](GameTheoryLib/NormalForm/ZeroSum/CommonPoint.lean) (`nonempty_iInter_of_convex_iUnion`).
- [x] **The same distance to all sets.** If the sets have no common point, then the smallest sphere that meets all of them touches all of them
  (`existsUnique_infDist_eq`).

**Example.** A relay serves [three roads](GameTheoryLib/Examples/NormalForm/ThreeRoads.lean) that form a triangle. The best place is the center of the
circle that touches all roads.

**Plan & Read.** [Implementation plan](plans/1M.md). `[Rag94]`, pages 747–748.

---

## 2 Static non-zero-sum games

Topics 2A–2D can proceed independently on top of `NormalForm/Basic` and
`NormalForm/TwoPlayer`. Topics 2E–2H build on 2A. Only the bound for
repeated play in 2H uses 5C. Topic 2I needs only constrained games and mixed strategies, and 2J
builds on the fixed-point theorems of 2I. Topic 2K needs only `NormalForm/Basic`, and its application to power
allocation uses 2G. Topic 2L uses the existence theorem of 2I and the minimax theorem of Phase 1.

### 2A Potential and congestion games

- [x] **Prove convergence of strict improvements in finite potential games.**
  On a finite profile space with linearly ordered payoffs, [every maximal
  improvement path stabilizes at a pure Nash equilibrium](GameTheoryLib/NormalForm/Potential/Basic.lean)
  (`IsGeneralizedOrdinalPotential.converges`) if a potential increases on every strict improvement.
  A maximal path exists from every start ([`NormalForm/Improvement.lean`](GameTheoryLib/NormalForm/Improvement.lean),
  `exists_maximalImprovementPath`), so a nonempty profile
  space guarantees an equilibrium (`exists_isNashEquilibrium`).

In [`NormalForm/Potential/Basic.lean`](GameTheoryLib/NormalForm/Potential/Basic.lean), `IsExactPotential` reproduces unilateral
payoff differences and `IsOrdinalPotential` preserves and reflects strict payoff gains.
On an ordered additive group, exactness implies ordinality.
Convergence needs only `IsGeneralizedOrdinalPotential`: each move raises it, so
the number of moves is strictly less than the number of profiles (`length_lt_card`).
A maximal path (`IsMaximalImprovementPath`) repeats its last profile once no strict improvement is possible.

In an [unweighted congestion game](GameTheoryLib/NormalForm/Potential/Congestion.lean), a user
of resource $r$ pays $c_r(\ell_r)$ at load $\ell_r$. Players maximize negative
cost, so Rosenthal's potential (`rosenthalPotential`) sums $-\sum_{k=1}^{\ell_r}c_r(k)$
over the used resources. It is exact (`isExactPotential_rosenthalPotential`)
for finite player types, arbitrary (possibly infinite) resource types, and costs in an
additive commutative group, without requiring monotone costs.

**Examples.** On [two parallel roads](GameTheoryLib/Examples/NormalForm/TwoRoute.lean),
splitting the drivers raises the potential from $-3$ to $-2$, and exactly the
split profiles are equilibria. In [Matching Pennies with an Exit](GameTheoryLib/Examples/NormalForm/MatchingPenniesExit.lean),
the four-move cycle (`improvement_cycle`) rules out every strictly increasing potential
(`no_generalizedOrdinalPotential`) despite the unique equilibrium.

**Plan & Read.** [Implementation plan](plans/2A.md). `[MS96]` §2, with [notes on
misprints](plans/MS96-errata.md), and `[Ros73]`.

### 2B Stackelberg games

- [x] **Compare commitment with simultaneous play.** With finite nonempty
  action types and linearly ordered payoffs, a [pure Stackelberg equilibrium
  exists](GameTheoryLib/NormalForm/Stackelberg.lean) (`exists_isStackelbergEquilibrium`) under either tie rule.
  If the follower has a unique best reply to each row, both rules give
  the same value (`pessimisticValue_eq_optimisticValue`). The leader
  earns at least as much as at any pure Nash equilibrium (`nash_payoff_le_stackelbergValue`).

The leader commits to a row $a$. The follower observes it and chooses from
the best replies `IsFollowerBestResponse` $R(a)$. The `TieBreaking` rule
compares the leader's payoffs among these replies. Under optimism (`le_optimisticValue_iff`),
a row reaches a target if at least one best reply yields that much. Under
pessimism (`le_pessimisticValue_iff`), every best reply to that row must yield at least
the target. The two leader values are

$$
V_{\mathrm{opt}} = \max_a \max_{b\in R(a)} u_1(a,b), \qquad
V_{\mathrm{pess}} = \max_a \min_{b\in R(a)} u_1(a,b).
$$

The leader can always commit to the Nash row. For the payoff comparison,
uniqueness at that row alone suffices; optimism needs no uniqueness (`nash_payoff_le_optimisticValue`).

In a [zero-sum game](GameTheoryLib/NormalForm/ZeroSum/Stackelberg.lean) with costs in a linearly ordered
additive group, the follower maximizes cost in the chosen row. At equilibrium the minimizing
leader pays the upper security value $H = \min_u\max_w c(u,w)$ (`isStackelbergEquilibrium_iff`),
and the leader's payoff is $-H$ (`stackelbergValue_eq_neg_upperValue`) under either rule, even without a pure saddle.

**Examples.** In [investment and adoption](GameTheoryLib/Examples/NormalForm/Stackelberg.lean),
the unique Nash outcome pays the leader 1; committing to invest induces adoption and
raises the payoff to 2 (`strict_advantage`). Raising one follower payoff (`tiedInvestment`)
makes adoption without investment a Nash outcome; the optimistic leader skips investment (value 3),
while the pessimistic leader still invests (value 2, strictly below the Nash payoff of 3).

**Plan & Read.** [Implementation plan](plans/2B.md). `[BO99]` §3.6 and §§4.4–4.5.

### 2C Continuous games and variational inequalities

- [x] **Characterize Nash equilibria by a variational inequality.** For
  finitely many players, the [constrained game](GameTheoryLib/NormalForm/Constrained.lean)
  restricts deviations to each player's own action set. These sets can lie in
  different real Hilbert spaces, including Euclidean spaces. At a feasible
  profile $x$, assume each payoff is concave in the player's own action on
  its convex feasible set and differentiable in that action at $x_i$.

In [`NormalForm/ConcaveVI.lean`](GameTheoryLib/NormalForm/ConcaveVI.lean),
for positive weights $r_i$, set $F_i(x)=-r_i\nabla_i u_i(x)$ (`weightedGradient`).
The Nash characterization (`isNashEquilibrium_iff_solvesVI`) is

$$
x\text{ is Nash}\quad\Longleftrightarrow\quad
\langle F(x),y-x\rangle\ge 0 \quad \text{for every feasible }y.
$$

[Summing the individual first-order tests](GameTheoryLib/MathlibExtras/PiL2.lean)
gives the inequality. A deviation in one coordinate recovers that
[player's first-order test](GameTheoryLib/MathlibExtras/FirstOrder.lean), including at
the boundary. Strict monotonicity of $F$ gives at most one equilibrium
(`isNashEquilibrium_eq_of_strictlyMonotone`).

For nonempty closed action sets, assume these payoff conditions throughout
the product $K$. If $F$ is $m$-strongly monotone ($m>0$) and $L$-Lipschitz on $K$,
there is exactly one equilibrium (`existsUnique_isNashEquilibrium`).
For $\alpha>0$, the [projection inequality](GameTheoryLib/MathlibExtras/MetricProjection.lean)
identifies solutions of the variational inequality with [fixed points](GameTheoryLib/MathlibExtras/VariationalInequality.lean)
of $x\mapsto P_K(x-\alpha F(x))$. Nonexpansiveness gives the squared distance bound
with factor $1-2\alpha m+\alpha^2L^2$, which contracts for every $0<\alpha<2m/L^2$.

A Lipschitz bound and strong monotonicity are not needed for existence on compact sets.
In [`MathlibExtras/MonotoneVI.lean`](GameTheoryLib/MathlibExtras/MonotoneVI.lean), a continuous
monotone field on a nonempty compact convex set has a solution (`exists_solvesVI_of_monotone`).
Mathlib's Sion minimax theorem solves the inequalities at
finitely many test points, and compactness gives a common solution. A concave game with
such a field therefore has an equilibrium (`ConstrainedGame.exists_isNashEquilibrium_of_monotone`).

**Example.** For [coupled quadratic costs](GameTheoryLib/Examples/NormalForm/CoupledQuadratic.lean)
$a^2-(2+b)a$ and $b^2-(2-a)b$ on $[0,1]^2$, the unit-weight field has
modulus $2$ and Lipschitz constant $\sqrt{5}$.
The unique equilibrium is $(1,1/2)$, where $F=(-1/2,0)$ and every feasible
displacement has a nonpositive first component.
[Cyclic crowding](GameTheoryLib/Examples/NormalForm/CyclicCrowding.lean) on three sites has a monotone
field with $\langle F(x)-F(y),x-y\rangle=0$ for all $x,y$ and no potential. Its only solution
is the uniform distribution.

**Plan & Read.** [Implementation plan](plans/2C.md). `[FP03]` Vol. I, `[Min67]` (historical: `[Ros65]`).

### 2D Harmonic games and game decomposition

- [x] **Prove the orthogonal Hodge decomposition of finite normal-form games.**
  Under [`NormalForm/Decomposition/`](GameTheoryLib/NormalForm/Decomposition.lean),
  every finite game over fixed action sets `A : N → Type*` admits a
  [unique orthogonal decomposition](GameTheoryLib/NormalForm/Decomposition/Hodge.lean)
  (`hodge_add`, `existsUnique_hodgeDecomposition`, `isInternal_hodgeSubspace`)

$$
G = G_{\mathrm{pot}} + G_{\mathrm{harm}} + G_{\mathrm{nonstrat}}
$$

into normalized potential ($`\mathcal{P}_{\mathrm{norm}}`$), normalized harmonic
($`\mathcal{H}_{\mathrm{norm}}`$), and non-strategic ($\mathcal{N}$) components,
preserving both pure and mixed Nash equilibria when the non-strategic component
is dropped (`isNashEquilibrium_iff_strategic`,
`isNashEquilibrium_mixedExtension_iff_strategic`).

In [`PayoffSpace.lean`](GameTheoryLib/NormalForm/Decomposition/PayoffSpace.lean),
`PayoffSpace A ℝ` weights each player block by $h_i=|A_i|$ and provides
the bridge `StrategicGame.ofPayoff`. In
[`FlowGraph.lean`](GameTheoryLib/NormalForm/Decomposition/FlowGraph.lean),
`IsUnilateralEdge`, `PotentialSpace`, and skew-symmetric pairwise flows
`FlowSpace` count each unoriented edge once. The coboundary
operator `coboundary` ($\delta_0$) is adjoint to `divergence` ($`\delta_0^*`$,
`adjoint_coboundary`), giving $`(\mathrm{im}\,\delta_0)^\perp = \ker\delta_0^*`$
(`orthogonal_range_coboundary`).

In [`Subspaces.lean`](GameTheoryLib/NormalForm/Decomposition/Subspaces.lean),
own-action averaging `nonStrategicProj` realizes the orthogonal projection onto
$\mathcal{N} = \ker D$ (`starProjection_nonStrategicSubspace`), $D$ restricts to
an inner-product isometry on $\mathcal{N}^\perp$
(`inner_payoffDiff_of_mem_orthogonal`, `payoffDiffEquiv`),
$`\mathcal{P} = \mathcal{P}_{\mathrm{norm}} \sqcup \mathcal{N}`$ coincides with
`IsExactPotentialGame` (`mem_potentialSubspace_iff_isExactPotentialGame`), and
normalized harmonic games are characterized by $\sum_i h_i u_i(a) = 0$
(`mem_normalizedHarmonicSubspace_iff_sum_eq_zero`). In
[`Harmonic.lean`](GameTheoryLib/NormalForm/Decomposition/Harmonic.lean), extending
[`NormalForm/MixedStrategy.lean`](GameTheoryLib/NormalForm/MixedStrategy.lean)
with the general $N$-player `mixedExtension` and support optimality
(`isNashEquilibrium_mixedExtension_iff`), every finite harmonic game has the
uniform profile `StdSimplex.barycenter` as a mixed Nash equilibrium
(`isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic`).

**Example.** In [`Examples/NormalForm/HodgeDecomposition.lean`](GameTheoryLib/Examples/NormalForm/HodgeDecomposition.lean),
payoff-form Matching Pennies has $u_{\mathrm{pot}} = 0$,
$u_{\mathrm{nonstrat}} \equiv (1/2, 1/2)$, nonzero $u_{\mathrm{harm}}$, and
uniform mixed Nash equilibrium (`matchingPennies_uniform_nash`);
[two-route congestion](GameTheoryLib/Examples/NormalForm/TwoRoute.lean) inherits
Rosenthal's potential so $u_{\mathrm{harm}} = 0$ (`twoRoute_harmonicComponent`);
and the composite $2\times 2$ benchmark splits explicitly as
$2 u^{\mathrm{coord}} + u^{\mathrm{mp}} + \mathbf{1}$ with all three components
nonzero.

- [x] **C1a. Align the inner products and prove the Helmholtz decomposition.**
  The [Moore–Penrose inverse](GameTheoryLib/MathlibExtras/Pseudoinverse.lean)
  satisfies the four Penrose equations and is unique. The
  [general Helmholtz theorem](GameTheoryLib/MathlibExtras/Helmholtz.lean)
  splits edge flows into gradients, harmonic flows and triangle boundaries.
  On the [game graph](GameTheoryLib/NormalForm/Decomposition/Helmholtz.lean)
  every triangle changes one coordinate, so payoff differences have zero
  curl (`curl_comp_payoffDiff`). The theorem `pinv_payoffDiff` identifies
  the pseudoinverse with the weighted adjoint.
  The [asymmetric test](tests/DecompositionConsumer.lean) checks that the
  centered $2\times3$ example $(3M,-2M)$ is harmonic and $(M,-M)$ is not.

- [x] **C1b. Compute the Hodge components and dimensions.**
  [Normalization](GameTheoryLib/NormalForm/Decomposition/Subspaces.lean)
  gives a unique representative with the same payoff differences, and
  harmonicity is equivalent to zero total unilateral payoff loss at every
  profile. The [player operators](GameTheoryLib/NormalForm/Decomposition/Operators.lean)
  yield the same pseudoinverse blocks under both payoff products and compute
  $\phi=\Delta_0^\dagger\sum_i\Delta_{0,i}u_i$.
  [Kernel bases and rank-nullity](GameTheoryLib/NormalForm/Decomposition/Dimensions.lean)
  give Proposition 4.1, Corollary 5.1 and Theorem 5.4. The
  [bimatrix bridge](GameTheoryLib/NormalForm/Decomposition/Bimatrix.lean)
  proves (31) for normalized games with equal action counts. The
  [generalized rock-paper-scissors example](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  verifies all of Table 2, including the unit-stake specialization.

- [x] **C2. Characterize pure, mixed and correlated harmonic equilibria.**
  [Departure functions](GameTheoryLib/NormalForm/Correlated.lean) give the
  pairwise switch test and recover mixed Nash equilibrium for independent
  laws. [Harmonic indifference](GameTheoryLib/NormalForm/Decomposition/Harmonic.lean)
  makes the pure-equilibrium exception Haar-null with two active players.
  [Obedience equations](GameTheoryLib/NormalForm/Decomposition/HarmonicCE.lean)
  give the affine dimension bound and a nonproduct equilibrium in Theorem B.3.
  The [adjacent basis](GameTheoryLib/NormalForm/Decomposition/Bimatrix.lean),
  [matrix kernel test](GameTheoryLib/NormalForm/Decomposition/BimatrixCE.lean)
  and [generic rank](GameTheoryLib/NormalForm/Decomposition/GenericRank.lean)
  give the two-player results. The [worked examples](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  check all panels of Table B.1 and the need for genericity in Table 3.

- [x] **C3. Compare game subspaces and transfer equilibria.**
  The [zero-sum and identical-interest split](GameTheoryLib/NormalForm/Decomposition/ZeroSum.lean)
  gives all nine dimensions in Table 4 for $h\geq 1$.
  The [nearest potential and harmonic games](GameTheoryLib/NormalForm/Decomposition/NearPotential.lean)
  retain the nonstrategic component. [Payoff perturbation](GameTheoryLib/NormalForm/ApproximateNash.lean)
  transfers pure and mixed equilibrium bounds in either direction.
  [Pareto existence](GameTheoryLib/NormalForm/Pareto.lean) and
  [negative regret](GameTheoryLib/NormalForm/Decomposition/Efficiency.lean)
  show exactly when pure Nash and Pareto sets can coincide after a
  nonstrategic shift. The [examples](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  verify Tables 5–6 and the matching pennies obstruction.

- [x] **C4. Check the figures and map the journal results.**
  The [road-sharing and Battle of the Sexes examples](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  give every edge of Figures 1–2. The [paper module](GameTheoryLib/Papers/Candogan2011.lean)
  groups the 37 journal entries separately from the footnote and preprint.
  The [showcase](website/lib/papers.mjs) links each to its statement and proof.

**Plan & Read.** [Phase 2D](plans/2D.md), [C1a](plans/CMOP11-C1a.md),
[C1b](plans/CMOP11-C1b.md), [C2](plans/CMOP11-C2.md), [C3](plans/CMOP11-C3.md)
and [C4](plans/CMOP11-C4.md).
`[CMOP11]` §§1–6 and Appendices A–B, plus `[CMOP11-arXiv]` §5.3 with the
[correction to Theorem 5.9](plans/CMOP11-errata.md#pareto-optimality).

### 2E Recognizing and building exact potentials

- [x] **Test for an exact potential without guessing one.** For arbitrary player
  and action sets, a game has an exact potential
  [if and only if payoff changes cancel around every four-move cycle](GameTheoryLib/NormalForm/Potential/Exact.lean)
  (`isExactPotentialGame_iff_four_cycle`), equivalently around every closed path
  of unilateral moves (`isExactPotentialGame_iff_closed_path`). With finitely
  many players, the potential is unique up to a constant
  (`IsExactPotential.exists_eq_add_const`).
- [x] **Build potential games from their payoffs.** A function is an exact
  potential [if and only if each payoff is that function plus a dummy term](GameTheoryLib/NormalForm/Potential/Constructions.lean),
  which the player's own action does not affect (`isExactPotential_iff_exists_dummy`).
  Separable payoffs (`isExactPotential_sum_of_separable`) and symmetric pairwise
  interactions (`isExactPotential_of_symmetric_interactions`) have explicit
  potentials. Sums, scaling, and restricted or relabelled actions preserve exact
  potentials (`IsExactPotential.add`, `.smul`, `.comap`).
- [x] **Weighted potentials.** Payoff changes of player $i$ equal $w_i$ times the
  change in a [weighted potential](GameTheoryLib/NormalForm/Potential/Weighted.lean).
  For nonzero weights this is an exact potential of the game with player $i$'s payoff
  divided by $w_i$ (`isWeightedPotential_iff_isExactPotential`). With positive weights
  it is an ordinal potential (`IsWeightedPotential.isOrdinalPotential`).

For players $i\ne j$, let $i$ switch to $a$, $j$ switch to $b$, then $i$ and $j$
switch back, visiting $A\to B\to C\to D\to A$. The test asks that

$$
[u_i(B)-u_i(A)]+[u_j(C)-u_j(B)]+[u_i(D)-u_i(C)]+[u_j(A)-u_j(D)]=0.
$$

Payoffs take values in any additive commutative group, and no order is used.

A second characterization compares two players at a time. An exact potential exists
if and only if any players $i\ne j$ share an observation $g_{ij}=g_{ji}$ such that
$u_i-g_{ij}$ does not depend on $j$'s action
(`isExactPotentialGame_iff_symmetric_observations`).

**Examples.** Every [symmetric two-by-two game](GameTheoryLib/Examples/NormalForm/PotentialPrisonersDilemma.lean)
passes the test (`isExactPotentialGame`), including the prisoner's dilemma,
where mutual defection is the only equilibrium (`isNashEquilibrium_iff`).
Matching pennies fails it (`not_isExactPotentialGame_matchingPennies`).
In the [max-cut game](GameTheoryLib/Examples/NormalForm/MaxCut.lean), players pick a side and
collect the weights of their links to the other side. The weight of the cut is an
exact potential, and a cut is an equilibrium exactly when every player has at least
half of their link weight across it (`isNashEquilibrium_iff`).
Multiplying the two players' payoffs in a
[prisoner's dilemma](GameTheoryLib/Examples/NormalForm/WeightedPrisonersDilemma.lean) by two and
three leaves a weighted potential and no exact one.

**Plan & Read.** [Implementation plan](plans/2E.md). `[MS96]` §2 and `[LCS16]` §§2.3.2, 2.4.

### 2F Ordinal and best-response potentials

- [x] **Recognize ordinal potential games.** For arbitrary player and action sets,
  a game has an ordinal potential with values in some linear order
  [if and only if it has no weak improvement cycle](GameTheoryLib/NormalForm/Potential/Ordinal.lean)
  (`exists_isOrdinalPotentialGame_iff`). With countably many profiles, the
  potential can be rational or real (`isOrdinalPotentialGame_iff_of_countable`).
  With finitely many, it can count the profiles from which weak improvements arrive
  (`HasNoWeakImprovementCycle.isOrdinalPotential_ncard`).
- [x] **Best-response and pseudo-potentials.** A [best-response potential](GameTheoryLib/NormalForm/Potential/BestResponse.lean)
  has each player's best responses as its unilateral maximizers. For a
  pseudo-potential, unilateral maximizers are best responses, but there can be other
  best responses. A finite game with a pseudo-potential has a pure equilibrium
  (`IsPseudoPotential.exists_isNashEquilibrium`). Best-response play stops with a
  best-response potential (`IsBestResponsePotential.no_infinite_best_response_path`).
  With a pseudo-potential it stops when movers pick its maximizers
  (`IsPseudoPotential.no_infinite_path`).

A weak improvement is a unilateral move that does not lower the mover's payoff. In a
weak improvement cycle at least one move raises it strictly
(`HasNoWeakImprovementCycle` rules this out).

Ordinal potentials are best-response potentials, and best-response and generalized
ordinal potentials are pseudo-potentials. If a finite game has no best-response
cycle, counting the profiles from which best-response play arrives gives a
pseudo-potential (`isPseudoPotential_ncard`).

**Examples.** [Two small games](GameTheoryLib/Examples/NormalForm/PotentialClasses.lean) separate
the three classes. A prisoner's dilemma whose gains do not match has an ordinal
potential and no exact one. In the second game a single indifference closes a weak
improvement cycle, so only a generalized ordinal potential exists.
A [two-by-three game](GameTheoryLib/Examples/NormalForm/PseudoPotentialCycle.lean)
has a pseudo-potential and a cycle of four strict best responses. So Theorem 2.8 of
`[LCS16]` needs the restriction above. Counting profiles does not give a
pseudo-potential in this game, so Theorem 2.13 needs the assumption on cycles.

**Plan & Read.** [Implementation plan](plans/2F.md). `[VN97]`, `[Voo00]`, `[DHZ06]` and `[LCS16]` §§2.1.5, 2.1.6, 2.3.1.
As printed, Theorems 3.1 and 3.2 of `[Voo00]` fail for a game in which one player
[has no best response](GameTheoryLib/Examples/NormalForm/NoBestReply.lean), see the
[errata and proof notes](plans/Voo00-errata.md).

### 2G Potential games with continuous actions

- [x] **Find equilibria by maximizing a potential.** A pure equilibrium exists on
  [compact action spaces](GameTheoryLib/NormalForm/Potential/Concave.lean) when a
  generalized ordinal potential is upper semicontinuous
  (`exists_isNashEquilibrium_of_upperSemicontinuous`). For finitely many players
  and a concave ordinal potential, a profile where the potential is differentiable
  is an equilibrium if and only if it maximizes the potential
  (`isNashEquilibrium_iff_isMaxOn_potential`). Strict concavity then allows at
  most one equilibrium, and compact action sets give exactly one
  (`existsUnique_isNashEquilibrium_of_strictConcaveOn_potential`).
- [x] **Cross-derivative test.** On convex action sets in real normed spaces, equal
  cross-derivatives of the marginal payoffs
  [give an exact potential](GameTheoryLib/NormalForm/Potential/CrossDerivative.lean), also when
  constraints bind (`isExactPotentialGame_of_hasFDerivWithinAt`). On open convex sets and
  for twice continuously differentiable payoffs the condition is also necessary
  (`isExactPotentialGame_iff_cross_derivatives`).
- [x] **Approximate improvement.** If an exact potential is bounded above,
  [moves that each gain more than a fixed $`\varepsilon>0`$ must stop](GameTheoryLib/NormalForm/Potential/Approximate.lean)
  (`IsExactPotential.no_infinite_path`), so an $\varepsilon$-equilibrium exists
  (`IsExactPotential.exists_isApproxNashEquilibrium`). Bounded payoff gains with
  finitely many players bound the potential (`IsExactPotential.bddAbove_range`).

The first-order step is a [coordinate test](GameTheoryLib/MathlibExtras/PiL2.lean):
a concave function that is differentiable at a point is maximized there once no
change of a single coordinate increases it (`isMaxOn_pi_iff_forall_update`).

**Examples.** [Cournot competition](GameTheoryLib/Examples/NormalForm/Cournot.lean) with price
$a-b\sum_j q_j$ has an exact potential for any production costs. With $b>0$, convex
differentiable costs, and capacity limits it has exactly one equilibrium. With a
common marginal cost $c\le a$ and enough capacity, each of the $n$ firms produces
$(a-c)/(b(n+1))$ (`isNashEquilibrium_iff`).
The potential itself must be differentiable. In a
[two-player game](GameTheoryLib/Examples/NormalForm/ConcavePotentialTies.lean) on $[-1,1]^2$
with differentiable payoffs, $-|x-y|-(x^2+y^2)/4$ is a strictly concave ordinal
potential, yet every profile with $x=y$ is an equilibrium.
If player $i$ receives $x_i\sum_j A_{ij}x_j$, an exact potential exists
[if and only if $`A`$ is symmetric](GameTheoryLib/Examples/NormalForm/BilinearGame.lean)
(`BilinearGame.isExactPotentialGame_iff`).
Approximate improvement needs an exact potential. In a
[game](GameTheoryLib/Examples/NormalForm/UnboundedPotential.lean) with payoffs $\arctan(x-y)$ and $\arctan(y-x)$,
$x+y$ is an ordinal potential, but the players can gain $\pi/4$ with every move
forever and no $\varepsilon$-equilibrium exists for $\varepsilon<\pi/2$. So Theorem 2.7 of
`[LCS16]` does not hold for ordinal potentials.

**Plan & Read.** [Implementation plan](plans/2G.md). `[MS96]` §4 and `[LCS16]` §2.2.1.

### 2H Price of anarchy

- [x] **Bound the cost of every equilibrium.** In a
  [game that is $`(\lambda,\mu)`$-smooth](GameTheoryLib/NormalForm/Smoothness.lean) (`IsSmooth`) with $\mu<1$, a pure Nash equilibrium costs at most $\lambda/(1-\mu)$
  times any other profile (`IsSmoothAt.le_of_isNashEquilibrium`). The same bound holds
  for mixed equilibria (`IsSmoothAt.mul_iConvexComb_le_of_isNashEquilibrium`), and for
  $\varepsilon$-coarse correlated equilibria with an error of $\varepsilon$ per player
  (`IsSmoothAt.mul_iConvexComb_le_of_isApproxCCE`). In
  [repeated play](GameTheoryLib/Repeated/NoRegret/PriceOfAnarchy.lean) the error is the sum of
  the players' external regrets (`IsSmoothAt.mul_sum_iConvexComb_le`).
- [x] **Affine congestion games.** With costs $a_rn+b_r$ and $a_r,b_r\ge0$, a congestion game
  [is $`(5/3,1/3)`$-smooth](GameTheoryLib/NormalForm/Potential/AffineCongestion.lean)
  (`HasAffineCosts.isSmooth`). So every pure equilibrium costs at most $5/2$ times the
  optimum. In a finite game some pure equilibrium costs at most $8/5$ times the optimum
  (`HasAffineCosts.exists_isNashEquilibrium_socialCost_le`).

A strategic game maximizes payoffs, so the cost of player $i$ is $-u_i$. The game is
$(\lambda,\mu)$-smooth for an objective $C$ if, for all profiles $\sigma$ and $\tau$,

$$
\sum_i -u_i(\tau_i,\sigma_{-i})\le\lambda C(\tau)+\mu C(\sigma).
$$

The bounds only need this inequality at the profile $\tau$ used for comparison
(`IsSmoothAt`), and $C$ can be smaller than the sum of the costs.

**Example.** In a [cyclic congestion game](GameTheoryLib/Examples/NormalForm/CyclicCongestion.lean) with
three players and six resources, each player uses two resources of their own or three of
their neighbours'. Both unanimous choices are equilibria. They cost $6$ and $15$, and
$6$ is optimal, so $5/2$ is attained (`socialCost_neighbours_eq`).

**Plan & Read.** [Implementation plan](plans/2H.md). `[Rou15]` §§2–3 and 5.1, `[CK05a]` §3.1,
`[AAE05]` §3 and `[CK05b]` §§3–4. See the [notes on misprints](plans/CK05-errata.md).

### 2I Existence of Nash equilibria

- [x] **Prove Nash's theorem.** Every game with finitely many players and actions has a
  [Nash equilibrium in mixed strategies](GameTheoryLib/NormalForm/Existence.lean)
  (`StrategicGame.exists_isNashEquilibrium_mixedExtension`).

The same file proves a more general result. Let there be finitely many players, and let the action sets be nonempty,
compact and convex. If payoffs are continuous and each payoff is concave in the own action, then a Nash
equilibrium exists (`ConstrainedGame.exists_isNashEquilibrium_of_concaveOn`). Payoffs do not have to be
differentiable, and the gradient field of 2C does not have to be monotone.

The proof needs [Brouwer's fixed-point theorem](GameTheoryLib/MathlibExtras/Brouwer.lean), which compares
the volume of a ball with the volume of its image. A corollary is
[Ky Fan's inequality](GameTheoryLib/MathlibExtras/KyFan.lean) on a nonempty compact convex set: if $\psi(x,y)$ is continuous in $x$ and quasiconcave in $y$, and $\psi(x,x)\le0$, then some
$x$ in the set satisfies $\psi(x,y)\le0$ for all $y$ in the set. For equilibria, $\psi(x,y)$ is the sum of
the gains of all players from their own deviations, a function used by `[Ros65]`. It also gives
solutions of variational inequalities for all continuous fields on compact convex sets
(`exists_solvesVI_of_isCompact`).

**Example.** Two players [choose a number](GameTheoryLib/Examples/NormalForm/LargestNumber.lean), and the
larger number wins. There is no equilibrium in mixed strategies with finite support, so the theorem needs
finitely many actions.

**Plan & Read.** [Implementation plan](plans/2I.md). `[MSZ20]` §§5.1 and 5.3, `[FP03]` §2.2,
`[Ros65]` Theorem 1, for independent action sets.

### 2J Continuous games and fixed points in infinite dimension

- [x] **Prove Glicksberg's theorem.** Let finitely many players have nonempty compact metrizable spaces of
  actions and continuous payoffs. Then there is a
  [Nash equilibrium in mixed strategies](GameTheoryLib/NormalForm/ContinuousGames.lean)
  (`StrategicGame.exists_isNashEquilibrium_measureExtension`). A mixed strategy is a Borel probability
  measure. For bounded measurable payoffs, it is enough to check deviations to pure actions
  (`StrategicGame.isNashEquilibrium_measureExtension_iff`).
- [x] **Prove the fixed-point theorems for compact convex sets in infinite dimension.** In a locally convex
  Hausdorff space, there are the theorems of
  [Kakutani–Fan–Glicksberg](GameTheoryLib/MathlibExtras/KakutaniFan.lean) for set-valued maps
  (`exists_mem_of_isClosed_graph`) and of Schauder–Tychonoff for continuous maps
  (`exists_fixedPoint_of_isCompact_of_locallyConvexSpace`).
- [x] **Apply them to probability measures.** On a nonempty compact metrizable space, every continuous map from the
  [probability measures](GameTheoryLib/MathlibExtras/ProbabilityMeasureFixedPoint.lean) to themselves has a
  fixed point (`exists_fixedPoint_probabilityMeasure`). For payoff functions that depend continuously on the
  measures, there are measures that are best replies to each other (`exists_forall_integral_le`). With one
  measure, this is an equilibrium of a large population with a continuous set of actions.
- [x] **Prove [Berge's maximum theorem](GameTheoryLib/MathlibExtras/Berge.lean).** Maximize a continuous
  function over compact feasible sets that are upper and lower hemicontinuous. The maximum is continuous
  (`continuousAt_sSup_image`), and the set of maximizers is upper hemicontinuous
  (`upperHemicontinuousAt_setOf_isMaxOn`).

**Plan & Read.** [Implementation plan](plans/2J.md). `[AB06]` ch. 17, `[FT91]` §1.3 (historical: `[Gli52]`).

### 2K Monotone best responses

- [x] **Prove uniqueness and convergence for standard best responses.** Let actions be nonnegative numbers and let the
  best-response map be monotone and scalable, $`g(\alpha x)<\alpha g(x)`$ for $\alpha>1$. Then there is
  [at most one equilibrium](GameTheoryLib/NormalForm/StandardBestResponse.lean)
  (`StrategicGame.isNashEquilibrium_eq_of_isStandard`). It exists if and only if $g(y)\le y$ for some $y$, and
  best-response play converges to it (`StrategicGame.tendsto_iterate_of_isStandard`). Bounded actions always give
  exactly one equilibrium. The [fixed-point theorem](GameTheoryLib/MathlibExtras/StandardFunction.lean) does not
  assume continuity.
- [x] **Prove that supermodular games have a greatest and a least pure equilibrium.** Action sets are
  [compact lattices](GameTheoryLib/NormalForm/Supermodular.lean), and payoffs are upper semicontinuous in the own
  action (`IsSupermodular.exists_isGreatest_isNashEquilibrium`, `IsSupermodular.exists_isLeast_isNashEquilibrium`).
  The greatest equilibrium rises if payoffs reward higher actions more
  (`IsSupermodular.exists_isNashEquilibrium_ge`). Two-player submodular games also have a pure equilibrium, but
  [three players](GameTheoryLib/Examples/NormalForm/CyclicSubmodular.lean) can have none.
- [x] **Solve the [water-filling](GameTheoryLib/MathlibExtras/WaterFilling.lean) problem.** For a nonempty finite
  set of channels with $\alpha_i>0$ and a positive budget, the unique maximizer of
  $`\sum_i\log(\alpha_i+x_i)`$ is $`x_i=\max(\nu-\alpha_i,0)`$ (`isMaxOn_sum_log_iff_exists`).

**Examples.** In [energy-efficient power control](GameTheoryLib/Examples/NormalForm/PowerControl.lean), assume positive
gains, rates and noise power, with efficiency peaking at $\beta$ as in `IsPeak`. Without power limits, $K\ge 1$ users
have an equilibrium if and only if $(K-1)\beta<1$. With positive limits there is exactly one equilibrium. In
[power allocation over parallel channels](GameTheoryLib/Examples/NormalForm/PowerAllocation.lean) with positive gains
and noise powers, the equilibria are exactly the maximizers of a concave potential. With positive budgets and at
least one channel, each user's best response is given by water-filling.
[Price competition](GameTheoryLib/Examples/NormalForm/PriceCompetition.lean)
with substitutes is supermodular.

**Plan & Read.** [Implementation plan](plans/2K.md). `[LT11]` §§2.2.4, 2.3.2, 7.3 and 8.2–8.3 with the
[errata](plans/LT11-errata.md), `[BV04]` Example 5.2.

### 2L Rationalizable strategies and perfect equilibria

- [x] **Compare rationalizable strategies with iterated elimination.** The
  [rationalizable strategies](GameTheoryLib/NormalForm/Rationalizable.lean) are the largest sets in which every strategy is a
  best reply to an independent belief on these sets. If beliefs can be correlated, then in a finite game they are exactly
  the strategies that survive the iterated elimination of strategies that are strictly dominated by a mixed strategy
  (`StrategicGame.mem_correlatedRationalizable_iff`). With two players, both notions agree
  (`TwoPlayerGame.mem_rationalizable_iff`). Strategies that are used in a mixed equilibrium are rationalizable
  (`StrategicGame.IsNashEquilibrium.mem_rationalizable`).
- [x] **Prove that perfect equilibria exist.** A [perfect equilibrium](GameTheoryLib/NormalForm/Perfect.lean) is a limit of
  equilibria of perturbed games, in which every action has a small positive probability. Every finite game has one
  (`StrategicGame.exists_isPerfectEquilibrium`). It is a Nash equilibrium and never uses an action that is weakly
  dominated by a mixed strategy (`StrategicGame.IsPerfectEquilibrium.weights_eq_zero`). A profile is perfect if and only if
  it is a best reply to each profile of a sequence that converges to it and in which everybody uses all actions
  (`StrategicGame.isPerfectEquilibrium_iff`).

**Examples.** With [three players](GameTheoryLib/Examples/NormalForm/CorrelatedOpponents.lean), a strategy can survive the
iterated elimination without being rationalizable. In
[a deal that needs both players](GameTheoryLib/Examples/NormalForm/NothingToLose.lean), to refuse is an equilibrium, but the
only perfect equilibrium is to agree.

**Plan & Read.** [Implementation plan](plans/2L.md). `[MSZ20]` §§5.4, 5.8 and 7.3 (historical: `[Ber84]`, `[Pea84]`, `[Sel75]`).

### 2M The order of elimination

- [x] **Show when the order of elimination matters.** Dominated actions can be removed
  [one at a time or together](GameTheoryLib/NormalForm/EliminationOrder.lean).
  - For strict dominance, all orders that end lead to the same actions
    (`StrategicGame.IsStrictEliminationResult.unique`). These are the actions that survive the simultaneous
    elimination.
  - For weak dominance, no order creates new equilibria (`StrategicGame.isNashEquilibrium_of_eliminatesWeakly`).
- [x] **Reach the equilibrium by best replies.** Let players take turns with best replies, such that nobody waits
  forever. In a finite game that is solved by strict dominance, they reach the equilibrium after finitely many steps and
  stay there (`StrategicGame.IsDominanceSolvable.exists_forall_eq_of_bestReplyPath`). Moves that are only improvements can
  [go in circles](GameTheoryLib/Examples/NormalForm/MatchingPenniesExit.lean).

**Example.** In a [game with three rows and columns](GameTheoryLib/Examples/NormalForm/WeakDominance.lean), two orders of
the elimination of weakly dominated actions leave two different profiles.

**Plan & Read.** [Implementation plan](plans/2M.md). `[MSZ20]` §§4.5, 4.7 and 4.11 and Exercise 4.10.

### 2N Perfect equilibria of two-player games

- [x] **Find beliefs in which everything is possible.** If no mixed strategy weakly dominates a mixed strategy, then it is a
  [best reply to a belief](GameTheoryLib/NormalForm/Undominated.lean) that gives every profile of the others a positive
  probability (`StrategicGame.exists_pos_belief_of_not_weaklyDominates`).
- [x] **Recognize perfect equilibria without limits.** In a finite two-player game, the perfect equilibria are the Nash
  equilibria in which no strategy is weakly dominated by a mixed strategy (`TwoPlayerGame.isPerfectEquilibrium_iff`).
  One direction holds for any number of players (`StrategicGame.IsPerfectEquilibrium.not_weaklyDominates`).

**Example.** With three players, an equilibrium without weakly dominated strategies
[need not be perfect](GameTheoryLib/Examples/NormalForm/TwoMistakes.lean). One player only gains if both opponents make a
mistake, and loses if one of them does.

**Plan & Read.** [Implementation plan](plans/2N.md). `[MSZ20]` §7.3 and Exercise 7.27.

### 2O Weakly acyclic games

- [x] **Reach an equilibrium step by step.** In a [weakly acyclic game](GameTheoryLib/NormalForm/WeaklyAcyclic.lean), some
  path of improvements by single players leads from every profile to a pure Nash equilibrium
  (`StrategicGame.IsWeaklyAcyclic`). For `IsWeaklyAcyclicUnderBestReplies`, each step has to be a best reply. This
  holds in finite games with a generalized ordinal potential or a best-response potential.
- [x] **Let chance choose the path.** If each step that improves has a positive probability, then the play ends in a Nash
  equilibrium with probability one from every start if and only if the finite game is weakly acyclic
  (`isWeaklyAcyclic_iff_ae_eventually`). The same holds for best replies
  (`isWeaklyAcyclicUnderBestReplies_iff_ae_eventually`). Both follow from a result on
  [random walks](GameTheoryLib/MathlibExtras/AbsorbingChain.lean).

**Example.** Sometimes only the [second-best reply](GameTheoryLib/Examples/NormalForm/SecondBest.lean) leads to the
equilibrium. The game is weakly acyclic, but players who switch to best replies play matching pennies forever. This
contradicts a theorem in the textbook.

**Plan & Read.** [Implementation plan](plans/2O.md). `[LT11]` §5.2.2 with the [errata](plans/LT11-errata.md).

### 2P How equilibria depend on the payoffs

- [x] **Take limits.** A limit of mixed Nash equilibria is an equilibrium of the
  [limit game](GameTheoryLib/NormalForm/EquilibriumManifold.lean) (`StrategicGame.isNashEquilibrium_of_tendsto`). If the
  payoffs change a little, then each equilibrium of the new game is close to one of the old game
  (`upperHemicontinuous_isNashEquilibrium`).
- [x] **The theorem of Kohlberg and Mertens.** For finite action sets, consider all pairs of a payoff function and
  one of its equilibria. This set is homeomorphic to the space of all payoff functions
  (`nonempty_equilibriumManifold_homeomorph`). In particular, a path of games and equilibria connects any two equilibria of any two
  games (`contractibleSpace_equilibriumManifold`).

**Example.** Two players receive $t$ if both [take part in a project](GameTheoryLib/Examples/NormalForm/TippingPoint.lean). For $t = 0$,
every profile is an equilibrium. For each $t > 0$, only two of them are left.

**Plan & Read.** [Implementation plan](plans/2P.md). `[MSZ20]` §5.10 and Exercise 5.86 (historical: `[KM86]`).

### 2Q Proper equilibria

- [x] **Compare mistakes.** In a [proper equilibrium](GameTheoryLib/NormalForm/Proper.lean), players can make mistakes, but a worse
  action is much less likely than a better one. Every proper equilibrium is perfect
  (`IsProperEquilibrium.isPerfectEquilibrium`).
- [x] **Myerson's theorem.** Every finite game has a proper equilibrium (`exists_isProperEquilibrium`).

**Example.** Two players can agree to a deal, refuse it, or [do harm to both](GameTheoryLib/Examples/NormalForm/CostlyMistake.lean). If they
fear this harm, it is a perfect equilibrium that both refuse. In the only proper equilibrium, both agree.

**Plan & Read.** [Implementation plan](plans/2Q.md). `[BO99]` §3.5.5 (historical: `[Mye78]`).

### 2R Rules that lead to a goal

- [x] **Only monotonic goals.** A planner writes the [rules of a game](GameTheoryLib/NormalForm/Implementation.lean) but does not know the
  payoffs. Suppose that the equilibria always give exactly the good outcomes. Then a good outcome stays good if no player starts to like another
  outcome better (`Mechanism.Implements.isMaskinMonotonic`).
- [x] **Maskin's theorem.** With three or more players, such rules exist for every monotonic goal without a veto
  (`IsMaskinMonotonic.implements_maskinMechanism`, `exists_implements_iff_isMaskinMonotonic`).
- [x] **Efficiency.** With three or more players, there are rules whose equilibria give exactly the outcomes that cannot be improved for all
  players (`implements_weaklyEfficient`).

**Example.** King Solomon wants to give a child to its [true mother](GameTheoryLib/Examples/NormalForm/TwoMothers.lean). This goal is not
monotonic, so no rules lead to it in every equilibrium.

**Plan & Read.** [Implementation plan](plans/2R.md). `[Palf02]` §2.1 (historical: `[Mas99]`).

### 2S Votes over options on a line

- [x] **Black's theorem.** The options lie on a line, and each voter likes them less with the distance from a
  [favorite option](GameTheoryLib/NormalForm/SinglePeaked.lean) on each side. An option does not lose any direct vote if and only if it is a
  median of the favorite options (`isWeakCondorcetWinner_iff_isMedian`). There is always a median.
- [x] **No reason to lie.** If the $k$-th smallest report is chosen, then no group of voters can gain by false reports
  (`IsKthPeak.exists_le_of_group`, `isBestResponse_kthPeakMechanism`).
- [x] **Two parties.** Two parties that want more votes than the other one are in an equilibrium if and only if both choose a median
  (`isSaddlePoint_partyGame_iff`).

**Example.** Three people choose the temperature of a room. If the [average](GameTheoryLib/Examples/NormalForm/AverageVote.lean) of their
reports is chosen, then one of them gains by a false report. With the median, the truth is an equilibrium.

**Plan & Read.** [Implementation plan](plans/2S.md). `[Mou94]` §§1.3 and 2.2, and `[GT92]` §4.1.

### 2T Hidden actions

- [x] **Contracts.** A principal hires an [agent](GameTheoryLib/NormalForm/Contract.lean) and sees only the output, not the action. If the agent is
  neutral to risk, then the principal can sell the output for a fixed fee and loses nothing (`IsFirstBest.isSecondBest_fee`). If the agent does
  not like risk and prefers another action at each constant wage, then the principal loses something (`IsSecondBest.principalPayoff_lt`).
- [x] **Partnerships.** [Partners](GameTheoryLib/NormalForm/Partnership.lean) choose efforts and share the output. Let the efforts matter only
  through one number, and let more effort be costly for some partner. Then no way to share the whole output makes efficient efforts an equilibrium
  (`IsEfficient.marginal_cost_eq_zero`).
- [x] **Increasing shares.** If more effort makes high outputs more likely, then the shares cannot all increase with the output
  (`IsEfficient.exists_not_monotone`).

**Example.** [Relays](GameTheoryLib/Examples/NormalForm/SharedRelays.lean) share the reward for a delivered message. With equal shares, each of $n$
relays chooses only the share $1 / n$ of the efficient effort. No other way to share gives efficient efforts.

**Plan & Read.** [Implementation plan](plans/2T.md). `[DR94]` §§2.1, 3 and 5.1.

### 2U Phantom voters

- [x] **No cycles.** If all voters have a favorite option on a line and like the others less with the distance on each side, then the
  [majority](GameTheoryLib/NormalForm/SinglePeaked.lean) has no cycles (`MajorityPrefers.trans`).
- [x] **All rules without a reason to lie.** Voters report their favorite options, and a rule chooses an option. The rules in which no voter can
  gain by a false report are given by [a number for each group](GameTheoryLib/NormalForm/PhantomVoters.lean) of voters
  (`isStrategyproof_iff_exists_eq_sup`). In these rules, no group can gain together (`IsStrategyproof.exists_le_of_group`).
- [x] **Moulin's theorem.** If such a rule treats all $n$ voters in the same way, then it is the median of all votes and $n + 1$ fixed votes, called
  phantom voters (`isStrategyproof_and_isAnonymous_iff`). If each option can win, then $n - 1$ fixed votes are enough
  (`isStrategyproof_and_isAnonymous_and_surjective_iff`).

**Example.** If all $n - 1$ fixed votes are for the [present state](GameTheoryLib/Examples/NormalForm/StatusQuo.lean), then the group only leaves it
when all members want to go in the same direction.

**Plan & Read.** [Implementation plan](plans/2U.md). `[Mou94]` §§1.3 and 2.2.

### 2V More pay for a higher output

The setting is that of 2T. The principal is neutral to risk, and the agent does not like risk.

- [x] **Existence.** For finitely many actions, a [second-best contract](GameTheoryLib/NormalForm/IncentivePay.lean) exists as soon as the agent
  accepts some contract (`exists_isSecondBest`).
- [x] **The pay follows the evidence.** If one output speaks more for the wanted action than another output, against each other action, then it
  pays at least as much (`IsSecondBest.pay_le`).
- [x] **The highest effort.** Let higher outputs always speak more for higher efforts. If the principal wants the highest effort, then the pay
  increases with the output (`IsSecondBest.monotone_of_forall_le`).
- [x] **Each effort.** This also holds for the other efforts, if more effort costs the agent more and more, and has a decreasing effect
  (`IsSecondBest.monotone`).

**Example.** The highest output of a [relay](GameTheoryLib/Examples/NormalForm/LuckyOutput.lean) can also be luck. The high power makes high outputs
more probable, but the best contract pays more for the output in the middle than for the highest one.

**Plan & Read.** [Implementation plan](plans/2V.md). `[DR94]` §3.

### 2W Shares that work

The partners of 2T share the output. There, all efforts have the same effect, and no shares of the whole output work.

- [x] **Different effects.** Partners can choose [balanced shares](GameTheoryLib/NormalForm/PartnershipShares.lean) with any marginal payments if and
  only if each effort has an effect, and two partners have different effects (`forall_exists_share_iff`).
- [x] **An equilibrium.** Let the probabilities of the outputs be linear in the effort of each partner. If two partners have different effects, then
  some way to share the whole output makes efficient efforts an equilibrium (`IsEfficient.exists_isNashEquilibrium`).
- [x] **Two partners and three outputs.** The probabilities do not have to be linear if the ratios of the marginal probabilities move in the right
  directions (`IsEfficient.exists_isNashEquilibrium_of_ratio`).

**Example.** One sender works for the basic layer of a [video](GameTheoryLib/Examples/NormalForm/LayeredVideo.lean), and another one for the
additional layer. If each of them gets the value of the own layer, then the efficient efforts are an equilibrium. With equal shares, they are not.

**Plan & Read.** [Implementation plan](plans/2W.md). `[DR94]` §5.1.

### 2X Voting for several candidates

Each voter names some candidates, and the candidates with the most votes win. With approval voting, any number of names is possible.

- [x] **Good ballots.** A voter does not know the other votes. We find all [ballots](GameTheoryLib/NormalForm/ApprovalVoting.lean) that are not
  dominated, for each fixed set of permitted ballot sizes (`isAdmissibleBallot_iff`). With approval voting, they name all best candidates and no
  worst one (`isAdmissibleBallot_approvalSystem_iff`).
- [x] **Honest voters.** A voter is indifferent between candidates on the same [level](GameTheoryLib/NormalForm/ApprovalLevels.lean). With at most
  three levels, all these ballots of approval voting are sincere. With two levels, there is only one such ballot. No other system always has these
  properties.
- [x] **The right winners.** If all voters have two levels, then approval voting [elects](GameTheoryLib/NormalForm/ApprovalElection.lean) exactly the
  candidates that do not lose a direct vote (`mem_electionWinners_iff_isWeakCondorcetWinner`). Every other system can fail here.

**Example.** For three [voters](GameTheoryLib/Examples/NormalForm/HonestBallots.lean), approval voting always elects the candidate that wins all direct
votes. With one name for each voter, the votes can be split between three candidates.

**Plan & Read.** [Implementation plan](plans/2X.md). `[Bra94]` §§3–4.

### 2Y The veto power of groups

Some coalitions can force the outcome to be in a set of options. An option is stable if no coalition can force an option that all its members like
better.

- [x] **When is there a stable option?** If the [veto power](GameTheoryLib/NormalForm/VetoPower.lean) is convex, then there is one for all preferences
  (Peleg's theorem, `IsConvexEffectivity.effectivityCore_nonempty`). Ties are allowed.
- [x] **Weights and prices.** Let each member have a weight and each option a price, and let a coalition veto what it can pay for. This is always stable
  (`effectivityCore_additiveEffectivity_nonempty`).
- [x] **Small groups keep some power.** There is always an option `a` such that a share `s` of the members never agrees that more than a share `1 - s` of
  the options is better than `a` (`exists_minority_principle`).
- [x] **Rules of a game.** The outcomes of strong equilibria are stable (`Mechanism.IsStrongEquilibrium.outcome_mem_effectivityCore`). If the rules
  always have a strong equilibrium, then a coalition can force a set, or the others can keep the outcome out of it
  (`Mechanism.effectivity_iff_not_compl`).

**Example.** Ten users choose a [power level](GameTheoryLib/Examples/NormalForm/PowerLevels.lean) for their channel. Six like low levels, and four like
high levels. A majority vote leads to the lowest level. Exactly one level respects both groups.

The [veto core](GameTheoryLib/ExtensiveForm/VetoCore.lean) of 6I is a special case of these stable options (`vetoCore_eq_effectivityCore`).

**Plan & Read.** [Implementation plan](plans/2Y.md). `[Mou94]` §§4.1 and 4.4.

### 2Z Two sellers choose places and prices

Customers live evenly along a line. Two sellers have places on this line and ask prices. A customer also pays for the way to the seller.

- [x] **The same place.** Then both [prices](GameTheoryLib/NormalForm/LocationGame.lean) are zero (`isPriceEquilibrium_self_iff`).
- [x] **Costs with the square of the distance.** There is exactly one equilibrium of the prices for all places
  (`existsUnique_isPriceEquilibrium_quadratic`).
- [x] **Which places do the sellers choose?** With these costs, they choose the two ends of the line (`places_with_prices_are_ends_iff`). More distance means less
  competition.
- [x] **Costs with the distance itself.** This is [Hotelling's model](GameTheoryLib/NormalForm/HotellingLine.lean). Here an equilibrium of the prices
  needs places that are far enough from each other. The theorem gives the exact condition and the prices (`isPriceEquilibrium_linear_iff`). If both
  sellers have the same distance to their ends, then this distance can be at most one quarter (`exists_isPriceEquilibrium_symmetric_iff`).

**Example.** Two providers place one [base station](GameTheoryLib/Examples/NormalForm/TwoStations.lean) each along a street.

**Plan & Read.** [Implementation plan](plans/2Z.md). `[GT92]` §§2.1.1 and 2.2.2.

### 2AA Many sellers who only choose a place

This continues 2Z, but all prices are equal and fixed. Each customer goes to the nearest seller. Sellers at the same place share their customers.

- [x] **When are the places stable?** There is an exact [condition](GameTheoryLib/NormalForm/PlacesOnLine.lean) for any number of sellers
  (`isNashEquilibrium_placesGame_iff`). At most two sellers have the same place, and the first and the last seller are never alone.
- [x] **How many sellers?** There is an equilibrium for all [numbers of sellers](GameTheoryLib/NormalForm/PlacesOnLineCount.lean) except three
  (`exists_isNashEquilibrium_places_iff`).
- [x] **Small numbers.** Two sellers meet in the middle. Four sellers are in pairs at `1 / 4` and `3 / 4`. With five sellers, one more is in the middle
  between two pairs (`isNashEquilibrium_two_iff`, `isNashEquilibrium_four_iff`, `isNashEquilibrium_five_iff`).

**Example.** For six [radio stations](GameTheoryLib/Examples/NormalForm/SixStations.lean), there are infinitely many equilibria. The list of conditions in
the source is not enough for an equilibrium.

**Plan & Read.** [Implementation plan](plans/2AA.md). `[GT92]` §4.1.

### 2AB Random access to one channel

Several transmitters share one channel. If two of them transmit at the same time, then both packets are lost. Each user decides by chance, and a
collision has a cost.

- [x] **All equilibria.** One user has the channel alone, or a [group of users](GameTheoryLib/Examples/NormalForm/RandomAccess.lean) transmits by chance.
  There is an explicit formula, also for users with different costs (`RandomAccess.isAccessEquilibrium_iff`).
- [x] **How many?** For `K` equal users, there are exactly [`2 ^ K - 1`](GameTheoryLib/Examples/NormalForm/RandomAccessCount.lean) equilibria
  (`RandomAccess.ncard_isNashEquilibrium`).
- [x] **How good are they?** A group of at least two users gains nothing on average (`RandomAccess.payoff_eq_zero`). Only the equilibria with one active
  user are Pareto optimal (`RandomAccess.isParetoOptimal_iff`).
- [x] **Which one is stable?** In a large population, exactly [one rate](GameTheoryLib/Examples/NormalForm/RandomAccessStability.lean) is evolutionarily
  stable, and the replicator dynamics lead to it (`RandomAccess.isEvolutionarilyStable_iff`, `RandomAccess.tendsto_replicator`).
- [x] **The best common rate.** If all users agree on one rate, then at least `1 / e` of the time slots can be successful (`RandomAccess.throughput_le`,
  `RandomAccess.exp_neg_one_le_throughput`).

**Plan & Read.** [Implementation plan](plans/2AB.md). `[LT11]` §9.2.

### 2AC Which channel to use

Several users share some channels. A user is successful if nobody else chooses the same channel.

- [x] **Pure equilibria.** The users are in [equilibrium](GameTheoryLib/Examples/NormalForm/ChannelChoice.lean) if and only if each user is alone or each
  channel is used (`ChannelChoice.isNashEquilibrium_pure_iff`). With more users than channels, a pure equilibrium uses all channels but one with
  success, and this is the best possible number (`ChannelChoice.sum_payoff_le`, `ChannelChoice.exists_sum_payoff_eq`).
- [x] **All users choose all channels.** There is only one such equilibrium, and all channels have the same probability
  (`ChannelChoice.isNashEquilibrium_iff_uniform`).
- [x] **Two channels.** We find [all mixed equilibria](GameTheoryLib/Examples/NormalForm/TwoChannels.lean). Either each channel has a user who always
  chooses it, or all users toss a coin (`ChannelChoice.isNashEquilibrium_two_iff`). For three users, the payoffs of all equilibria follow
  (`ChannelChoice.exists_isNashEquilibrium_payoff_iff`).

**Plan & Read.** [Implementation plan](plans/2AC.md). `[LT11]` §9.3.

### 2AD A price for power

This continues the power control of 2K. Without a price, all users of a channel use too much power. Now each user [pays for each unit of
power](GameTheoryLib/Examples/NormalForm/PowerPricing.lean). The success rate is concave for all possible ratios.

- [x] **Existence.** The game is supermodular, so it has an equilibrium for all prices (`PowerControl.isSupermodular_pricedGame`,
  `PowerControl.exists_isNashEquilibrium_priced`).
- [x] **Uniqueness.** With positive prices, there is exactly one equilibrium (`PowerControl.existsUnique_isNashEquilibrium_priced`). The source does not
  prove this. If prices go up, then no user uses more power (`PowerControl.IsNashEquilibrium.le_of_price_le`).
- [x] **The right prices.** Take the powers that are best for all users if they have the same received power. With an explicit price for each user,
  these powers are the only equilibrium (`PowerControl.isNashEquilibrium_cooperationPrice_iff`). Then each user has a higher payoff than without prices,
  if we do not count the payments (`PowerControl.efficiency_lt_of_isTarget`).

**Plan & Read.** [Implementation plan](plans/2AD.md). `[LT11]` §7.4.

### 2AE Licenses for a patent

An inventor has a patent that makes a product cheaper. The inventor [sells licenses to equal firms](GameTheoryLib/Examples/NormalForm/Licensing.lean),
and then the firms choose their quantities. Let `K` be the number of licensed firms for which the price falls to the old cost.

- [x] **The quantities.** For each set of licensed firms, there is exactly one equilibrium (`Licensing.isNashEquilibrium_iff`). If there are at least
  `K` licenses, then the other firms stop. This uses a new theorem about [quantities with different
  costs](GameTheoryLib/Examples/NormalForm/Cournot.lean) (`Cournot.isNashEquilibrium_linear_iff`).
- [x] **An auction.** We find the best number of licenses in all cases (`Licensing.auctionRevenue_eq_iff`, `Licensing.auctionRevenue_eq_sq_iff`,
  `Licensing.auctionRevenue_lt_all`, `Licensing.auctionRevenue_lt_one`).
- [x] **A fixed fee.** We say which firms buy a license in an equilibrium (`Licensing.isNashEquilibrium_feeGame_iff`). A license is worth at most as much
  as in an auction (`Licensing.feeValue_le_licenseValue`).
- [x] **A payment for each unit.** An auction is better if `K` is an integer or large (`Licensing.royaltyRevenue_lt_auctionRevenue`), but not always
  (`Licensing.auctionRevenue_lt_royaltyRevenue`).
- [x] **The best possible revenue.** If `K` is an integer and not too large, then an auction gives the inventor the largest profit that all firms can
  have together (`Licensing.industryProfit_le`).

**Plan & Read.** [Implementation plan](plans/2AE.md). `[Kam92]` §§2, 3, 5 and 7.

### 2AF Users who only need a minimum quality

Often, a user of a network does not look for the best quality, but only needs a minimum. A [satisfaction
equilibrium](GameTheoryLib/NormalForm/Satisfaction.lean) gives each player what this player needs. When does it exist, and how do the users find it?

- [x] **The satisfaction game.** Satisfied players get one, and all others get zero. We compare its Nash equilibria with the satisfaction equilibria
  (`StrategicGame.isNashEquilibrium_satisfactionGame_iff`).
- [x] **Power control.** We say [exactly which signal qualities](GameTheoryLib/Examples/NormalForm/ServiceDemands.lean) are possible at the same time
  (`ServiceDemands.exists_power_iff`). There is a smallest solution (`ServiceDemands.isLeast_leastPower`), and the users find it step by step
  (`ServiceDemands.tendsto_iterate_targetPower`).
- [x] **Random access.** For equal needs, we find the largest success rate that all users can have (`ServiceDemands.exists_access_iff`). The set of
  possible rates is not convex (`ServiceDemands.not_convex_successRates`).
- [x] **The choice of a channel.** All users can be satisfied if and only if there is [enough space](GameTheoryLib/Examples/NormalForm/ChannelLoads.lean)
  (`ChannelLoads.exists_isSatisfactionEquilibrium_iff`). Then a few moves by single users are enough (`ChannelLoads.length_le_excess`), and random moves
  also succeed (`ChannelLoads.ae_eventually_isSatisfactionEquilibrium`).

**Plan & Read.** [Implementation plan](plans/2AF.md). `[LT11]` §§1.5.4.11, 6.8 and 9.2.1.6.

### 2AG How do users of a shared channel find a solution?

In 2AF, users of a shared channel need a minimum success rate. Here each user has an own need. All users
[adjust their probabilities](GameTheoryLib/Examples/NormalForm/AccessAdjustment.lean) again and again: each takes the smallest one that is enough at present.

- [x] **The smallest solution.** If the needs are possible, then one solution is the smallest for each user
  (`AccessAdjustment.exists_isLeast_accessSolution`).
- [x] **The users find it** if they start at or below this solution, for example with zero (`AccessAdjustment.tendsto_adjust`).
- [x] **A bad start.** If two users with small needs start with high probabilities, then they can always transmit after one step. Then
  nobody is successful any more (`AccessAdjustment.adjust_iterate_crowded`).
- [x] **Two users.** Their needs are possible if and only if $\sqrt{\rho_1} + \sqrt{\rho_2} \le 1$ (`AccessAdjustment.exists_two_users_iff`).

**Plan & Read.** [Implementation plan](plans/2AG.md). `[LT11]` §9.2.1.6 with the [errata](plans/LT11-errata.md#random-access).

### 2AH Users of a shared channel with a limited amount of energy

Several users share a channel for $T$ time slots, and each user has [energy for only some
transmissions](GameTheoryLib/Examples/NormalForm/EnergyBudget.lean).

- [x] **Schedules.** All users together have the most successful transmissions if and only if exactly one user transmits in each slot
  (`EnergyBudget.sum_payoff_eq_iff`). No group of users can leave such a schedule and gain (`EnergyBudget.isStrongEquilibrium_schedule`). We say when the
  energy is enough for a schedule (`EnergyBudget.exists_isFeasible_schedule_iff`).
- [x] **Equal probabilities.** Users with the same energy can also transmit with the same probability in each slot
  (`EnergyBudget.isEquilibrium_const`). But this loses slots (`EnergyBudget.sum_payoff_const_lt`).
- [x] **The number of equilibria.** There can be $K^T$ or more (`EnergyBudget.exists_many_equilibria`).

**Plan & Read.** [Implementation plan](plans/2AH.md). `[LT11]` §9.4.

### 2AI Users who only disturb receivers near them

In a large network, a receiver only hears the [users near it](GameTheoryLib/Examples/NormalForm/SpatialAccess.lean). So user A can disturb user B, although
user B does not disturb user A. Is there still an equilibrium with fixed actions?

- [x] **Equilibria are stable sets.** If each transmission has a price between zero and one, then the equilibria are exactly the stable sets of von Neumann
  and Morgenstern for the relation "disturbs" (`SpatialAccess.isNashEquilibrium_iff_isStableFor`).
- [x] **Existence.** There is an equilibrium if users only disturb each other mutually (`SpatialAccess.exists_isNashEquilibrium_of_symmetric`). There is
  exactly one if no circle of users disturb each other (`SpatialAccess.existsUnique_isNashEquilibrium`). For users in one circle, there is an
  equilibrium if and only if their number is even (`SpatialAccess.exists_isNashEquilibrium_circle_iff`).
- [x] **Successful transmissions.** If each receiver hears a user and all transmissions are successful, then this is an equilibrium for each price
  (`SpatialAccess.isNashEquilibrium_of_covers`). There is at most one success for each receiver (`SpatialAccess.sum_payoff_le`).

**Plan & Read.** [Implementation plan](plans/2AI.md). `[LT11]` §9.3.3.

### 2AJ Random access with regret

A user who waits can have a [regret](GameTheoryLib/Examples/NormalForm/RandomAccessRegret.lean) if a transmission would have been successful. This is one
game for 2AB and 2AI: users can disturb all others or only some of them. Now the users decide by chance.

- [x] **The threshold.** A user compares the probability of no disturbance with one threshold (`RandomAccessRegret.isNashEquilibrium_iff_quiet`).
- [x] **Equal numbers of neighbors.** If each user is disturbed by the same number of others, then there is an equilibrium in which all users transmit
  with the same probability (`RandomAccessRegret.exists_isNashEquilibrium_regular`). This also holds for an odd circle, where 2AI finds no equilibrium.
- [x] **All users disturb each other.** Then the regret acts like a higher gain, and there are $2^K-1$ equilibria
  (`RandomAccessRegret.ncard_isNashEquilibrium_regret`). An equilibrium in which nobody always transmits is not good
  (`RandomAccessRegret.payoff_lt_single`).

**Plan & Read.** [Implementation plan](plans/2AJ.md). `[LT11]` §§9.2.5 and 9.3.3.

### 2AK Power allocation with relays

In 2K, all users who split their power over several channels have the same receiver. Now each user has an [own receiver](GameTheoryLib/Examples/NormalForm/ParallelChannels.lean),
which also hears the other users. There can also be relays.

- [x] **Existence.** An equilibrium exists if each rate is continuous, and concave in the own power (`ParallelChannels.exists_isNashEquilibrium`). This
  covers interference, and [two kinds of relays](GameTheoryLib/Examples/NormalForm/ChannelsWithRelays.lean): relays that amplify by constant factors
  (`ParallelChannels.exists_isNashEquilibrium_amplified`) and relays that decode (`ParallelChannels.exists_isNashEquilibrium_decoded`).
- [x] **Two users and [two bands](GameTheoryLib/Examples/NormalForm/TwoBands.lean).** There are one, two, three or infinitely many equilibria
  (`ParallelChannels.equilibria_infinite_or`), and each case occurs. For weak interference there is only one
  (`ParallelChannels.existsUnique_isNashEquilibrium`).
- [x] **Taking turns.** If the two users take turns and always choose the best power, then the powers converge to an equilibrium
  (`ParallelChannels.exists_tendsto_reply`).

**Example.** Let both users have the same noise and the own gains $1$. For cross gains below $1$ there is one equilibrium, for $1$ there are infinitely
many, and for $2$ there are three.

**Plan & Read.** [Implementation plan](plans/2AK.md). `[LT11]` §8.4.

### 2AL Repeated water-filling

In 2AK, two users with two bands reach an equilibrium if they take turns. Now there are finitely many users and channels, and the
[interference is weak](GameTheoryLib/Examples/NormalForm/WeakInterference.lean).

- [x] **Distances.** Water-filling does not increase distances (`norm_waterFill_sub_le`).
- [x] **Convergence.** Users change their powers again and again to the best response. They can take turns, change at the same time, or follow any other
  schedule. For weak interference, the powers converge to an equilibrium from every start (`ParallelChannels.tendsto_of_isBestResponse`), and there is
  only one equilibrium (`ParallelChannels.existsUnique_isNashEquilibrium_of_isWeak`). If all users change at the same time, then the distance shrinks
  geometrically (`ParallelChannels.powerDist_le_pow_mul`).
- [x] **Relays with full power.** Without direct links, an equilibrium exists for relays that amplify and always use their whole power
  (`ParallelChannels.exists_isNashEquilibrium_fullPower`).

**Example.** For $K$ users, it is enough that all cross gains are at most $g$ times the own gain, with $(K-1)g<1$ (`ParallelChannels.isWeak_of_le`). For
two users and $g=1$, this is no longer true, since there can be infinitely many equilibria (2AK).

**Plan & Read.** [Implementation plan](plans/2AL.md). `[LT11]` §§5.2 and 8.4.3.

### 2AM Repeated water-filling with one receiver

In 2AL, the interference has to be weak. If all users have the same receiver, then this is not necessary, because the sum rate is a potential.
This is the sum rate if the receiver decodes the users one after the other. It is not the sum of the payoffs, where each user treats the others as noise.

- [x] **Games with a [continuous potential](GameTheoryLib/NormalForm/Potential/BestResponsePlay.lean).** The players change to the best response one after
  the other, and nobody waits longer than a fixed number of steps. If the action sets are compact and best responses are unique, then all limits of
  the play are pure Nash equilibria (`StrategicGame.IsTurnPlay.isNashEquilibrium_of_mapClusterPt`).
- [x] **[Water-filling](GameTheoryLib/Examples/NormalForm/PowerAllocationPlay.lean).** The sum rate converges to its maximum for all gains
  (`PowerAllocation.tendsto_potential`). There can be several equilibria, but they all have the same received power on each channel
  (`PowerAllocation.received_eq`), and the received powers converge (`PowerAllocation.tendsto_received`).

**Plan & Read.** [Implementation plan](plans/2AM.md). `[LT11]` §8.2.1.1.

### 2AN One equilibrium for almost all gains

The game of 2AM can have several equilibria, for example if all gains are equal. But this is an exception.

- [x] **[Products](GameTheoryLib/MathlibExtras/GenericProducts.lean).** If two equilibria are different, then the gains agree with a product
  $x_iy_q$ on some special channels. For almost all gains, this is not possible (`ae_hasFewProducts`).
- [x] **[One equilibrium](GameTheoryLib/Examples/NormalForm/PowerAllocationUnique.lean).** For almost all gains there is exactly one equilibrium, for
  all noise levels and all positive budgets (`PowerAllocation.ae_existsUnique_isNashEquilibrium`). Then the powers of all users converge to it if they
  fill water one after the other (`PowerAllocation.tendsto_of_hasFewProducts`).

**Plan & Read.** [Implementation plan](plans/2AN.md). `[LT11]` §8.2.1.1.

### 2AO Players who sometimes make mistakes

In each step, one player is drawn at random and chooses a new action. Better actions are more likely, but each mistake is possible.

- [x] **[Chains that forget the start](GameTheoryLib/MathlibExtras/MixingChain.lean).** If a finite Markov chain can stay at each state and can reach
  each state from each other state, then its law converges to the stationary law (`tendsto_iterate_iConvexComb`).
- [x] **[The law of the play](GameTheoryLib/NormalForm/Potential/LogitPlay.lean).** Let $\Phi$ be an exact potential, and let $\eta>0$ be the noise. The
  law of the play converges to a law with probabilities proportional to $e^{\Phi/\eta}$ (`StrategicGame.IsExactPotential.tendsto_logitLaw`).
- [x] **[Little noise](GameTheoryLib/NormalForm/Potential/LogitPlay.lean).** If $\eta$ is small, then after a long time the play is almost always at a
  profile with the highest potential (`StrategicGame.IsExactPotential.exists_forall_eventually_lt`). Such a profile is a pure equilibrium.

**Example.** Players [hunt together](GameTheoryLib/Examples/NormalForm/HuntTogether.lean) for a stag, or each one hunts a hare. For all players, the stag is
better, if everybody helps. But with few mistakes, they mostly hunt hares, if the stag is worth less than all hares together.

**Plan & Read.** [Implementation plan](plans/2AO.md). `[LT11]` §5.4.

### 2AP Logit equilibria

All players know the mixed strategies of the others, but they make mistakes. Better actions are more frequent.

- [x] **[Existence](GameTheoryLib/NormalForm/LogitEquilibrium.lean).** Each finite game has a logit equilibrium
  (`StrategicGame.exists_isLogitEquilibrium`). A two-player zero-sum game has only one (`TwoPlayerGame.isLogitEquilibrium_unique`).
- [x] **[Almost a Nash equilibrium](GameTheoryLib/NormalForm/LogitEquilibrium.lean).** With the noise $\eta$ and $n$ own actions, nobody gains more than
  $\eta\log n$ (`StrategicGame.IsLogitEquilibrium.expectedPayoff_deviate_le`). If the noise goes to zero, then the limits are Nash equilibria
  (`StrategicGame.isNashEquilibrium_of_tendsto_isLogitEquilibrium`).
- [x] **[Entropy](GameTheoryLib/NormalForm/LogitEquilibrium.lean).** Logit equilibria are the Nash equilibria if $\eta$ times the entropy of the own
  strategy is added to the payoff (`StrategicGame.isLogitEquilibrium_iff`).

**Example.** In [matching pennies](GameTheoryLib/Examples/NormalForm/UnevenPennies.lean), let one side have a higher prize for the row player. In the Nash
equilibrium, this does not change the behavior of the row player. In the logit equilibrium, the row player shows this side more often.

**Plan & Read.** [Implementation plan](plans/2AP.md). `[LT11]` §1.5.4.4 and §5.4.1.

### 2AQ Costs of changing the action

One player after the other chooses an action, but each change has a cost. The game has an exact potential that is bounded above.

- [x] **[Finite costs](GameTheoryLib/NormalForm/Potential/MovingCosts.lean).** The sum of all costs is at most the increase of the potential
  (`StrategicGame.IsCostlyPlay.summable_cost`). The payoffs and the costs can depend on the time.
- [x] **[The play stops](GameTheoryLib/NormalForm/Potential/MovingCosts.lean)** if each change costs at least $\varepsilon>0$
  (`StrategicGame.IsCostlyPlay.exists_isEquilibriumWithCosts`). At the end, nobody gains more than the cost of the change.
- [x] **[Limits](GameTheoryLib/NormalForm/Potential/MovingCosts.lean).** If only small changes are cheap, then the same is true for all limits of the play
  (`StrategicGame.IsCostlyPlay.isEquilibriumWithCosts_of_mapClusterPt`). For payoffs that are concave in the own action and quadratic costs, the limits are
  Nash equilibria (`ConstrainedGame.isNashEquilibrium_of_mapClusterPt`). Best responses can have ties.

**Example.** Two users [fill a channel](GameTheoryLib/Examples/NormalForm/FillTheChannel.lean) together. Without costs, the first user takes everything. With quadratic
costs, both users get a share, and the shares are known exactly.

**Plan & Read.** [Implementation plan](plans/2AQ.md). `[LT11]` §5.5.

### 2AR Learning by experiments

Each player only remembers an action and its payoff. With a small probability $\varepsilon$, a player tries another action, and keeps it if the payoff is
higher. Nobody has to know the game or the actions of the others.

- [x] **[Almost always an equilibrium](GameTheoryLib/NormalForm/Experiments.lean).** In a finite weakly acyclic game, the expected number of steps without a
  pure Nash equilibrium in the first $T$ steps is at most $K(\varepsilon T+1/\varepsilon)$. The number $K$ only depends on the game
  (`StrategicGame.IsWeaklyAcyclic.exists_le_sum_equilibriumChance_uniform`). So the share of the equilibria is as close to one as we like
  (`StrategicGame.IsWeaklyAcyclic.exists_forall_share_le`).
- [x] **[Drift bound](GameTheoryLib/MathlibExtras/DriftBound.lean).** If a function on the states of a Markov chain goes down on average, then this bounds the
  long-run averages (`MathlibExtras.sum_iterate_iConvexComb_le`).

**Example.** Three players [keep trying](GameTheoryLib/Examples/NormalForm/KeepTrying.lean) at an equilibrium. They miss it in more than the share $\varepsilon$ of the
steps. So Theorem 161 of the book needs a correction.

**Plan & Read.** [Implementation plan](plans/2AR.md). `[LT11]` §6.3.

### 2AS Relays that send estimates

In 2AK, there are relays that amplify and relays that decode. Now a relay sends a [compressed version](GameTheoryLib/Examples/NormalForm/RelaysWithEstimates.lean) of its
signal. The compression adds noise, and this noise depends on the powers of the users.

- [x] **The rate.** It is concave in the own power (`ParallelChannels.concaveOn_estimateRatio`). For given powers, the relay never makes a rate smaller
  (`ParallelChannels.interferenceRate_le`), but an estimate is not better than the signal itself (`ParallelChannels.estimateRatio_le`).
- [x] **Existence.** There is an equilibrium for all gains and any finite number of users (`ParallelChannels.exists_isNashEquilibrium_estimated`).

**Plan & Read.** [Implementation plan](plans/2AS.md). `[LT11]` §8.4.2 with the [errata](plans/LT11-errata.md#relays-that-send-estimates).

### 2AT How long players with mistakes need

In 2AO, the law of the play converges to the Gibbs law of the potential. How many steps does this take with $K$ players?

- [x] **[Much noise: fast](GameTheoryLib/NormalForm/Potential/LogitTime.lean).** Let the other players have an influence of at most $c\eta$ on each player, with $c<1$. Then
  $\frac{K}{1-c}\log\frac{K}{\varepsilon}$ steps are enough for an error of at most $\varepsilon$, from every start
  (`StrategicGame.HasInfluence.abs_sum_logitLaw_sub_le`). This also holds without a potential, and there is only one stationary law.
- [x] **[Little noise: sometimes slow](GameTheoryLib/NormalForm/Potential/LogitTime.lean).** Start at $\sigma$. At each time, the profile $\tau$ has a probability of at most
  $e^{(\Phi(\tau)-\Phi(\sigma))/\eta}$ (`StrategicGame.IsExactPotential.logitLaw_single_le`). So it takes a long time to pass profiles with a low potential.

**Examples.** When users [share channels](GameTheoryLib/Examples/NormalForm/SharedChannels.lean), much noise makes the play fast. If
[nothing is at stake](GameTheoryLib/Examples/NormalForm/CoinsOneByOne.lean), then the order $K\log K$ is needed. In a
[large hunt](GameTheoryLib/Examples/NormalForm/LargeHunt.lean) with little noise, the time is exponential in $K$. So Proposition 152 of the book needs a correction.

**Plan & Read.** [Implementation plan](plans/2AT.md). `[LT11]` §5.4 with the [errata](plans/LT11-errata.md#the-time-with-mistakes).

### 2AU Leaving an expensive channel

A player who is not drawn does not change the action. So the play of 2AO cannot leave the start very fast, with any noise.

- [x] **[Any game](GameTheoryLib/NormalForm/Potential/LogitTime.lean).** After $n$ steps, player $i$ still uses the first action with a probability of at least $(1-m_i)^n$
  (`StrategicGame.le_sum_logitLaw_single`), where $m_i$ is the probability that $i$ is drawn.
- [x] **[Two channels](GameTheoryLib/Examples/NormalForm/ExpensiveChannel.lean).** $K$ users start on an expensive channel, although a cheap one is better for all. It takes at least
  $(K-1)\log(1/\varepsilon)$ steps until the average share of the users on the expensive channel is at most $\varepsilon$
  (`Examples.ExpensiveChannel.le_of_average_share_le`). This is a congestion game with increasing costs, as in Example 153 of the book.

**Plan & Read.** [Implementation plan](plans/2AU.md). `[LT11]` §5.4 with the [errata](plans/LT11-errata.md#the-time-with-mistakes).

### 2AV Correlated equilibria of concave games

Can a mediator help the players of a concave game? Not if there is only one equilibrium for the reason in 2C or 2F.

- [x] **[Rosen's condition](GameTheoryLib/NormalForm/CorrelatedConcave.lean).** If the weighted gradient is strictly monotone, then the pure equilibrium is the only correlated equilibrium
  (`ConstrainedGame.isCorrelatedEquilibrium_iff_of_strictlyMonotone`). If it is only monotone and continuous, then the mean of each correlated equilibrium is a pure equilibrium.
- [x] **[A concave potential](GameTheoryLib/NormalForm/CorrelatedConcave.lean).** The correlated equilibria are the laws on the maximizers of the potential
  (`ConstrainedGame.isCorrelatedEquilibrium_iff_isMaxOn_potential`).

**Example.** In the [power allocation game](GameTheoryLib/Examples/NormalForm/PowerAllocationCorrelated.lean), there is only one correlated equilibrium for almost all gains.

**Plan & Read.** [Implementation plan](plans/2AV.md). `[LT11]` §8.2.2.1, `[Ros65]` §3.

### 2AW Users and receivers with several antennas

Each user chooses a covariance matrix for its antennas. The rates are averages of logarithms of determinants over the states of the channel.

- [x] **[The logarithm of the determinant](GameTheoryLib/MathlibExtras/LogDet.lean)** is strictly concave. An inequality for traces with any number of users gives Rosen's condition
  (`MathlibExtras.sum_invSq_le_trace`).
- [x] **[One equilibrium](GameTheoryLib/Examples/NormalForm/MultipleAntennas.lean).** An equilibrium exists. It is unique if the channel tells different covariance matrices apart, and then it
  is the only correlated equilibrium. This holds for each order in which the receiver decodes the users, also if some users are decoded at the same time.
- [x] **[Fast fading](GameTheoryLib/Examples/NormalForm/MultipleAntennasFading.lean).** With independent Gaussian entries, this is true if each transmit antenna reaches a receive antenna.
  These are Theorems 187 and 188 of the book, with the missing conditions.
- [x] **[Fixed channels](GameTheoryLib/Examples/NormalForm/MultipleAntennasFixed.lean).** If the users are decoded one after the other in a random order, then the equilibrium is unique for all
  channels that are not zero. The book says that it need not be unique.

**Plan & Read.** [Implementation plan](plans/2AW.md). `[LT11]` §§8.2.1 and 8.2.2 with the [errata](plans/LT11-errata.md#several-antennas).

### 2AX Repeated water-filling with several antennas

All users of 2AW send to the same receiver, and each one treats the others as noise. They take turns, and each one chooses the best covariance matrix. Where does this lead?

- [x] **[A potential](GameTheoryLib/Examples/NormalForm/MultipleAntennasPlay.lean).** The sum rate with successive decoding is an exact potential
  (`MultipleAntennas.isExactPotential`). The equilibria are its maxima (`MultipleAntennas.isNashEquilibrium_iff_isMaxOn`).
- [x] **[The sum rate converges](GameTheoryLib/Examples/NormalForm/MultipleAntennasPlay.lean)** to its maximum from each start, if each user has only one best reply
  (`MultipleAntennas.tendsto_potential`). This is true for all fixed channels that are not zero (`MultipleAntennas.tendsto_potential_budget`).
- [x] **[What else converges](GameTheoryLib/Examples/NormalForm/MultipleAntennasPlay.lean).** For fixed channels, the covariance matrix of the received signals converges, also if
  there are many equilibria. If the channel tells the matrices of all users apart, then the matrices converge to the only equilibrium.

**Plan & Read.** [Implementation plan](plans/2AX.md). `[LT11]` §8.2.1.1.

### 2AY Rules that lead almost always to a goal

In 2R, only monotonic goals can be reached exactly. What if the goal only has to be reached with a probability close to one, and the outcome can be a lottery?

- [x] **[Lotteries reveal preferences](GameTheoryLib/NormalForm/FavoriteLottery.lean).** For each utility, there is a favorite lottery. A player strictly prefers the own one to the favorite lottery of any player with other preferences
  (`expectedUtility_favoriteLottery_lt`).
- [x] **[Every goal, almost exactly](GameTheoryLib/NormalForm/VirtualImplementation.lean).** Let there be three or more players, let nobody be indifferent between all outcomes, and let no two players have the same preferences. Then for each goal and each
  $ε > 0$, some rules with finitely many messages lead to the goal up to an error of $ε$. The players only have to remove strictly dominated messages again and again, and one profile is left. This is the theorem of Abreu and Matsushima
  (`exists_mechanism_isDominanceSolvable`).

**Example.** Three friends choose a [restaurant](GameTheoryLib/Examples/NormalForm/SecondChoice.lean), and the goal depends on the second choice of one friend. No rules reach this goal in every equilibrium, but some rules reach it almost always.

**Plan & Read.** [Implementation plan](plans/2AY.md). `[Palf02]` §2.3 (historical: `[AM92]`).

### 2AZ Equilibria that no group can break

In a Nash equilibrium, no single player gains from a change. But a group of players may gain if its members change together. In a *strong equilibrium*, this is not possible.

- [x] **[Groups of each size](GameTheoryLib/NormalForm/StrongEquilibrium.lean).** With groups of one player, we get the Nash equilibria (`StrategicGame.isStrongUpTo_one_iff`). With groups of all sizes, we get the strong equilibria (`StrategicGame.isStrongUpTo_card_iff`).
- [x] **[Two players](GameTheoryLib/NormalForm/StrongEquilibrium.lean).** For two players, the strong equilibria are the Nash equilibria that cannot be improved for both players (`StrategicGame.isStrongEquilibrium_iff_of_card_eq_two`).
- [x] **[One resource for each player](GameTheoryLib/NormalForm/Potential/StrongCongestion.lean).** Let each player use exactly one resource, and let the costs not decrease with the number of users. Then every Nash equilibrium is strong (`CongestionGame.isStrongEquilibrium_iff`), and strong equilibria exist
  (`CongestionGame.exists_isStrongEquilibrium`). This is a theorem of Holzman and Law-Yone.

**Examples.** [Two of three](GameTheoryLib/Examples/NormalForm/TwoOfThree.lean): a Pareto-optimal Nash equilibrium of three players that two of them can break. [Channels](GameTheoryLib/Examples/NormalForm/ChannelAgreement.lean): no group of users can agree on better channels than in an equilibrium.

**Plan & Read.** [Implementation plan](plans/2AZ.md). `[LT11]` §1.5.4.2 (historical: `[HL97]`).

### 2BA Pure equilibria if the payoffs can jump

The existence theorem in 2J needs continuous payoffs. But if a seller passes another one on a street, then the payoffs jump. When is there still a pure equilibrium?

- [x] **[Reny's theorem](GameTheoryLib/NormalForm/DiscontinuousExistence.lean).** Let the actions be compact convex sets, and let the payoffs be bounded and quasi-concave in the own action. If the game is [better-reply secure](GameTheoryLib/NormalForm/BetterReplySecure.lean), then it has a pure equilibrium
  (`ConstrainedGame.exists_isNashEquilibrium_of_isBetterReplySecure`).
- [x] **[Two simple conditions](GameTheoryLib/NormalForm/BetterReplySecure.lean).** A game is better-reply secure if the payoffs are continuous. It is also enough that their sum is continuous and that each player can secure almost the own payoff (`ConstrainedGame.IsPayoffSecure.isBetterReplySecure`).
- [x] **[Quasi-concave payoffs](GameTheoryLib/NormalForm/DiscontinuousExistence.lean).** For continuous payoffs, we get the theorem of Debreu, Fan and Glicksberg (`ConstrainedGame.exists_isNashEquilibrium_of_quasiconcaveOn`). In 2J, the payoffs had to be concave.
- [x] **[An exact condition](GameTheoryLib/NormalForm/RecursiveUpset.lean).** Tian's theorem says exactly when a game with compact strategy sets has a pure equilibrium (`StrategicGame.exists_isNashEquilibrium_iff_upsets`). It needs no convexity.

**Examples.** Two [base stations on a street](GameTheoryLib/Examples/NormalForm/StationsOnStreet.lean) have an equilibrium for every continuous distribution of the users. A game with [no largest payoff](GameTheoryLib/Examples/NormalForm/NoLargestPayoff.lean) shows that Reny's theorem needs bounded payoffs.

**Plan & Read.** [Implementation plan](plans/2BA.md). `[LT11]` §§2.2.1, 2.2.2 and 2.2.5 with the [errata](plans/LT11-errata.md#better-reply-secure-games) (historical: `[Ren99]`, `[Tia15]`).

### 2BB Mixed equilibria if the payoffs can jump

In 2AA, three sellers on a street have no stable places. Is there an equilibrium if they choose their places at random? The shares jump if two sellers meet, so Glicksberg's theorem from 2J does not help.

- [x] **[Reny's theorem for mixed strategies](GameTheoryLib/NormalForm/DiscontinuousMixed.lean).** Let the actions be compact metrizable spaces, and let the payoffs be measurable and bounded. If the game with mixed strategies is better-reply secure, then it has an equilibrium
  (`StrategicGame.exists_isNashEquilibrium_measureExtension_of_isMixedBetterReplySecure`). The actions do not need to be convex.
- [x] **[A condition on the payoffs](GameTheoryLib/NormalForm/DiscontinuousMixed.lean).** It is enough that the sum of the payoffs is continuous and that each player has [safe replies](GameTheoryLib/NormalForm/DiscontinuousMixed.lean): instead of an action, a player can use a mixed strategy that is almost as good, also if the others move a little
  (`StrategicGame.HasSafeReplies.exists_isNashEquilibrium_measureExtension`). A small set of exceptions is allowed.
- [x] **[Random places](GameTheoryLib/NormalForm/PlacesOnLineMixed.lean).** For every number of sellers on a line, there is an equilibrium with random places, also for three sellers (`exists_isNashEquilibrium_measureExtension_placesGame`).
- [x] **[A game without a mixed equilibrium](GameTheoryLib/Examples/NormalForm/NoMixedEquilibrium.lean).** The game of Sion and Wolfe is better-reply secure in pure strategies, but it has no equilibrium, also not in mixed strategies. So the condition has to hold for the game with mixed strategies.

**Plan & Read.** [Implementation plan](plans/2BB.md). `[LT11]` §2.2.6 with the [errata](plans/LT11-errata.md#mixed-equilibria-and-better-replies), `[BO99]` §4.3, `[GT92]` §4.1 (historical: `[Ren99]`, `[SW57]`).

### 2BC Random places for three sellers

In 2BB, three sellers on a street have an equilibrium with random places, but the theorem does not say which one. Here is a simple one.

- [x] **[All places in the middle are equally good](GameTheoryLib/NormalForm/ThreeSellers.lean).** Let two sellers take random places in the middle half of the street, from $1/4$ to $3/4$, all with the same probability. Then the third seller gets on average $1/3$ of the customers at each place in the middle half
  (`integral_share_middleHalf`), and less at all other places (`integral_share_middleHalf_lt`).
- [x] **[The equilibrium](GameTheoryLib/NormalForm/ThreeSellers.lean).** So it is a Nash equilibrium that all three sellers do this (`isNashEquilibrium_three_middleHalf`). Each of them gets $1/3$ on average (`payoff_three_middleHalf`).

**Plan & Read.** [Implementation plan](plans/2BC.md). `[GT92]` §4.1.

### 2BD An odd number of equilibria

A game with two players is *nondegenerate* if a mixed strategy never has more pure best responses than it uses actions. So there are no unnecessary ties.

- [x] **[The number is odd](GameTheoryLib/NormalForm/NondegenerateGames.lean).** A nondegenerate game has finitely many Nash equilibria in mixed strategies, and their number is odd (`TwoPlayerGame.HasFewBestResponses.odd_ncard_isNashEquilibrium`). In particular, there is an equilibrium. This proof does not need a fixed-point theorem.
- [x] **[Almost all games](GameTheoryLib/NormalForm/NondegenerateGames.lean).** If the payoffs are drawn at random with a density, then the game is nondegenerate with probability one (`TwoPlayerGame.ae_hasFewBestResponses`).
- [x] **[Walks along edges](GameTheoryLib/MathlibExtras/PolytopeEdges.lean).** In a polytope without degenerate corners, each edge has two ends (`exists_unique_other_vertex`). The argument of Lemke and Howson counts these ends (`even_ncard_complementary`).

**Example.** Two friends choose one of [two meeting points](GameTheoryLib/Examples/NormalForm/MeetingPoint.lean). If both places are equally good, then there are three equilibria. If the second place is worth nothing, then the game is degenerate and there are exactly two equilibria.

**Plan & Read.** [Implementation plan](plans/2BD.md). `[vSt02]` §2.

### 2BE Games with many players

The payoff of a player depends on the own action and on the shares of the players who use each action. Different players may have different payoffs.

- [x] **[Almost-equilibria without random choices](GameTheoryLib/NormalForm/LargeGames.lean).** If there are many players, then there is a pure profile at which nobody can gain much. For `n` players, `m` actions and payoffs that are `L`-Lipschitz in the shares, nobody can gain more than `L (4 m + 2) / n` (`exists_isApproxNashEquilibrium_of_lipschitz`).
- [x] **[Payoffs that are only continuous](GameTheoryLib/NormalForm/LargeGames.lean).** Take a finite set of continuous payoff functions, or any set with a common modulus of continuity. If there are enough players, then there is a pure profile at which no player with such a payoff function can gain more than `ε`. The other players may have any continuous payoffs (`exists_forall_card_exists_gain_le`).

**Examples.** [Seekers and avoiders](GameTheoryLib/Examples/NormalForm/SeekersAvoiders.lean) choose one of two places. There is never a pure equilibrium, but there is a pure profile at which nobody can gain more than `5 / n`. In the second example, one or two [players are very sensitive](GameTheoryLib/Examples/NormalForm/SensitivePlayer.lean) to the choices of the others. Then somebody can always gain at least `1`, for any number of players. This contradicts Corollary 10 of the source as it is printed.

**Plan & Read.** [Implementation plan](plans/2BE.md). `[KhS02]` §§3.1 and 10.2.

### 2BF Political parties with free entry

Parties choose positions on a line, and each voter votes for the favorite one. A party survives if at least $m$ voters like it better than all others. In an *entry equilibrium*, all parties survive, and no party with another position would survive.

- [x] **[Equilibria exist](GameTheoryLib/NormalForm/FreeEntry.lean)** for each quota $m$, if all voters have single-peaked preferences (`exists_forall_le_ncard_partySupport_iff`). This is a theorem of Greenberg and Weber. It is also true for other rules that say which groups are large enough (`exists_isEntryEquilibrium`).
- [x] **[Groups cannot gain](GameTheoryLib/NormalForm/FreeEntry.lean).** In an entry equilibrium, no group that is large enough has a position that all of its members like better than all parties (`IsEntryEquilibrium.exists_le`).

**Example.** [Eight voters](GameTheoryLib/Examples/NormalForm/EightVoters.lean) live on a line with four positions. If a party needs three votes, then two parties are an entry equilibrium. But if the parliament has two seats, then each pair of parties leaves a place for a third one with more votes than one of them. With preferences that go around in a circle, free entry fails, too.

**Plan & Read.** [Implementation plan](plans/2BF.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Gre94]` §7.

### 2BG Expected utility and social utility

All payoffs in this library are numbers, and random payoffs are compared by their mean. Here we see when this is justified for a player who only has preferences over lotteries.

- [x] **[The theorem of von Neumann and Morgenstern](GameTheoryLib/NormalForm/ExpectedUtility.lean).** A preference comes from the mean of a utility function if and only if it is complete and transitive, a mixture with a third lottery does not change it, and no lottery is infinitely better than others (`isLotteryPreference_iff`). The utility function is unique up to its zero and its unit (`IsLinearUtility.exists_eq_mul_add`). For finitely many outcomes, it is a list of payoffs (`isLotteryPreference_lotteries_iff`).
- [x] **[Harsanyi's theorem](GameTheoryLib/NormalForm/SocialUtility.lean).** Let a planner also satisfy these conditions. The planner respects the preferences of all players if and only if the planner maximizes the sum of their utilities, in some units (`respectsPreferences_iff_exists_sum`).

**Examples.** [Two natural choices](GameTheoryLib/Examples/NormalForm/LotteryChoices.lean) violate the conditions. Many people like a certain prize better than a larger risky one, but change their mind if both become less likely. And a planner may want to throw a coin between two equally bad outcomes.

**Plan & Read.** [Implementation plan](plans/2BG.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §4, `[Har92]` §4, `[MSZ20]` §§2.2–2.5.

### 2BH Subjective probabilities and stochastic dominance

Two more questions about lotteries. Where do the probabilities come from if nobody knows them? And when do all reasonable players agree on the better lottery?

- [x] **[The theorem of Anscombe and Aumann](GameTheoryLib/NormalForm/SubjectiveProbability.lean).** An act gives a lottery for each state of the world. A preference over acts satisfies five simple conditions if and only if the player has probabilities for the states and maximizes an expected utility (`isSubjectivePreference_iff`). The probabilities are unique (`IsSubjectiveUtility.prob_eq`), so the choices of a player show the beliefs.
- [x] **[Risk and stochastic dominance](GameTheoryLib/NormalForm/StochasticDominance.lean).** A player avoids risk if and only if the utility of money is concave (`isRiskAverse_iff_concaveOn`). All players who like money prefer one lottery if and only if it makes small amounts less likely (`forall_monotone_iff`). There is a similar test for all players who also avoid risk (`forall_monotone_concave_iff`).

**Example.** In [Ellsberg's urn](GameTheoryLib/Examples/NormalForm/UnknownUrn.lean), many people prefer bets with known probabilities. No beliefs explain these choices, but a look at the worst case does. The same file compares a safe amount with a coin.

**Plan & Read.** [Implementation plan](plans/2BH.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §§4, 7, 8, `[MSZ20]` §2.7.

### 2BI Accident law and damages for broken contracts

A rule of law defines a game. We ask which rules lead to efficient behavior if everybody only looks at the own costs.

- [x] **[Accident law](GameTheoryLib/NormalForm/AccidentLaw.lean).** An injurer and a victim choose how much care they take. If one of them has an efficient standard of care, then the efficient care of both is the only equilibrium (`IsNegligenceRule.isNashEquilibrium_iff`, `IsContributoryRule.isNashEquilibrium_iff`). So a court only needs to observe one of them. If the same person always pays, then the other one takes no care.
- [x] **[Damages for a broken contract](GameTheoryLib/NormalForm/ContractDamages.lean).** If the seller must pay for the lost value, or for the lost investment, then the buyer invests as if the delivery were certain. This is too much (`investment_le_of_isMaxOn_welfare`). If only the investment is paid, then the seller also takes less care (`reliance_care_le`). The source says that the buyer then invests too little, which is a [mistake](plans/HGT-errata.md#damages-for-a-lost-investment).

**Example.** [A road and a spare part](GameTheoryLib/Examples/NormalForm/SparePart.lean) have explicit equilibria for these rules.

**Plan & Read.** [Implementation plan](plans/2BI.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[BeKo02]` §2.

### 2BJ Choices, and preferences with a threshold

When does a player act as if there were a utility function? And what if the player does not notice small differences? Then the player can be indifferent between `x` and `y`, and between `y` and `z`, and still prefer `x` to `z`.

- [x] **[Choices](GameTheoryLib/NormalForm/ChoiceFunctions.lean).** Arrow's condition says: if a menu gets smaller and some chosen option stays, then the player chooses exactly the chosen options which stay. It holds if and only if the player chooses the best options of a total and transitive preference (`isArrowChoice_iff`). For countably many options, this preference has a utility function (`exists_utility`, `isArrowChoice_iff_utility`).
- [x] **[Interval orders](GameTheoryLib/NormalForm/ThresholdPreference.lean).** For countably many options, a preference has a utility function with a threshold if and only if two preferences `x ≻ a` and `y ≻ b` always give `x ≻ b` or `y ≻ a` (`isIntervalOrder_iff`).
- [x] **[The theorem of Scott and Suppes](GameTheoryLib/NormalForm/ThresholdPreference.lean).** For finitely many options, the threshold can be the same number for all options if and only if the preference is a semiorder (`isSemiorder_iff_of_finite`). For countably many options, a semiorder still has a threshold which respects the order of the options (`isSemiorder_iff`).

**Example.** A player does not notice a few [grains of sugar in the coffee](GameTheoryLib/Examples/NormalForm/SugarInCoffee.lean). No utility function describes this preference, but one with a threshold does.

**Plan & Read.** [Implementation plan](plans/2BJ.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §3.

### 2BK Which of two equilibria is less risky

Two players have two actions each, and both pairs of equal actions are strict equilibria. Which one do they choose if they are not sure about each other? Harsanyi and Selten multiply the losses of the players who leave an equilibrium alone. The equilibrium with the larger product risk-dominates.

- [x] **[Probabilities](GameTheoryLib/NormalForm/RiskDominance.lean).** An equilibrium risk-dominates if and only if two probabilities have a sum below one: how sure must each player be that the other one follows, before they follow too (`IsCoordination.riskDominates_iff`)? These two probabilities describe the best responses of the mixed game completely (`IsCoordination.isMixedBestResponseEquiv_iff`).
- [x] **[Axioms](GameTheoryLib/NormalForm/RiskDominance.lean).** Three axioms determine risk dominance: no order in symmetric games with a conflict, the same order for the same best responses, and a better equilibrium is less risky (`isRiskOrder_riskOrder`, `IsRiskOrder.eq_riskOrder`).
- [x] **[A little noise](GameTheoryLib/Information/Bayesian/GlobalGame.lean).** Two players can invest, and each one sees the cost with a small error. Then each player invests below half of the payoff and does not invest above it (`IsNoisyEquilibrium.eq_one_and_eq_zero`). This is the risk-dominant action. It is even true for all sets of actions which the players can justify by beliefs (`IsJustified.false_notMem`, `IsJustified.true_notMem`).

**Example.** Two farmers can dig a [shared well](GameTheoryLib/Examples/NormalForm/SharedWell.lean). Both prefer the new well, but the old wells are risk-dominant. If each farmer sees the value of an old well with a small error, then a value above 1.5 is enough to keep the old wells.

**Plan & Read.** [Implementation plan](plans/2BK.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[vDa02]` §5.2 · [Notes on the chapter](plans/HGT-errata.md#axioms-for-risk-dominance).

### 2BL When a number can describe a preference

In a game, each player has one number for each outcome. When is this possible? And when is the number a sum of two parts?

- [x] **[The theorem of Cantor](GameTheoryLib/NormalForm/OrdinalUtility.lean).** A preference has a utility function if and only if it is a weak order and countably many options separate all others (`exists_utility_iff`). The lexicographic order of pairs of real numbers has no utility function (`not_exists_utility_lex`).
- [x] **[Options that cannot be compared](GameTheoryLib/NormalForm/OrdinalUtility.lean).** For a partial order, the same condition gives a number that grows with each strict preference (`IsOrderDense.exists_utility`).
- [x] **[Two parts](GameTheoryLib/NormalForm/UtilityForms.lean).** The payoff is a sum if and only if only the marginal laws of a lottery matter (`exists_eq_add_iff_marginals`). If the comparison of the first parts never depends on the second part, then the second part only changes the zero and the unit (`exists_eq_mul_add_iff_conditional`).

**Example.** Three buyers [compare phones](GameTheoryLib/Examples/NormalForm/PhoneChoice.lean). The first one puts safety first, the second one multiplies speed and battery life, and the third one needs two gloves.

**Plan & Read.** [Implementation plan](plans/2BL.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §§3 and 4.

### 2BM From comparisons to numbers

Players make comparisons, but games use numbers: payoffs and probabilities. When do the comparisons come from numbers?

- [x] **[Lotteries](GameTheoryLib/NormalForm/PartialPreference.lean).** Some players cannot compare all lotteries. If they follow two rules for mixtures, then there is still a linear utility function that gets larger with every strict preference (`IsPartialLotteryPreference.exists_linearMap`). Groups that only decide together follow these rules (`isPartialLotteryPreference_of_forall`).
- [x] **[Events](GameTheoryLib/NormalForm/ComparativeProbability.lean).** A player says which of two events is more likely. There are finitely many states. Then the comparisons come from probabilities if and only if they satisfy a condition for lists of events (`isComparativeProbability_iff`).

**Example.** A fan compares the chances of [five teams](GameTheoryLib/Examples/NormalForm/FiveTeams.lean). The comparisons satisfy the conditions of de Finetti, but they do not come from probabilities.

**Plan & Read.** [Implementation plan](plans/2BM.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §§4 and 6.

### 2BN Preferences that can go in a circle

A player can like A better than B, B better than C, and C better than A. No payoffs describe this. Here a number says how much better one lottery is than another one.

- [x] **[Comparison utilities](GameTheoryLib/NormalForm/ComparisonUtility.lean).** The number is linear in the probabilities of both lotteries. The preference determines it up to a positive factor (`IsComparisonUtility.pos_iff_pos_iff`).
- [x] **Best lotteries.** Among the mixtures of finitely many lotteries, one is at least as good as all others (`IsComparisonUtility.exists_forall_nonneg`).
- [x] **Games.** Each finite game with such players has a Nash equilibrium in mixed strategies (`IsComparisonUtility.exists_equilibrium`).

**Examples.** [Three laptops](GameTheoryLib/Examples/NormalForm/LaptopChoice.lean) go in a circle, and the only best lottery gives each of them the same probability. The choices of Allais from phase 2BG [are possible](GameTheoryLib/Examples/NormalForm/LotteryChoices.lean) if each outcome also has a weight.

**Plan & Read.** [Implementation plan](plans/2BN.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §5.

### 2BO Bargains around a bad law

A law can give the wrong incentives. Coase observed that the people can then make a contract. Does this always lead to an efficient result?

- [x] **[Known costs](GameTheoryLib/NormalForm/BuyingRights.lean).** An injurer can avoid a damage with care. The victim offers a contract, and the injurer accepts or refuses. In each equilibrium, care is efficient for each law. The law only changes who pays (`BargainOverCare.IsEquilibrium.outcome`).
- [x] **Unknown costs.** Now the victim does not know the cost of care. Without damages, the victim offers less than the damage for care, and there is too little care (`lt_of_isMinOn_bribeCost`). With large damages, the victim asks for more than the damage, and there is too much care (`lt_of_isMaxOn_permitProfit`).

**Examples.** For a [noisy factory](GameTheoryLib/Examples/NormalForm/NoisyFactory.lean), it depends on the damage which law is better. For [a laundry and two factories](GameTheoryLib/Examples/Coalitional/LaundryAndFactories.lean), the core is empty under one law, and has one point under the other law.

**Plan & Read.** [Implementation plan](plans/2BO.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[BeKo02]` §3.

### 2BP Laws, vetoes and agencies

A House and a Senate can [make a law](GameTheoryLib/NormalForm/LawMaking.lean), or leave the decision to an agency of the President. Policies are points on a line. How much power does the agency get?

- [x] **Legislation.** The House proposes, the Senate approves, the President can veto, and two thirds of both houses can overrule the veto. This game always has an equilibrium (`Lawmakers.exists_isLegislation`). If all people want to move away from the status quo in the same direction, then the Senate is either indifferent, or the House gets its ideal point (`Lawmakers.IsLegislation.law_propose_eq`).
- [x] **Delegation.** The agency moves first. Then the policy is the ideal point of the one member of the House who decides if two thirds agree (`Lawmakers.IsDelegation.result_eq`). The old status quo does not matter.
- [x] **Vetoes against the agency.** They move the policy back (`IsVetoGame.result_eq`). A veto that needs both houses is as strong as a veto of the House alone (`IsTwoHouseVeto.result_eq`).

**Example.** For a [law about clean air](GameTheoryLib/Examples/NormalForm/CleanAirAct.lean), the houses choose the policy 8, and the agency chooses 1. With a veto of both houses, it is 2.

**Plan & Read.** [Implementation plan](plans/2BP.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[BeKo02]` §4.

### 2BQ Savage's theorem on probabilities

A player only says which of two events is more likely. Where do the probabilities come from? For finitely many states, 2BM needs a condition on long lists of events. Savage found simple conditions for events that can be split into small parts.

- [x] **[Two equal halves](GameTheoryLib/NormalForm/FineComparison.lean).** Under these conditions, each event has two parts that are equally likely (`IsFineComparison.exists_half`).
- [x] **[Savage's theorem](GameTheoryLib/NormalForm/SavageProbability.lean).** There is exactly one probability that describes the comparisons (`IsFineComparison.existsUnique_probability`). Each event has parts with all smaller probabilities (`IsFineComparison.exists_subset_eq_mul`). So there are infinitely many states (`IsFineComparison.infinite`).
- [x] **The converse.** Comparisons from such a probability satisfy all conditions (`isFineComparison_iff`).

The probability of two events that do not overlap is a sum. This does not have to be true for infinitely many events.

**Example.** One can choose [a random whole number](GameTheoryLib/Examples/NormalForm/RandomNumber.lean) such that each single number has the probability zero, and an even number has the probability 1/2.

**Plan & Read.** [Implementation plan](plans/2BQ.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §6.

### 2BR Savage's theorem on choices between acts

An act gives an outcome in each state. A player compares acts, and we do not assume that the player knows any probabilities or utilities. Savage's theorem says when it still looks as if the player uses both.

- [x] **[Probabilities](GameTheoryLib/NormalForm/SavagePreference.lean).** An event is more likely than another one if the player prefers to win a prize there. These comparisons have exactly one probability (`IsSavagePreference.exists_probability`).
- [x] **[Expected utility](GameTheoryLib/NormalForm/SavageUtility.lean).** The player prefers the act with the larger expected utility (`IsSavagePreference.exists_actUtility`). The probability is unique, and the utility function is unique up to its zero and its unit (`IsSavagePreference.actUtility_unique`).
- [x] **The converse.** If there are finitely many outcomes, then expected utility satisfies all conditions (`isSavagePreference_iff`).

This is for acts with finitely many outcomes. For all acts, see 2BS.

**Example.** A random number decides about [a trip, a book or nothing](GameTheoryLib/Examples/NormalForm/NumberPrizes.lean). The choices of the player show how good a book is. The usual choices for an urn with unknown colors violate Savage's conditions.

**Plan & Read.** [Implementation plan](plans/2BR.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §7.

### 2BS Savage's theorem for all acts

In 2BR, each act has finitely many outcomes. Savage's last condition P7 compares an act with the single outcomes of another act. With it, the theorem holds for all acts.

- [x] **[Expected values](GameTheoryLib/NormalForm/AdditiveIntegral.lean).** The probability is only additive for finitely many events. A bounded function still has an expected value (`meanValue`), and it is additive (`IsAdditiveProbability.meanValue_add`).
- [x] **[Savage's theorem](GameTheoryLib/NormalForm/SavageIntegral.lean).** Under P1 to P7, the utility function is bounded, and the player always prefers the act with the larger expected utility (`IsSavagePreference.exists_meanValue`).
- [x] **[The converse](GameTheoryLib/NormalForm/SavageCharacterization.lean).** The conditions hold if and only if there are such a probability and such a utility function (`isSavagePreference_and_isDominancePreference_iff`). They are unique, up to the zero and the unit of the utility function (`IsSavagePreference.meanValue_unique`).

**Example.** A player has to wait for a [random number of days](GameTheoryLib/Examples/NormalForm/RandomWait.lean). The wait is always finite, but each fixed wait is better.

**Plan & Read.** [Implementation plan](plans/2BS.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Fis94]` §7.

### 2BT An election with uncertain votes

Two candidates choose positions. They only know the probability of each vote, and it depends on the utilities of the voter for the two positions. Each candidate wants as many votes as possible.

- [x] **[An equilibrium exists](GameTheoryLib/NormalForm/ProbabilisticVoting.lean)** if the probabilities are concave in the utility of the own position and convex in the other one (`exists_isSaddlePointOn_election`).
- [x] **[Both candidates choose the same position](GameTheoryLib/NormalForm/ProbabilisticVoting.lean).** If only the difference of the utilities matters, then the position has the largest sum of the utilities (`eq_and_isMaxOn_sum_of_isSaddlePointOn`). If only the quotient matters, then it has the largest product (`eq_and_isMaxOn_sum_log_of_isSaddlePointOn`). The derivative of the probability must be positive.

**Example.** Five [voters who do not notice small differences](GameTheoryLib/Examples/NormalForm/CubicVoters.lean) show that an increasing probability is not enough, although the source says so.

**Plan & Read.** [Implementation plan](plans/2BT.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[Ban02]` §5, Proposition 11.

---

## 3 Dynamic games

Develop finite-horizon, discrete-time games. State who observes each move.
Prove verification theorems for proposed policies on general action spaces,
then use stronger hypotheses when constructing optimal policies.

### 3A Dynamics and information structures

- [x] **Show that finer observations preserve worst-case guarantees.**
  If a controller can keep the cost at most $c$ against every adversary
  policy, it [can still guarantee](GameTheoryLib/Dynamic/Guarantees.lean) $c$
  (`Refinement.canGuarantee`) when it can recover the old signal from the new one.
  The adversary keeps the same information and move order (`AdversaryObservation`).

In [`Dynamic/Defs.lean`](GameTheoryLib/Dynamic/Defs.lean), at time $t$ the `History`
contains the current state and the preceding $t$ state and joint-action pairs.
The `trajectory` follows $x_{t+1}=f_t(x_t,a_t)$, and `totalCost` sums
$\sum_{t<T}\ell_t(x_t,a_t)+g(x_T)$ (reducing to $g(x_0)$ when $T=0$).

In [`Dynamic/Observation.lean`](GameTheoryLib/Dynamic/Observation.lean),
for fixed $x_0$, `openLoop` uses time alone, `outputFeedback` reads a sensor,
`stateFeedback` observes the state, and `fullHistory` observes the full history.
In each case a `Refinement` decoder $d_t$ recovers the coarse signal from the fine one.
The lifted policy $p_t\circ d_t$ reproduces every trajectory prefix (`Refinement.trajectory_lift`)
against each fixed adversary policy without finiteness or attainment.
For finite nonempty policy spaces, the upper security value cannot increase (`Refinement.upperValue_le`).

**Example.** In [sign cancellation](GameTheoryLib/Examples/Dynamic/SignCancellation.lean)
the first disturbance sets the state to either sign and the controller must
choose the opposite sign on the second move. For each fixed open-loop plan,
the disturbance can match its second sign, whereas one feedback law cancels
both signs; the optimal worst-case cost drops strictly from 1 to 0.

**Plan & Read.** [Implementation plan](plans/3A.md). `[BO99]` ch. 5 and Bertsekas & Rhodes (1973).

### 3B Minimax dynamic programming

- [x] **Verify and construct optimal state feedback.** Both players observe
  the state. The controller moves first and the disturbance sees the control.
  For finite nonempty action types and linearly ordered costs, the
  [backward recursion](GameTheoryLib/Dynamic/Minimax.lean) (`minimaxValue`) takes
  the upper value of each `continuationGame`. It starts at $V_T=g$ and satisfies

```math
V_t(x)=\min_u\max_w\{\ell_t(x,u,w)+V_{t+1}(f_t(x,u,w))\}.
```

The [cost to go](GameTheoryLib/Dynamic/Defs.lean) starts at any history and agrees
at time zero with the forward trajectory sum (`costToGo_zero`).
For preordered costs with left-monotone addition, backward induction verifies
an upper bound for a proposed control (`costToGo_le_of_control`)
and a lower bound for a proposed response (`le_costToGo_of_response`)
on arbitrary action spaces.

For finite nonempty action types and linearly ordered costs, classical choice
selects `minimaxControl` and `worstResponse`. After every history
ending at $(t,x)$, one controller keeps the cost at most $V_t(x)$
(`costToGo_minimaxControl_le`) and one response forces at least $V_t(x)$
(`minimaxValue_le_costToGo_worstResponse`), characterizing achievable bounds
(`canGuarantee_iff_minimaxValue_le`) even for infinite state spaces.

With simultaneous moves, suppose the two feedback actions form a saddle
of each continuation game with cost $V_t(x)$ and $V_T=g$. The bounds hold
against history-dependent deviations after every history (`IsFeedbackSaddle`,
`isFeedbackSaddle_of_stageSaddle`) and give a full-horizon saddle
(`isSaddlePoint_of_stageSaddle`) on unbounded action spaces, ready for
[4B](#4b-zero-sum-lq-games-and-disturbance-attenuation).

**Example.** In [`Examples/Dynamic/Minimax.lean`](GameTheoryLib/Examples/Dynamic/Minimax.lean),
with zero stages the initial state determines the terminal cost; with one stage
of matching pennies, a disturbance observing the control forces 1A's upper value 1,
while reversing the moves gives the lower value 0 (`move_order_gap`).

**Plan & Read.** [Implementation plan](plans/3B.md). `[Ber17]` §1.6 and `[BO99]` Corollary 6.2.

### 3C Feedback Nash equilibria

- [x] **Verify a non-zero-sum equilibrium after every history.** Players
  observe the public state and move simultaneously. In
  [`Dynamic/FeedbackNash.lean`](GameTheoryLib/Dynamic/FeedbackNash.lean), a proposed feedback
  profile $p_t(x)$ is Nash in every subgame (`IsFeedbackNash`, `isFeedbackNash_of_stageNash`)
  if it is Nash in each `stageGame` and realizes the proposed continuation costs. For each player $i$, set

$$
Q_{i,t}(x,a)=\ell_{i,t}(x,a)+V_{i,t+1}(f_t(x,a)).
$$

Assume $V_{i,T}=g_i$ and $Q_{i,t}(x,p_t(x))=V_{i,t}(x)$ at every time
and state. These equalities alone [identify the remaining costs](GameTheoryLib/Dynamic/Defs.lean)
(`costToGo_eq_of_feedback`). For the Nash comparison, costs are preordered
with left-monotone addition; no player, state, or action set needs to be finite.

A unilateral change of policy (`profileRule_update`) replaces
only that player's action at each history. The deviator pays at least $V_{i,t}(x)$
(`le_costToGo_of_stageNash`) even when using the entire past, establishing
feedback Nash optimality including after off-path histories.

- [x] **Prove that feedback equilibria exist.** If the stage games have Nash equilibria for all costs to
  go, then [backward induction](GameTheoryLib/Dynamic/Existence.lean) gives a feedback Nash equilibrium
  (`exists_isFeedbackNash`). It is enough to consider costs to go with a property that each step keeps
  (`exists_isFeedbackNash_of_mem`). The same is true for feedback saddles (`exists_isFeedbackSaddle_of_mem`).
  If only one player moves at a time and all players have finitely many actions, then no assumption on the
  stage games is needed (`exists_isFeedbackNash_of_mover`).

**Example.** In [backup power](GameTheoryLib/Examples/Dynamic/BackupPower.lean),
either user can prevent an outage for 1. In the initial open-loop equilibrium (`plan_nash`),
Row maintains and neither schedules a repair; after an off-path outage, Row can
cut cost from 4 to 2 (`plan_not_nash_at_outage`). The feedback rule adds the
repair and is Nash after every history (`feedback_nash`).

**Plan & Read.** [Implementation plan](plans/3C.md). `[BO99]` §§6.2.1–6.2.2, Theorem 6.6, and §6.3, and `[MSZ20]` Theorem 7.9.

### 3D Reachability and invariance

- [x] **Characterize the states from which safety can be enforced.**
  The controller observes the state and moves first. The disturbance
  sees the full history and the current control. For nonempty action
  types, the [backward recursion](GameTheoryLib/Dynamic/Reachability.lean)
  (`canReachSafely_iff_of_recursion`) characterizes exactly when one state
  policy works against every response.

For $x^+=f(x,u,w)$ the [controlled predecessor](GameTheoryLib/Dynamic/Invariance.lean)
(`Invariance.controlledPre`) is $`\mathrm{Pre}(K)=\{x\mid\exists u\,\forall w,\ f(x,u,w)\in K\}`$.
The `safetySet` and `reachSet` iterations satisfy

```math
\begin{aligned}
K_0 &= S, & K_{n+1} &= S\cap\mathrm{Pre}(K_n),\\
R_0 &= G, & R_{n+1} &= G\cup(S\cap\mathrm{Pre}(R_n)).
\end{aligned}
```

From $K_n$ the controller can stay safe through time $n$ (`CanStaySafe`, `mem_safetySet_iff`).
For $G\subseteq S$, membership in $R_n$ means the controller can reach $G$ by time $n$
while staying safe through arrival (`CanReachSafely`, `mem_reachSet_iff`).
Every controlled invariant subset of $S$ survives every safety round.
For finite $S$ the sets stabilize within $|S|$ rounds (`Invariance.safetySet_stabilizes`)
at the greatest such subset (`Invariance.isGreatest_safetySet`), even when the state space is infinite.

In [`Dynamic/InvariantCover.lean`](GameTheoryLib/Dynamic/InvariantCover.lean),
a memoryless encoder and decoder can preserve $S$ with $k\ge1$ noiseless messages
(`Invariance.CanMaintainWith`) exactly when $k$ actions cover $S$ (`Invariance.canMaintainWith_iff_cover`):
$S\subseteq\bigcup_{j<k} C_{u_j}$, where $`C_u=\{x\in S\mid\forall w,\ f(x,u,w)\in S\}`$
(`Invariance.safeRegion`). Reusing the same [encoder and decoder at every step](GameTheoryLib/Dynamic/Reachability.lean)
(`trajectory_mem_of_invariant_code`) keeps the entire trajectory in $S$.

**Example.** In [integer sign invariance](GameTheoryLib/Examples/Dynamic/SignInvariance.lean)
($x^+=x+u+w$ with $`S=U=W=\{-1,1\}`$), each action protects only the opposite sign:
one message fails (`one_message_fails`) and two suffice (`two_messages_suffice`)
via $u=-x$. Both signs stay safe at every horizon, but the controller cannot force
a safe visit to the other sign (`reachSet_singleton`).

**Plan & Read.** [Implementation plan](plans/3D.md). `[BM15]` chs. 4–5 and `[TRZ19]` §§4.1 and 6.2.

### 3E Games against future selves

- [x] **Find equilibria of a person whose costs change over time.** At each decision time, a different
  self chooses the action and judges the present and the future by [its own
  costs](GameTheoryLib/Dynamic/FutureSelves/Defs.lean). States can be random. A policy is an equilibrium
  if no self gains by a change of its own action. This is a pure Nash equilibrium of the game in which
  each self in each state is a player (`isEquilibrium_iff_isNashEquilibrium`).
  - With finitely many actions, [backward induction](GameTheoryLib/Dynamic/FutureSelves/Equilibrium.lean)
    gives an equilibrium (`exists_isEquilibrium`).
  - If the selves agree about the future up to a factor, then an equilibrium is best for every self among
    all policies (`IsEquilibrium.selfCost_le`). Exponential discounting is such a case.
  - Under quasi-hyperbolic discounting, a further weight $\beta$ on the whole future makes the selves
    disagree.

**Example.** A [task with a deadline](GameTheoryLib/Examples/Dynamic/Deadline.lean) costs $3$ today, $5$
tomorrow, and $8$ if it is never done. With $\beta=1/2$, the best plan of today's self is to do it
tomorrow. Tomorrow's self would not follow this plan, so the task is done today in every equilibrium.

**Plan & Read.** [Implementation notes](plans/3E.md) · [Consumer tests](tests/DynamicConsumer.lean) ·
[Blueprint chapter 4](blueprint/src/chapters/04-dynamic.tex). Historical: `[Str55]`, `[PP68]` and `[Lai97]`.

### 3F Differential games

- [x] **Verify equilibria of games in continuous time.** A [play](GameTheoryLib/Dynamic/Differential/Defs.lean)
  is a continuous path of the state whose right derivative follows the dynamics, so actions may jump.
  - If a function of time and state solves the
    [Hamilton–Jacobi–Isaacs equation](GameTheoryLib/Dynamic/Differential/Isaacs.lean), then the saddle
    actions of the static games form a feedback saddle (`SolvesIsaacs.isFeedbackSaddle`).
  - With many players, the coupled Hamilton–Jacobi–Bellman equations give a
    [feedback Nash equilibrium](GameTheoryLib/Dynamic/Differential/FeedbackNash.lean)
    (`isFeedbackNash_of_stageNash`).
  - For [linear dynamics and quadratic costs](GameTheoryLib/Dynamic/Differential/LQ.lean), a solution of the
    Riccati differential equation gives linear rules and a bound on the effect of a disturbance, from any
    initial state (`energy_add_terminal_le`).
- [x] **Prove that solutions and plays exist.** A rule has a [play](GameTheoryLib/Dynamic/Differential/Trajectory.lean)
  from every state if the velocity under the rule is Lipschitz in the state (`DifferentialGame.exists_isPlay`).
  - With [continuous coefficients](GameTheoryLib/Dynamic/Differential/LQExistence.lean), the Riccati equation
    has a solution on the whole horizon if the control is at least as strong as the disturbance
    (`exists_isRiccatiSolution`), or if $\gamma$ is large (`eventually_exists_isRiccatiSolution`).
  - So for large $\gamma$ there is a feedback saddle, and the controller attenuates every continuous
    disturbance (`eventually_exists_isFeedbackSaddle`, `eventually_exists_attenuation`).

Outside linear-quadratic games, the theorems start from a smooth solution and do not say that one exists.
In an equilibrium, the rules have a play from each time and state. Values that are not smooth need viscosity
solutions, which are not covered. The critical value of $\gamma$ is not identified.

**Example.** In a [tug of war](GameTheoryLib/Examples/Dynamic/TugOfWar.lean), two players push a point in
opposite directions. The value at time $t$ and position $x$ is $2x^2/(3-t)$.

**Plan & Read.** [Implementation notes](plans/3F.md) · [Consumer tests](tests/DynamicConsumer.lean) ·
[Blueprint chapter 4](blueprint/src/chapters/04-dynamic.tex) · `[BO99]` §§5.3, 5.5.2, 6.5.1 and 6.5.2
and `[BB95]` §§4.2.2, 4.3.1 and 4.5.2. Historical: `[Isa65]`.

### 3L Bargaining with alternating offers

- [x] **Predict the agreement when players make offers in turn.** Two players share one unit. If an
  [offer](GameTheoryLib/Dynamic/AlternatingOffers.lean) is rejected, the other player makes the next one, and
  this can go on forever. Player $i$ multiplies later payoffs by $\delta_i<1$ per round.
  - There is exactly one subgame-perfect equilibrium (`isSubgamePerfect_iff`).
  - The first offer is accepted. The player who makes it gets $(1-\delta_j)/(1-\delta_i\delta_j)$, where $j$
    is the other player (`value_equilibrium`).
  - If the time between two offers goes to zero, then the shares are inversely proportional to the discount
    rates (`tendsto_proposerShare`).

**Example.** If two equally patient players [split one unit](GameTheoryLib/Examples/Dynamic/SplitTheUnit.lean)
with quick offers, their shares tend to the Nash bargaining solution of [8G](#8g-bargaining), which is one half
for each. If one player is more patient, then the limit is the Nash solution with unequal weights of
[8L](#8l-the-properties-of-the-nash-solution).

**Plan & Read.** [Implementation notes](plans/3L.md) · [Consumer tests](tests/DynamicConsumer.lean) ·
[Blueprint chapter 4](blueprint/src/chapters/04-dynamic.tex) · `[BOR92]` §§2.1–2.3. Historical: `[Rub82]`
and `[SS84]`.

### 3M A limited number of inspections

- [x] **Decide when to inspect if there are not enough inspections.** In each of $n$ stages, an inspectee can break
  the rules, but at most $k$ times. The inspector can inspect $m$ times. An undetected violation is worth one unit,
  and a detected one costs $b$ and [ends the game](GameTheoryLib/Dynamic/SequentialInspection.lean).
  - The value and optimal strategies of both players have explicit formulas (`isSaddlePoint`, `cost_optimal`).
  - The optimal probability of an inspection only depends on the remaining stages and inspections. So the inspector
    does not need to know about undetected violations (`isSaddlePoint_blindGame`).

**Example.** A treaty [forbids weapon tests](GameTheoryLib/Examples/Dynamic/TestBan.lean). There are ten suspicious
events and two inspections, and $b=1$. One possible test is worth $9/14$. The inspector looks at the first event
with probability $5/28$.

**Plan & Read.** [Implementation notes](plans/3M.md) · [Consumer tests](tests/DynamicConsumer.lean) ·
[Blueprint chapter 4](blueprint/src/chapters/04-dynamic.tex) · `[ASZ02]` §4.1. Historical: `[Dre62]` and `[vSt91]`.

### 3N Announced inspections

- [x] **Find out if an inspector should announce the inspection strategy.** As in 3M, there are $n$ stages, $m$
  inspections, and at most one violation. But now a detected violation is also
  [bad for the inspector](GameTheoryLib/Dynamic/AnnouncedInspection.lean), with a loss $a<1$. So the game is not zero-sum.
  - Both players mix at each stage with some, but not enough inspections left, and the probabilities are unique in a
    subgame-perfect equilibrium (`isSubgamePerfect_iff`). Both payoffs have explicit formulas
    (`IsSubgamePerfect.payoff_eq`).
  - If the inspector announces a strategy at the start, then the same strategy is optimal. The inspectee behaves legally
    as long as inspections are left (`isStackelbergEquilibrium_announcement`). The inspectee gets the same as before, and
    the inspector gets more (`IsSubgamePerfect.payoff_lt_announcement`).

**Example.** A food inspector can [visit a restaurant once in two weeks](GameTheoryLib/Examples/Dynamic/SpotCheck.lean),
with $a=1/2$ and $b=1$. The inspector expects $-2/3$ with a secret plan and $-1/3$ with a published plan.

**Boundary.** The inspectee is indifferent between legal behavior and a violation. The best announcement assumes that ties
are broken in favor of the inspector.

**Plan & Read.** [Implementation notes](plans/3N.md) · [Consumer tests](tests/DynamicConsumer.lean) ·
[Blueprint chapter 4](blueprint/src/chapters/04-dynamic.tex) · `[ASZ02]` §§4.1 and 5.2. Historical: `[Mas66]`.

### 3O Infinite games of perfect information

- [x] **Find out if one player can always win a game that never ends.** Two players
  [choose elements of a set](GameTheoryLib/Dynamic/InfiniteGame.lean), one after the other. The first player wins if the infinite
  sequence lies in a target set.
  - If the target is open or closed, then one of the players can always win (`canForce_or_of_isOpen`, `canForce_or_of_isClosed`).
  - For payoffs, the game has a value if the sets below each level are open or closed (`iSup_iInf_play_eq`). This covers
    all games with a fixed number of moves (`iSup_iInf_play_eq_of_finite`).
  - A player who moves infinitely often can avoid any countable set (`canForce_compl_of_countable`).
- [x] **Show that an assumption is necessary.** The axiom of choice gives a target such that
  [no player can always win](GameTheoryLib/Dynamic/UndeterminedGame.lean) (`exists_not_canForce`).

**Example.** Two players [write the digits of a number](GameTheoryLib/Examples/Dynamic/IrrationalNumber.lean). The second player can always
make it irrational.

**Boundary.** Martin's theorem on Borel sets is not included. There is a
[separate Lean formalization](https://arxiv.org/abs/2502.03432) of it (`[Man25]`), which also contains the open and closed case.

**Plan & Read.** [Implementation notes](plans/3O.md) · [Consumer tests](tests/DynamicConsumer.lean) ·
[Blueprint chapter 4](blueprint/src/chapters/04-dynamic.tex) · `[Myc92]` §§2–4. Historical: `[GS53]`.

### 3P A common resource that runs out

- [x] **Find out how fast several players use up a resource.** Each player [extracts from the same stock](GameTheoryLib/Dynamic/Differential/CommonResource.lean)
  in continuous time, and nothing grows back. The utility is a power or the logarithm of the extraction rate. The players can have different utilities and different discount rates.
  - There is an equilibrium in which each player always extracts a fixed share of the stock (`isEquilibrium_share`). The share has an explicit formula.
  - The strategies depend only on the stock. They are an equilibrium from each stock, and a deviation can have jumps.
- [x] **Show that the players are too fast.** Identical players all gain if they extract together like one player and share equally (`value_share_lt`).

**Example.** Two firms [share an oil field](GameTheoryLib/Examples/Dynamic/TwoOilFirms.lean). The competition makes the patient firm two times as fast.

**Boundary.** We do not show that this is the only equilibrium. For resources that grow back, see [3Q](#3q-a-common-resource-that-grows-back).

**Plan & Read.** [Implementation notes](plans/3P.md) · [Consumer tests](tests/DynamicConsumer.lean) ·
[Blueprint chapter 4](blueprint/src/chapters/04-dynamic.tex) · `[ClWa94]` §3.

### 3Q A common resource that grows back

- [x] **Find out how several players use a resource that grows back.** Several players [fish in the same lake](GameTheoryLib/Dynamic/Differential/RenewableResource.lean).
  The stock $x$ grows at the rate $x (a - b \ln x)$ with $b \ge 0$, and each player gets the discounted logarithm of the catch.
  - If all others catch fixed shares of the stock, then the best reply is the share $r + b$, where $r$ is the own discount rate. It does not depend on the others (`IsPlay.eventually_payoff_le`).
  - So these shares are an equilibrium (`isEquilibrium_share`).
  - For $b > 0$, the stock tends to a positive limit, and it is smaller if the players catch more (`tendsto_stock`).
- [x] **Show that the players catch too much.** Identical players all gain if they catch less and share equally (`value_share_lt`).

**Example.** [Two fishers](GameTheoryLib/Examples/Dynamic/TwoFishers.lean) catch more than three times as much fish in the long run if both halve their effort.

**Boundary.** Random growth, several species, other laws of growth and other equilibria are not included.

**Plan & Read.** [Implementation notes](plans/3Q.md) · [Consumer tests](tests/DynamicConsumer.lean) ·
[Blueprint chapter 4](blueprint/src/chapters/04-dynamic.tex) · `[ClWa94]` §4.

---

## 4 Quadratic and decentralized games

Construct feedback laws for linear-quadratic (LQ) games under `Dynamic/LQ/`
(with static quadratic saddles in `NormalForm/ZeroSum/{Quadratic,StateQuadratic}.lean`) and use
Phase 3 to verify them. The independent static team theorem in 4D
(`Information/Teams/`) uses convex optimization on a product of decision rules.

### 4A Quadratic games

- [x] **Certify quadratic equilibria by completing the square.** In
  [`MathlibExtras/QuadraticOptimization.lean`](GameTheoryLib/MathlibExtras/QuadraticOptimization.lean),
  completing the square (`complete_square`, `complete_square_of_mulVec_add_eq_zero`)
  characterizes global minimizers of symmetric positive semidefinite quadratics
  by `H *ᵥ uStar + b = 0` (`isGlobalMin_quadratic_iff_mulVec_add_eq_zero`),
  establishes uniqueness (`existsUnique_isGlobalMin_quadratic`) and minimum value
  $c - b^\top H^{-1} b$ (`min_le_quadratic_of_posDef`, `min_lt_quadratic_of_posDef`)
  when $H \succ 0$, provides the concave maximization dual, and certifies
  unboundedness in indefinite directions.

In [`MathlibExtras/SchurComplement.lean`](GameTheoryLib/MathlibExtras/SchurComplement.lean),
`IsUnit`-based Schur complement equivalences and block inverses prove that
$S + M^\top R^{-1} M \succ 0$ (`posDef_schurComplement_right`) and
$`K = \begin{pmatrix} R & M \\ M^\top & -S \end{pmatrix}`$ is invertible
(`isUnit_fromBlocks_neg`, `inv_fromBlocks_neg`) whenever $R \succ 0$ and
$S \succ 0$, alongside polarization extensionality for symmetric matrices
(`isSymm_ext_dotProduct_mulVec`).

In [`NormalForm/ZeroSum/Quadratic.lean`](GameTheoryLib/NormalForm/ZeroSum/Quadratic.lean),
`QuadraticGame` formalizes $J(u,w) = u^\top R u - w^\top S w + 2 u^\top M w + 2 r^\top u + 2 s^\top w + c$.
For $R, S \succeq 0$, saddle points coincide with solutions of the linear
stationarity system (`isSaddlePoint_iff_stationarity`), covering singular
boundaries. For $R, S \succ 0$, the unique saddle point (`existsUnique_isSaddlePoint`,
`isSaddlePoint_iff`) satisfies the Schur-complement elimination formulas
(`saddleCol_eq_schurComplement`, `saddleRow_eq_neg_inv`) with saddle value
$c + r^\top u^\star + s^\top w^\star = c - \binom{r}{s}^\top K^{-1}\binom{r}{s}$
(`cost_saddleRow_saddleCol`, `cost_saddleRow_saddleCol_eq_sub_inv`). In
[`NormalForm/ZeroSum/StateQuadratic.lean`](GameTheoryLib/NormalForm/ZeroSum/StateQuadratic.lean),
for state-parameterized games (`StateQuadraticGame`), `rowGain` and `colGain` give
linear feedback saddle laws (`isSaddlePoint_gains`), `valueMatrix` gives a
symmetric quadratic value form (`isSymm_valueMatrix`,
`cost_gains_eq_dotProduct_valueMatrix`, `cost_gains_eq_toQuadraticForm'`), and
`posSemidef_valueMatrix_of_nonneg_zero` preserves positive semidefiniteness for
4B's Riccati backward recursion.

**Example.** In [`Examples/NormalForm/QuadraticSaddle.lean`](GameTheoryLib/Examples/NormalForm/QuadraticSaddle.lean),
the unconstrained scalar game $(x + u + w)^2 + \rho u^2 - \gamma^2 w^2$
($\rho > 0$) has a unique saddle point for $\gamma^2 > 1$
(`isSaddlePoint_iff_of_one_lt_sq`, `cost_saddle_of_one_lt_sq`), retains the
unique boundary saddle $(-x, \rho x)$ with value $\rho x^2$ at the affine
threshold $\gamma^2 = 1$ (`isSaddlePoint_iff_of_sq_eq_one`, `cost_boundary`),
and is unbounded above in $w$ with no saddle for $\gamma^2 < 1$
(`not_bddAbove_of_sq_lt_one`, `no_saddle_of_sq_lt_one`), giving
`exists_saddle_iff` ($\iff 1 \le \gamma^2$).

**Plan & Read.** [Implementation plan](plans/4A.md). `[BB95]` ch. 2 and `[BO99]` §4.3.
*Reuse in 4B and 4C.* Coordinate vectors use `m → ℝ` with `[Fintype m]`.
4B uses `StateQuadraticGame` and its saddle gains. For 4C,
[`isGlobalMin_affine_quadratic_iff`](GameTheoryLib/MathlibExtras/QuadraticOptimization.lean)
reduces a quadratic plus the cost of an affine next state to
`isGlobalMin_quadratic_iff_mulVec_add_eq_zero`.

### 4B Zero-sum LQ games and disturbance attenuation

- [x] **Derive a finite-horizon Riccati recursion and verify a linear feedback
  saddle.** [`ZeroSumLQGame`](GameTheoryLib/Dynamic/LQ/ZeroSum/Defs.lean) uses
  $x^+=A_tx+B_tu+D_tw$ and simultaneous state feedback. The controller
  minimizes $`\|z_t\|^2-\gamma^2\|w_t\|^2`$ plus continuation cost, where
  $`\|z_t\|^2=x_t^\top Q_tx_t+u_t^\top R_tu_t`$. The disturbance maximizes it.
  Starting with $P_T=Q_T$, `WellPosed` requires $\gamma>0$, $Q_s\succeq0$
  for all $s$, $R_t\succ0$ and $\gamma^2I-D_t^\top P_{t+1}D_t\succ0$
  at each decision.

The [Riccati proof](GameTheoryLib/Dynamic/LQ/ZeroSum/Riccati.lean) identifies the
continuation game with 4A's `StateQuadraticGame`. It proves invertibility of
$\Lambda_t$ and derives the update $P_t=Q_t+A_t^\top P_{t+1}\Lambda_t^{-1}A_t$
from the static value matrix (`riccati_eq_valueMatrix`). Each $P_s$ is
symmetric positive semidefinite (`posSemidef_riccati`). The closed forms
`controlGain_eq` and `disturbanceGain_eq` give the two linear laws.

[Verification](GameTheoryLib/Dynamic/LQ/ZeroSum/Verification.lean) applies 3B after
every history (`isFeedbackSaddle`, `costToGo_eq`) and from every initial state
(`isSaddlePoint`). Even when the disturbance sees the current control, the
controller guarantees
$`\sum_{t<T}\|z_t\|^2+x_T^\top Q_T x_T\le\gamma^2\sum_{t<T}\|w_t\|^2+x_0^\top P_0 x_0`$
(`energy_add_terminal_le`). Dropping the terminal cost gives `outputEnergy_le`
and starting from rest gives the finite-horizon $H_\infty$ bound (`hinf_bound`).

- [x] **Prove that the game is solvable for large $\gamma$.** If $Q_s\succeq0$ and $R_t\succ0$, then
  `WellPosed` [holds](GameTheoryLib/Dynamic/LQ/ZeroSum/Existence.lean) for all large $\gamma$
  (`eventually_wellPosed`). So a feedback saddle and an attenuating controller exist without a condition on
  the recursion (`eventually_exists_isFeedbackSaddle`, `eventually_exists_attenuation`).

**Example.** For [two scalar stages](GameTheoryLib/Examples/Dynamic/ScalarLQ.lean)
with $x^+=x+u+w$, $Q_0=0$ and all remaining weights one, the strict test
holds iff $\gamma^2>c=1+\sqrt{2}/2$ for $\gamma>0$ (`wellPosed_iff`).
At equality the first disturbance curvature vanishes. The first-stage
saddle $(-x,x/c)$ still has value $x^2$ (`boundary_saddle`). Below the threshold
every causal controller faces unbounded total cost (`not_bddAbove_of_lt`). Including terminal
energy, the exact achievable levels from rest are $\gamma\ge\sqrt c$
(`canGuarantee_iff`).

**Plan & Read.** [Implementation plan](plans/4B.md). `[BB95]` §§3.2.2, 3.2.4,
3.3.1–2, Theorem 3.2 and equations (3.27)–(3.28), (3.37).

*Reuse in 4C.* Both recursions use `Fin.reverseInduction` and
`DynamicGame.costToGo_eq_of_feedback`. The invertibility proof for a
single saddle matrix depends on the zero-sum structure.

### 4C Non-zero-sum LQ games

- [x] **Construct a two-player feedback Nash equilibrium.**
  [`NashLQGame`](GameTheoryLib/Dynamic/LQ/Nash/Defs.lean) models simultaneous
  controls in $x^+=A_tx+B_{1,t}u_1+B_{2,t}u_2$. Each player pays a separate
  quadratic cost on the state and both efforts. Starting at $P_{i,T}=Q_{i,T}$,
  `WellPosed` requires symmetric weights, positive definite own-action
  blocks $H_i=R_{ii}+B_i^\top P_{i,t+1}B_i$ and an invertible joint
  response matrix $\Phi$ at every decision.

The [coupled Riccati proof](GameTheoryLib/Dynamic/LQ/Nash/CoupledRiccati.lean)
identifies stage Nash profiles with the stacked stationarity equations
even for semidefinite own-action blocks (`isNashEquilibrium_iff_stationarity`).
The off-diagonal blocks $B_i^\top P_{i,t+1}B_j$ need not be transposes of one another.
Under `WellPosed`, $`\Phi K=[B_i^\top P_{i,t+1}A]_i`$ gives the unique
stage Nash actions $u_i=-K_ix$ (`isNashEquilibrium_stageGame_iff`).
For $F=A-B_1K_1-B_2K_2$ the update
$P_{i,t}=Q_{i,t}+\sum_j K_j^\top R_{ij,t}K_j+F^\top P_{i,t+1}F$
preserves symmetry (`isSymm_riccati`).

[Verification](GameTheoryLib/Dynamic/LQ/Nash/Verification.lean) identifies
each remaining cost with $x^\top P_{i,t}x$ (`costToGo_eq`). Phase 3C then
rules out improvements by arbitrary unilateral history-dependent policies
after every history (`le_costToGo`, `isFeedbackNash`).

- [x] **Prove that the recursion is solvable in common cases.** Let the state weights and the
  cross weights be positive semidefinite and the own effort weights positive definite. Then
  [only the joint invertibility remains](GameTheoryLib/Dynamic/LQ/Nash/Existence.lean). It holds
  for a scalar state, for two equal costs, and when the effort weights are multiplied by a large
  number. In [a game with a planar state](GameTheoryLib/Examples/Dynamic/PlanarLQNash.lean) it
  fails, and there is no feedback Nash equilibrium.

**Example.** In [the scalar game](GameTheoryLib/Examples/Dynamic/ScalarLQNash.lean)
with $x^+=x+u_1+u_2$ and costs $r_i u_i^2+(x^+)^2$ for $r_i>0$, the gains
are $(r_2,r_1)/(r_1r_2+r_1+r_2)$. Both unilateral bounds are explicit
(`row_deviation`, `col_deviation`). Prices $(1,2)$ give gains $(2/5,1/5)$
and costs $(8/25,6/25)x^2$. The [consumer tests](tests/Examples/DynamicConsumer.lean)
also show that at zero prices both own blocks are identities while the
joint system is singular.

**Plan & Read.** [Implementation plan](plans/4C.md). `[BO99]` §6.2.2,
Theorem 6.6, Corollary 6.1, (6.17a–c) and Remarks 6.4–6.5.

*Notes for 4D.* A unilateral minimum supplies a first-order inequality for
one decision rule. In a team, summing those inequalities uses a common
objective and joint convexity. The affine quadratic lemma can handle the
individual minimizations in the estimation example.

### 4D Decentralized teams

- [x] **Prove finite-signal Radner optimality.**
  [`StaticTeam`](GameTheoryLib/Information/Teams/Defs.lean) gives each agent a
  private observation and a set of admissible rules. Person-by-person
  optimality is Nash equilibrium of the constrained game paying $-J$.
  [`isPersonByPersonOptimal_iff_isTeamOptimal`](GameTheoryLib/Information/Teams/Radner.lean)
  proves equivalence with global optimality for a jointly convex expected cost
  differentiable within the feasible product at the candidate. The
  [product minimum lemma](GameTheoryLib/MathlibExtras/FirstOrder.lean) adds
  the directional inequalities along feasible unilateral segments.

**Examples.** [Quadratic estimation](GameTheoryLib/Examples/Information/TeamEstimation.lean)
reduces to a diagonal quadratic for each agent and gives the conditional
equations on positive-mass signals. For two fair bits, unit effort prices
and $\theta=4y_1+4y_2-1$, the unique rules $2y_i$ attain cost $7$.
For the [cost](GameTheoryLib/Examples/Information/NonconvexTeam.lean) $(ab-1)^2$, the smooth,
separately convex cost stays at $1$ under any unilateral move from zero,
but $(1,1)$ achieves $0$.

**Plan and reading.** [Plan and notes for 5D](plans/4D.md) ·
[Consumer tests](tests/InformationConsumer.lean) · [Blueprint §7.1](blueprint/src/chapters/07-information.tex) ·
`[YB13]` §§2.2, 2.6.1, Lemma 2.6.1 and Theorem 2.6.3, following `[Rad62]`.

---

## 5 Stochastic and repeated games

Subphases 5A–5C, 5F–5H, 5K, 5M and 5AF–5AN belong to `Repeated/`, 5AO to `NormalForm/`, and 5AE is an example of a repeated game. Phase 5D lives in
[`Information/Experiments/`](GameTheoryLib/Information/Experiments.lean).
Phases 5E, 5U–5Y, 5AT, 5AU, 5BF and a part of 5AX live in [`Information/Communication/`](GameTheoryLib/Information/Communication.lean),
Phases 5L, 5Q, 5AV, 5AX, 5BD, 5BE and a part of 2BK in [`Information/Bayesian/`](GameTheoryLib/Information/Bayesian.lean), Phases 5R–5T in
[`Information/Auctions/`](GameTheoryLib/Information/Auctions.lean), Phases 5Z and 5AA–5AD in
[`Information/Trade/`](GameTheoryLib/Information/Trade.lean), Phases 5AP–5AS and 5AZ in
[`Information/Search/`](GameTheoryLib/Information/Search.lean), Phases 5N and 5BH in
[`Information/Statistics/`](GameTheoryLib/Information/Statistics.lean), and Phases 5O, 5P, 5AY, 5BA–5BC and 5BG in
[`Information/Knowledge/`](GameTheoryLib/Information/Knowledge.lean).
The shared [Ionescu–Tulcea layer](GameTheoryLib/MathlibExtras/TrajectoryMeasure.lean)
constructs the law of infinite sequences from finite prefixes. 5B also uses its
one-step integral rule, for vector payoffs.

### 5A Stochastic games

- [x] **Prove Shapley's theorem for finite discounted zero-sum games.**
  In the [observed-state model](GameTheoryLib/Repeated/Stochastic/Defs.lean), actions
  are simultaneous and $0\le\beta<1$. Applying 1C to each matrix
  $c(s,u,w)+\beta\sum_{s'}P(s'\mid s,u,w)V(s')$ gives a
  [sup-norm contraction with a unique fixed point](GameTheoryLib/Repeated/Stochastic/Shapley.lean).
  The [discounted tail bound](GameTheoryLib/Repeated/Stochastic/Discounted.lean)
  holds pathwise and in expectation. At the fixed point, any statewise
  mixed saddle selection [secures the value](GameTheoryLib/Repeated/Stochastic/Optimality.lean)
  from every state against arbitrary history-dependent opponents
  (`stationary_guarantees`, `exists_stationary_saddle`).

**Example.** In [two-state matching pennies with exit](GameTheoryLib/Examples/Repeated/TwoState.lean),
fair play costs $1/(2(1-\beta))$ and exit costs one. Above $\beta=1/2$,
every optimal strategy must exit immediately in the active state.

**Plan and reading.** [Implementation plan and notes for 5B](plans/5A.md) ·
[Consumer tests](tests/RepeatedConsumer.lean) · `[Sol22]` ch. 5 and `[Sha53]` Theorems 1–2.

### 5B Approachability

- [x] **Prove Blackwell's approachability criterion.** In a finite game with simultaneous moves and
  observed vector payoffs, a nonempty closed convex target is
  [approachable](GameTheoryLib/Repeated/Approachability/Basic.lean) if and only if every opponent
  mixture has a response whose expected payoff lies in the target
  (`isApproachable_iff_isResponsive`). In infinite dimension, the target must be complete.

The [response condition](GameTheoryLib/Repeated/Approachability/Response.lean) holds exactly when the
first player can keep the expected payoff in every half-space that contains the target
(`isResponsive_iff_forall_halfspace`). In that case a
[steering strategy](GameTheoryLib/Repeated/Approachability/Steering.lean) gives
$`\mathbb E\,d(\bar g_T,S)^2\le 4M^2/T`$ against every opponent, where $M$ is the diameter of the
payoffs (`exists_forall_integral_sq_infDist_le`). The average payoff then converges to the target almost
surely, at a speed that does not depend on the opponent (`Approaches.ae_tendsto`).

A target that is not convex is approachable if it is a
[B-set](GameTheoryLib/Repeated/Approachability/BSet.lean) (`IsBSet.isApproachable`). For nonempty
complete convex targets, the B-sets are exactly the approachable sets (`isApproachable_iff_isBSet`).

**Examples.** In a [planar game](GameTheoryLib/Examples/Repeated/PlanarTargets.lean), the target
$x+y\ge c$ is approachable if and only if $c\le1/2$. A
[B-set of three points](GameTheoryLib/Examples/Repeated/TruncatedTarget.lean) stops being a B-set
when it is cut to a ball that contains the payoffs, although the rest is still approachable.

**Plan & Read.** [Implementation plan](plans/5B.md) and
[notes on the textbook proof](plans/MSZ20-errata.md). `[MSZ20]` ch. 14 (historical: `[Bla56]`).

### 5C No-regret learning

- [x] **Connect external regret to equilibrium.** For losses in $[0,1]$
  on a finite nonempty action set, [Hedge](GameTheoryLib/Repeated/NoRegret/Hedge.lean)
  has regret at most $\log |A|/\eta+\eta T/8$ for every $\eta>0$.
  Tuning gives $\sqrt{T\log |A|/2}$ when $T>0$ and $|A|>1$.
  In a finite game with independent draws within each round, the
  [empirical joint law](GameTheoryLib/Repeated/NoRegret/Defs.lean) is an
  $\varepsilon$-[coarse correlated equilibrium](GameTheoryLib/NormalForm/Correlated.lean)
  [exactly when](GameTheoryLib/Repeated/NoRegret/CoarseCorrelated.lean) every player's average external regret is at most $\varepsilon$
  (`isApproxCCE_empirical_iff`). In zero-sum games the
  [empirical saddle gap](GameTheoryLib/Repeated/NoRegret/ZeroSum.lean)
  equals the sum of both average regrets (`mixedSaddleGap_empirical_eq`).

**Example.** In [matching pennies](GameTheoryLib/Examples/Repeated/NoRegret.lean)
each iterate of the four-step cycle has gap one. After any positive number
of periods both regrets vanish and the marginals form the fair saddle.
Two tuned Hedge learners have empirical gap at most $\sqrt{2\log 2/T}$.

**Plan and reading.** [Implementation and reuse notes](plans/5C.md) ·
[Consumer tests](tests/RepeatedConsumer.lean) · [Blueprint §6.5](blueprint/src/chapters/06-stochastic.tex) ·
`[CBL06]` Theorem 2.2 and §§7.3–7.4.

### 5D Information-theoretic games

- [x] **Prove the garbling direction of Blackwell's comparison of experiments.**
  [Experiments and randomized rules](GameTheoryLib/Information/Experiments/Defs.lean)
  have finitely supported rows on arbitrary alphabets.
  [Simulating the garbling before acting](GameTheoryLib/Information/Experiments/Blackwell.lean)
  preserves the action law in every state. Hence the garbled experiment's
  attainable risk set is a subset of the original one, and neither optimal
  Bayes nor minimax risk decreases. Point-mass channels recover
  [3A's decoder lift](GameTheoryLib/Dynamic/Observation.lean) at a fixed time.
- [x] **Prove the converse for finitely many states and signals.** If one experiment has at most
  the [Bayes risk of another](GameTheoryLib/Information/Experiments/BlackwellConverse.lean) for
  every loss, under one prior with full support, then the second is a garbling of the first.

**Example.** For a fair bit with zero-one loss, copying a
[binary symmetric sensor](GameTheoryLib/Examples/Information/BinarySensor.lean)
minimizes both average and worst-case error. A second channel changes both
optima from $\varepsilon$ to $\varepsilon+\eta(1-2\varepsilon)$ for
$\varepsilon,\eta\in[0,1/2]$. The increase is strict if
$\varepsilon<1/2$ and $\eta>0$.

**Plan and reading.** [Implementation and reuse in 5E](plans/5D.md) ·
[Consumer tests](tests/InformationConsumer.lean) · [Blueprint §7.2](blueprint/src/chapters/07-information.tex) ·
`[PW25]` §§28.1, 28.3, 33.7 and `[YB13]` §4.3, following `[Bla53]`.
Capacity saddle points (`[PW25]` §5.2) remain a [further direction](ROADMAP.md#further-directions).

### 5E Strategic communication games

- [x] **Find the value of Bayesian persuasion.** A sender commits to an
  [experiment](GameTheoryLib/Information/Experiments/Defs.lean) about the state. A receiver with the same
  prior sees the signal and chooses a best action, and among several the best one for the sender.
  - The [posterior beliefs](GameTheoryLib/Information/Experiments/Posterior.lean) average to the prior
    (`IsPosterior.iConvexComb_eq`). Conversely, every way to write the prior as an average of beliefs
    comes from an experiment (`exists_isPosterior_id`).
  - The best payoff of the sender is the
    [concave envelope](GameTheoryLib/MathlibExtras/ConcaveEnvelope.lean) of their
    [payoff as a function of the belief](GameTheoryLib/Information/Communication/Persuasion.lean)
    (`expectedSenderPayoff_le`, `exists_expectedSenderPayoff_eq`). An optimal experiment recommends an
    action, and at most as many actions as there are states.
- [x] **Compare with cheap talk.** Without commitment, both players choose
  [rules](GameTheoryLib/Information/Communication/CheapTalk.lean), and in an equilibrium neither gains by
  a change. There is always a babbling equilibrium (`IsBestResponse.isCheapTalkEquilibrium`). No
  equilibrium gives the sender more than the best experiment
  (`IsCheapTalkEquilibrium.le_concaveEnvelope`).

**Examples.** A [prosecutor](GameTheoryLib/Examples/Information/Prosecutor.lean) chooses an investigation,
and the judge convicts if guilt is at least as likely as innocence. If the accused is guilty with
probability $x<1/2$, the judge convicts with probability $2x$ under the best investigation, $x$ if the
truth comes out, and $0$ without an investigation. In the example with
[biased advice](GameTheoryLib/Examples/Information/BiasedAdvice.lean), the sender cannot reveal the state,
but a partial message is an equilibrium and helps both players. A sender can have
[good news](GameTheoryLib/Examples/Information/UnsharedNews.lean) to share and still gain from no experiment.

**Plan and reading.** [Implementation plan](plans/5E.md) · [Notes on the paper](plans/KG11-errata.md) ·
[Consumer tests](tests/InformationConsumer.lean) · `[KG11]`, `[CS82]`, and `[ALB17]`.

---

### 5F Regularized learning in games

- [x] **Show when learning leads to an equilibrium.** Each player adds scaled payoff
  gradients to a score and plays the [mirror map](GameTheoryLib/MathlibExtras/MirrorMap.lean)
  of a strongly convex regularizer. This
  [dual averaging](GameTheoryLib/Repeated/NoRegret/DualAveraging.lean) has bounded regret for
  arbitrary payoff vectors (`sum_inner_le_fenchelCoupling`).
  [Hedge](GameTheoryLib/Repeated/NoRegret/EntropicHedge.lean) is the case of
  [negative entropy](GameTheoryLib/MathlibExtras/NegEntropy.lean) (`toLp_hedge_weights`).
  A set is [variationally stable](GameTheoryLib/MathlibExtras/VariationalInequality.lean) if
  the field points away from it. For payoff gradients such a set
  [consists of the Nash equilibria](GameTheoryLib/NormalForm/VariationalStability.lean).
  On a compact convex set with a continuous field, play
  [approaches every stable set](GameTheoryLib/Repeated/Learning/Convergence.lean) if
  $\sum_n\gamma_n=\infty$ and $\sum_n\gamma_n^2<\infty$ (`IsDualAveraging.tendsto_infDist`).
  If the field is strongly monotone, $n$ rounds with a suitable constant step give an average
  squared distance of order $1/\sqrt n$ (`IsDualAveraging.average_sq_norm_sub_le`).
  Stability for some positive player weights is enough, and the players
  [need not know the weights](GameTheoryLib/Repeated/Learning/Decentralized.lean).
  The maximizers of a concave differentiable potential are stable, so players
  [learn the pure Nash equilibria](GameTheoryLib/Repeated/Learning/Potential.lean).
- [x] **Extend potentials to mixed strategies.** The expected value of a weighted potential is a
  [potential of the mixed extension](GameTheoryLib/NormalForm/Potential/Mixed.lean) with the
  same weights.
- [x] **Learn in finite potential games.** The beliefs of every
  [fictitious play](GameTheoryLib/Repeated/Learning/FictitiousPlay/Potential.lean)
  are eventually an $\varepsilon$-equilibrium for each $\varepsilon>0$.

**Examples.** With [alternating payoffs](GameTheoryLib/Examples/Repeated/OnlineLinear.lean)
the bound exceeds the exact regret by at most $1/(2\eta)$ after every even number of rounds.
With [two actions](GameTheoryLib/Examples/Repeated/LogisticHedge.lean) Hedge is a logistic function.
[A square-root loss](GameTheoryLib/Examples/NormalForm/SquareRootLoss.lean) has a stable point
without monotonicity. Play converges in the
[coupled quadratic game](GameTheoryLib/Examples/Repeated/CoupledQuadraticLearning.lean), but not in
the [bilinear zero-sum game](GameTheoryLib/Examples/Repeated/BilinearDualAveraging.lean), whose
field is monotone but not strictly. In
[a game with two payoff scales](GameTheoryLib/Examples/Repeated/WeightedLearning.lean)
the equilibrium is stable only after weighting, and play still converges.
Firms in [Cournot competition](GameTheoryLib/Examples/Repeated/CournotLearning.lean)
learn the equilibrium quantities from their marginal profits.
In a [coordination game](GameTheoryLib/Examples/NormalForm/Coordination.lean) the uniform
equilibrium does not maximize the expected potential. The beliefs of
[a fictitious play](GameTheoryLib/Examples/Repeated/FictitiousPlay.lean) of this game
converge to it although the players never coordinate. If the players break a tie differently,
they agree forever; under Footnote 6's tie-breaking rule, every off-diagonal fictitious play
is uniquely forced into a period-4 cycle whose beliefs converge to the uniform equilibrium. A
[three-player game](GameTheoryLib/Examples/Repeated/FictitiousPlayStep.lean) shows that the constant in
bound (1.6) of `[MS96b]` is too small, and a
[2×2 utility transformation](GameTheoryLib/Examples/Repeated/FictitiousPlayTransform.lean)
disproves Remark 3's claim that FPPS is invariant under strictly increasing transformations.
All five numbered/named results and remarks of `[MS96b]` (including Lemma 1 and Miyasawa's
theorem for nondegenerate 2×2 games in
[Miyasawa.lean](GameTheoryLib/Repeated/Learning/FictitiousPlayTwoPlayer/Miyasawa.lean))
are mapped in [MondererShapley1996b.lean](GameTheoryLib/Papers/MondererShapley1996b.lean); see the
[errata and proof notes](plans/MS96b-errata.md).

**Plan and reading.** [Implementation notes](plans/5F.md) · [Consumer
tests](tests/RepeatedConsumer.lean) · [Blueprint §6.6](blueprint/src/chapters/06-stochastic.tex) ·
`[MZ19]` §§2–4 and 6, with [notes on (H3)](plans/MZ19-errata.md), which fails for [projections to a
disc](GameTheoryLib/Examples/Repeated/DiscProjection.lean), `[MS96]` Theorem 2.4 and Lemma 2.10, and
`[MS96b]` (complete journal map).

### 5G Stochastic games with any number of players

- [x] **Define the value of stationary policies and prove its one-step equations.**
  In the [payoff-maximizing model](GameTheoryLib/Repeated/Stochastic/NPlayer/Defs.lean),
  all players see the state, act simultaneously and share one discount
  factor $0\le\beta<1$. Each player's
  [value](GameTheoryLib/Repeated/Stochastic/NPlayer/Value.lean) is a
  [discounted sum along a finite Markov chain](GameTheoryLib/MathlibExtras/DiscountedSum.lean).
  The one-step equations have no other solution (`value_eq`,
  `value_eq_of_auxiliary_eq`). The value is also the
  [expected discounted sum over infinite paths](GameTheoryLib/Repeated/Stochastic/NPlayer/Paths.lean),
  whose law comes from `Trajectory.law` (`discountedPayoff_stationary`).
- [x] **Characterize Nash policies.** Against stationary opponents, one deterministic
  stationary policy is a [best response](GameTheoryLib/Repeated/Stochastic/NPlayer/BestResponse.lean)
  from every first state, among all strategies that depend on the past
  (`exists_deterministic_bestResponse`). A policy is a Nash policy if and only if no action
  improves on it in one step (`isNashPolicy_iff_actionValue_le`).
- [x] **Prove that Nash policies exist.** Every game with finitely many players and states, and finite
  nonempty action sets, has a [Nash policy](GameTheoryLib/Repeated/Stochastic/NPlayer/Existence.lean) in stationary
  mixed actions (`exists_isNashPolicy`, Fink's theorem). The proof applies the lemma behind 7G and
  9A to one simplex per player and state.
- [x] **Find Nash policies without mixing in Markov potential games.** A
  [Markov potential](GameTheoryLib/Repeated/Stochastic/NPlayer/MarkovPotential.lean)
  changes exactly as the value of the player who changes their policy. Finite Markov
  potential games have a deterministic Nash policy
  (`IsMarkovPotential.exists_deterministic_nash`). There is a Markov potential if the
  actions do not move the state and every state game has a potential, or if the
  players' payoffs differ only by constants.
- [x] **Relate stationary policies to Nash policies.** The
  [policy gradient](GameTheoryLib/Repeated/Stochastic/NPlayer/PolicyGradient.lean)
  is the expected discounted number of visits times the value of the action. It is the
  derivative of the value, and of a Markov potential. If no linearized gain exceeds
  $\varepsilon$, the policy is $D\varepsilon/(1-\beta)$-Nash
  (`IsApproxStationary.isApproxNashPolicy`). Here $D$ compares the visits from every first
  state with the law of the first state.
- [x] **Prove a rate for independent gradient play.** A Markov potential is
  [linear up to a quadratic error](GameTheoryLib/Repeated/Stochastic/NPlayer/Smoothness.lean)
  with constant $L=(1+\beta)R\sum_i|A_i|/(1-\beta)^3$. If all players take
  [projected steps](GameTheoryLib/Repeated/Stochastic/NPlayer/GradientPlay.lean) of size $1/L$
  along their own gradients, one of the first $T$ policies is $\varepsilon$-Nash, with $T$ of order
  $1/\varepsilon^2$ (`IsMarkovPotential.exists_isApproxNashPolicy_gradientPlay`). This holds for
  the best round and exact gradients. Theorem 3 of `[ZRL24]` also states that the gains tend to zero,
  without a rate. This is not proved here.

The rate is a known result: Theorem 3 of `[ZRL24]` bounds the average of the squared gains.
The proof here uses no derivatives. It corrects the constants in `[LOPP22]`, see the
[errata and proof notes](plans/LOPP22-errata.md):

- Lemma 4.2 needs the factor $\sqrt{2|S|}$ instead of $\sqrt{|S|}$, and $D$ must cover every
  first state, not only a random one.
- The smoothness constant of Lemma 4.4 has a factor $\beta$ that should not be there. The
  constant is too small for $\beta\le1/10$.
- Theorem 4.5 inherits these constants.

**Examples.** [Two players prefer opposite states](GameTheoryLib/Examples/Repeated/OpposingStates.lean)
and the state changes when their actions differ. If the state never changes, one
player collects $2/(1-\beta)$ and the other nothing. One player who mixes equally
in every state fixes all values. Every state game has a potential, but for $\beta>0$ no
deterministic policy is a Nash policy, so there is no Markov potential and Fink's theorem needs mixing.
A [policy with one mistake](GameTheoryLib/Examples/Repeated/OneMistake.lean) shows that both changes
to Lemma 4.2 are needed. In [repeated coordination](GameTheoryLib/Examples/Repeated/CoordinationPlay.lean)
every valid smoothness constant is at least $1/(1-\beta)$. Gradient play that starts at equal
mixing stays there, at half of the largest value.

**Plan and reading.** [Implementation plan](plans/5G.md) ·
[Consumer tests](tests/RepeatedConsumer.lean) · [Blueprint §6.3](blueprint/src/chapters/06-stochastic.tex) ·
`[MSZ20]` §15.3.6 (historical: `[Fin64]`), `[LOPP22]` §§2–4, `[ZRL24]` §§2–3, Theorem 3 and Lemma 18, and `[AKLM21]` Lemmas 4.1 and D.3.

### 5H Repeated games with incomplete information

- [x] **Prove the theorem of Aumann and Maschler.** A state is drawn once from a finite set. The
  second player learns it, and the first player only knows its distribution $p$. In the
  [repeated zero-sum game](GameTheoryLib/Repeated/IncompleteInformation/Defs.lean) of this state, both
  players observe all actions, but the first player does not observe the costs. Let $u(p)$ be the value
  of the one-stage game with the average cost matrix.
  - The informed player can [guarantee](GameTheoryLib/Repeated/IncompleteInformation/Informed.lean) the
    [concave envelope](GameTheoryLib/MathlibExtras/ConcaveEnvelope.lean) $`\mathrm{cav}\,u(p)`$ in every
    number of stages (`concaveEnvelope_le_lowerValue`).
  - In $T$ stages, the uninformed player can
    [guarantee](GameTheoryLib/Repeated/IncompleteInformation/Uninformed.lean) every number above
    $`\mathrm{cav}\,u(p)+2M/\sqrt T`$, where $M$ is the diameter of the cost vectors (`upperValue_le`).
  - Hence the lower and upper values of the finite games
    [converge](GameTheoryLib/Repeated/IncompleteInformation/Value.lean) to $`\mathrm{cav}\,u(p)`$, and
    this is the uniform value (`tendsto_upperValue`, `isUniformValue_concaveEnvelope`).

The informed player draws a signal from a lottery that depends on the state. A
[single strategy](GameTheoryLib/Repeated/IncompleteInformation/Lottery.lean) without this lottery gives
the same law of the actions (`exists_strategy_integral_eq`).

**Example.** The first player pays $c$ if [both actions match the hidden
state](GameTheoryLib/Examples/Repeated/HiddenState.lean). For $c\ge0$ the uniform value is $`c\,p_0p_1`$, and
the informed player reaches it by ignoring the state. For $c\le0$ it is zero, and they reveal the state.

**Plan and reading.** [Implementation plan](plans/5H.md) · [Notes on the textbook](plans/MSZ20-errata.md) ·
[Consumer tests](tests/RepeatedConsumer.lean) ·
`[MSZ20]` §14.7 and Exercises 14.29, 14.30 and 14.33 (historical: `[AM95]`).

### 5K Stochastic games without discounting

- [x] **Prove that finite zero-sum stochastic games have a uniform value.** Consider the average cost of the first $n$
  stages. For every $\varepsilon>0$, each player has [one strategy](GameTheoryLib/Repeated/Stochastic/Undiscounted.lean)
  that secures the value up to $\varepsilon$ for all large $n$, against every history-dependent opponent and from every
  state (`isUniformValue_limitValue`). The uniform value is unique, and it is the limit of the normalized discounted
  values (`IsUniformValue.eq_limitValue`).
  - The value of a [matrix game](GameTheoryLib/NormalForm/ZeroSum/MatrixValue.lean) is a ratio of two determinants of
    its entries (`IsValue.exists_mul_denominator_eq`).
  - Hence the discounted value is a [root of a polynomial](GameTheoryLib/Repeated/Stochastic/Determinant.lean) in the
    discount rate and the value (`exists_polynomial`).
  - A bounded continuous [root](GameTheoryLib/MathlibExtras/PolynomialBranch.lean) converges at a power rate. So the
    normalized values $`v_\lambda`$ [converge](GameTheoryLib/Repeated/Stochastic/Asymptotic.lean) with
    $`|v_\lambda-v_0|\le C\lambda^a`$ (`exists_abs_normalizedValue_sub_le`).
  - A player who is optimal for a [discount rate that depends on the past
    payoffs](GameTheoryLib/Repeated/Stochastic/AdaptiveRate.lean) secures $`v_0-\varepsilon`$ on average (`exists_rate`).

**Example.** In the [Big Match](GameTheoryLib/Examples/Repeated/BigMatch.lean) the uniform value is zero. Against every
stationary strategy of the maximizer, the average payoff can be pressed down to almost $-1$. So the strategies need
memory.

**Plan and reading.** [Implementation plan](plans/5K.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[Mer02]` §§2, 4
and 5 (historical: `[SS50]`, `[BF68]`, `[BK76]`, `[MN81]`, `[AOB19]`).

### 5L Bayesian games

- [x] **Prove that finite games with incomplete information have equilibria.** In a
  [Bayesian game](GameTheoryLib/Information/Bayesian/Defs.lean), a profile of types is drawn from a common prior,
  and every player learns only their own type. In a Bayesian equilibrium, no type gains from another action.
  - The Bayesian equilibria are the Nash equilibria of the game in which the players choose their strategies
    before the types are drawn (`isNashEquilibrium_exAnteGame_iff`). Types of probability zero are allowed.
  - They are also the mixed equilibria of the [agent form](GameTheoryLib/Information/Bayesian/Existence.lean), in
    which every type is a player (`isNashEquilibrium_agentForm_iff`). So there is an equilibrium if the types and
    actions are finite (`exists_isBayesianEquilibrium`).
  - If the types do not affect the payoffs, every Bayesian equilibrium leads to a
    [correlated equilibrium](GameTheoryLib/Information/Bayesian/Correlated.lean) (`isCorrelatedEquilibrium_actionLaw`).
    A law is a correlated equilibrium if and only if it is a Bayesian equilibrium to follow the recommendations of a
    mediator who draws from it (`isBayesianEquilibrium_recommendation_iff`).
  - If [only one of two players](GameTheoryLib/Information/Bayesian/OneSided.lean) knows the state, there is one
    condition for every state and one on average (`isBayesianEquilibrium_oneSided_iff`).

**Examples.** Only one player knows [which of two matrices](GameTheoryLib/Examples/Information/PrivateMatrix.lean) is
played. All equilibria are found, and they form a segment. In
[quantity competition with a private cost](GameTheoryLib/Examples/Information/PrivateCost.lean) there is one
equilibrium, also among the mixed strategies. No firm loses on average if the cost becomes public.

**Plan and reading.** [Implementation plan](plans/5L.md) · [Notes on the textbook](plans/MSZ20-errata.md) ·
[Consumer tests](tests/InformationConsumer.lean) · `[MSZ20]` §§8.2 and 9.4 (historical: `[Har67]`).

### 5M Regret matching

- [x] **Prove that simple adaptive play leads to correlated equilibria.** Every player looks at the payoffs that they
  would have gained by other actions in the past.
  - With probabilities [proportional to the positive regrets](GameTheoryLib/Repeated/NoRegret/RegretMatching.lean), the
    average regrets for all actions are at most zero in the limit, whatever the other players do
    (`IsRegretMatching.ae_tendsto`). The mean square of their positive parts is at most $|A|B^2/n$ after $n$ rounds.
  - A player can also balance the regrets for all switches from an action $a$ to an action $b$
    (`IsSwitchRegretMatching.ae_tendsto`). If all players do so, the
    [empirical law of play](GameTheoryLib/Repeated/NoRegret/CorrelatedPlay.lean) converges almost surely to the set of
    correlated equilibria (`ae_tendsto_infDist_of_isSwitchRegretMatching`).
  - The same holds if all players only compare the other actions with their
    [last action](GameTheoryLib/Repeated/NoRegret/Inertia.lean), and otherwise repeat it
    (`ae_tendsto_infDist_of_isInertialMatching`). The mean square of the average regrets is at most of order
    $n^{-1/5}$.

**Example.** [Matching pennies](GameTheoryLib/Examples/Repeated/PenniesMatching.lean) has one correlated equilibrium.
So the frequency of every pair of actions converges to $1/4$ in the last procedure.

**Plan and reading.** [Implementation plan and proof](plans/5M.md) · [Consumer tests](tests/RepeatedConsumer.lean) ·
`[MSZ20]` §14.8 for external regret, `[HMC00]` §§2–3 and `[LT11]` §6.5 for switching and inertia.

### 5N Games from information theory and statistics

- [x] **Show that redundancy, growth and tests are games.** One side picks a code, an investment or a test, and the other
  side makes this as difficult as possible.
  - A coder does not know which of several sources is used. The smallest redundancy that a
    [code](GameTheoryLib/Information/Statistics/Redundancy.lean) can guarantee is the capacity of the channel from the
    source to the letter (`isGLB_redundancy`). If all letters are possible, the coder and nature have a saddle
    point (`exists_isSaddlePoint_redundancyGame`). Lengths are real numbers.
  - An investor splits the wealth between assets in every period. A
    [split](GameTheoryLib/Information/Statistics/Investment.lean) has the best growth in the long run if and only if no
    other split does better on average relative to it (`isLogOptimal_iff`). The wealth almost surely grows at this
    rate (`tendsto_log_prod_wealth_div`).
  - In a [horse race](GameTheoryLib/Information/Statistics/HorseRace.lean), only bets that are proportional to the
    probabilities are optimal, for all odds (`isLogOptimal_raceReturn_iff`). A signal raises the growth rate by its
    mutual information with the winner (`log_growthFactor_signal_sub`).
  - The same split is optimal in a [contest](GameTheoryLib/Information/Statistics/InvestmentContest.lean) over one
    period, together with a uniform stake. The value of this game is $1/2$ (`isSaddlePoint_investmentContest`).
  - The best [tests](GameTheoryLib/Information/Statistics/HypothesisTest.lean) are likelihood ratio tests, also if a
    violator chooses between several laws (`exists_isSaddlePoint_nondetectionGame`).
  - An [inspection game](GameTheoryLib/Information/Statistics/Inspection.lean) is not a zero-sum game. All its equilibria
    are described (`isEquilibrium_iff`), if some violation only leads to signals that are also possible for legal
    behavior. For finitely many violations there is always one (`exists_isEquilibrium`).

**Examples.** For [two sources](GameTheoryLib/Examples/Information/TwoSources.lean) that send the same letter with
probability $a$, the redundancy is $(1-a)\log2$. To bet [everything on the favorite](GameTheoryLib/Examples/Information/DoubleOrNothing.lean)
has the best average and loses everything in the long run. An inspector who sees a
[noisy reading](GameTheoryLib/Examples/Information/SuspiciousReading.lean) ignores half of the suspicious ones.

**Plan and reading.** [Implementation plan](plans/5N.md) · [Consumer tests](tests/InformationConsumer.lean) ·
`[CT06]` §§6.1–6.2, 11.7, 13.1, 16.1–16.2 and 16.6, and `[ASZ02]` §3.1.

### 5O Common knowledge

- [x] **Show that players cannot agree to disagree.** Every player has a partition of the states of the world and learns
  the cell of the true state.
  - An event is [common knowledge](GameTheoryLib/Information/Knowledge/CommonKnowledge.lean) if everybody knows it,
    everybody knows that everybody knows it, and so on. This holds if and only if the event contains every state that can
    be reached from the true state by steps that some player cannot notice (`isCommonKnowledge_iff`).
  - Let the players have the same prior. If two players have common knowledge of their
    [conditional expectations](GameTheoryLib/Information/Knowledge/Agreement.lean) of a quantity, these are equal
    (`eq_of_isCommonKnowledge_posteriorMean`). It is never common knowledge that both sides of a bet expect to win
    (`not_isCommonKnowledge_bet`).
  - If the players announce their expectations again and again, they agree after finitely many rounds. This needs finitely
    many states and players (`exists_forall_posteriorMean_eq`).

These results are for states of positive probability.

**Example.** Two players first believe in an event with the probabilities $1/3$ and $1/2$. After
[two rounds of announcements](GameTheoryLib/Examples/Information/TwoAnnouncements.lean), both are certain.

**Plan and reading.** [Implementation plan](plans/5O.md) · [Consumer tests](tests/InformationConsumer.lean) ·
`[MSZ20]` §§9.1–9.2 (historical: `[Aum76]`, `[GP82]`).

### 5P Belief spaces

- [x] **Let the players be wrong.** In each state of a [belief space](GameTheoryLib/Information/Knowledge/BeliefSpace.lean), every
  player has a belief about the state, and knows this belief. The beliefs need not come from a common prior.
  - An event is common belief if and only if it contains every state that can be reached from the true state, if in each step
    some player considers the next state possible (`isCommonBelief_iff`).
  - The states that can be reached are the smallest set that the players never leave in their beliefs (`isLeast_minimal`).
- [x] **Find out if there is a common prior.** A distribution is [consistent](GameTheoryLib/Information/Knowledge/Consistency.lean) if it is the
  average belief of every player. Then all beliefs are its conditional distributions (`isConsistent_iff`).
  - If no smaller set of states is enough, then there is at most one consistent distribution (`IsConsistent.eq_of_minimal`).
  - If the true state is consistent, then this is common belief (`isCommonBelief_consistentStates`). If it is not, then the players can
    be wrong about it.

**Example.** One player is sure of rain, and the other one is sure of snow, but [it is dry](GameTheoryLib/Examples/Information/SharedMistake.lean).
No common prior explains this. But it is common belief that there is one.

**Plan and reading.** [Implementation plan](plans/5P.md) · [Consumer tests](tests/InformationConsumer.lean) ·
`[MSZ20]` §§10.1, 10.2, 10.4 and 10.6.

### 5Q Beliefs without a common prior

- [x] **Bet if and only if the beliefs do not fit together.** A [bet](GameTheoryLib/Information/Knowledge/Betting.lean) moves money between the
  players, and the amounts depend on the state. For finitely many states, there is a common prior if and only if no bet always looks
  good to all players (`exists_isConsistent_iff`).
  - For one state: the bet looks good to all players, and this is common belief (`exists_isConsistent_iff_isCommonBelief`).
  - For two players, a bet is one random variable (`exists_isConsistent_iff_fin_two`).
- [x] **Play without a common prior.** In a [subjective game](GameTheoryLib/Information/Bayesian/Subjective.lean), every type has a belief about the
  state. If there are finitely many states and actions, then there is a Bayesian equilibrium (`exists_isBayesianEquilibrium`).
  - Any common prior gives the same equilibria if the payoffs are rescaled (`isBayesianEquilibrium_rescaled_iff`).
  - The equilibria are the Nash equilibria before the players learn their types, also with different priors
    (`isNashEquilibrium_exAnteGame_iff`).

**Example.** Two players have [beliefs that do not fit together](GameTheoryLib/Examples/Information/IncompatibleBeliefs.lean). There is a
bet that both of them always like. The game has a Bayesian equilibrium in which all types mix.

**Plan and reading.** [Implementation plan](plans/5Q.md) · [Consumer tests](tests/InformationConsumer.lean) ·
`[MSZ20]` §10.5, with a [correction](plans/MSZ20-errata.md#example-1041), and Exercise 10.28 · `[AH02]` Proposition 9.2.

### 5R Auctions

One object is for sale. All buyers know their own values, which are independent, and send bids.

- [x] **Revenue equivalence.** Take an [equilibrium](GameTheoryLib/Information/Auctions/RevenueEquivalence.lean) in which the highest
  value wins and a buyer with value zero pays nothing on average. The expected payments depend only on the laws of the values
  (`IsEquilibrium.expectedPayment_eq`). So all such auctions give the same expected revenue (`IsEquilibrium.revenue_eq_revenue`).
- [x] **Three auctions.** [Equilibria](GameTheoryLib/Information/Auctions/Symmetric.lean) are found for each of them. Let $Y$ be
  the highest value of the other buyers.
  - Second price: all buyers bid their values, also with different laws (`isEquilibrium_secondPrice`).
  - First price: a buyer with value $v$ bids the mean of $Y$, given $Y \le v$ (`isEquilibrium_firstPrice`).
  - All pay: she bids the integral of $Y$ over the event $Y \le v$ (`isEquilibrium_allPay`).
- [x] **Uniqueness.** In the first-price and all-pay auctions, no other increasing strategy that all buyers share is an equilibrium
  (`IsEquilibrium.eq_firstPriceBid`, `IsEquilibrium.eq_allPayBid`).

**Example.** Two buyers have [uniform values](GameTheoryLib/Examples/Information/UniformAuction.lean) on $[0, 1]$. The first-price bid is
half the value. The seller earns $1/3$ in all three auctions.

**Plan and reading.** [Implementation plan](plans/5R.md) · [Consumer tests](tests/InformationConsumer.lean) ·
`[MSZ20]` §12.5. For mechanisms and optimal auctions, see [EconCSLib](https://github.com/gametheoryinlean/EconCSLib).

### 5S Buyers who avoid risk

A [utility function](GameTheoryLib/Information/Auctions/RiskAversion.lean) $U$ gives the value of money to the buyers. If $U$ is concave, then they avoid
risk.

- [x] **Second price.** All buyers still bid their values (`isUtilityEquilibrium_secondPrice`).
- [x] **First price.** In an increasing equilibrium that all buyers share, a strictly concave $U$ leads to higher bids
  (`IsUtilityEquilibrium.firstPriceBid_lt_bid`), and a convex $U$ does not (`IsUtilityEquilibrium.bid_le_firstPriceBid`).
- [x] **Revenue.** If the buyers avoid risk, then the seller earns more with first prices than with second prices
  (`IsUtilityEquilibrium.revenue_secondPrice_lt`). So revenue equivalence fails.
- [x] **Power functions.** For $U(x) = x^c$, a formula gives an equilibrium (`isUtilityEquilibrium_powerBid`).

**Example.** Two buyers have [uniform values](GameTheoryLib/Examples/Information/CautiousBidders.lean) and the utility $x^c$. They bid $v / (1 + c)$. The seller
earns more than with second prices if and only if $c < 1$.

**Plan and reading.** [Implementation plan](plans/5S.md) · [Consumer tests](tests/InformationConsumer.lean) ·
`[MSZ20]` §12.7 and Exercises 12.25–12.27.

### 5T Reserve prices and entry fees

The seller does not have to sell. He can set a lowest price $\rho$, or let every buyer who takes part pay a fee.

- [x] **Reserve price.** Let $Y$ be the highest value of the other buyers. In the
  [first-price auction](GameTheoryLib/Information/Auctions/Reserve.lean), a buyer with value $v \ge \rho$ bids the mean of
  $\max(Y, \rho)$, given $Y \le v$ (`isEquilibrium_firstPriceReserve`). In the second-price auction, she bids $v$
  (`isEquilibrium_secondPriceReserve`). Both auctions give the same revenue (`revenue_firstPriceReserve_eq`).
- [x] **Entry fee.** In a [second-price auction](GameTheoryLib/Information/Auctions/EntryFee.lean) with a fee, only buyers with a value of
  at least $r$ take part (`isEquilibrium_secondPriceFee`). For every fee and every buyer, there is such an $r$ (`exists_mul_rivalLaw_eq`).
- [x] **Comparison.** The fee gives the same payments and the same revenue as the reserve price $r$ (`revenue_secondPriceFee`).

**Example.** The values of $n$ buyers are [uniform](GameTheoryLib/Examples/Information/ReservePrice.lean) on $[0, 1]$. The best reserve price is
$1/2$ for every $n$. For $n = 2$, the revenue grows from $1/3$ to $5/12$.

**Plan and reading.** [Implementation plan](plans/5T.md) · [Consumer tests](tests/InformationConsumer.lean) ·
`[MSZ20]` §12.5.4, Example 12.34, and Exercises 12.14 and 12.15.

### 5U Signals that have a cost

A sender knows the own type and sends a signal. The cost of the signal depends on the type, so the signal can show the type.

- [x] **Equilibria.** In a [signalling game](GameTheoryLib/Information/Communication/Signalling.lean), the rules are a Nash equilibrium if and only
  if each type only sends best signals, and each answer to a used signal is a best reply for the belief from Bayes' rule
  (`isNashEquilibrium_iff`). If higher types suffer less from higher signals, then higher types send higher signals
  (`IsNashEquilibrium.le_of_lt`).
- [x] **Only one outcome.** In a [market](GameTheoryLib/Information/Communication/MarketSignalling.lean) with two qualities, there are many sequential
  equilibria. Only one outcome passes the intuitive criterion of Cho and Kreps (`IsRegularMarket.eq_of_not_failsIntuitiveCriterion`). The low
  quality sends no signal, and the high quality sends the smallest signal that is not worth imitating.

**Example.** A seller gives a [warranty](GameTheoryLib/Examples/Information/Warranty.lean) for a used car. The outcome does not depend on the share of
good cars. If more than half of the cars are good, then both types would like it better if there were no warranties.

**Plan and reading.** [Implementation plan](plans/5U.md) · [Consumer tests](tests/InformationConsumer.lean) · `[KrSo94]` §§2–5.

### 5V Buyers who offer contracts

The market is that of 5U, but the buyers move first. Several buyers offer contracts, each with a signal and a price. Then the seller, who knows the
quality, chooses one of them or none.

- [x] **Only one outcome.** In each [equilibrium](GameTheoryLib/Information/Communication/Screening.lean) in pure strategies, no buyer has a profit
  (`IsScreeningEquilibrium.buyerProfit_eq_zero`). The outcome is the one of 5U: the low quality uses no signal, and the high quality uses the smallest
  signal that is not worth imitating (`IsScreeningEquilibrium.exists_choice_eq`).
- [x] **Existence.** An equilibrium does not always exist. There is an exact condition on the costs and the share of the low quality
  (`exists_isScreeningEquilibrium_iff`). If the low quality is rare, then there is no equilibrium (`not_exists_isScreeningEquilibrium`).

**Example.** Buyers offer contracts with a [warranty](GameTheoryLib/Examples/Information/WarrantyOffers.lean) for used cars. An equilibrium exists if
and only if at most half of the cars are good.

**Plan and reading.** [Implementation plan](plans/5V.md) · [Consumer tests](tests/InformationConsumer.lean) · `[KrSo94]` §6.

### 5W Agreement when some players lie

Some players want to agree on a value. They send private messages in rounds. But some of them are bad and can send any messages, and nobody knows who is
bad. The good players have to decide on the same value. If all inputs are the same, then this has to be the value. This is called Byzantine agreement.

- [x] **A third is too many.** If at most `t` of `n` players are bad and `n ≤ 3 * t`, then no [protocol](GameTheoryLib/Information/Communication/RoundProtocol.lean)
  works, with any number of rounds (`RoundProtocol.not_reachesAgreement`).
- [x] **Fewer than a third is fine.** If `n > 3 * t`, then the [protocol](GameTheoryLib/Information/Communication/ByzantineAgreement.lean) of Lamport,
  Shostak and Pease works with `t + 1` rounds (`reachesAgreement_reportProtocol`). Together, this is an exact condition
  (`exists_reachesAgreement_iff`).

**Example.** Four [sensors](GameTheoryLib/Examples/Information/LyingSensor.lean) can agree if one of them is broken, but one vote is not enough for this.
Three sensors cannot agree.

**Plan and reading.** [Implementation plan](plans/5W.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Lin94]` §2.

### 5X Agreement in a network

This continues 5W. Now only neighbors in a network can send messages to each other.

- [x] **The network needs enough links.** If `2 * t` players or fewer can cut the network into two parts, then no
  [protocol](GameTheoryLib/Information/Communication/RoundProtocol.lean) works against `t` bad players
  (`RoundProtocol.ReachesAgreement.preconnected`).
- [x] **Enough links are enough.** In all other networks, the players can [pass messages on](GameTheoryLib/Information/Communication/MessageRelay.lean)
  with the list of the players on the route, and they can find out which copies are true. So each protocol for linked players also works in the network,
  with more rounds (`RoundProtocol.ReachesAgreement.relay`).
- [x] **An exact condition.** Agreement in a network is possible if and only if fewer than a third of the players are bad and the network has enough links
  (`exists_usesOnly_reachesAgreement_iff`).

**Example.** Six [stations](GameTheoryLib/Examples/Information/StationRing.lean) in a ring cannot agree if one of them can be broken. If each station
reaches all others except the opposite one, then they can agree.

**Plan and reading.** [Implementation plan](plans/5X.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Lin94]` §2.1.

### 5Y Computing with secret numbers

Each player has a secret number. The players want to know the value of a function of all numbers. A mediator could compute it, but here there is no
mediator.

- [x] **Share a secret.** A dealer gives one share of a [secret](GameTheoryLib/Information/Communication/SecretSharing.lean) to each player. Any `t + 1`
  players can find the secret (`sum_revealWeight_mul_secretShare`), but `t` players know nothing about it (`card_secretShare_eq`).
- [x] **Wrong shares.** If at most `t` players show wrong shares, then the secret is still determined, if and only if there are more than `3 * t`
  players (`secret_unique_iff`).
- [x] **Compute in private.** The players can [add and multiply](GameTheoryLib/Information/Communication/PrivateComputation.lean) shared secrets. If all
  players follow the rules, and if there are more than `2 * t` players, then they can compute every function over a finite field. Each player learns
  the own result, and no `t` players together learn anything else (`exists_private_computation`).

**Example.** Three [providers](GameTheoryLib/Examples/Information/SecretVeto.lean) share a frequency band only if all agree. If one says no, then the
others do not know who it was.

**Plan and reading.** [Implementation plan](plans/5Y.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Lin94]` §§3.2.5 and 3.3.

### 5Z Trade with private values

A good should go to the player with the highest value. All players only know their own values. We ask for payments such that nobody wants to lie,
everybody wants to take part, and no money comes from outside.

- [x] **Payoffs up to a constant.** If two [mechanisms](GameTheoryLib/Information/Trade/Defs.lean) give the same amounts and nobody wants to lie, then
  the payoffs of a player differ by a constant (`TradingMechanism.IsIncentiveCompatible.exists_payoff_eq_add`).
- [x] **When is it possible?** For any number of players, there is an [exact condition](GameTheoryLib/Information/Trade/Efficient.lean)
  (`IsEfficientRule.isEfficientTradePossible_iff`). The payments can balance for all values, not only on average
  (`TradingMechanism.exists_sum_money_eq`).
- [x] **One seller and one buyer.** This is the theorem of Myerson and Satterthwaite. If both [orders of the
  values](GameTheoryLib/Information/Trade/TwoTraders.lean) are possible, then efficient trade is not possible
  (`isEfficientTradePossible_oneUnit_iff`).
- [x] **Partners who split up.** Several [partners](GameTheoryLib/Information/Trade/Partnership.lean) own shares of a good. There is an exact condition on
  the shares (`isEfficientTradePossible_partners_iff`). Equal shares always work (`isEfficientTradePossible_equalShares`), but one owner of everything
  does not (`not_isEfficientTradePossible_oneOwner`).

**Example.** Two [partners](GameTheoryLib/Examples/Information/TwoPartners.lean) have uniform values on $[0, 1]$. They can split up if and only if no
share is larger than about $0.79$.

**Plan and reading.** [Implementation plan](plans/5Z.md) · [Consumer tests](tests/InformationConsumer.lean) · `[ACD02]` §2. For the payments of Vickrey,
Clarke and Groves, see also [EconCSLib](https://github.com/gametheoryinlean/EconCSLib).

### 5AA The best possible trade

Often, efficient trade is not possible, see 5Z. So which possible trade gives the largest mean gain?

- [x] **Which trades are possible?** For any number of players and any [rule](GameTheoryLib/Information/Trade/Possible.lean), there is an exact condition
  (`exists_money_iff_rent`). The mean amounts must grow with the values, and the gain must pay for what the players get because they know more.
- [x] **Virtual values.** For one [seller and one buyer](GameTheoryLib/Information/Trade/SecondBest.lean) with densities, the condition uses the virtual
  values (`isPossibleTrade_iff`).
- [x] **The best trade.** They trade if the value of the buyer is higher after a correction. With the right size of the correction, no possible rule has a
  larger mean gain (`integral_gain_le_of_isPossibleTrade`).

**Example.** Two traders with uniform values on $[0, 1]$ make offers at the same time. In a [double
auction](GameTheoryLib/Examples/Information/DoubleAuction.lean), linear offers are an equilibrium (`isEquilibrium_linear`). The mean gain is $9/64$, and no
possible rule gives more (`integral_gain_le`). With efficient trade, it would be $1/6$.

**Plan and reading.** [Implementation plan](plans/5AA.md) · [Consumer tests](tests/InformationConsumer.lean) · `[ACD02]` §2.

### 5AB When does a market break down?

A seller knows the quality of a good, and the buyer does not. The good is worth more to the buyer, so trade is always good. But a buyer who
offers a price must expect to get only the bad qualities.

- [x] **Which rules are possible?** There is an [exact condition](GameTheoryLib/Information/Trade/AdverseSelection.lean) (`exists_payment_iff`). Better
  qualities must be sold less often, and one integral must not be negative.
- [x] **Selling everything.** This is possible if and only if the mean value for the buyer is at least the value of the best quality for the seller
  (`exists_alwaysSell_iff`).
- [x] **Breakdown.** Some trade is possible if and only if it is possible with one fixed price (`exists_sale_iff`). So if no price works, then no other
  mechanism works.
- [x] **The best trade exists.** This completes 5AA. For [two traders with private values](GameTheoryLib/Information/Trade/BestTrade.lean), there is a
  correction of the right size (`exists_best_trade`).

**Example.** The quality of a used [car](GameTheoryLib/Examples/Information/Lemons.lean) is uniform on $[0, 1]$, and the car is worth $\beta$ times as much
to the buyer. For $\beta < 2$, no car with a positive quality is ever sold (`eq_zero_of_lt_two`). For $\beta \ge 2$, all cars can be sold.

**Plan and reading.** [Implementation plan](plans/5AB.md) · [Consumer tests](tests/InformationConsumer.lean) · `[ACD02]` §2.

### 5AC Does it help a seller if the price can change?

A seller names a price, and only the buyer knows what the good is worth. Can the seller earn more with different prices at different dates?

- [x] **All prices fixed in advance.** Then the answer is no. No [list of prices](GameTheoryLib/Information/Trade/FixedPrice.lean) and no lottery has a
  larger mean profit than the best fixed price (`IsPossibleOffer.integral_le`, `integral_discounted_price_le`). This holds for each law of the values.
- [x] **A new price at each date.** The seller cannot promise that the price will not fall. We define a [simple
  equilibrium](GameTheoryLib/Information/Trade/RepeatedOffers.lean) in which the seller and
  all remaining types of the buyer have a best answer after each price.
- [x] **The conjecture of Coase, for one example.** The value is uniform on $[0, 1]$. We find such an
  [equilibrium](GameTheoryLib/Examples/Information/PatientBuyers.lean) for each discount factor $\delta < 1$ (`isStationaryEquilibrium`). For
  $\delta \to 1$, the first price and the profit go to zero, and nothing is lost for both players together (`tendsto_firstPrice`, `tendsto_profit`,
  `tendsto_gain`).

**Example.** The best fixed price is $1/2$, and the profit is $1/4$. For $\delta = 3/4$, the first price without a promise is only $1/3$, and the
profit is $1/6$.

**Plan and reading.** [Implementation plan](plans/5AC.md) · [Consumer tests](tests/InformationConsumer.lean) · `[ACD02]` §§3.1, 4.1.

### 5AD The Coase conjecture

In 5AC, patient buyers take all power from the seller, but only in one example. Here we prove this for each law of the values without atoms.

- [x] **The conjecture.** Take the simple [equilibria](GameTheoryLib/Information/Trade/CoaseConjecture.lean) of 5AC in which buyers with higher values
  accept higher prices, and no price is negative. If the discount factor is close enough to one, then in each of them the first price and the profit are
  at most $l + \varepsilon$ (`coase_conjecture`). Here $l$ is the lowest value of the buyer.
- [x] **Why?** A buyer only accepts a high price if it stays high for a long time. But a seller could go through all high prices in a few dates
  (`sweep_le_value`). So after a short time, almost nothing can be left to gain (`mul_remaining_le`).
- [x] **An example.** The values are uniform on $[l, b]$ with $0 < l < b \le 2 l$. Then there is an equilibrium in which the seller [sells at
  once](GameTheoryLib/Examples/Information/KnownGain.lean) for the price $l$. This holds for each $\delta < 1$ (`KnownGain.isStationaryEquilibrium`).

**Plan and reading.** [Implementation plan](plans/5AD.md) · [Consumer tests](tests/Examples/InformationConsumer.lean) · `[ACD02]` §§3.1, 4.1.

### 5AE Two users ask the same server

Two users share a server. A user first sends a request, and then a packet. If both users send a request at the same time, then the requests are lost, and
nobody is told. So a user does not know if the server waits for its packet. What one user wins, the other one loses.

- [x] **Two steps of memory are enough.** There is a [plan](GameTheoryLib/Examples/Repeated/ServerRequests.lean) that only looks at the last two own
  actions. Its expected gain in $n$ slots is at least $-(3/4)^n$ against each other plan (`ServerRequests.neg_pow_le_gain_twoStep`). So the value of a
  long round goes to zero, and both users can use this plan (`ServerRequests.value_zero`).
- [x] **One step is not enough.** For each plan that only looks at the last action, the other user has a plan that wins a fixed positive amount in all
  long rounds (`ServerRequests.exists_gain_le_of_lastAction`).

**Plan and reading.** [Implementation plan](plans/5AE.md) · [Consumer tests](tests/Examples/RepeatedConsumer.lean) · `[LT11]` §9.5.1 with the
[errata](plans/LT11-errata.md#requests-to-a-server).

### 5AF Two players learn to share

Two players share an amount $v$. In each round, both ask for a part. They get their parts if the sum is at most $v$, and nothing otherwise. Each player
plays a best response to all past demands of the other one.

- [x] **[Only two demands](GameTheoryLib/Repeated/Learning/SharingGame.lean).** Each player only asks for the first own demand or for the rest that the first
  demand of the other one leaves (`SharingGame.demand_eq_or`).
- [x] **[The better agreement wins](GameTheoryLib/Repeated/Learning/SharingGame.lean).** So two efficient agreements are possible. In the end, the players always
  play the one with the larger product of the payoffs (`SharingGame.exists_forall_eq_left`, `SharingGame.exists_forall_eq_right`).
- [x] **[No agreement](GameTheoryLib/Repeated/Learning/SharingGame.lean).** If two equal players start with the same demand, then they can fail to agree forever
  (`SharingGame.exists_isFictitiousPlay_forall_ne`).

**Example.** Two senders choose the rates to [one receiver](GameTheoryLib/Examples/Repeated/SharedReceiver.lean). The higher first rate wins.

**Plan and reading.** [Implementation plan](plans/5AF.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[LT11]` §5.6.2 with the
[errata](plans/LT11-errata.md#learning-to-share).

### 5AG Learning from the own payoffs

Each player only knows the own action and the own payoff. After each round, the players change their mixed strategies a bit. In cross learning, the strategy
moves towards the last action, and the payoff says how far. In the rule of Bush and Mosteller, each player has an aspiration level and two actions. A
disappointed player moves towards the other action.

- [x] **[The players settle](GameTheoryLib/Repeated/Learning/Reinforcement.lean).** Suppose that the players can always find a profile in which nobody moves
  away. Then the strategies come close to such a profile, and the probability of the opposite goes to zero exponentially (`Reinforcement.exists_far_le`).
  Each such profile has a positive probability if the first strategies use its actions (`Reinforcement.exists_forall_le_close`).
- [x] **[Cross learning](GameTheoryLib/Repeated/Learning/Reinforcement.lean).** If all payoffs are between zero and one, then the players always settle
  (`Reinforcement.exists_far_le_cross`).
- [x] **[Aspirations](GameTheoryLib/Repeated/Learning/Reinforcement.lean).** With the rule of Bush and Mosteller, the players settle at a profile that satisfies
  everybody. This holds for low aspiration levels (`Reinforcement.canSettle_of_low`), and for two players with high levels, if there is such a profile
  (`Reinforcement.canSettle_of_high`).

**Example.** Two [radio links](GameTheoryLib/Examples/Repeated/SatisfiedLinks.lean) that want more end with the low power. This is better for both, but it is not an
equilibrium. If they are content with less, then they can also end with the high power.

**Plan and reading.** [Implementation plan](plans/5AG.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[LT11]` §6.4 with the
[errata](plans/LT11-errata.md#cross-learning).

### 5AH Small steps in cross learning

In cross learning, let each step be multiplied by a small number $l$. This phase compares the rule with the replicator dynamics of the game, in which the share
of an action grows if its payoff is larger than the average.

- [x] **[Replicator dynamics](GameTheoryLib/NormalForm/Replicator.lean).** For each finite game and each start, there is a path for all times
  (`StrategicGame.exists_isReplicatorPath`).
- [x] **[One round](GameTheoryLib/Repeated/Learning/SmallSteps.lean).** On average, one round moves the strategies by $l$ times the replicator dynamics
  (`Reinforcement.iConvexComb_revise_cross`).
- [x] **[A fixed time](GameTheoryLib/Repeated/Learning/SmallSteps.lean).** For the first $T/l$ rounds, the strategies stay close to the replicator dynamics.
  The mean square of the distance is at most a constant times $l$ (`Reinforcement.exists_sq_le_mul`).
- [x] **[Actions that are always better](GameTheoryLib/Repeated/Learning/SmallSteps.lean).** The player learns such an action, and the probability of a mistake
  goes to zero exponentially with $1/l$ (`Reinforcement.exists_lt_le_of_dominant`). If each player has such an action, then the players learn the equilibrium
  (`Reinforcement.exists_not_close_le_of_dominant`).

**Example.** The two [radio links](GameTheoryLib/Examples/Repeated/SmallStepLinks.lean) from 5AG now learn the high power, with a probability of more than 99 percent. It
is the equilibrium, but the low power is better for both.

**Plan and reading.** [Implementation plan](plans/5AH.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[LT11]` §§6.4.2–6.4.3 with the
[errata](plans/LT11-errata.md#cross-learning).

### 5AI Paths of the replicator dynamics

This phase answers where the [paths of the replicator dynamics](GameTheoryLib/NormalForm/ReplicatorPaths.lean) from 5AH can end.

- [x] **Limits.** A profile is a rest point if and only if each player gets the same payoff from all actions in use (`StrategicGame.replicator_eq_zero_iff`). If
  all actions are in use and the path converges, then the limit is an equilibrium (`IsReplicatorPath.isNashEquilibrium_of_tendsto`). An action that is always
  worse than another one disappears (`IsReplicatorPath.tendsto_weights_zero`).
- [x] **Two players with opposite interests.** The total relative entropy of an equilibrium never grows (`IsReplicatorPath.antitoneOn_relEntropy`). It is
  constant if the equilibrium uses all actions (`IsReplicatorPath.relEntropy_eq`). So a path that uses all actions does not converge, unless it starts at an
  equilibrium (`IsReplicatorPath.eq_of_tendsto`).

**Example.** In [matching pennies](GameTheoryLib/Examples/Repeated/CirclingPennies.lean), the replicator dynamics do not converge, but cross learning settles at a pure
profile for each step. So the replicator dynamics do not tell us how the learning rule ends.

**Plan and reading.** [Implementation plan](plans/5AI.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[LT11]` §6.4.3 with the
[errata](plans/LT11-errata.md#cross-learning).

### 5AJ Averages of the replicator dynamics

The [paths of the replicator dynamics](GameTheoryLib/NormalForm/ReplicatorAverages.lean) do not have to converge. What can we say about their averages over time?

- [x] **No regret.** Let each action have a probability of at least $\delta>0$ at the start. Until the time $T$, no fixed action would have been better on average
  by more than $\log(1/\delta)/T$ (`IsReplicatorPath.isApproxCCE_averagePlay`). So each limit of the average joint play is a coarse correlated equilibrium
  (`IsReplicatorPath.isApproxCCE_of_tendsto`). This holds for any finite number of players.
- [x] **Two players.** If the average strategies converge, then the limit is an equilibrium (`IsReplicatorPath.isNashEquilibrium_of_tendsto_average`).
- [x] **Two players with opposite interests.** The average strategies are an equilibrium up to the error $2\log(1/\delta)/T$
  (`IsReplicatorPath.isApproxNashEquilibrium_average`), and the average payoffs converge (`IsReplicatorPath.abs_average_payoff_sub_le`). If there is only one
  equilibrium, then the average strategies converge to it (`IsReplicatorPath.tendsto_averageStrategy`).

**Example.** In [matching pennies](GameTheoryLib/Examples/Repeated/CirclingPennies.lean), the paths go on without a limit, but the average strategies converge to the
equilibrium.

**Plan and reading.** [Implementation plan](plans/5AJ.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[LT11]` §3.5.4 with the
[errata](plans/LT11-errata.md#the-average-joint-play).

### 5AK Fictitious play in zero-sum games

In [fictitious play](GameTheoryLib/Repeated/Learning/ZeroSumPlay.lean), each player chooses a best action against the past choices of the other player. What does this give if
one player wins what the other one loses?

- [x] **Robinson's theorem.** In each finite matrix game, the past choices are nearly optimal strategies after enough rounds (`MatrixGame.exists_forall_isValue_sum_le`). The
  number of rounds does not depend on the play. Small errors are allowed: each choice only has to be best up to a constant for the sum of the past payoffs.
- [x] **The value.** The average payoff of the best row against the past columns converges to the value (`MatrixGame.tendsto_iSup_fictitiousPlay`).
- [x] **[Games](GameTheoryLib/Repeated/Learning/FictitiousPlayZeroSum.lean).** Each finite game with two players and a constant sum of the payoffs has the fictitious play property
  (`StrategicGame.hasFictitiousPlayProperty_of_sum_eq`). If there is only one equilibrium, then the beliefs converge to it (`StrategicGame.IsFictitiousPlay.tendsto_beliefs`).
- [x] **A shorter proof for 2×2 games.** Miyasawa's theorem from 5F now uses Robinson's theorem. The long calculation for zero-sum 2×2 games is not needed any more.

**Example.** In [rock, paper, scissors](GameTheoryLib/Examples/Repeated/RockPaperScissorsPlay.lean), each player uses each action one third of the time in the long run. A
textbook says the opposite, see the [errata](plans/LT11-errata.md#fictitious-play-in-rock-paper-scissors).

**Plan and reading.** [Implementation plan](plans/5AK.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[Rag94]` §3 · `[LT11]` §5.3.1.2.

### 5AL Fictitious play without a limit

Fictitious play finds an equilibrium in zero-sum games (5AK) and in potential games (5F). Does it always do this?

- [x] **Limits are equilibria.** In each finite game, if the beliefs of a [fictitious play](GameTheoryLib/Repeated/Learning/FictitiousPlay.lean) converge, then the limit is an
  equilibrium (`StrategicGame.IsFictitiousPlay.isNashEquilibrium_of_tendsto`).
- [x] **[Shapley's game](GameTheoryLib/Examples/Repeated/ShapleyCycle.lean).** But there does not have to be a limit. In this game with three actions for each player, there is only one
  equilibrium. If the first pair of actions gives a positive payoff, then the beliefs do not converge (`ShapleyCycle.not_tendsto_beliefs`). This holds for all ways to break ties.
- [x] **The players do better than in the equilibrium.** Both together get three in each round, but only two in the equilibrium. This is the reason why the beliefs stay away from it.
- [x] **The start matters.** If the players start badly, they can get nothing in each round, and the beliefs converge to the equilibrium (`ShapleyCycle.tendsto_beliefs_badPlay`).

**Plan and reading.** [Implementation plan](plans/5AL.md) · [Consumer tests](tests/Examples/RepeatedConsumer.lean) · `[Rag02]` §12.

### 5AM Fictitious play and rationalizable actions

A player who thinks about the reasons of the others can remove actions step by step. Do players also find this if they only look at the past?

- [x] **Only rationalizable actions remain.** In each finite game, there is a round after which
  [fictitious play](GameTheoryLib/Repeated/Learning/FictitiousPlayRationalizable.lean) uses only rationalizable actions (`StrategicGame.exists_forall_mem_rationalizable`). The round
  does not depend on the play.
- [x] **Dominance solvable games.** If iterated strict dominance leaves only one profile, then each fictitious play is equal to it from some round on
  (`StrategicGame.IsDominanceSolvable.exists_forall_eq_fictitiousPlay`).
- [x] **[Supermodular games](GameTheoryLib/NormalForm/SupermodularRationalizable.lean).** All rationalizable actions lie between two pure equilibria. So in a finite supermodular game with
  only one pure equilibrium, each fictitious play is equal to it from some round on (`StrategicGame.IsSupermodular.exists_forall_eq_fictitiousPlay`).

**Example.** Two links [choose power levels](GameTheoryLib/Examples/Repeated/PowerSteps.lean) and disturb each other. They always find the only equilibrium.

**Plan and reading.** [Implementation plan](plans/5AM.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[Rag02]` §12 · `[LT11]` Table 6.2 · `[MSZ20]` §5.8.

### 5AN Regret matching and rationalizable actions

Regret matching (5M) leads to the set of correlated equilibria, which can be large. When does it lead to one outcome?

- [x] **[Correlated equilibria](GameTheoryLib/NormalForm/CorrelatedRationalizable.lean).** They only recommend actions that are rationalizable by correlated beliefs
  (`IsCorrelatedEquilibrium.mem_correlatedRationalizable`). So if each player has only one such action, then there is only one correlated equilibrium.
- [x] **Two classes of games.** This holds for finite games that iterated strict dominance solves, and for supermodular games with only one pure equilibrium, also with infinitely many
  actions.
- [x] **[Regret matching](GameTheoryLib/Repeated/NoRegret/RationalizablePlay.lean).** The share of the rounds with an action that is not rationalizable tends to zero
  (`StrategicGame.tendsto_share_not_rationalizable`). If only one profile is left, then its frequency tends to one, almost surely.

**Example.** The two links from 5AM also find their [power levels](GameTheoryLib/Examples/Repeated/PowerSteps.lean) with regret matching.

**Plan and reading.** [Implementation plan](plans/5AN.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[LT11]` §§1.4.4.2 and 6.5.

### 5AO The replicator dynamics and rationalizable actions

In 5AI, an action that is always worse than another action disappears in the [replicator dynamics](GameTheoryLib/NormalForm/ReplicatorPaths.lean). What happens next?

- [x] **[Only rationalizable actions remain](GameTheoryLib/NormalForm/ReplicatorRationalizable.lean).** Let a path use all actions at the start. Then the probability of each action that is
  not rationalizable by correlated beliefs goes to zero (`StrategicGame.IsReplicatorPath.tendsto_weights_zero_of_notMem`).
- [x] **[One equilibrium](GameTheoryLib/NormalForm/ReplicatorRationalizable.lean).** So each such path converges to the equilibrium if iterated strict dominance solves the finite game, or if the game
  is supermodular with only one pure equilibrium.

**Example.** The two links from 5AM find their [power levels](GameTheoryLib/Examples/Repeated/PowerSteps.lean) also in this way.

**Plan and reading.** [Implementation plan](plans/5AO.md) · [Consumer tests](tests/NormalFormConsumer.lean) · `[LT11]` §6.4.3.

### 5AP Search

A searcher pays for each new offer. When is it time to stop? And which prices do sellers ask if buyers have to search?

- [x] **[Reservation value](GameTheoryLib/Information/Search/ReservationValue.lean).** There is exactly one value that makes the searcher indifferent between stopping and one more offer
  (`Search.existsUnique_isReservationValue`). It falls with the cost of the search and rises if the offers are more dispersed. It rises with the patience, if the search is worth at least the cost of the
  first offer.
- [x] **[Best rule](GameTheoryLib/Information/Search/StoppingRule.lean).** Accept the first offer that is at least the reservation value. No stopping rule with a finite expected cost earns more
  (`Search.IsOfferSequence.integral_payoff_le`), also if old offers stay open (`Search.IsOfferSequence.integral_payoff_bestOffer_le`).
- [x] **[Equal sellers](GameTheoryLib/Information/Search/Market.lean).** If the search has a positive cost, then the only equilibrium is that all sellers ask the monopoly price
  (`Search.SearchMarket.isEquilibrium_iff_monopoly`). This is Diamond's paradox.
- [x] **[Different sellers](GameTheoryLib/Information/Search/Market.lean).** There is an equilibrium in which each seller asks the own monopoly price or the highest price that buyers accept
  (`Search.SearchMarket.isEquilibrium_min`). If the monopoly prices are different, then these prices are also different.

**Examples.** [Two shops](GameTheoryLib/Examples/Information/PricesWithSearch.lean) with different costs, and [bad offers](GameTheoryLib/Examples/Information/PickySearcher.lean) that make a patient
searcher less picky.

**Plan and reading.** [Implementation plan](plans/5AP.md) · [Consumer tests](tests/InformationConsumer.lean) · `[McRo94]` §§1–3.

### 5AQ Buyers who compare prices

Equal sellers sell the same good. Buyers decide at the start how many prices they see, and buy at the lowest one. The first price is free, and each other price costs $k$.

- [x] **[The prices](GameTheoryLib/Information/Search/SeveralPrices.lean).** If all buyers see one price, then all sellers ask the highest price $v$. If all see two prices, then all sellers ask the
  production cost $c$. If there are buyers of both kinds, then there is exactly one equilibrium law of the prices (`Search.isPriceEquilibrium_iff`), and each price has the probability zero.
- [x] **[The buyers](GameTheoryLib/Information/Search/SampleSize.lean).** Each new price helps less than the one before (`Search.expectedLowest_sub_antitone`). So a buyer who is indifferent between one
  price and two prices does not want more (`Search.isBestSampleSize_zero_and_one_iff`).
- [x] **[Several equilibria](GameTheoryLib/Information/Search/SampleSize.lean).** It is always an equilibrium that nobody compares prices and all sellers ask $v$. If $0<k\le(v-c)/10$, then there are at least
  two more equilibria, with different prices (`Search.exists_two_isSampleEquilibrium`).

**Plan and reading.** [Implementation plan](plans/5AQ.md) · [Consumer tests](tests/InformationConsumer.lean) · `[McRo94]` §3.

### 5AR Prices that sellers advertise

Buyers do not search. A seller pays $b$ for a message with a price, and the message reaches one random buyer. Each buyer buys at the lowest price among the received messages, and pays at most $a$. A unit costs $c$.

- [x] **[The prices](GameTheoryLib/Information/Search/Advertising.lean).** There is exactly one equilibrium (`Search.isAdEquilibrium_iff`). Sellers advertise all prices from $c+b$ to $a$, and there are
  $\ln((p-c)/b)$ messages per buyer with a price of at most $p$ (`Search.adLaw_real_Iic`).
- [x] **[The number of messages](GameTheoryLib/Information/Search/Advertising.lean).** Some buyers receive no message (`Search.IsAdEquilibrium.exp_neg_measureReal_univ`). But no other number of messages is
  as good for society (`Search.IsAdEquilibrium.adSurplus_lt`).
- [x] **[Measures without atoms](GameTheoryLib/MathlibExtras/Atomless.lean).** The measure of the points up to $x$ is a continuous function of $x$. 5AQ now uses the same file.

**Plan and reading.** [Implementation plan](plans/5AR.md) · [Consumer tests](tests/InformationConsumer.lean) · `[McRo94]` §3.

### 5AS Bargaining in a market

Sellers and buyers look for partners. A pair can share one unit, and in each period a random one of the two makes an offer. After a rejection, both can meet a new partner and then leave the old one. Type $i$ meets a
partner with the probability $m_i$ per period, and later payoffs are multiplied by $\delta<1$ per period. All agents of one type use the same plan in all periods.

- [x] **[The shares](GameTheoryLib/Information/Search/Bargaining.lean).** There is an equilibrium (`Search.isMarketEquilibrium_marketPlan`). In each equilibrium, the first offer is accepted, and the expected
  share of type $i$ is $(1-(1-m_i)\delta)/(2-(2-m_1-m_2)\delta)$ (`Search.IsMarketEquilibrium.eq_marketShare`).
- [x] **[Short periods](GameTheoryLib/Information/Search/Bargaining.lean).** If $\delta\to1$, then the unit is divided in the ratio $m_1:m_2$ (`Search.tendsto_marketShare`). With $n_1$ sellers and $n_2$ buyers in
  the market, the sellers get $n_2/(n_1+n_2)$ (`Search.tendsto_marketShare_of_number`). So the smaller side gets more, but not all.

**Plan and reading.** [Implementation plan](plans/5AS.md) · [Consumer tests](tests/InformationConsumer.lean) · `[McRo94]` §4.

### 5AT Private computation needs a majority

In 5Y, the players compute in private if there are more than $2t$ players and at most $t$ of them work together. This bound is necessary.

- [x] **[Protocols](GameTheoryLib/Information/Communication/PrivacyLimit.lean).** The players make random choices and send private messages in rounds (`RandomProtocol`). A protocol is private if everything that a
  group sees is also possible for all other secret numbers with the same own numbers and results (`RandomProtocol.IsPrivate`). This is weaker than equal probabilities.
- [x] **[The limit](GameTheoryLib/Information/Communication/PrivacyLimit.lean).** If there are at least two and at most $2t$ players, then no protocol computes "or" in private against $t$ players
  (`RandomProtocol.not_isPrivate_or`). The same is true for "and" (`RandomProtocol.not_isPrivate_and`).

**Example.** [Two providers](GameTheoryLib/Examples/Information/TwoProviders.lean) cannot find out in private if both agree. But they can find out if their answers are different.

**Plan and reading.** [Implementation plan](plans/5AT.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Lin94]` §3.3.

### 5AU Agreement needs $t+1$ rounds

In 5W, the players agree after $t+1$ rounds if at most $t$ of them lie. No protocol is faster.

- [x] **[The lower bound](GameTheoryLib/Information/Communication/RoundBound.lean).** If a protocol for at least two players reaches agreement against $t$ bad players, then it has more than $t$ rounds
  (`RoundProtocol.ReachesAgreement.lt_rounds`).
- [x] **[The smallest number](GameTheoryLib/Information/Communication/RoundBound.lean).** For at least two and more than $3t$ players, $t+1$ is the smallest number of rounds (`isLeast_rounds`).

**Plan and reading.** [Implementation plan](plans/5AU.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Lin94]` §2, `[MR02]`.

### 5AV Goals with private information

In 2R, all players know the state, and only the planner does not. Now each player only knows the own type. The planner wants an outcome that depends on all types. The rules of the game are good if all Bayesian equilibria lead to the goal.

- [x] **[Honest reports](GameTheoryLib/Information/Bayesian/Implementation.lean).** A goal is the result of some equilibrium under some rules if and only if nobody wants to report a wrong type while the others are honest (`BayesianDomain.isIncentiveCompatible_iff`). This is the revelation principle.
- [x] **[Two necessary conditions](GameTheoryLib/Information/Bayesian/Implementation.lean).** If some rules implement a goal, then the goal is incentive compatible (`BayesianDomain.Implements.isIncentiveCompatible`) and Bayesian monotonic (`BayesianDomain.Implements.isBayesianMonotonic`):
  if wrong reports lead to a wrong outcome, then some player wants to object, but would not object if all were honest.
- [x] **[They are also enough](GameTheoryLib/Information/Bayesian/Implementation.lean)** for three or more players, if all types are possible, each type knows a best outcome, and no outcome is best for two players (`BayesianDomain.exists_implements_iff`).

**Example.** [An extra message](GameTheoryLib/Examples/Information/ExtraMessage.lean): two players only report their types, and there is a bad equilibrium. One more bit of the first player removes it.

**Plan and reading.** [Implementation plan](plans/5AV.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Palf02]` §3.2.

### 5AW The electronic mail game

Two players want to choose the same action, and the right action depends on the state. Only the first player knows the state. In the unusual state, the players confirm each message by another message, until one is lost. So they know more and more about what the other one knows.

- [x] **[Almost common knowledge](GameTheoryLib/Examples/Information/ElectronicMail.lean).** Both players believe that both believe … that the state is unusual, in `k` steps, if and only if more than `k` messages are sent (`iterate_believes`). But this is never a common belief (`not_isCommonBelief`).
- [x] **[It is not enough](GameTheoryLib/Examples/Information/ElectronicMail.lean).** If the first player chooses the usual action in the normal state, then there is only one equilibrium. Both players always choose the usual action, even after a hundred messages (`isBayesianEquilibrium_mail_iff`).
- [x] **[Other laws of the number of messages](GameTheoryLib/Examples/Information/ElectronicMail.lean).** The proof only needs that more messages are less likely (`isBayesianEquilibrium_iff`).

If both players know the state, then it is an equilibrium that both choose the better action (`isNashEquilibrium_stateGame`).

**Plan and reading.** [Implementation plan](plans/5AW.md) · [Consumer tests](tests/Examples/InformationConsumer.lean) · `[MSZ20]` Exercise 9.46.

### 5AX Games with a mediator

Each player only knows the own type. Before the players choose their actions, they can communicate by any machine: each player sends a report, and the machine sends a message to each player. An honest mediator is a special machine. The mediator asks for the types and recommends actions.

- [x] **[Honest players](GameTheoryLib/Information/Bayesian/Mediation.lean).** All players are honest and obey in equilibrium if and only if no type gains by a wrong report or by another action (`BayesianGame.isBayesianEquilibrium_honest_iff`).
- [x] **[The revelation principle](GameTheoryLib/Information/Bayesian/Mediation.lean).** Each equilibrium with any machine has the same result as an honest mediator whom all players obey (`BayesianGame.isIncentiveCompatiblePlan_simulate`). All types expect the same payoffs (`BayesianGame.interimPayoff_eq_simulate`).
- [x] **[Correlated equilibria](GameTheoryLib/Information/Bayesian/Mediation.lean)** are the case without private information (`BayesianGame.isIncentiveCompatiblePlan_iff_isCorrelatedEquilibrium`).
- [x] **[A sender and a receiver](GameTheoryLib/Information/Communication/Mediator.lean).** For two players, there are only two simple conditions (`PersuasionGame.isMediated_iff`). They hold for each equilibrium with a noisy channel (`PersuasionGame.IsNoisyTalkEquilibrium.isMediated`).

**Example.** [A carrier pigeon](GameTheoryLib/Examples/Information/CarrierPigeon.lean) that often gets lost is better than a perfect message. With perfect messages, the receiver always chooses the safe action. With the pigeon, both players gain. We also find the best that any way to communicate can give to each player.

**Plan and reading.** [Implementation plan](plans/5AX.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Mye94]` §§2 and 3.

### 5AY What players must know to reach an equilibrium

Why should rational players play a Nash equilibrium? In each state of the world, each player has an action, a payoff function, and a belief about the state. The belief of a player about the actions of the others is a conjecture.

- [x] **[Known actions](GameTheoryLib/Information/Knowledge/EquilibriumConditions.lean).** Rational players who know the actions of the others play a Nash equilibrium (`ActionBeliefs.isNashEquilibrium_act`).
- [x] **[Known conjectures](GameTheoryLib/Information/Knowledge/EquilibriumConditions.lean).** All players know the game and the conjectures, and know that all are rational. Then the conjectures are an equilibrium in mixed strategies if they fit together (`ActionBeliefs.isNashEquilibrium_conjectureAbout`). This means that any two players have the same conjecture about a third one, and that the actions of the others are independent in every conjecture.
- [x] **[Two players](GameTheoryLib/Information/Knowledge/EquilibriumConditions.lean).** For two players, it is enough that the conjecture of each player gives the mixed strategy of the other (`ActionBeliefs.isNashEquilibrium_of_card_eq_two`).
- [x] **[A common prior](GameTheoryLib/Information/Knowledge/EquilibriumConditions.lean).** If the players have a common prior and the conjectures are common belief, then the conjectures fit together (`ActionBeliefs.conjectures_fit_of_isCommonBelief`). So they are an equilibrium (`ActionBeliefs.exists_isNashEquilibrium_of_isCommonBelief`).

**Example.** [Two bettors](GameTheoryLib/Examples/Information/TwoBettors.lean) buy opposite tickets, because each one is sure about a coin. All are rational and all conjectures are common belief, but there is no equilibrium in which both buy. The bettors have no common prior.

**Plan and reading.** [Implementation plan](plans/5AY.md) · [Consumer tests](tests/InformationConsumer.lean) · `[HiKo02]` §15.

### 5AZ Why shops have sales

Equal shops sell the same good. Some buyers know all prices and go to the cheapest shop. The others do not compare prices.

- [x] **[No fixed prices](GameTheoryLib/Information/Search/SalesProfit.lean).** There is no equilibrium in pure strategies (`Search.not_isNashEquilibrium_salesGame`). A shop wants to be a little cheaper than the others, or it wants to take a higher price.
- [x] **[Random sales](GameTheoryLib/Information/Search/Sales.lean).** There is exactly one law such that it is an equilibrium if all shops draw their prices from it (`Search.isNashEquilibrium_salesGame_iff`). All prices from the lowest one to the highest one give the same profit (`Search.mul_add_mul_salesLaw_pow`).
- [x] **[Private costs](GameTheoryLib/Information/Search/PrivateCosts.lean).** If each shop has a private cost, then the shops do not need random choices. The price is a formula in the cost, and each other price is worse (`Search.integral_salesProfit_lt_privatePrice`). If all costs are close to one number, then the law of the prices is close to the law of the random sales (`Search.exists_abs_law_sub_lt`).

**Example.** [Two bakeries](GameTheoryLib/Examples/Information/TwoBakeries.lean) have the cost 1, and buyers pay at most 4. Then the prices are between 2 and 4, and on half of the days a bakery asks more than 2.50.

**Plan and reading.** [Implementation plan](plans/5AZ.md) · [Consumer tests](tests/InformationConsumer.lean) · `[BaWo02]` §5.

### 5BA Mistakes with information

People forget, or they do not notice what they do not know. Then their information sets are not a partition. Which of these mistakes matter? There are three conditions. The true state is never excluded. A person knows what they know. Information is nested: if two information sets overlap, then one of them contains the other.

- [x] **[Decisions](GameTheoryLib/Information/Knowledge/InformationErrors.lean).** More information is never harmful exactly if all three conditions hold (`forall_isOptimalRule_le_iff`). If one of them fails, then there is a decision between two actions in which the person does worse than without the information (`exists_isOptimalRule_lt`).
- [x] **[Bets](GameTheoryLib/Information/Knowledge/InformationErrors.lean).** With a common prior, it cannot be public that all persons expect to win a bet, if no one excludes the true state and the information is nested (`exists_iConvexComb_indicator_nonpos`).
- [x] **[Disagreement](GameTheoryLib/Information/Knowledge/InformationErrors.lean).** With a common prior, two persons cannot agree to disagree, if they never exclude the true state and know what they know (`eq_of_isSelfEvident`).

**Example.** A [doctor](GameTheoryLib/Examples/Information/BloodTest.lean) only notices the good results of a blood test. Then they operate too often, and it is better to do no test. The doctor and a colleague even publicly agree on a bet that both expect to win.

**Plan and reading.** [Implementation plan](plans/5BA.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Gea94]` §17.

### 5BB Common knowledge of actions, and no speculation

People have different information. Is this a reason to bet against each other, or to trade?

- [x] **[Common knowledge of actions](GameTheoryLib/Information/Knowledge/CommonActions.lean).** Let each player have a rule with the sure-thing principle. If the actions are common knowledge, then one public event leads to the same actions for all players (`IsSureThing.apply_class_eq`). So players with the same rule take the same action (`IsSureThing.eq_of_isCommonKnowledge`).
- [x] **[The same information](GameTheoryLib/Information/Knowledge/CommonActions.lean).** If the actions in an equilibrium are common knowledge in some state, then the same actions are an equilibrium if all players have the same information in this state (`IsInformationEquilibrium.exists_same_information`).
- [x] **[No speculation](GameTheoryLib/Information/Knowledge/CommonActions.lean).** Let each player have a safe action, and let the safe actions be efficient. Then they are the only equilibrium (`isInformationEquilibrium_iff_eq_safe`). The actions do not have to be common knowledge, and the players can even make some mistakes with their information.

**Example.** [Two brothers](GameTheoryLib/Examples/Information/TwoEnvelopes.lean) have two envelopes with money, and one has ten times as much as the other. Each brother expects more money in the other envelope. But in the only equilibrium they never change the envelopes.

**Plan and reading.** [Implementation plan](plans/5BB.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Gea94]` §§2, 6, 9 and 10.

### 5BC Approximate common knowledge

Messages can get lost, so almost nothing is common knowledge. What can we use instead?

- [x] **[Common belief with probability `q`](GameTheoryLib/Information/Knowledge/CommonPBelief.lean).** All players give an event a probability of at least `q`, and it is evident in the same sense that they do so (`IsCommonPBelief`). Common knowledge is a special case (`IsCommonKnowledge.isCommonPBelief`).
- [x] **[Small disagreement](GameTheoryLib/Information/Knowledge/CommonPBelief.lean).** Players with the same prior have probabilities that differ by at most `1 - q` (`IsCommonPBelief.abs_sub_le`). This is better than the bound in the source.
- [x] **[Almost the same information](GameTheoryLib/Information/Knowledge/CommonPBelief.lean).** If the actions in an equilibrium are a common `q`-belief, then these actions are almost best if all players have the same information (`IsInformationEquilibrium.exists_same_information_of_isCommonPBelief`).
- [x] **[Equilibria survive](GameTheoryLib/Information/Knowledge/CommonPBelief.lean).** If it is a common `q`-belief which game is played, then each equilibrium of this game can still be played, and no player can gain much (`exists_approx_equilibrium_of_pBelief`, `IsCommonPBelief.exists_approx_equilibrium`).

**Example.** [One message](GameTheoryLib/Examples/Information/OneMessage.lean) is enough for two friends who want to meet, if only one of ten messages is lost. A second example shows that the last theorem in the source needs a stronger assumption.

**Plan and reading.** [Implementation plan](plans/5BC.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Gea94]` §14.

### 5BD Voting in a jury

Each juror has a private signal about the guilt of a defendant. All jurors want the right verdict. Which voting rule is best?

- [x] **[Condorcet's jury theorem](GameTheoryLib/Information/Bayesian/Jury.lean).** If the majority decides, then it is an equilibrium that all jurors vote as their signals say (`isNashEquilibrium_sincere`). In a large jury, both errors vanish (`errors_sincere_le`, `tendsto_errors_sincere`).
- [x] **[Juries that must agree](GameTheoryLib/Information/Bayesian/JuryUnanimity.lean).** Under unanimity, there is exactly one equilibrium with equal strategies in which the votes depend on the signals. The jurors sometimes vote for conviction against their own signal (`isNashEquilibrium_unanimity_iff`, `existsUnique_isNashEquilibrium_unanimity`).
- [x] **[The theorem of Feddersen and Pesendorfer](GameTheoryLib/Information/Bayesian/JuryUnanimity.lean).** Under unanimity, both errors stay away from zero, even in a large jury (`exists_le_errors_unanimity`). We also compute the limits (`tendsto_errors_unanimity`).

**Example.** [Three jurors](GameTheoryLib/Examples/Information/ThreeJurors.lean) have signals that are right with the probability `4 / 5`. Under unanimity, they make the wrong decision more often than with the majority rule.

**Plan and reading.** [Implementation plan](plans/5BD.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Ban02]` §5.

### 5BE Juries where a share of the votes is enough

Under unanimity, even a large jury makes mistakes. What happens with other voting rules, for example if two thirds of the votes are needed?

- [x] **[The equilibrium for each rule](GameTheoryLib/Information/Bayesian/JuryThreshold.lean).** For each number of votes that is needed, there is exactly one equilibrium with equal strategies in which the votes depend on the signals, with a formula (`isNashEquilibrium_threshold_iff`, `existsUnique_isNashEquilibrium_threshold`). The jurors correct a rule that is too strict or too weak.
- [x] **[Unanimity is special](GameTheoryLib/Information/Bayesian/JuryThreshold.lean).** If the share of the votes that is needed converges to a number between zero and one, then both errors vanish in a large jury (`tendsto_errors_threshold`). This holds for each fixed share (`exists_tendsto_errors_ceil`).

**Example.** [Six jurors](GameTheoryLib/Examples/Information/SixJurors.lean) vote against a signal for innocence if five votes are needed, and against a signal for guilt if two votes are enough.

**Plan and reading.** [Implementation plan](plans/5BE.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Ban02]` §5.

### 5BF Why a parliament gives power to a committee

A committee knows more than the parliament, and it wants a slightly different outcome. Should the parliament keep the right to change the proposals of the committee?

- [x] **[The open rule](GameTheoryLib/Information/Communication/OpenRule.lean).** The parliament can choose any policy, so the proposal is only a message. The committee can name one of several intervals, and the number of intervals is large if both want similar outcomes (`isOpenRuleEquilibrium_partition`). We prove a formula for the loss of the parliament in every equilibrium, and a lower bound (`IsOpenRuleEquilibrium.floorLoss_eq`, `IsOpenRuleEquilibrium.le_floorLoss`).
- [x] **[The closed rule](GameTheoryLib/Information/Communication/ClosedRule.lean).** The parliament can only accept or reject the proposal. We prove the equilibrium of Gilligan and Krehbiel and its loss (`isClosedRuleEquilibrium`, `floorLoss_closedRule`). If both want similar outcomes, then it is better for the parliament than every equilibrium under the open rule (`exists_closedRule_lt`).

**Example.** With the closed rule for [fishing](GameTheoryLib/Examples/Information/FishingRules.lean), the loss of the parliament is about half as large.

**Plan and reading.** [Implementation plan](plans/5BF.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Ban02]` §5.

### 5BG What Ann expects Bob to expect

Ann has an expectation of a number. Bob does not know it, so he has an expectation of it. Ann has an expectation of this expectation, and so on. What happens in the end?

- [x] **[The limit is a constant](GameTheoryLib/Information/Knowledge/IteratedExpectations.lean).** There are finitely many states and players. They always consider the true state possible, and there is no smaller belief subspace. If every player appears infinitely often, then these expectations converge, and the limit is the same in all states (`exists_tendsto_iteratedExpectation`). A common prior is not necessary for this.
- [x] **Common priors.** With a common prior, the limit is the expectation for this prior (`IsConsistent.tendsto_iteratedExpectation`). There is a common prior if and only if the order of the players never changes the limit (`exists_isConsistent_iff_tendsto`). If two players take turns, then it is enough to compare who begins (`exists_isConsistent_iff_tendsto_takeTurns`).

**Example.** Ann and Bob do not know if a [shop is open](GameTheoryLib/Examples/Information/OpenShop.lean). Ann is more optimistic, and the limit depends on who begins. In an extreme case, they sometimes consider the true state impossible, and there is no limit.

**Plan and reading.** [Implementation plan](plans/5BG.md) · [Consumer tests](tests/InformationConsumer.lean) · `[AH02]` §9.

### 5BH Statistics as a game against nature

Nature chooses an unknown parameter. A statistician sees data and makes a decision. A rule is a minimax rule if its worst expected loss is as small as possible. Mathlib already has these games, and we add results about them.

- [x] **[Rules with the same risk everywhere](GameTheoryLib/Information/Statistics/MinimaxRules.lean).** If a rule has the same risk for all parameters and is best against some prior, then it is a minimax rule (`minimaxRisk_eq_of_equalizer`). This prior is the worst one for the statistician.
- [x] **[Estimate a probability](GameTheoryLib/Information/Statistics/ProportionEstimate.lean).** After $n$ experiments with $k$ successes, the minimax estimate is $(k + \sqrt{n}/2)/(n + \sqrt{n})$. Its risk is $1/(4(\sqrt{n} + 1)^2)$, and random rules are not better (`ProportionEstimate.minimaxRisk_binomial`).
- [x] **[Linear regression](GameTheoryLib/Information/Statistics/RegressionGame.lean).** If only some moments are known, then the linear regression is a minimax prediction, also among nonlinear predictions (`exists_minimax_regression`). The proof uses a simpler strategy of nature than the source. Polynomial regressions are a special case.

**Example.** For [four experiments](GameTheoryLib/Examples/Information/FourExperiments.lean), add one success and one failure: the estimate is $(k + 1)/6$.

**Plan and reading.** [Implementation plan](plans/5BH.md) · [Consumer tests](tests/InformationConsumer.lean) · `[Schw94]`, appendix.

## 6 Extensive-form games

The [extensive-form pillar](GameTheoryLib/ExtensiveForm.lean) reduces trees
to strategic games and unfolds state-space games into trees. It imports
both `NormalForm/` and `Dynamic/` without reverse imports.

### 6A Game trees, information sets and normal-form reduction

- [x] **Finite game trees and the normal-form reduction.**
  [Game trees](GameTheoryLib/ExtensiveForm/Basic.lean) have finite chance
  moves, player-specific information sets with nonempty menus and real
  terminal payoffs. `GameTree.expectedPayoff_eq` identifies recursive evaluation
  with expectation over terminal histories in every subtree.
  [`ExtensiveGame.toNormalForm`](GameTheoryLib/ExtensiveForm/NormalForm.lean)
  preserves pure and independently mixed Nash equilibria in both directions.
  `mixedOutcome_weights` gives the product-weighted law of the leaf, and
  `mixedExtension_payoff` evaluates the mixed payoff against that law.
  [Implementation plan](plans/6A.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean).

**Example.** [Sequential entry deterrence](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
has exactly two pure Nash equilibria, entry with accommodation and staying
out against a threat to fight. The incumbent strictly prefers accommodation
in the continuation after entry.

**From 6A to 6B and 6C.** In 6B a sampled plan fixes one action per label
even on repeated visits. The recorded edges let us compare a player's
earlier information sets and choices along two paths. In 6C each subtree
accepts the original plans, even off path. `GameTree.expectedPayoff_congr`
shows that labels outside that subtree cannot affect its payoff.

**Read.** `[MSZ20]` §§3.3, 3.5–3.6, 4.2, 5.1 and `[OR94]` chs. 6, 11.

### 6B Perfect recall and Kuhn's theorem

- [x] **Kuhn's equivalence of behavioral and mixed strategies.**
  [Behavioral strategies](GameTheoryLib/ExtensiveForm/Behavioral.lean) mix
  locally at each information set. `GameTree.behavioralOutcome_weights` factors
  their terminal law into chance weights and one realization weight per player.
  [Perfect recall](GameTheoryLib/ExtensiveForm/PerfectRecall.lean) says that the
  nodes of an information set share one ordered record of the player's own
  earlier moves. [`ExtensiveGame.kuhn`](GameTheoryLib/ExtensiveForm/Kuhn.lean)
  gives every mixed strategy an equivalent behavioral strategy and conversely.
  `GameTree.PerfectRecall.realizationEquivalent` accepts every local lottery at
  an information set that the mixed strategy excludes. The converse,
  `GameTree.realizationEquivalent_mixedOfBehavioral`, only needs each
  information set to be met at most once per history. Equivalent strategies
  have the same terminal law against all opponents
  (`RealizationEquivalent.behavioralOutcome_update`), so under perfect recall
  each mixed profile has a behavioral profile with the same law and payoffs
  (`exists_behavioralOutcome_eq_mixedOutcome`).
  [Implementation plan](plans/6B.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean).

**Example.** A [player who forgets the first of two choices](GameTheoryLib/Examples/ExtensiveForm/ImperfectRecall.lean)
meets each information set once but lacks perfect recall. Mixing evenly over
the two constant plans never mismatches the choices. Every behavioral strategy
either mismatches with positive probability or misses a matching history.

**From 6B to 6C.** `GameTree.Experience` records a player's earlier moves
on the way to a decision. A singleton label fixes that record, giving
`GameTree.PerfectInformation.perfectRecall`. The subgame-perfect equilibria
in 6C use pure plans.

**Read.** `[MSZ20]` ch. 6 and `[OR94]` §11.4.

### 6C Backward induction and subgame-perfect equilibria

- [x] **Backward induction and subgame perfection.**
  [Subgames](GameTheoryLib/ExtensiveForm/Subgame.lean) retain whole information
  sets, even across zero-probability branches. Perfect information implies
  perfect recall and makes every node a subgame root.
  [Backward induction](GameTheoryLib/ExtensiveForm/BackwardInduction.lean)
  yields a pure SPE (`ExtensiveGame.exists_isSubgamePerfect`) realizing its
  value vector at every node. The argument allows chance and arbitrary
  player types. In [two-player zero-sum trees](GameTheoryLib/ExtensiveForm/ZeroSum/SaddlePoint.lean),
  the same plans give a pure saddle in each continuation, with both security
  values equal to Column's payoff.
  [Simultaneous rounds](GameTheoryLib/ExtensiveForm/Simultaneous.lean)
  hide current actions. The [feedback bridge](GameTheoryLib/ExtensiveForm/FeedbackNash.lean)
  identifies SPE in a history tree with full-history Nash after every
  reachable continuation. Phase 3C's `IsFeedbackNash` is equivalent to SPE
  for the family of trees from all histories.
  [Implementation plan](plans/6C.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean).

**Examples.** [Entry with accommodation](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
is the unique SPE. The [three-move centipede](GameTheoryLib/Examples/ExtensiveForm/Centipede.lean)
has a unique SPE that stops everywhere. Prescribing a final pass preserves
root Nash but fails subgame perfection.

**Read.** `[MSZ20]` §7.1, Definition 7.2, Theorem 7.9 and Example 7.16,
and `[BO99]` §§5.2, 5.6 and 6.2.2.

### 6D Board games

- [x] **Prove Zermelo's theorem for games such as chess and Go.** Two sides move in turn between
  [positions](GameTheoryLib/ExtensiveForm/BoardGame/Defs.lean). The game ends when there is no move.
  Positions can repeat, there can be infinitely many of them, and an endless play counts as a draw.
  Finite game trees do not cover this case. From [every position](GameTheoryLib/ExtensiveForm/BoardGame/Zermelo.lean),
  one side can force a win, or both can force at least a draw (`canWin_or_canWin_or_canAvoidLoss`).
  - Strategies may use the whole past, but one positional strategy for each side is enough from all
    positions at once (`exists_positional_wins`, `exists_positional_neverLoses`).
  - If every play ends, and never with a draw, then one side can force a win (`canWin_or_canWin`).

The theorem says that one of the three cases holds for chess. It does not say which one.

**Examples.** Two sides [take up to three stones](GameTheoryLib/Examples/ExtensiveForm/TakeAway.lean) in
turn, and the last stone wins. The side to move can force a win exactly if the number of stones is not a
multiple of four. In a [game that only a mistake can end](GameTheoryLib/Examples/ExtensiveForm/EndlessPlay.lean),
every end has a winner, but no side can force a win.

**Plan and reading.** [Implementation notes](plans/6D.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[MSZ20]` ch. 1 and `[AE16]`
(historical: `[Zer13]`).

### 6E Sequential equilibria

- [x] **Give the players beliefs.** In an assessment, every player also has a
  [belief](GameTheoryLib/ExtensiveForm/Sequential.lean) about the node at each information set. It is a sequential
  equilibrium if nobody can gain from any information set on, and the beliefs are limits of conditional probabilities
  for strategies that use all actions (`ExtensiveGame.IsSequentialEquilibrium`).
- [x] **Check one move at a time.** With perfect recall and consistent beliefs, it is enough that nobody can gain by
  changing one move (`IsConsistent.isSequentiallyRational_iff`). The proof splits the value of a deviation into
  [single moves](GameTheoryLib/ExtensiveForm/Visits.lean). In particular, a sequential equilibrium is a Nash equilibrium
  (`IsSequentialEquilibrium.isBehavioralNashEquilibrium`).
- [x] **Prove existence.** In the [agent form](GameTheoryLib/ExtensiveForm/AgentForm.lean), every information set has its
  own agent. A perfect equilibrium of this game is part of a sequential equilibrium. So every finite game with perfect
  recall has one (`exists_isSequentialEquilibrium`). Every branch of a chance move needs a positive probability.

**Example.** A firm can enter a market on a small or a [large scale](GameTheoryLib/Examples/ExtensiveForm/HiddenEntry.lean),
and the incumbent does not see the scale. The threat to fight is subgame perfect, because there is no proper subgame
after an entry. But the incumbent never fights in a sequential equilibrium.

**Plan & Read.** [Implementation notes](plans/6E.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[MSZ20]` §7.4. Historical: `[KW82]` and `[Sel75]`.

### 6F Sequential, subgame-perfect and perfect equilibria

- [x] **Drop the beliefs with perfect information.** Then every information set has one node. A profile is part of a
  [sequential equilibrium](GameTheoryLib/ExtensiveForm/SequentialSubgame.lean) if and only if it is subgame perfect
  (`PerfectInformation.isSequentialEquilibrium_iff`). For pure profiles, it is enough to compare with pure plans
  (`PerfectInformation.isSequentialEquilibrium_toBehavioral_iff`). So backward induction gives a sequential equilibrium.
- [x] **Reach all information sets.** With perfect recall, a Nash equilibrium that reaches every information set is part of a
  sequential equilibrium (`IsBehavioralNashEquilibrium.isSequentialEquilibrium`). The beliefs are the conditional
  probabilities. Every branch of a chance move needs a positive probability.

**Example.** Two players get one unit each if [both press a button](GameTheoryLib/Examples/ExtensiveForm/TwoButtons.lean).
Not pressing is part of a sequential equilibrium. But in a perfect equilibrium of the agent form, both players press.

**Plan & Read.** [Implementation notes](plans/6E.md#phase-6f) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[MSZ20]` §7.4.

### 6G The value of information

- [x] **Split the information sets of one player.** Then this player [knows more](GameTheoryLib/ExtensiveForm/AddedInformation.lean)
  when they move, and can still ignore it (`Splitting.payoff_ignore`). So their maxmin and their minmax in mixed strategies do
  not fall (`Splitting.OnlyFor.mixedMaxmin_le`, `Splitting.OnlyFor.mixedMinmax_le`).
- [x] **Compare equilibria.** In a two-player zero-sum game, the equilibrium payoff of this player does not fall
  (`Splitting.OnlyFor.payoff_le_of_zeroSum`). Both results only use that the player gets
  [more strategies](GameTheoryLib/NormalForm/MoreStrategies.lean).

**Example.** A seeker gets five units in every equilibrium if they do not see where the other player hides. If they
[see it](GameTheoryLib/Examples/ExtensiveForm/UnwelcomeInformation.lean), then the other player does not hide any more, and the seeker
gets one unit in every equilibrium.

**Plan & Read.** [Implementation notes](plans/6G.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[MSZ20]` §5.7.

### 6H Rules in several steps that lead to a goal

This continues 2R. The rules of the planner now ask one player after another, and all earlier answers are public.

- [x] **Look ahead.** The outcomes of the subgame-perfect equilibria are the [results of looking ahead](GameTheoryLib/ExtensiveForm/Implementation.lean)
  step by step (`SequentialRules.isResult_iff`). The sets of answers can be infinite.
- [x] **A necessary condition.** If an outcome is good in one state and not in another one, then a chain of outcomes leads from it to a change of the
  preferences (`SequentialRules.Implements.hasIndirectSwitch`). Maskin's condition asks for a chain with one step
  (`SequentialRules.isMaskinMonotonic_iff`).

**Examples.** The goal of a [committee](GameTheoryLib/Examples/ExtensiveForm/Committee.lean) is not monotonic, but two steps lead to it. King Solomon
[cannot reach his goal](GameTheoryLib/Examples/ExtensiveForm/SolomonPays.lean) in this way without payments. If the women can pay, then two questions
are enough, and nobody pays in the end.

**Plan & Read.** [Implementation notes](plans/6H.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[Palf02]` §2.2.

### 6I Voting by veto

The voters strike out one option after another, in a fixed order. The last option wins. Nobody has ties.

- [x] **Looking ahead reverses the order.** If all voters look ahead, then the outcome is the same as for
  [sincere voters](GameTheoryLib/ExtensiveForm/VetoVoting.lean) in the reverse order (`isResult_vetoRules_iff`).
- [x] **Working together.** The outcomes of the strong equilibria are exactly the options in the [veto core](GameTheoryLib/ExtensiveForm/VetoCore.lean)
  (`exists_isStrongEquilibrium_iff`). The veto core is never empty (`vetoCore_nonempty`), and the order of the turns does not matter for it.
- [x] **Who can win?** An option is in the veto core if and only if the voters can share the work of striking out all other options
  (`mem_vetoCore_iff_exists_isVetoShare`), or if and only if it wins for sincere voters in some order (`mem_vetoCore_iff_exists_vetoLeaves`).

**Example.** Four users [strike out channels](GameTheoryLib/Examples/ExtensiveForm/ChannelVeto.lean) until one of five channels is left. Sincere users and
users who look ahead end with different channels. These two channels form the veto core.

**Plan & Read.** [Implementation notes](plans/6I.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[Mou94]` §§3.3 and 4.2.

### 6J Power control with an order of moves

This continues the power control of 2K. The transmitters now choose their powers [one after the other](GameTheoryLib/ExtensiveForm/MovesInOrder.lean),
and each one sees the powers of the users before. A user who moves early knows that a higher power makes the later users louder.

- [x] **The equilibrium.** There is an explicit [formula](GameTheoryLib/Examples/ExtensiveForm/PowerHierarchy.lean) for the only subgame-perfect
  equilibrium (`PowerControl.isOrderedEquilibrium_iff`, `PowerControl.received_eq`).
- [x] **Everybody gains.** Each user gets at least as much as in the game in which all users move at the same time (`PowerControl.efficiency_nash_le`).
- [x] **Is it good to be the first?** No. A later position is at least as good as an earlier one (`PowerControl.effectiveness_mono`).
- [x] **The best order.** The sum of the payoffs is largest if the user with the smallest product of rate and channel gain moves first
  (`PowerControl.welfare_perm_le`).

**Example.** For the [outage probability](GameTheoryLib/Examples/ExtensiveForm/PowerHierarchyOutage.lean), there is an equilibrium for every number of
users, also if there is none without an order.

**Plan & Read.** [Implementation notes](plans/6J.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[LT11]` §7.5.

### 6K Sequential equilibria in subgames

In 6F, sequential equilibria are subgame perfect if there is perfect information. Now the players only need perfect recall.

- [x] **Beliefs in a subgame.** Consistent beliefs are [right in every subgame](GameTheoryLib/ExtensiveForm/SubgameBeliefs.lean), also if play never reaches it
  (`IsConsistent.visitSum_update_subgame`). The reason is that a subgame keeps whole information sets.
- [x] **Sequential equilibria are subgame perfect** (`IsSequentialEquilibrium.isBehavioralSubgamePerfect`). The same is true for the perfect equilibria of the agent form
  (`isBehavioralSubgamePerfect_of_isPerfectEquilibrium`).
- [x] **Existence.** Each finite game with perfect recall has a subgame-perfect equilibrium in behavioral strategies (`exists_isBehavioralSubgamePerfect`). Every branch of a chance move needs a positive probability.

**Example.** The converse is false. In the [hidden entry](GameTheoryLib/Examples/ExtensiveForm/HiddenEntry.lean) of 6E, an empty threat is subgame perfect, but it is not part of a sequential equilibrium.

**Plan & Read.** [Implementation notes](plans/6K.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[MSZ20]` §§7.3 and 7.4.

### 6L Quasi-perfect equilibria

All players can make small mistakes. Should a player also fear the own mistakes later in the game? In a quasi-perfect equilibrium, the answer is no.

- [x] **From the normal form to the tree.** The normal form does not show the order of the moves. But its [proper equilibria](GameTheoryLib/NormalForm/Proper.lean) lead to
  [quasi-perfect equilibria](GameTheoryLib/ExtensiveForm/QuasiPerfect.lean) in each game with perfect recall that has this normal form (`exists_isQuasiPerfect_of_isProperEquilibrium`). So there is always a quasi-perfect equilibrium (`exists_isQuasiPerfect`).
- [x] **Other concepts.** A quasi-perfect equilibrium is part of a sequential equilibrium (`IsQuasiPerfect.exists_isSequentialEquilibrium`), and it is a perfect equilibrium of the normal form (`IsQuasiPerfect.isPerfectEquilibrium`).
- [x] **Changes of a plan.** The proof changes a plan only [after one information set](GameTheoryLib/ExtensiveForm/PlanChanges.lean). The gain is then the gain at this set (`GameTree.behavioralPayoff_sub_of_onlyBelow`).

Every branch of a chance move needs a positive probability.

**Example.** A hiker can take the bus or walk on a [mountain path](GameTheoryLib/Examples/ExtensiveForm/MountainPath.lean) with a junction. To walk is quasi-perfect. But a hiker who fears the own mistakes at the junction always takes the bus.

**Plan & Read.** [Implementation notes](plans/6L.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[HiKo02]` §10.4.

---

## 7 Mean field games

A [mean field game](GameTheoryLib/MeanField.lean) describes a large population of identical
players. One player does not change the law of the population.

### 7A Flows and equilibria

- [x] **Define equilibria and write them as a variational inequality.**
  [The model](GameTheoryLib/MeanField/Basic.lean) has decision times $0,\dots,T$. Payoffs and
  transitions of one player depend on the joint law of states and actions in the population.
  A policy generates a flow of such laws. It is an equilibrium if no policy earns more against
  that flow (`MeanFieldGame.IsEquilibrium`).

The [feasible flows](GameTheoryLib/MeanField/Flow.lean) of a player are exactly the flows of
policies (`mem_feasibleFlows_iff`), because conditioning on the state recovers a policy. It is
arbitrary at states without mass, so equilibrium is a condition on flows.

If transitions do not depend on the population and states and actions are finite, the flows form
a [convex compact set](GameTheoryLib/MeanField/Variational.lean) $K$. With
$`F(m)_{t,x,a}=-r_t(x,a,m_t)`$, a policy with flow $m$ is an equilibrium exactly when
$\langle F(m),v-m\rangle\ge0$ for all $v\in K$ (`IsDecoupled.isEquilibrium_iff_solvesVI`).

**Example.** Everyone starts at one of [two sites](GameTheoryLib/Examples/MeanField/TwoSites.lean).
Moving costs $c$, and the last payoff is $-\kappa$ times the share of people at the same site.
For $0\le c\le\kappa$ and $\kappa>0$, a policy is an equilibrium exactly when a share
$(1-c/\kappa)/2$ moves.

**Plan & Read.** [Implementation plan](plans/7.md). `[GL26]` ch. 2 and (3.3)–(3.4) (published, discounted: `[SBR18]`, `[GPL+22]`).

### 7B Monotone games

- [x] **Prove uniqueness of the population flow and existence for monotone payoffs.**
  Payoffs are [monotone](GameTheoryLib/MeanField/Monotone.lean) if, for each time $t$ and all
  laws $\nu,\nu'$, the change $\Delta=r_t(\cdot,\nu)-r_t(\cdot,\nu')$ has a mean under $\nu$ that
  is at most its mean under $\nu'$ (`IsMonotone`). Transitions do not depend on the population.

Two equilibria are then best replies to each other, and the two means of $\Delta$ agree at each
time. If they differ whenever a part of the law differs, this part is unique
(`eq_of_isStrictAt`). The part can be the state law or the joint law, and it is enough to ask for
this at the time in question. If the joint law is unique, the policies agree at each state with
mass. This argument allows infinite types.

For finite states and actions and continuous payoffs, the variational inequality of 7A is
monotone, so an equilibrium exists (`exists_isEquilibrium_of_isMonotone`). This proof needs no
fixed-point theorem. Continuity alone is enough for existence, see [7G](#7g-existence-for-continuous-payoffs).

**Example.** In the [two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) with $\kappa>0$ the
site shares at time $1$ are unique, and the last action is arbitrary. If players like company
($\kappa<0$) and moving is free, it is an equilibrium that everyone stays, and also that everyone
moves.

**Plan & Read.** [Implementation plan](plans/7.md#7b-monotone-games). `[GL26]` Definition 3.2 and Theorem 3.3
(published, for a related model: `[GMS10]` Theorem 6).

### 7C Potential games

- [x] **Show that maximizers of a potential over flows are equilibria.**
  A [potential](GameTheoryLib/MeanField/Potential.lean) is a function $\Phi_t$ of the population
  law. Its one-sided derivative at $\nu$ towards $\nu'$ is
  $\sum_z r_t(z,\nu)(\nu'(z)-\nu(z))$ (`IsPotential`). Only laws are used, so $\Phi_t$ needs no
  extension outside the simplex. Transitions do not depend on the population.

A policy whose flow maximizes $\sum_t\Phi_t(m_t)$ is an equilibrium, also if $\Phi$ is not concave
(`IsPotential.isEquilibrium_of_forall_le`). With finite types and continuous $\Phi$, an
equilibrium therefore exists. If each $\Phi_t$ is concave, the equilibria are exactly the
maximizers (`IsPotential.isEquilibrium_iff`), and the payoffs are monotone.

**Example.** The [two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) has the potential
$-\frac\kappa2\sum_x\nu(x)^2$ at time $1$, for both signs of $\kappa$. The factor $\frac12$ separates it
from the total payoff. If transitions depend on the population, the theorem fails:
[pushing](GameTheoryLib/Examples/MeanField/PushingCost.lean) costs $2/5$ and improves everyone's next
state. The potential is largest when everyone pushes, but in equilibrium nobody does.

**Plan & Read.** [Implementation plan](plans/7.md#7c-potential-games). `[GL26]` §2.7
(published, discounted: `[GPL+22]` Theorem 1 and Property 1).

### 7D Finitely many players

- [x] **Bound the gain from deviating in the $N$-player game.**
  In [the $`N`$-player game](GameTheoryLib/MeanField/FinitePopulation.lean), the empirical law of
  all players replaces the population law. A deviating player may use their whole own history of
  states and actions, but does not observe the others (`withHistory`, `finiteGame`). Transitions
  do not depend on the population.

Let the payoffs be $L$-Lipschitz in the law of a statistic with $d$ values, for the $\ell^1$
distance. This is the sum of the absolute differences, not the total variation. If all players
use an $\varepsilon_0$-equilibrium of the mean field game, no player gains more than
$$\varepsilon_0+(T+1)L\Bigl(2\sqrt{(d-1)/N}+2/N\Bigr)$$
by deviating (`IsPayoffLipschitz.isApproxNashEquilibrium`). If payoffs depend on the population
through states only, $d$ is the number of states. The proof uses the
[expected error of an empirical law](GameTheoryLib/MathlibExtras/EmpiricalLaw.lean). For
continuous payoffs and finite types, the additional error tends to zero
(`IsDecoupled.exists_forall_isApproxNashEquilibrium`).

If payoffs are affine in the population law, $r_t(z,\nu)=\sum_w C_t(z,w)\nu(w)$, the additional
error is $2(T+1)D/N$, where $D$ bounds $|C_t(z,w)-C_t(z,w')|$
(`IsDecoupled.isApproxNashEquilibrium_of_affine`). Only the player's own weight $1/N$ in the
empirical law matters, and the expected payoff has an exact formula.

**Example.** In the [two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) $L=\kappa$ and $d=2$.
With $\kappa=1$ and $10{,}000$ players, the first bound is $0.0404$. The payoffs are affine, and the
best deviation gains exactly $c(1-c/\kappa)/(2N)$. So order $1/N$ is attained for $0<c<\kappa$.

**Plan & Read.** [Implementation plan](plans/7.md#7d-finitely-many-players). `[GL26]` Theorem 2.1,
`[MER+22]` Theorem 23 (published, discounted: `[SBR18]` Theorem 4.1).

### 7E Computing equilibria

- [x] **Bound the error of Frank–Wolfe on flows, also in the $N$-player game.**
  In round $k$, take a [best reply](GameTheoryLib/MeanField/BestReplyAveraging.lean) to the
  population flow and give its flow the weight $\gamma_k$ in the next one (`IsBestReplyRun`). This
  is [Frank–Wolfe](GameTheoryLib/MathlibExtras/FrankWolfe.lean) on the flows. Its gap in a round
  is the most a single player can gain, so it is known during the run
  (`IsBestReplyRun.isApproxEquilibrium_iff`).

Let the transitions not depend on the population, and let states and actions be finite. All three
bounds need a potential and payoffs that are $L$-Lipschitz in the $\ell^1$ distance. The total
potential then has curvature at most $4L(T+1)$ (`IsPotential.hasCurvatureBound`).

| Policy | Weights | Concave potential? | Error in the mean field game |
|---|---|---|---|
| last round $K\ge2$ | $2/(k+2)$ | yes | $8(T+1)L/\sqrt{K+2}$ |
| round with the smallest gain among $0,\dots,K-1$, $K\ge2$ | $3/(k+3)$ | yes | $36(T+1)LK/((K+4)(K-1))$ |
| round with the smallest gain among $0,\dots,K-1$ | $1/\sqrt K$ | no | $(\Phi(m_K)-\Phi(m_0)+2(T+1)L)/\sqrt K$ |

If all $N$ players use this policy, add the error $(T+1)L(2\sqrt{(d-1)/N}+2/N)$ of 7D. These are
known kinds of bounds. For the last round, a bound of this order is Theorem 3 of `[GPL+22]`, for
discounted games. The other two rows apply known kinds of bounds for Frank–Wolfe (`[Jag13]` Theorem 2 and
`[LJ16]` Theorem 1) with other steps and constants. The error for $N$ players is of the kind in
`[MER+22]` Theorem 23, for (coarse) correlated equilibria and another Lipschitz condition.

**Example.** In the [two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) with $c=1/2$ and
$\kappa=1$, start from "nobody moves". After two rounds a third of the population moves, and the best
deviation with $N$ players gains exactly $1/18+1/(9N)$.

**Plan & Read.** [Implementation plan](plans/7.md#7e-computing-equilibria). `[GPL+22]` Section 4.1 and
Theorem 3 (see the [notes](plans/GPL22-errata.md)), `[Jag13]`, `[LJ16]`, and `[MER+22]` Theorem 23 (see the
[notes](plans/MER22-errata.md)).

### 7F One decision time

- [x] **Show that games with one decision time are population games.**
  A plan chooses an action for every initial state. For $T=0$, a mean field game is a
  [population game](GameTheoryLib/MeanField/Population.lean) whose actions are the plans. A population
  state is a Nash equilibrium if and only if its policy is an equilibrium of the mean field game
  (`isNashEquilibrium_toPopulationGame_iff`).

If there are finitely many initial states, every policy comes from a population state
(`exists_planPolicy_eq`). With finitely many actions as well, continuous payoffs stay continuous
(`continuous_payoff_toPopulationGame`), so the results of Phase 9 apply. If the payoffs are monotone
in the sense of 7B, the population game is contractive (`IsMonotone.isContractive_toPopulationGame`).
The converse is false, because the law of the initial state is fixed. Conversely, every population
game is a mean field game with one decision time and one state
(`isEquilibrium_toMeanFieldGame_iff`). Then the payoffs are monotone if and only if the population
game is contractive (`isMonotone_toMeanFieldGame_iff`).

**Example.** In the game of [hawks and doves](GameTheoryLib/Examples/Population/HawkDove.lean), the only
equilibrium has one dove for every four hawks, and the average payoff is $12/5$. If the animals know
[who is the owner and who is the intruder](GameTheoryLib/Examples/MeanField/OwnersAndIntruders.lean),
every plan in which the two roles behave differently is evolutionarily stable, and the average
payoff is $5$.

**Plan & Read.** [Implementation plan](plans/7.md#7f-one-decision-time). The equivalence is not taken from
a source. The example follows an idea of `[MSP76]`, which was not compared with the statements here.

### 7G Existence for continuous payoffs

- [x] **Prove that equilibria exist if payoffs and transitions are continuous.**
  Let states and actions be finite, and let payoffs and transitions be continuous in the population law.
  Then the mean field game has an [equilibrium](GameTheoryLib/MeanField/Existence.lean)
  (`MeanFieldGame.exists_isEquilibrium`). Transitions can depend on the population.

The action value $Q_t(x,a)$ is the payoff from time $t$ on, if a player uses $a$ in $x$ and then follows
the policy $\pi$. The value of another policy minus the value of $\pi$ is a sum over time of averages of
action values (`value_occupation_sub`). So $\pi$ is an equilibrium if every mixed action $\pi_t(x)$
maximizes $Q_t(x,\cdot)$ against the flow of $\pi$. View each pair $(t,x)$ as a player. Then all of them
can have a [best reply at the same time](GameTheoryLib/MathlibExtras/SimplexProduct.lean)
(`exists_forall_iConvexComb_le`), by Ky Fan's inequality from 2I.

**Example.** The case of one player is a population game, so every
[population game](GameTheoryLib/Population/Equilibrium.lean) with continuous payoffs has a Nash
equilibrium. People who like a [bar](GameTheoryLib/Examples/Population/CrowdedBar.lean) if and only if at
most half of the population goes there have no equilibrium. Their payoffs are not continuous.

**Plan & Read.** [Implementation plan](plans/7.md#7g-existence-for-continuous-payoffs). `[GL26]` Theorem 3.2,
where the proof uses Kakutani's theorem.

---

## 8 Coalitional games

A [coalitional game](GameTheoryLib/Coalitional.lean) assigns a worth to every set of players,
who can share it in any way.

### 8A Imputations and the core

- [x] **Define the core and relate it to the imputations.**
  [The model](GameTheoryLib/Coalitional/Defs.lean) is a function $v$ on finite sets of players
  with $v(\emptyset)=0$. Games on the same players form a module.
  An [imputation](GameTheoryLib/Coalitional/Core.lean) shares $v(N)$ and gives each player $i$
  at least $`v(\{i\})`$. One exists exactly when $`\sum_i v(\{i\})\le v(N)`$
  (`imputations_nonempty_iff`). The core also gives every coalition $S$ at least $v(S)$.
  It is a convex and compact set of imputations (`core_subset_imputations`, `convex_core`,
  `isCompact_core`). [No payoff vector dominates](GameTheoryLib/Coalitional/Domination.lean) a
  vector of the core. Every undominated imputation is in the core if
  $`v(S)+\sum_{i\notin S}v(\{i\})\le v(N)`$ for all $S$ (`mem_core_iff_not_dominates`).

**Examples.** Three players share one unit that any two of them can obtain. This
[majority game](GameTheoryLib/Examples/Coalitional/Majority.lean) has imputations but an empty
core. In the [glove game](GameTheoryLib/Examples/Coalitional/Glove.lean) one player owns a left
glove and two own a right glove. The core is the single vector $(1,0,0)$. In a
[third game](GameTheoryLib/Examples/Coalitional/Undominated.lean) the core is empty, but the
imputation $(1/4,1/4,1/2)$ is undominated.

**Plan & Read.** [Implementation plan](plans/8.md). `[MSZ20]` Definitions 17.1, 17.16
and 18.2 and Theorem 18.3, `[Bon63]` §1 and Lemma 1.2.

### 8B Shapley value

- [x] **Characterize the Shapley value by its axioms and by the potential of Hart and Mas-Colell.**
  A coalition is worth the sum of the [dividends](GameTheoryLib/Coalitional/Dividend.lean) $d(T)$ of
  its subsets. This determines them (`eq_dividend`). The
  [Hart–Mas-Colell potential](GameTheoryLib/Coalitional/HartMasColell.lean)
  $P(A)=\sum_{\emptyset\ne T\subseteq A}d(T)/|T|$ is the only function with $P(\emptyset)=0$ and
  $\sum_{i\in A}(P(A)-P(A\setminus i))=v(A)$ for every coalition $A$
  (`existsUnique_hartMasColellPotential`). It is a function of the coalition, for one game. The
  [exact potential](GameTheoryLib/NormalForm/Potential/Basic.lean) of a strategic game is instead
  a function of the actions.

The [Shapley value](GameTheoryLib/Coalitional/ShapleyValue.lean) of player $i$ in the subgame $A$ is
$P(A)-P(A\setminus i)$ (`hartMasColellPotential_sub_erase_eq_shapleyValueOn`). It shares each dividend
equally among the members of its coalition, so the values add up to $v(A)$.

A rule that assigns payoffs to every game on a finite set of players is the Shapley value if and only
if it satisfies [four axioms](GameTheoryLib/Coalitional/ShapleyAxioms.lean): it shares $v(N)$, pays
interchangeable players equally, pays nothing to null players, and is additive
(`satisfiesShapleyAxioms_iff`).

**Example.** In the [glove game](GameTheoryLib/Examples/Coalitional/Glove.lean) the value is
$(\frac23,\frac16,\frac16)$. It is not in the core, whose only vector is $(1,0,0)$.

**Plan & Read.** [Implementation plan](plans/8.md#8b-shapley-value). `[HMC89]` Theorem A and
Proposition 2.4, `[MSZ20]` Theorems 19.15, 19.17 and 19.21, `[Ui00]` §4.

### 8C Shapley values and potential games

- [x] **Characterize exact potential games by payoffs that are Shapley values.**
  A strategic game with finitely many players has an exact potential if and only if each profile
  $\sigma$ has a coalitional game $v_\sigma$ such that the payoffs at $\sigma$ are its Shapley values,
  and $v_\sigma(S)$ depends only on the actions of the members of $S$
  ([`isExactPotentialGame_iff_exists_shapleyValue`](GameTheoryLib/Coalitional/PotentialGames.lean)).
  The Hart–Mas-Colell potential of $v_\sigma$ at the set of all players, as a function of $\sigma$, is
  then an exact potential.

This follows from a statement [without coalitional games](GameTheoryLib/NormalForm/Potential/Interaction.lean).
An exact potential exists if and only if $u_i=\sum_{S\ni i}\Phi_S$, where $\Phi_S$ depends only on the
actions of the players in $S$. The sum of all $\Phi_S$ is an exact potential
(`isExactPotentialGame_iff_exists_interaction`).

In the [participation game](GameTheoryLib/Coalitional/PotentialGames.lean) of a coalitional game, each
player joins or stays out, and those who join share their worth. For every payoff from staying out, it
has an exact potential if and only if the members of every coalition receive their Shapley values
(`isExactPotentialGame_participationGame_iff`).

**Example.** Each player [invests](GameTheoryLib/Examples/Coalitional/Investment.lean) $a_i$ at a cost
$c_i(a_i)$, and every pair in a coalition produces $a_ia_j$. By the Shapley value each pair divides its
product equally. Then $\frac12\sum_{i<j}a_ia_j-\sum_ic_i(a_i)$ is an exact potential.

With infinitely many players the sum of all $\Phi_S$ may not exist. If each player belongs to finitely
many sets with $\Phi_S\neq0$, there is still an exact potential (`isExactPotentialGame_of_interaction`).
An example has [one player for each integer](GameTheoryLib/Examples/NormalForm/InfiniteLine.lean).
Its exact potential can be neither bounded nor continuous. This makes a remark in the 1999 version of
`[Ui00]` precise, see the [errata and proof notes](plans/Ui00-errata.md).

**Plan & Read.** [Implementation plan](plans/8.md#8c-shapley-values-and-potential-games). `[Ui00]`
Theorems 2 and 3, `[MS96]` Theorem 6.1, `[HMC89]` Theorem A.

### 8D Convex games

- [x] **Show that the core of a convex game contains the marginal vectors and the Shapley value.**
  A game is [convex](GameTheoryLib/Coalitional/Convex.lean) if
  $v(S)+v(T)\le v(S\cup T)+v(S\cap T)$ for all coalitions. Equivalently, a player adds more to a
  larger coalition (`isConvex_iff_marginal_le`).

If the players enter one after the other, each adds some worth to the players already there. These
contributions form the [marginal vector](GameTheoryLib/Coalitional/MarginalVector.lean) of the order.
The Shapley value is the average of the marginal vectors over all orders
(`shapleyValue_eq_sum_marginalVector`).

A game with finitely many players is convex if and only if all its marginal vectors are in the core
(`isConvex_iff_forall_marginalVector_mem_core`). Equivalently, for any coalitions $S\subseteq T$,
some vector in the core gives both exactly their worths (`isConvex_iff_forall_exists_mem_core`).
Also equivalently, the core is not empty, and if a vector in the core gives two coalitions exactly
their worths, it does the same for their union and intersection (`isConvex_iff_core_regular`). The
core of a convex game is therefore not empty, and it contains the Shapley value
(`IsConvex.shapleyValue_mem_core`).

A set of feasible vectors is [stable](GameTheoryLib/Coalitional/Domination.lean) if it consists of the
feasible vectors that no vector of the set dominates. The core of a convex game is its only stable set
(`IsConvex.isStableSet_iff`).

**Examples.** If a coalition is worth the [square of its total
weight](GameTheoryLib/Examples/Coalitional/SquareGame.lean) and no weight is negative, the game is
convex. Its Shapley value is proportional to the weights. The
[majority game](GameTheoryLib/Examples/Coalitional/Majority.lean) has an empty core, so it is not convex.

**Plan & Read.** [Implementation plan](plans/8.md#8d-convex-games). `[Sha71]` §2 and Theorems 2, 4,
5, 7 and 8, `[MSZ20]` Theorems 18.54, 18.55, 18.60 and 19.32.

### 8E Balanced games

- [x] **Prove the Bondareva–Shapley theorem.**
  [Balanced weights](GameTheoryLib/Coalitional/Balanced.lean) are numbers $w_S\ge0$ with
  $\sum_{S\ni i}w_S=1$ for every player $i$. A game is balanced if $\sum_Sw_Sv(S)\le v(N)$ for all
  balanced weights. With finitely many players and real payoffs, the core is not empty if and only if
  the game is balanced (`core_nonempty_iff_isBalanced`).

It is enough to consider sets of nonempty coalitions with positive weights
(`isBalanced_iff_forall_collection`). A nonempty core implies the condition over every ordered
commutative ring. The converse uses the
[minimax theorem](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean).

Balanced weights are reduced if no other balanced weights are positive only where they are. There are
finitely many of them (`finite_setOf_isReducedWeights`), and it is enough to check these
(`core_nonempty_iff_forall_isReducedWeights`).

**Example.** Three players obtain $1$ together and nothing alone. If the
[pairs](GameTheoryLib/Examples/Coalitional/PairGame.lean) obtain $a$, $b$ and $c$, the core is not empty
if and only if $a+b+c\le2$ and $a,b,c\le1$.

**Plan & Read.** [Implementation plan](plans/8.md#8e-balanced-games). `[MSZ20]` §18.3, Theorems 18.14
and 18.19, `[Sha67]` §3 and Theorems 1 and 2, `[Bon63]` Theorem 2.1. Small mistakes in the last two are
in the notes on [Shapley](plans/Sha67-errata.md) and [Bondareva](plans/Bon63-errata.md).

### 8F Nucleolus

- [x] **Find the fairest division by comparing complaints.** At a payoff vector $x$, a coalition $S$ has the excess
  $v(S)-x(S)$.
  - The [nucleolus](GameTheoryLib/Coalitional/Nucleolus.lean) first makes the largest excess as small as possible, then
    the second largest, and so on. If there are imputations, exactly one is the nucleolus (`existsUnique_mem_nucleolus`).
    If the core is not empty, the nucleolus is in the core (`nucleolus_eq_prenucleolus`).
  - The prenucleolus also allows vectors that are not imputations. An efficient vector is the prenucleolus if and only if
    the coalitions with an excess of at least $a$ form a balanced collection for every $a$, unless there are none. This is
    [Kohlberg's theorem](GameTheoryLib/Coalitional/Kohlberg.lean) (`mem_prenucleolus_iff`).
  - An estate $E$ is divided among creditors with the claims $d_i$. A coalition is worth what remains after the claims of
    all others. A division is the nucleolus of this game if and only if every two creditors divide what they receive
    together by the [contested garment rule](GameTheoryLib/Coalitional/Bankruptcy.lean)
    (`mem_nucleolus_bankruptcy_iff`). If $`E\le\frac12\sum_id_i`$, it pays $`\min(d_i/2,l)`$ to creditor $i$, for
    some $l$.

Players with the same role receive the same payoff, and null players receive nothing. If every player adds at least their
own worth to every coalition, the nucleolus is the prenucleolus.

**Examples.** Three widows claim $100$, $200$ and $300$. The [Talmud](GameTheoryLib/Examples/Coalitional/Talmud.lean)
divides an estate of $200$ as $(50,75,75)$, and this is the nucleolus. In the
[glove game](GameTheoryLib/Examples/Coalitional/Glove.lean), the nucleolus is $(1,0,0)$.

**Plan & Read.** [Implementation plan](plans/8.md#8f-nucleolus). `[MSZ20]` §§21.1–21.5 and 21.8 (historical: `[Sch69]`,
`[Koh71]`, `[AM85]`).

### 8G Bargaining

- [x] **Characterize two bargaining solutions by their properties.** The players can agree on any payoff vector of a
  [compact convex set](GameTheoryLib/Coalitional/Bargaining/Defs.lean) $S$. Without an agreement they get $d\in S$, and
  some $x\in S$ is better for everybody.
  - The [Nash solution](GameTheoryLib/Coalitional/Bargaining/Nash.lean) maximizes $`\prod_i(x_i-d_i)`$ over the
    $x\in S$ with $x\ge d$. It exists and is unique for any finite number of players. An agreement $x$ with
    $x_i>d_i$ for all $i$ is the Nash solution if and only if $`\sum_i(y_i-d_i)/(x_i-d_i)`$ is at most the number of
    players for every $y\in S$ (`isNashSolution_iff_sum_div_le`).
  - It is the only solution that is symmetric, efficient, covariant under positive affine transformations, and
    independent of irrelevant alternatives (`satisfiesNashAxioms_iff`).
  - The [Kalai–Smorodinsky solution](GameTheoryLib/Coalitional/Bargaining/KalaiSmorodinsky.lean) gives all players the
    same share of their largest possible gain, and this share is as large as possible. Let there be two players who can
    always give up a part of their gains. Then this is the only solution that is symmetric, efficient, covariant under
    positive affine transformations, and monotone for games with the same largest gains
    (`satisfiesKalaiSmorodinskyAxioms_iff`).

**Example.** With [more to share](GameTheoryLib/Examples/Coalitional/RicherOffer.lean), the second player gets less at the
Nash solution, namely $7/10$ and not $3/4$. At the Kalai–Smorodinsky solution both players get more.

**Plan & Read.** [Implementation plan](plans/8.md#8g-bargaining). `[MSZ20]` §§16.2–16.5 and 16.7–16.9 (historical:
`[Nas50]`, `[KS75]`).

### 8H Coalition structures and the bargaining set

- [x] **Describe the core for a coalition structure.** The players form a
  [partition](GameTheoryLib/Coalitional/CoalitionStructure.lean) $P$, and every $B\in P$ shares its worth $v(B)$. The core for $P$
  is the part of the core of the superadditive cover that consists of imputations for $P$ (`coreFor_eq`). If it is not empty,
  then $P$ is a best way to split all players (`sum_parts_eq_of_coreFor_nonempty`).
- [x] **Prove that the bargaining set is not empty.** A player can object against a member of the same coalition, who can
  answer with a counterobjection. The [bargaining set](GameTheoryLib/Coalitional/BargainingSet.lean) contains the imputations
  for $P$ at which every objection has an answer. It contains the core and the nucleolus
  (`coreFor_subset_bargainingSet`, `mem_bargainingSet_of_mem_nucleolusOn`), so it is not empty if there are
  imputations (`bargainingSet_nonempty`). For the coalition of all players, it is the core if the game is convex
  (`IsConvex.bargainingSet_eq_core`) or if there is a veto player (`bargainingSet_eq_core_of_veto`).
- [x] **Prove that the core and the prenucleolus are consistent.** In a
  [reduced game](GameTheoryLib/Coalitional/ReducedGame.lean), some players share their part of a payoff vector again. The core and
  the prenucleolus lead to the same payoffs (`restrict_mem_core_reducedGame`, `restrict_mem_prenucleolus_reducedGame`). An
  efficient vector is in the core if this holds for all pairs of players (`mem_core_of_forall_pair`).

**Example.** An agency pays $4$ for player 0 with one of the other two players, and $2$ for these two. If players 0 and 1
[work together](GameTheoryLib/Examples/Coalitional/TwoCelebrities.lean), then the core is empty, but the bargaining set is
the single vector $(3,1,0)$.

**Plan & Read.** [Implementation plan](plans/8.md#8h-coalition-structures-and-the-bargaining-set). `[MSZ20]` §§18.6, 18.10,
20.1, 20.4 and 21.6 and Theorem 21.21 (historical: `[DM67]`, `[Pel67]`).

### 8I Market games

- [x] **Describe the games in which every coalition can work alone.** A game is
  [totally balanced](GameTheoryLib/Coalitional/TotallyBalanced.lean) if the core of each subgame is not empty. This holds if
  and only if the game is the minimum of finitely many additive games (`isTotallyBalanced_iff_exists_isLeast`). Convex games
  are totally balanced (`IsConvex.isTotallyBalanced`).
- [x] **Find the games that come from a market.** In a [market](GameTheoryLib/Coalitional/Market.lean), the members of a
  coalition exchange goods and turn them into money. The production functions are continuous and concave. A game comes
  from a market if and only if it is totally balanced (`isTotallyBalanced_iff_exists_market`).

**Example.** In a [market for gloves](GameTheoryLib/Examples/Coalitional/GloveMarket.lean), each player owns one glove. If
there are fewer left gloves than right gloves, then the owners of the left gloves get everything in the core.

**Plan & Read.** [Implementation plan](plans/8.md#8i-market-games). `[MSZ20]` §§18.4 and 18.5 (historical: `[SS69]`).

### 8J Network games

- [x] **Share the traffic of a network with many owners.** In a [flow game](GameTheoryLib/Coalitional/Flow.lean), each edge of
  a network belongs to a player, and a coalition is worth the largest flow through its own edges. By the
  [theorem of Ford and Fulkerson](GameTheoryLib/MathlibExtras/MaxFlow.lean), this is the smallest capacity of a cut
  (`exists_isFlow_net_eq`). The flow games are exactly the totally balanced games in which no player has a negative
  worth (`isTotallyBalanced_and_nonneg_iff_exists_flowProblem`).
- [x] **Share the cost of a network.** Players need a connection to a source, and every link has a cost. In a cheapest
  [spanning tree](GameTheoryLib/Coalitional/SpanningTree.lean), let each player pay for the first link on the way to the source.
  Then no coalition pays more than it would pay alone (`mem_core_of_next`). So the core is not empty (`exists_mem_core`).

**Example.** Traffic goes over a [toll road](GameTheoryLib/Examples/Coalitional/TollRoad.lean) for $2$ units, and then over one
of two larger roads. The owner of the first road gets at least $1$ in the core, and may have to share the rest.

**Plan & Read.** [Implementation plan](plans/8.md#8j-network-games). `[MSZ20]` §§18.8 and 18.9, with a
[correction](plans/MSZ20-errata.md#theorem-1869) (historical: `[Bir76]`, `[FF56]`, `[KZ82]`).

### 8K Comparing gains in bargaining

- [x] **Characterize the solutions with fixed ratios of the gains.** A
  [proportional solution](GameTheoryLib/Coalitional/Bargaining/Proportional.lean) fixes a vector $p$ with positive entries. The
  gains are $tp$ for the largest possible $t$. Consider the games with $d=0$ in which the players can give up a part of their
  gains. Then the proportional solutions are the only solutions that are weakly efficient and homogeneous, give everybody a
  gain, and hurt nobody if there are more alternatives (`satisfiesKalaiAxioms_iff`). The number of players is arbitrary.
- [x] **Find the Nash solution by weights.** Let positive [weights](GameTheoryLib/Coalitional/Bargaining/Weights.lean) translate
  the utilities into a common unit. The Nash solution is the only agreement at which, for some weights, all gains are equal
  and their sum is as large as possible (`isEgalitarianUtilitarian_iff`).
- [x] **Let some players bargain again.** If the others keep their payoffs from the Nash solution, then the
  [Nash solution of the smaller game](GameTheoryLib/Coalitional/Bargaining/Consistency.lean) changes nothing
  (`nashSolution_renegotiate`).

**Example.** Let one player gain [at most one unit](GameTheoryLib/Examples/Coalitional/LimitedGain.lean) and the other at most two.
With equal gains both get $1$, which is not efficient. The Nash solution is $(1,2)$.

**Plan & Read.** [Implementation plan](plans/8.md#8k-comparing-gains-in-bargaining). `[MSZ20]` §§16.5, 16.8 and 16.9
(historical: `[Kal77]`, `[Sha69]`).

### 8L The properties of the Nash solution

- [x] **Maximize the welfare of the gains.** A [welfare function](GameTheoryLib/Coalitional/Bargaining/Welfare.lean) assigns a
  number to the gains of all players. If it is continuous, increasing, and prefers the middle of two equally good gain
  vectors, then each game has exactly one agreement with the largest welfare. This solution is efficient and does not
  depend on irrelevant alternatives (`IsWelfare.unique`, `IsWelfare.isEfficient`, `IsWelfare.welfareSolution_eq_of_subset`).
- [x] **Drop symmetry.** The [weighted Nash solutions](GameTheoryLib/Coalitional/Bargaining/WeightedNash.lean) maximize
  $`\prod_i(x_i-d_i)^{w_i}`$ for positive weights $w$. They are the only solutions that give everybody a gain and have Nash's
  properties except symmetry (`satisfiesNashAxiomsWithoutSymmetry_iff`). The number of players is arbitrary.
- [x] **Show that Nash needs each property.** For each of the four properties, there is
  [another solution](GameTheoryLib/Examples/Coalitional/NashAxioms.lean) with the three others (`without_efficiency`,
  `without_symmetry`, `without_covariance`, `without_independence`).

**Example.** Two players [split one unit](GameTheoryLib/Examples/Dynamic/SplitTheUnit.lean) with alternating offers, as in
[3L](#3l-bargaining-with-alternating-offers). If the offers follow each other quickly, then the shares tend to the Nash solution
in which the weights are the inverse discount rates.

**Plan & Read.** [Implementation plan](plans/8.md#8l-the-properties-of-the-nash-solution). `[MSZ20]` §16.6, with a
[correction](plans/MSZ20-errata.md#example-1625), and `[BOR92]` §3 for the example.

### 8M How much is missing for a stable split

- [x] **Find the smallest total payoff that is stable.** The core can be empty if all players together are not worth enough.
  The [stable worth](GameTheoryLib/Coalitional/BalancedCover.lean) is the smallest total payoff with which each coalition can get
  at least its worth. It is the largest weighted sum of the worths for balanced weights (`isGreatest_stableWorth`,
  `isLeast_stableWorth`). The core is not empty if and only if all players together have the stable worth
  (`core_nonempty_iff_stableWorth_eq`).
- [x] **Do the same for each coalition.** If each coalition gets the stable worth of its subgame, then the game becomes
  [totally balanced](GameTheoryLib/Coalitional/BalancedCover.lean). No other totally balanced game above the given one is
  smaller (`worth_totallyBalancedCover_le`). A game is totally balanced if and only if this changes nothing
  (`totallyBalancedCover_eq_iff`).
- [x] **Make it costly to leave.** In the [ε-core](GameTheoryLib/Coalitional/LeastCore.lean), each coalition gets at least its
  worth minus $\varepsilon$. For at least two players, there is a smallest $\varepsilon$ for which this is possible
  (`isLeast_leastCoreValue`). This least core contains the prenucleolus (`mem_leastCore_of_mem_prenucleolus`).

**Example.** Let only [one pair of three players](GameTheoryLib/Examples/Coalitional/ExpensivePair.lean) be worth something, and all
three together nothing. The nucleolus gives nothing to everybody and is not in the least core. An exercise in `[MSZ20]` says that
it always is.

**Plan & Read.** [Implementation plan](plans/8.md#8m-how-much-is-missing-for-a-stable-split). `[MSZ20]` §18.4.1 and
Exercises 18.31, 18.33 and 21.27, with a [correction](plans/MSZ20-errata.md#exercise-2127) (historical: `[MPS79]`, `[SS66]`).

### 8N Assignment games

- [x] **Match buyers and sellers.** In an [assignment game](GameTheoryLib/Coalitional/Assignment.lean), a buyer $i$ and a
  seller $j$ can earn $a_{ij}$ together, and everybody can be in at most one pair. The core is not empty (`core_nonempty`), and
  it is the set of solutions of a linear program (`mem_core_iff`). Each best matching fits to each payoff in the core
  (`isStable_iff`). Assignment games are totally balanced, so they are [market games](#8i-market-games)
  (`isTotallyBalanced_game`).
- [x] **Compare the outcomes in the core.** The core is a lattice (`elim_max_min_mem_core`). One payoff in the core is the best
  one for all buyers and the worst one for all sellers (`exists_isBuyerOptimal`). Another one is the opposite
  (`exists_sellerOptimal`).
- [x] **Find the prices.** At [competitive prices](GameTheoryLib/Coalitional/AssignmentPrices.lean), each buyer gets the best
  offer, and unsold objects cost nothing. These prices are the payoffs of the sellers in the core (`isCompetitive_iff`).
- [x] **Give buyers a reason to be honest.** In the best payoff for the buyers, each buyer gets the marginal contribution
  (`IsBuyerOptimal.eq_sub`). So no buyer gains from a false report of the own values (`IsBuyerOptimal.sub_le`).

**Example.** Three families want [three houses](GameTheoryLib/Examples/Coalitional/ThreeHouses.lean). The competitive prices lie
between $1, 3, 0$ and $2, 5, 1$. All families like the second house most, but the family with the highest value for it gets
another one.

**Plan & Read.** [Implementation plan](plans/8.md#8n-assignment-games). `[RS92]` §§3.4, 4 and 5.1 (historical: `[SS72]`,
`[Leo83]`). For matchings without money, see [EconCSLib](https://github.com/gametheoryinlean/EconCSLib).

### 8O Games without transferable utility

- [x] **Drop the transfers.** In an [NTU game](GameTheoryLib/Coalitional/NTU.lean), each coalition has a set of payoffs that it can
  reach. Payoffs are in the core if all players together can reach them, and no coalition can give more to all of its members.
- [x] **Prove Scarf's theorem.** The core of a balanced game is not empty (`NTUGame.IsBalanced.core_nonempty`). The proof uses a
  [theorem on closed covers of a simplex](GameTheoryLib/MathlibExtras/KKMS.lean), which follows from Kakutani's theorem.
- [x] **Compare with transfers.** A game with transferable utility has the same core as an NTU game (`core_toNTUGame`), and the
  two notions of a balanced game agree (`isBalanced_toNTUGame_iff`).
- [x] **Exchange goods.** In an [exchange economy](GameTheoryLib/Coalitional/ExchangeEconomy.lean) with continuous and
  quasiconcave utilities, the goods can be shared such that no coalition can do better for all of its members with its own goods
  (`exists_stable_allocation`).

**Example.** Two of three players can share one unit in any way, but all three together have
[fixed shares](GameTheoryLib/Examples/Coalitional/FixedShares.lean). There is exactly one stable outcome, although the game is not
balanced. So Scarf's condition is not necessary.

**Plan & Read.** [Implementation plan](plans/8.md#8o-games-without-transferable-utility). `[Kann92]` §§5 and 7 (historical:
`[Sca67]`, `[Sha73]`).

### 8P New players in assignment games

- [x] **Compare two markets.** A [new buyer](GameTheoryLib/Coalitional/AssignmentEntrants.lean) comes to an
  [assignment game](#8n-assignment-games). Take one payoff from each core. The larger payoffs for the sellers with the smaller
  payoffs for the buyers are in the new core, and the other choices are in the old core (`sellerJoin_mem_core_and`).
- [x] **Compare the best outcomes.** The lowest and the highest payoff of each seller cannot go down, and those of the old buyers
  cannot go up (`compare_new`). With a new seller, the roles are the other way around (`compare_new_seller`).
- [x] **Compare all stable outcomes.** The partner of the new buyer cannot lose, the old partner of this seller cannot gain, and
  so on (`IsAffected.compare`). For these players, the best payoff in one market is the worst one in the other market
  (`IsAffected.eq`).

**Example.** A [new family](GameTheoryLib/Examples/Coalitional/NewFamily.lean) gets a house whose price was at most $3$. Now it
is at least $3$. The price of another house can fall.

**Plan & Read.** [Implementation plan](plans/8.md#8p-new-players-in-assignment-games). `[RS92]` §4.3 (historical: `[Mo88]`).

### 8Q The properties of the core

- [x] **Compare games with different players.** A [solution](GameTheoryLib/Coalitional/CoreAxioms.lean) assigns a set of payoff
  vectors to each game that some people play. In the reduced game of some players, all of them together get what the others leave
  over. If they share this in another way that is in the core of the reduced game, then the result is still in the core
  (`extend_mem_core`).
- [x] **Single out the core.** Let there be at least three people. The core is the only feasible solution with four properties
  (`satisfiesCoreAxioms_iff`). Each game with a nonempty core has a solution. Nobody gets less than alone. Solutions of two games
  add up. The shares of one or two players are a solution of their reduced game.
- [x] **Show that each property is needed.** For each of the four properties, there is
  [another solution](GameTheoryLib/Examples/Coalitional/CoreAxioms.lean) with the three others (`without_nonempty`,
  `without_individuallyRational`, `without_superadditive`, `without_weaklyConsistent`).

**Example.** Let two of three players be worth one unit together. The best core payoff for one of these two players satisfies all
properties except superadditivity, and the set of all imputations satisfies all except the one about reduced games.

**Plan & Read.** [Implementation plan](plans/8.md#8q-the-properties-of-the-core). `[Pel92]` §§2.1 and 2.2 (historical: `[Pel86]`).

### 8R Two more ways to single out the Shapley value

- [x] **Look only at marginal contributions.** The Shapley value depends only on what a player adds to the coalitions of others,
  and [it grows with these contributions](GameTheoryLib/Coalitional/ShapleyMarginal.lean)
  (`isMonotoneInMarginals_shapleyValue`). By Young's theorem, no other efficient and symmetric rule depends only on them
  (`satisfiesYoungAxioms_iff`). Additivity is not assumed.
- [x] **Compare what players lose when others leave.** Player $i$ loses as much if $j$ leaves as $j$ loses if $i$ leaves. Only the
  [Shapley values of the subgames](GameTheoryLib/Coalitional/ShapleyConsistency.lean) share the worth of each coalition in this way
  (`eq_shapleyValueOn_of_balanced`).
- [x] **Let some players leave with their payoffs.** In the reduced game of Hart and Mas-Colell, the other players get the same
  Shapley value as before (`shapleyValueOn_hartMasColellReduced`). No other efficient, symmetric and covariant rule has this
  property (`SatisfiesConsistencyAxioms.eq_shapleyValueOn`).

**Example.** Two coalitions of five players become [worth more](GameTheoryLib/Examples/Coalitional/Windfall.lean), and two players who
belong to both of them get less in the core. So no rule that always chooses from the core is monotone.

**Plan & Read.** [Implementation plan](plans/8.md#8r-two-more-ways-to-single-out-the-shapley-value). `[MSZ20]` §§19.5 and 19.8,
`[Win02]` §5 and `[You94]` §7 (historical: `[HMC89]`, `[Mye77]`, `[You85]`).

### 8S Voting games and power

- [x] **Who can block a decision?** In a [voting game](GameTheoryLib/Coalitional/VotingGame.lean), each coalition wins or loses. If
  all players together win, then the core consists of the ways to share one unit among the players with a veto
  (`IsVotingGame.mem_core_iff`).
- [x] **Who has power?** The index of Shapley and Shubik is the probability that a player turns a losing coalition into a winning one, if
  the players enter in a random order (`IsVotingGame.shapleyValue_eq_card_isPivot`). The index of Banzhaf uses a random
  coalition of the others.
- [x] **Dubey's theorem.** The sum of two voting games is usually not a voting game. Instead of additivity, use the union and the intersection of two games.
  With efficiency, symmetry and null players, only the index of Shapley and Shubik is left (`SatisfiesDubeyAxioms.eq_shapleyValue`).
  With other values in unanimity games, only the index of Banzhaf is left (`HasTransfer.eq_banzhafValue`).

**Example.** The [Security Council](GameTheoryLib/Examples/Coalitional/SecurityCouncil.lean) got four more members without a veto in 1965. Each
of these members had the power $1/462$ before, and $4/2145$ after it, which is less.

**Plan & Read.** [Implementation plan](plans/8.md#8s-voting-games-and-power). `[MSZ20]` §19.6 and Exercise 18.12, `[Str94]` §§1 and 3, and
`[Win02]` §6 (historical: `[DS79]`, `[Dub75]`, `[SS54]`).

### 8T Weights in majority games

- [x] **Which weights describe the players?** In a [weighted majority game](GameTheoryLib/Coalitional/WeightedMajority.lean), a coalition
  wins if its weights reach a quota. Different weights can give the same game. Let exactly one of two complementary
  coalitions win. If the game has any weights, then the nucleolus is such a vector of weights
  (`isRepresentation_of_mem_nucleolus`). Among all weights with sum one, it makes the lightest winning coalition as heavy as
  possible (`quota_le_quota_of_mem_nucleolus`).
- [x] **Homogeneous weights.** Suppose that some weights are the same for all minimal winning coalitions. Then the nucleolus
  has this property too (`isHomogeneous_of_mem_nucleolus`). It is the only such vector with sum one in which null players
  have no weight (`mem_nucleolus_of_isHomogeneous`).

**Example.** Three [parties](GameTheoryLib/Examples/Coalitional/Parliament.lean) have $4$, $4$ and $1$ seats, but the nucleolus gives
them the same weight. For six parties with $2,2,2,1,1,1$ seats, no weights are homogeneous. There the nucleolus is proportional to the
seats.

**Plan & Read.** [Implementation plan](plans/8.md#8t-weights-in-majority-games). `[MSZ20]` §21.7 (historical: `[Pel68]`).

### 8U Sharing costs and savings

- [x] **Dual games.** In the [dual game](GameTheoryLib/Coalitional/Dual.lean), a coalition is worth what the group loses without it. The
  Shapley value is the same (`shapleyValue_dual`). If the worths are costs, then the core of the dual game contains the payments
  for which no coalition can save by leaving (`mem_core_dual_iff`).
- [x] **Common facilities.** A [facility](GameTheoryLib/Coalitional/CostSharing.lean) has several parts with costs and users. With the
  Shapley value, the users of each part share its cost equally (`shapleyValue_costGame`). No coalition pays more than its own cost
  (`sum_shapleyValue_costGame_le`). Runways and roads without cycles are special cases.
- [x] **Queues.** Customers with jobs of different lengths can [change their places](GameTheoryLib/Coalitional/Sequencing.lean). The best
  order collects the positive savings of pairs (`isGreatest_saving`). The game is convex (`isConvex_sequencingGame`). Two ways to
  share the savings are in the core: the Shapley value, and equal shares for each pair (`equalGainSplit_mem_core`).

**Examples.** Eight planes share a [runway](GameTheoryLib/Examples/Coalitional/Runway.lean). Three customers wait for an
[architect](GameTheoryLib/Examples/Coalitional/Queue.lean).

**Plan & Read.** [Implementation plan](plans/8.md#8u-sharing-costs-and-savings). `[MSZ20]` §17.1.6 and Exercises 18.15, 19.17–19.19
and 19.30 (historical: `[CPT89]`).

### 8V Random orders and weights

- [x] **The Weber set.** The [Weber set](GameTheoryLib/Coalitional/WeberSet.lean) contains the averages of the marginal vectors, for all
  probabilities on the orders of the players (`mem_weberSet_iff`). It always contains the core (`core_subset_weberSet`). The two sets are
  equal if and only if the game is convex (`isConvex_iff_core_eq_weberSet`).
- [x] **Random coalitions.** The [multilinear extension](GameTheoryLib/Coalitional/MultilinearExtension.lean) is the expected worth of a random
  coalition. Its integral along the diagonal gives the Shapley value (`shapleyValue_eq_integral`), and its derivatives at one half give
  the Banzhaf value (`expectedMarginal_half`).
- [x] **Weights.** With [weighted Shapley values](GameTheoryLib/Coalitional/WeightedShapley.lean), the members of a coalition share its
  dividend in proportion to their weights. There are formulas with a potential (`weightedShapleyValue_eq_weightedPotential_sub`) and with
  an integral (`weightedShapleyValue_eq_integral`). A theorem of Kalai and Samet characterizes these values
  (`satisfiesKalaiSametAxioms_iff`).

**Example.** In the [glove game](GameTheoryLib/Examples/Coalitional/WeightedGlove.lean), a player with a larger weight can receive less.

**Plan & Read.** [Implementation plan](plans/8.md#8v-random-orders-and-weights). `[MoSa02]` §§4 and 5, and `[MSZ20]` Theorem 18.58
and Remark 18.59 (historical: `[KS87]`, `[Owe72]`, `[Web88]`).

### 8W Probabilistic values

- [x] **Definition by axioms.** A [probabilistic value](GameTheoryLib/Coalitional/ProbabilisticValue.lean) gives each player the expected
  marginal contribution to a random coalition of the others. For linear rules, there are two equivalent lists of conditions
  (`probabilisticValue_tfae`).
- [x] **Weber's theorem.** A probabilistic value shares the worth of all players if and only if it comes from a random order of the players
  (`sum_probabilisticValue_eq_iff_exists_random_order`). So the weighted Shapley values belong to the Weber set, and in a convex game to
  the core (`IsConvex.weightedShapleyValue_mem_core`).
- [x] **Semivalues.** If the names of the players do not matter, then the probabilities only depend on the size of the coalition
  (`exists_semivalue_iff`). The sums of the payoffs determine a semivalue (`semivalue_eq_of_sum_eq`). The Shapley value is the only
  semivalue that shares the worth of all players (`semivalue_eq_shapleyValue_iff`).

**Example.** With [three orders](GameTheoryLib/Examples/Coalitional/RandomOrders.lean) of the glove game, two equal players receive
different amounts. The Banzhaf value of the majority game does not come from a random order.

**Plan & Read.** [Implementation plan](plans/8.md#8w-probabilistic-values). `[MoSa02]` §§3, 4 and 6 (historical: `[DNW81]`, `[Web88]`).

### 8X Players in unions

- [x] **The Owen value.** Players in [unions](GameTheoryLib/Coalitional/OwenValue.lean) enter together. The Owen value is the expected
  marginal contribution for a random order of the unions and of their members (`owenValue_eq_sum_marginalVector`).
- [x] **Axioms.** The Owen value is the only rule with five properties (`satisfiesOwenAxioms_iff`). Two of them are about symmetry, one for
  the members of a union and one for the unions.
- [x] **Links to other values.** Each union receives its Shapley value in the game between the unions (`sum_owenValue_eq_shapleyValue`).
  In a convex game, the Owen value is in the core for all unions (`IsConvex.owenValue_mem_core`).

**Example.** A union of [two allies](GameTheoryLib/Examples/Coalitional/TwoAllies.lean) gains in the majority game, but loses if the unit
needs all three players.

**Plan & Read.** [Implementation plan](plans/8.md#8x-players-in-unions). `[Win02]` §7 (historical: `[Owe77]`).

### 8Y Players in a network

- [x] **The game for a graph.** Players can only work together if the [links](GameTheoryLib/Coalitional/MyersonValue.lean) between them
  connect them. A coalition splits into its connected groups. The Myerson value is the Shapley value of this game.
- [x] **Myerson's theorem.** The Myerson value is the only rule with two properties (`isFairAllocation_iff`). Each connected group shares
  its own worth, and a new link gives the same gain or loss to both of its players.
- [x] **More results.** If all members of each group are linked, then each group shares its worth with the Shapley value
  (`myersonValue_eq_shapleyValueOn_of_complete`). In a superadditive game, a new link never hurts its two players
  (`IsSuperadditive.myersonValue_le_sup_edge`).

**Example.** In the majority game, a player [in the middle](GameTheoryLib/Examples/Coalitional/Middleman.lean) of two others receives two
thirds.

**Plan & Read.** [Implementation plan](plans/8.md#8y-players-in-a-network). `[MoSa02]` §8 and `[Win02]` §7 (historical: `[Mye77]`).

### 8Z Votes over several options

- [x] **Nakamura's theorem.** An option is [defeated](GameTheoryLib/Coalitional/Nakamura.lean) if a winning coalition likes another option
  better. The Nakamura number is the smallest number of winning coalitions without a common member. For all preferences, some option is not
  defeated if and only if there are fewer options than this number (`forall_exists_not_defeats_iff`).
- [x] **Vetoes.** The Nakamura number is infinite if and only if some player has a veto (`IsVotingGame.nakamuraNumber_eq_top_iff`).
- [x] **Votes with a quota.** If $n$ players vote and $q$ votes are needed, then $m$ options are safe if and only if $m (n - q) < n$
  (`forall_exists_not_defeats_majorityGame_iff`).

**Example.** All voters but one have to agree. With as many options as voters, there can be a [cycle](GameTheoryLib/Examples/Coalitional/VotingCycle.lean)
in which every option is defeated by the next one. For three voters, this is Condorcet's paradox.

**Plan & Read.** [Implementation plan](plans/8.md#8z-votes-over-several-options). `[Mou94]` §1.4 (historical: `[Nak75]`).

### 8AA Votes in a space

The options are the points of a space, and each voter likes options that are closer to an ideal point. An option is stable if no option defeats it.

- [x] **Stable options.** An option is [stable](GameTheoryLib/Coalitional/SpatialVoting.lean) if and only if it is in the convex hull of the ideal
  points of each winning coalition (`isStableOption_iff`).
- [x] **Stable options are an exception.** With majorities and an odd number of voters, there is at most one stable option, and it is the ideal point of
  a voter (`IsStableOption.eq`, `IsStableOption.exists_eq`).
- [x] **How many dimensions are safe?** In dimension $d$, there is a stable option for all ideal points if and only if the Nakamura number is larger than
  $d + 1$ (`forall_exists_isStableOption_iff`). If $n$ players vote and $q$ votes are needed, then the condition is $(d + 1) (n - q) < n$
  (`forall_exists_isStableOption_majorityGame_iff`).
- [x] **McKelvey's theorem.** If no option is stable, then a [chain of votes](GameTheoryLib/Coalitional/VotingChaos.lean) leads from each option to each
  other option (`transGen_defeats`). So the person who sets the agenda has full control.

**Example.** The ideal points of three voters are the corners of a [triangle](GameTheoryLib/Examples/Coalitional/VotingPlane.lean). Then no budget is
stable. If one of five voters is in the center of the others, then only the center is stable.

**Plan & Read.** [Implementation plan](plans/8AA.md). `[Str94]` §6.

### 8AB Agendas

A group decides between several options by a sequence of votes with two sides. The plan of these votes is a tree, the agenda.

- [x] **Who can win?** An option wins for some [agenda](GameTheoryLib/Coalitional/Agenda.lean) with all options if and only if chains of defeats lead
  from it to all other options (`Agenda.exists_winner_eq_iff`). It is enough to use each option once.
- [x] **A safe winner.** An option that defeats all others wins for all agendas (`Agenda.winner_eq_of_forall`).
- [x] **Voters who look ahead.** If all voters [look ahead](GameTheoryLib/Coalitional/AgendaVoting.lean), then the result is the winner of the agenda
  (`Agenda.result_lookAhead`). This is a Nash equilibrium for the agenda and for each of its parts (`Agenda.isNashEquilibrium_lookAhead`).

**Example.** Three voters look ahead, and they [get an option](GameTheoryLib/Examples/Coalitional/LastWord.lean) although all of them like another one
better. With votes in the plane, the person who writes the agenda can choose each point.

**Plan & Read.** [Implementation plan](plans/8AB.md). `[Mou94]` §3.2.

### 8AC Stable sets

Von Neumann and Morgenstern call a set of imputations stable if no imputation of the set dominates another one, and each other imputation is dominated
by one of the set.

- [x] **Stable sets for any relation.** Without cycles, there is exactly one [stable set](GameTheoryLib/Coalitional/StableSet.lean)
  (`exists_isStableFor`, `IsStableFor.eq_of_wellFounded`). With a circle of three, there can be none (`not_isStableFor_of_cycle`).
- [x] **Voting games.** Each minimal winning coalition gives a stable set (`CoalitionalGame.isStableFor_face`). If the players have fixed prizes that
  fit all minimal winning coalitions, then there is a finite stable set (`CoalitionalGame.isStableFor_mainSimple`).
- [x] **Three players with majority.** We find [all stable sets](GameTheoryLib/Examples/Coalitional/StandardsOfBehavior.lean). Either two players share
  equally, or one player gets a fixed amount below one half and the others share the rest (`StandardsOfBehavior.isStableFor_iff`).
- [x] **One seller and two buyers.** The stable sets are exactly the [curves](GameTheoryLib/Examples/Coalitional/SellerAndTwoBuyers.lean) on which no
  buyer gets more if the seller gets more (`SellerAndTwoBuyers.isStableFor_iff_exists_curve`).

**Plan & Read.** [Implementation plan](plans/8AC.md). `[Luc92]` §§2, 4 and 6.1.

### 8AD Influence on a vote

Each player votes yes or no, and a rule gives the answer. The influence of a group is the probability that the group can still decide the answer if all others vote at random and the group votes last.

- [x] **[Influence](GameTheoryLib/Coalitional/Influence.lean).** The influence is the sum of what the group can add to the probabilities of yes and no (`Coalitional.influence_eq_add`). For one player in
  a voting game, it is the index of Banzhaf (`Coalitional.influence_singleton_eq_banzhafValue`).
- [x] **[Monotone rules](GameTheoryLib/Coalitional/Influence.lean).** For each rule, there is a monotone rule with the same probability of yes in which no group has more influence
  (`Coalitional.exists_isUpperSet_influence_le`).
- [x] **[Hart's bound](GameTheoryLib/Coalitional/InfluenceBound.lean).** Let $p$ be the probability of yes. The influences of all players have at least the sum $`2p\log_2(1/p)`$ (`Coalitional.le_sum_influence`),
  and this bound cannot be better (`Coalitional.sum_influence_superset`). For $p=1/2$, some player has at least the influence $1/n$ (`Coalitional.exists_one_div_le_influence`).

**Plan & Read.** [Implementation plan](plans/8AD.md). `[Lin94]` §4.1.

### 8AE The theorem of Kahn, Kalai and Linial

Let $n$ players vote at random, and let $p$ be the probability of yes. Hart's bound gives a player with an influence of the order $1/n$. In fact, there is always a player with an influence of the order $\log n/n$.

- [x] **[Small effects on a cube](GameTheoryLib/MathlibExtras/CubeVariance.lean).** A logarithmic Sobolev inequality for the cube (`MathlibExtras.mean_sq_mul_log_le`), and a lower bound for the sum of the squares of all effects
  if the effect of each coordinate is small (`MathlibExtras.cubeVariance_mul_log_le`).
- [x] **[One player](GameTheoryLib/Coalitional/InfluenceLogBound.lean).** Some player has at least the influence $`\frac{2}{3}p(1-p)\log n/n`$ (`Coalitional.exists_log_div_le_influence`). There is a similar bound for the sum of the squares
  (`Coalitional.sq_le_card_mul_sum_influence_sq`).
- [x] **[Small groups](GameTheoryLib/Coalitional/InfluenceLogBound.lean).** Some group of at most $k$ players can reduce the probability of no by the factor $`e^{-pk\log n/(3n)}`$ (`Coalitional.exists_le_card_reachable`).
  So a small part of the players can have almost all influence (`Coalitional.exists_le_influence`).

**Plan & Read.** [Implementation plan](plans/8AE.md). `[Lin94]` §4.1, `[FS07]`, `[Ross06]`.

### 8AF Tribes

The players belong to $m$ tribes with $b$ members each. The answer is yes if some tribe votes yes without exception. This rule shows that the order $\log n/n$ in 8AE cannot be better.

- [x] **[Exact numbers](GameTheoryLib/Coalitional/Tribes.lean).** The probability of no is $`(1-2^{-b})^m`$ (`Coalitional.card_tribes`), and each player has the influence $`2\cdot 2^{-b}(1-2^{-b})^{m-1}`$
  (`Coalitional.influence_tribes_singleton`). A group has the influence one if it contains a whole tribe and at least one member of each tribe (`Coalitional.influence_tribes_eq_one`).
- [x] **[Players without a vote](GameTheoryLib/Coalitional/Tribes.lean).** They do not change the influences of the others (`Coalitional.influence_addDummies`).
- [x] **[The best possible order](GameTheoryLib/Coalitional/Tribes.lean).** For each $n\ge 2$, there is a rule for $n$ players for which yes has a probability between $1/2$ and $3/4$, and each player has at most the influence
  $`12\log n/n`$ (`Coalitional.exists_influence_le_log_div`).

**Plan & Read.** [Implementation plan](plans/8AF.md). `[Lin94]` §4.1, Example 4.3.

### 8AG Coin-flipping games

Some players want to find a random answer. They flip coins one after the other, and all players see each coin. The members of a group can work together and choose their coins.

- [x] **[The best plan](GameTheoryLib/Coalitional/CoinFlipping.lean).** The largest probability of an answer that a group can reach is a maximum over all plans (`Coalitional.CoinGame.isGreatest_best`). For each group, either the group can
  force yes, or the players outside can force no (`Coalitional.CoinGame.best_eq_one_or`).
- [x] **[The product inequality](GameTheoryLib/Coalitional/CoinFlipping.lean).** Take groups such that each player is outside of exactly $e$ of them. Then the product of their best probabilities is at least $p^e$, where $p$ is the probability
  in the fair game (`Coalitional.CoinGame.pow_le_prod_best`).
- [x] **[The average influence](GameTheoryLib/Coalitional/CoinFlipping.lean).** On average, a group of $k$ of the $n$ players adds at least $`\frac{k}{n} p\log(1/p)`$ to the probability of an answer
  (`Coalitional.CoinGame.mul_log_le_average`).

**Plan & Read.** [Implementation plan](plans/8AG.md). `[Lin94]` §4.3.

### 8AH Committees of committees

A rule is neutral if the opposite votes give the opposite answer. In the iterated majority of three, the majority of three committees decides, and each committee uses the same rule for three smaller committees. After $d$ levels, there are $n=3^d$ voters.

- [x] **[Three committees](GameTheoryLib/Coalitional/Committees.lean).** If a group has the influences $x$, $y$ and $z$ in three committees with the same neutral rule, then its influence on their majority is $\frac{1}{2}(x+y+z-xyz)$
  (`Coalitional.influence_committees`).
- [x] **[Small groups](GameTheoryLib/Coalitional/Committees.lean).** After $d$ levels, a group of $k$ voters has at most the influence $k/2^d$ (`Coalitional.influence_iteratedMajority_le`). Some group of $2^d$ voters always decides
  (`Coalitional.exists_influence_iteratedMajority_eq_one`). Here $`2^d=n^{\log 2/\log 3}`$ (`Coalitional.card_voter_rpow`).

**Plan & Read.** [Implementation plan](plans/8AH.md). `[Lin94]` §4.2.

### 8AI Market prices in large economies

In 8O, players exchange goods, and some allocation is stable. In a competitive equilibrium, each good has a price, and each player buys the best bundle for the value of the own goods.

- [x] **[Prices are stable](GameTheoryLib/Coalitional/MarketPrices.lean).** No coalition can do better than a competitive equilibrium (`ExchangeEconomy.IsCompetitive.isStable`).
- [x] **[Debreu and Scarf](GameTheoryLib/Coalitional/MarketPrices.lean).** Take many copies of each player. An allocation is stable for each number of copies if and only if it is a competitive equilibrium for some prices
  (`ExchangeEconomy.forall_isStable_iff`). Here each player owns something of each good, and always likes more goods better.
- [x] **[Equal bundles](GameTheoryLib/Coalitional/EqualTreatment.lean).** If the players also like mixtures better, then copies of the same player get the same bundle in each stable allocation (`ExchangeEconomy.IsStable.eq_of_copies`).
- [x] **[Market prices exist](GameTheoryLib/Coalitional/EqualTreatment.lean).** Under these conditions, there is a competitive equilibrium (`ExchangeEconomy.exists_isCompetitive`).

**Example.** [Two traders](GameTheoryLib/Examples/Coalitional/EdgeworthBox.lean) can agree on a stable allocation without market prices. With enough traders of both kinds, it is not stable any more.

**Plan & Read.** [Implementation plan](plans/8AI.md). `[Kann92]` §7, `[And92]` §1.

### 8AJ Almost market prices

In 8AI, the players like mixtures of bundles, and there are many copies of each player. Now we allow any players, and preferences that are not convex. Then market prices may not exist.

- [x] **[Large sums are almost convex](GameTheoryLib/MathlibExtras/ShapleyFolkman.lean).** Take a point in the convex hull of a sum of sets. It is a sum of points from the convex hulls of the sets, and at most $d$ of these points are not in the sets themselves,
  where $d$ is the dimension of the space (`exists_sum_eq_of_mem_convexHull_sum`). This is the Shapley–Folkman theorem.
- [x] **[Almost market prices](GameTheoryLib/Coalitional/PriceGap.lean).** The *price gap* of a player measures how far the own bundle is from the best bundles for the value of the own goods. In a competitive equilibrium, all gaps are zero. Anderson's theorem says that each
  stable allocation has prices such that all gaps together are at most $4 k M$, for $k$ goods, if no player owns more than $M$ of one good (`PreferenceEconomy.IsStable.exists_sum_priceGap_le`). This does not depend on the number of players.
- [x] **[Most players have a small gap](GameTheoryLib/Coalitional/PriceGap.lean).** At most $4 k M / ε$ players have a gap of $ε$ or more (`PreferenceEconomy.IsStable.exists_card_priceGap_le`).

**Example.** [Three traders](GameTheoryLib/Examples/Coalitional/ThreeTraders.lean) can each use only one of two goods. There are no market prices. But there is a stable allocation, and with equal prices, its gaps together are at most $1/2$.

**Plan & Read.** [Implementation plan](plans/8AJ.md). `[And92]` §§2–5.

### 8AK A continuum of traders

In 8AI and 8AJ, there are finitely many players, and market prices only exist in the limit or with a small error. Now there are so many traders that one of them alone has no weight. Then there is no error.

- [x] **[Cutting measures into parts](GameTheoryLib/MathlibExtras/DivisibleMeasure.lean).** If a finite measure has no atoms, then each measurable set has a measurable subset of each smaller size (`exists_subset_measureReal_eq`). This is Sierpiński's theorem. On the real line and similar
  spaces, a finite measure has no atoms if each point has the measure zero (`noAtoms_of_standardBorelSpace`).
- [x] **[Aumann's theorem](GameTheoryLib/Coalitional/ContinuumEconomy.lean).** The traders form a finite measure space without atoms. An allocation is *stable* if no set of traders with a positive measure can do better with its own goods. This holds if and only if
  the allocation is a competitive equilibrium for some positive prices (`PreferenceEconomy.isStableOn_iff_exists_isCompetitiveOn`). The preferences do not need to be convex.
- [x] **[Weaker assumptions](GameTheoryLib/Coalitional/ContinuumEconomy.lean).** For monotone and measurable preferences, each stable allocation is a *quasi-equilibrium*: no better bundle is cheaper than the own goods (`PreferenceEconomy.IsStableOn.exists_isQuasiCompetitiveOn`).

**Example.** [Many traders](GameTheoryLib/Examples/Coalitional/ManyTraders.lean) of the two kinds from the example in 8AI: one half owns $(3, 1)$, and the other half owns $(1, 3)$. Two traders have several stable allocations. Now only one is left, up to a set of measure zero: everybody gets $(2, 2)$.

**Plan & Read.** [Implementation plan](plans/8AK.md). `[And92]` §6.

### 8AL Large games almost have a core

The core of a game can be empty. In a large game, this matters less. There are finitely many types of players, and the worth of a group only depends on the number of players of each type.

- [x] **[The weak approximate core](GameTheoryLib/Coalitional/WeakEpsilonCore.lean).** In the weak $ε$-core, each coalition gets at least its worth minus $ε$ for each member. It is not empty if and only if the stable worth of 8M is at most $n ε$ larger than the worth of all $n$ players (`CoalitionalGame.weakEpsilonCore_nonempty_iff`).
- [x] **[Payoffs for the types](GameTheoryLib/Coalitional/Technology.lean).** Let two groups together be worth at least as much as both alone, and let the worth for each player be bounded. Then there are payoffs for the types such that no group is worth more than its payoffs. All types together
  get the limit of the worth of $k$ players of each type, divided by $k$ (`Technology.exists_prices`).
- [x] **[Wooders' theorem](GameTheoryLib/Coalitional/Technology.lean).** For each $ε > 0$, the weak $ε$-core is not empty if there are enough players of each type. Players of the same type can get the same, and nobody gets less than the own worth (`Technology.exists_mem_weakEpsilonCore`).
- [x] **[Large markets](GameTheoryLib/Coalitional/LargeMarket.lean).** This applies to markets with money and any utilities that are at most as large as a linear function plus a constant. The utilities do not need to be concave, so goods may be indivisible (`LargeMarket.exists_mem_weakEpsilonCore`).

**Example.** [The odd player](GameTheoryLib/Examples/Coalitional/OddPlayer.lean): players work in pairs. For an odd number $k ≥ 3$ of players, the core is empty. The weak $ε$-core is not empty if and only if $ε ≥ 1/(2k)$.

**Plan & Read.** [Implementation plan](plans/8AL.md). `[Kann92]` §8.

### 8AM Random choices that small groups cannot rig

In 8AG, a group can change the result of a random choice. Two examples show how to make this harder.

- [x] **[An election with a baton](GameTheoryLib/Coalitional/BatonGame.lean).** Each holder passes a baton to a random player who did not have it. The last holder is elected. A group wants that one of its members wins. Its best plan is to pass the baton to players outside of the group
  (`Coalitional.BatonGame.isGreatest_chance`).
- [x] **[Small groups have a small chance](GameTheoryLib/Coalitional/BatonGame.lean).** For $t$ members and $s$ other players without the baton, the chance is at least $t/(s+t)$ and at most $`e\,t\log(s+1)/(s+1)`$ for $s ≥ 2$ (`Coalitional.BatonGame.chance_le_log`).
- [x] **[The equality game](GameTheoryLib/Coalitional/EqualityGame.lean).** Two players compare two random numbers from a set with $m^2$ elements. If one player tells the number in two parts, then a cheating player can raise the probability of equal numbers only from $1/m^2$ to $1/m$
  (`Coalitional.EqualityGame.card_second_cheats_le`, `Coalitional.EqualityGame.card_first_cheats_le`).
- [x] **[Two players cannot do better](GameTheoryLib/Coalitional/EqualityGame.lean).** If two players flip coins and an answer has the probability $p$, then one of them can raise it to at least $\sqrt{p}$ (`Coalitional.CoinGame.exists_sqrt_le_best`). This is sharp (`Coalitional.CoinGame.exists_best_eq`).

**Plan & Read.** [Implementation plan](plans/8AM.md). `[Lin94]` §§4.3 and 4.4.

### 8AN Elections that no small group can rig

By 8AG, in each coin-flipping game some groups of $k$ of the $n$ players have an influence of at least the order $k/n$. Is there a game in which no group of this size has more? In the baton game of 8AM, our bound has an additional factor $\log n$.

- [x] **[Good elections](GameTheoryLib/Coalitional/HardToRig.lean).** Let $δ < 1/3$. For each number $n$ of players, there is an election such that each group of $k ≤ δ n$ players wins with a probability of at most $C k/n$. The constant $C$ only depends on $δ$ (`Coalitional.ElectionTree.exists_win_le`).
- [x] **[Fair coins](GameTheoryLib/Coalitional/HardToRig.lean).** So there is a coin-flipping game in which both answers have the probability $1/2$, and each such group can add at most $C k/n$ to the probability of an answer (`Coalitional.CoinGame.exists_best_le`).
  For groups with at most a tenth of the players, $C=2$ is enough (`Coalitional.CoinGame.exists_best_le_two`).

The proof takes a random tree. It shows that good trees exist, but it does not give one.

**Plan & Read.** [Implementation plan](plans/8AN.md). `[Lin94]` §4.3.

### 8AO Large markets with smooth utilities

In 8AL, each member of a coalition has a small cost $ε$. Now the cost $ε$ is for the whole coalition, for any number of members. This is the $ε$-core of 8M. In a large market, it is not empty if the utilities are smooth.

- [x] **[Average market prices](GameTheoryLib/Coalitional/StrongEpsilonCore.lean).** The utilities do not need to be concave. Players of the same type may take different bundles, but each bundle is a best one for the prices, and the market clears on average (`LargeMarket.IsAverageEquilibrium`).
  If all players of a type take the same bundle, then the payoffs for the prices are in the core (`LargeMarket.IsAverageEquilibrium.mem_core`).
- [x] **[Only little is missing](GameTheoryLib/Coalitional/StrongEpsilonCore.lean).** Let the utilities be differentiable along the rays through these bundles. Then for each $ε > 0$ and all large $k$, the market with $k$ players of each type has an element of the $ε$-core. Nobody gets less than the own worth
  (`LargeMarket.IsAverageEquilibrium.exists_mem_epsilonCore`).
- [x] **[The theorem of Shapley and Shubik](GameTheoryLib/Coalitional/StrongEpsilonCore.lean).** If all players have the same utility, then a concave cover of the utility gives such prices (`LargeMarket.exists_mem_epsilonCore_of_concaveOn`). The prices are a [supergradient](GameTheoryLib/MathlibExtras/Supergradient.lean) of the cover.

**Example.** [The odd player](GameTheoryLib/Examples/Coalitional/OddPlayer.lean) is important if the utility has kinks: for each odd number of three or more players, the $ε$-core is empty for $ε < 1/3$.

**Plan & Read.** [Implementation plan](plans/8AO.md). `[Kann92]` §8 and the end of §7.

### 8AP The core and the wages in a direct market

In a [market](GameTheoryLib/Coalitional/Market.lean) with money, prices for the goods give each player a payoff. We compare these competitive payoffs with the core.

- [x] **[Prices are stable](GameTheoryLib/Coalitional/DirectMarket.lean).** In every market, the competitive payoffs are in the core (`Market.competitivePayoffs_subset_core`).
- [x] **[The direct market](GameTheoryLib/Coalitional/DirectMarket.lean).** The goods are the working hours of the players, and each coalition makes its worth in one hour of common work. The production function is continuous and concave. If a game is totally balanced, then it is the game of its direct market
  (`CoalitionalGame.IsTotallyBalanced.game_directMarket`).
- [x] **[The core gives the wages](GameTheoryLib/Coalitional/DirectMarket.lean).** If the core of a game is not empty, then it is exactly the set of competitive payoffs of the direct market (`CoalitionalGame.competitivePayoffs_directMarket`). This is a theorem of Shapley and Shubik.

**Example.** In a [market with one good and two players](GameTheoryLib/Examples/Coalitional/OnePrice.lean), the first player gets between $4$ and $6$ in the core. But only one price clears the market, and it gives $5$. So other markets can have fewer competitive payoffs.

**Plan & Read.** [Implementation plan](plans/8AP.md). `[Kann92]` §7 and `[MSZ20]` §18.4.

### 8AQ Many copies of the players in a market with money

This is the theorem of Debreu and Scarf from 8AI for markets with money. The players of a [market](GameTheoryLib/Coalitional/MarketCopies.lean) get copies with the same goods and the same production function.

- [x] **[Prices exist](GameTheoryLib/Coalitional/MarketCopies.lean).** If somebody owns each good, then the market has a competitive payoff (`Market.competitivePayoffs_nonempty`).
- [x] **[Copies get the same](GameTheoryLib/Coalitional/MarketCopies.lean).** In the core, all copies of a player get the same payoff (`Market.eq_of_copies`).
- [x] **[Only prices survive](GameTheoryLib/Coalitional/MarketCopies.lean).** Payoffs are in the core for every number of copies if and only if they are competitive (`Market.forall_mem_core_replicate_iff`). The proof separates zero from a convex set of [trades with their gains](GameTheoryLib/MathlibExtras/Supergradient.lean).

**Example.** In the [market of 8AP](GameTheoryLib/Examples/Coalitional/OnePrice.lean) with one good, the first player gets between $4$ and $6$ in the core. With more and more copies, only $5$ is left.

**Plan & Read.** [Implementation plan](plans/8AQ.md). `[Kann92]` §7.

### 8AR The bargaining set with three players

A game is 0-monotonic if no coalition loses when a player joins it and gets the own worth. For three players, this makes the bargaining set of the coalition of all players easy to compute.

- [x] **[With a core](GameTheoryLib/Coalitional/ThreePlayers.lean).** If the core is not empty, then the bargaining set is the core (`bargainingSet_top_eq_core`).
- [x] **[Without a core](GameTheoryLib/Coalitional/ThreePlayers.lean).** If the core is empty, then the bargaining set has only one element (`bargainingSet_top_eq_singleton`). There, all coalitions with two players could gain the same amount. This is also the nucleolus (`nucleolus_eq_singleton`).

**Example.** In a [game with unequal pairs](GameTheoryLib/Examples/Coalitional/UnequalPairs.lean), the core is empty and the players get $2/3$, $5/3$ and $8/3$. A second game there is not 0-monotonic. It has an empty core and infinitely many elements in the bargaining set.

**Plan & Read.** [Implementation plan](plans/8AR.md). `[MSZ20]` §20.3.

### 8AS The kernel and the prekernel

The *surplus* of a player against another one is the most that the player can hope to gain in a coalition without the other one. In the prekernel, two players always have the same surplus against each other. In the kernel, the surplus of a player may also be smaller than the surplus of the other one, if the other one already gets only the own worth.

- [x] **[Between two other solutions](GameTheoryLib/Coalitional/Kernel.lean).** For every coalition structure, the kernel contains the nucleolus (`nucleolusOn_subset_kernel`) and is contained in the bargaining set (`kernel_subset_bargainingSet`). So it is not empty if there are imputations (`kernel_nonempty`).
- [x] **[Equations are enough](GameTheoryLib/Coalitional/Kernel.lean).** In the core, the kernel is the prekernel (`mem_kernel_iff_of_mem_coreFor`). For the coalition of all players, this is also true everywhere if the game is 0-monotonic (`IsZeroMonotonic.kernel_top_eq`).
- [x] **[The middle of the core](GameTheoryLib/Coalitional/Kernel.lean).** A point of the core is in the prekernel if and only if it is in the middle of each segment in the core along which one player pays another one (`mem_prekernel_top_iff_forall_segment`).
- [x] **[Useful players](GameTheoryLib/Coalitional/Kernel.lean).** A player who is more useful than another one does not get less (`le_of_mem_kernel`). For the coalition of all players, nobody gets more than the most that they add to a coalition (`exists_le_worth_insert_sub`).
- [x] **[Peleg's theorem](GameTheoryLib/Coalitional/PrekernelConsistency.lean).** The prekernel is the only solution with six properties (`satisfiesPrekernelAxioms_iff`). The main ones are about the reduced games of two players, which keep the surpluses (`surplus_reducedAlong`).

**Example.** In the game [Me and my aunt](GameTheoryLib/Examples/Coalitional/MyAunt.lean), one strong player needs only one partner, and the four others need each other. The kernel and the nucleolus give the strong player three times as much as each other player. If the strong player forms a coalition with one partner, then the kernel tells them to share equally. A second game there has a player who adds nothing, but gets everything in the kernel for some coalition structure.

**Plan & Read.** [Implementation plan](plans/8AS.md). `[Masc92]` §§4 and 6.

### 8AT Teams along a line or in a hierarchy

If all coalitions can form, then each way to split the players can be unstable. Often only some coalitions make sense. In a hierarchy, a *team* has a boss, and with each member also all players between this member and the boss. In a line, the teams are the *consecutive* coalitions (`exists_isTeam_iff`).

- [x] **[Stable teams](GameTheoryLib/Coalitional/Teams.lean).** Let the players above each player form a chain. Then the players can split into teams such that no other team can give more to all of its members (`NTUGame.exists_teams`). This is also true without transferable utility. The same payoffs work for each part of the players that contains all players below its members.
- [x] **[Transferable utility](GameTheoryLib/Coalitional/Teams.lean).** If only teams create worth, then some coalition structure has a nonempty core (`CoalitionalGame.exists_coreFor_nonempty`). For a line, this is a theorem of Greenberg and Weber (`CoalitionalGame.exists_coreFor_nonempty_of_consecutive`).

**Example.** Two of [three towns](GameTheoryLib/Examples/Coalitional/ThreeTowns.lean) can earn $1$ with trade. If all pairs can trade, then no coalition structure is stable. If the towns lie along a river and the town in the middle can stop the ships, then there is a stable structure, and the town in the middle gets everything.

**Plan & Read.** [Implementation plan](plans/8AT.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Gre94]` §6.

### 8AU Partners who share equally, and moves of single players

- [x] **[One ranking for all](GameTheoryLib/Coalitional/FixedPayoffs.lean).** Let each coalition have fixed payoffs, and let all players use the same ranking of the coalitions. Then there is a partition such that no coalition is better for all of its members (`IsCommonRanking.exists_isStablePartition`). Without ties, it is unique (`IsStablePartition.eq`).
- [x] **[Equal shares](GameTheoryLib/Coalitional/FixedPayoffs.lean).** If partners share their output equally, and able partners produce more, then there is a stable partition in which partners have similar abilities (`CoalitionalGame.exists_isStablePartition_equalShares`). This is a theorem of Farrell and Scotchmer.
- [x] **[One player moves](GameTheoryLib/Coalitional/SingleMoves.lean).** If a player can only leave with the consent of the old partners, who may get a compensation, then a stable structure always exists (`CoalitionalGame.exists_isContractuallyStable`). This is a theorem of Drèze and Greenberg.

**Example.** Three players form [pairs that never last](GameTheoryLib/Examples/Coalitional/RestlessPartners.lean). With fixed payoffs, no partition is stable, although two players always agree about the coalitions to which both belong. This contradicts a claim of the source as it is printed, see the [errata](plans/HGT-errata.md#players-who-agree-about-coalitions). With shared payoffs, a single player can always move, but not if the old partner must agree.

**Plan & Read.** [Implementation plan](plans/8AU.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Gre94]` §§5 and 6.

### 8AV Public goods, personal prices and voluntary gifts

All players use the same amount of a public good. Who should pay for it?

- [x] **[Personal prices are stable](GameTheoryLib/Coalitional/PublicGoods.lean).** In a Lindahl equilibrium, each player has an own price for the public good, and all players want the same amount. Then no coalition can do better with its own goods (`PublicEconomy.IsLindahl.isStable`). This is a theorem of Foley.
- [x] **[Personal prices exist](GameTheoryLib/Coalitional/LindahlPrices.lean).** Let utility be money plus a concave benefit. Then an amount has personal prices if and only if it is best for all players together (`PublicEconomy.exists_isLindahl_iff`).
- [x] **[Gifts are too small](GameTheoryLib/NormalForm/VoluntaryGifts.lean).** If each player gives what it likes, then the total is not larger than any efficient amount (`total_gift_le_of_isNashEquilibrium`).

**Example.** The `n` houses in a [dark street](GameTheoryLib/Examples/Coalitional/StreetLamps.lean) should spend `n ^ 2` on lamps. Personal prices reach this amount. With gifts, the total is always `1`.

**Plan & Read.** [Implementation plan](plans/8AV.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Kur94]` §2.

### 8AW Bargaining with a cautious player

Is it good to bargain with somebody who avoids risk? One player becomes more cautious, and nothing else changes.

- [x] **[The Nash solution](GameTheoryLib/Coalitional/Bargaining/RiskAversion.lean).** The cautious player gets an outcome that is not better for the old utility (`IsMoreCautious.exists_nashSolution_le`). So a single opponent does not lose (`IsMoreCautious.nashSolution_le_of_two`).
- [x] **[The Kalai–Smorodinsky solution](GameTheoryLib/Coalitional/Bargaining/RiskAversion.lean).** Here no other player loses, also with more than two players (`IsMoreCautious.kalaiSmorodinsky_le`).

**Example.** Two [partners](GameTheoryLib/Examples/Coalitional/CautiousPartner.lean) bargain with a seller. If the first partner becomes cautious, then the second partner also loses at the Nash solution.

**Plan & Read.** [Implementation plan](plans/8AW.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Thoms94]` §5.3.

### 8AX Bargaining when new players arrive

Some players divide a gain. Then new players arrive who also have a claim. The alternatives of the first players stay the same, so none of them should gain.

- [x] **[Nobody gains](GameTheoryLib/Coalitional/Bargaining/NewPlayers.lean).** This is true at the Kalai–Smorodinsky solution (`kalaiSmorodinsky_le_among`) and at the proportional solutions (`proportional_le_among`).
- [x] **[Two characterizations](GameTheoryLib/Coalitional/Bargaining/NewPlayers.lean).** For two players, the Kalai–Smorodinsky solution is the only one with this and three simpler properties (`eq_kalaiSmorodinsky_of_le_among`). With independence of irrelevant alternatives, we get the egalitarian solution (`SatisfiesEgalitarianAxioms.proportional_le`).
- [x] **[Guarantees for one player](GameTheoryLib/Coalitional/Bargaining/Guarantees.lean).** When `n` players arrive, each first player keeps at least the share `1 / (n + 1)` of the gain at the Kalai–Smorodinsky solution (`isLeast_gain_kalaiSmorodinsky`). No other solution is better (`exists_gain_le_one_div`).
- [x] **[Guarantees for the group](GameTheoryLib/Coalitional/Bargaining/Guarantees.lean).** For the sum of these shares over all `m` first players, the Nash solution is the best, with `m ^ 2 / (m + n)` (`sq_div_le_sum_gain_nashSolution`, `exists_sum_gain_eq`). The source has a [different number](plans/HGT-errata.md#guarantees-for-a-group).

**Example.** Two [gardens](GameTheoryLib/Examples/Coalitional/ThreeGardens.lean) share a water pipe. When a third garden is added at the other side of the second one, the first garden gains at the Nash solution.

**Plan & Read.** [Implementation plan](plans/8AX.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Thoms94]` §§6.2, 6.3 and 6.5.

### 8AY Votes on amendments

Two options meet in a vote, the winner meets the next option, and so on. This is how many parliaments vote on a bill and its amendments. The voters look ahead. In 8AB, the agenda could have any form. Here only the order of the options is free.

- [x] **[The Banks set](GameTheoryLib/Coalitional/Amendments.lean).** An option wins for some order of all options if and only if it is in the Banks set (`Agenda.exists_winner_amendments_iff`). The set is not empty (`nonempty_banksSet`).
- [x] **[Good properties](GameTheoryLib/Coalitional/Amendments.lean).** No winner is worse for all voters than another option (`CoalitionalGame.not_forall_lt_of_mem_banksSet`). An option that is covered by another one never wins (`notMem_banksSet_of_covers`). An option that defeats all others always wins (`banksSet_eq_singleton`).

**Example.** In the example of 8AB, a bad option can win for some agenda. With votes on [amendments](GameTheoryLib/Examples/Coalitional/RejectedAmendment.lean), it never wins, and each other option can win.

**Plan & Read.** [Implementation plan](plans/8AY.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Ban02]` §3.

### 8AZ The egalitarian value

In many games, the members of a coalition cannot pay each other. Then a coalition has a set of payoffs, and not one worth. What is a fair share in such a game? In the egalitarian solution, each coalition gives the same gain to all of its members, on top of what they get from smaller coalitions. With weights, the gains are proportional to the weights.

- [x] **[One solution](GameTheoryLib/Coalitional/Egalitarian.lean).** There is exactly one egalitarian solution (`NTUGame.isEgalitarianSolution_iff`). It comes from a potential, which is also unique (`NTUGame.IsPotential.eq_potential`).
- [x] **[Two old solutions](GameTheoryLib/Coalitional/Egalitarian.lean).** With transferable utility, the value is the weighted Shapley value (`NTUGame.egalitarianValue_toNTUGame`). If only all players together can gain something, then it is the proportional solution of the bargaining problem (`NTUGame.egalitarianValue_of_bargaining`).
- [x] **[Good properties](GameTheoryLib/Coalitional/Egalitarian.lean).** If a coalition can reach more, then its members do not lose (`NTUGame.egalitarianValue_mono`). If new members do no harm to a coalition, then nobody gets less than alone (`NTUGame.le_egalitarianValue`).

**Example.** Two players can only pay each other with a large loss. A [banker](GameTheoryLib/Examples/Coalitional/Banker.lean) moves their money without a loss and gets one fifth of it.

**Plan & Read.** [Implementation plan](plans/8AZ.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[McL02]` §§6 and 7.1.

### 8BA The disagreement point in bargaining

What do the players get if the payoffs without an agreement change? And what if they are not sure about these payoffs?

- [x] **[A better fallback position](GameTheoryLib/Coalitional/Bargaining/DisagreementPoint.lean).** A player with a better fallback position does not lose at the Nash solution (`nashSolution_le_moveDisagreement`), at the Kalai–Smorodinsky solution (`kalaiSmorodinsky_le_moveDisagreement`) and at the proportional solutions. At the proportional solutions, also no other player gains (`proportional_moveDisagreement`).
- [x] **[An uncertain disagreement point](GameTheoryLib/Coalitional/Bargaining/DisagreementPoint.lean).** At a proportional solution, it is better for everybody to agree now than to wait (`le_proportional_mix`).
- [x] **[A move towards the agreement](GameTheoryLib/Coalitional/Bargaining/DisagreementPoint.lean).** Then the agreement does not change (`nashSolution_moveDisagreement_eq`, `proportional_moveDisagreement_eq`).
- [x] **[Risk sensitivity](GameTheoryLib/Coalitional/Bargaining/RiskSensitivity.lean).** Suppose that a player who becomes more cautious never gains. For two players and efficient agreements, the solution then does not depend on the units of the utilities (`IsRiskSensitive.rescale`). For more players, this is true if also no other player loses (`IsStronglyRiskSensitive.rescale`).

**Example.** Three [radio links in a row](GameTheoryLib/Examples/Coalitional/ThreeLinks.lean) share a channel. The first link finds another channel. At the Nash solution, this also helps the last link. If the first link is unsure about the other channel, then it prefers to wait.

**Plan & Read.** [Implementation plan](plans/8BA.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Thoms94]` §5.

### 8BB Votes whose order does not matter

The person who writes the agenda often has much power. When is this not the case? The voters look ahead.

- [x] **[Votes on amendments](GameTheoryLib/Coalitional/IssueByIssue.lean).** The status quo comes last. If an option defeats all options that the status quo does not defeat, then it wins for each order of the others (`Agenda.winner_amendments_concat`).
- [x] **[Votes issue by issue](GameTheoryLib/Coalitional/IssueByIssue.lean).** If no single change can win, then nothing changes, for each order of the issues (`Agenda.winner_issueByIssue`). By Kramer's theorem, the medians of the peaks on all issues are such an outcome (`winner_issueByIssue_of_isMedian`, `exists_forall_winner_issueByIssue`).
- [x] **[Projects with shared costs](GameTheoryLib/Coalitional/IssueByIssue.lean).** Votes on amendments give the cheapest projects that are just enough for a majority (`Projects.winner_amendments`). Votes project by project reject everything (`Projects.winner_issueByIssue`).

**Example.** For [three roads](GameTheoryLib/Examples/Coalitional/RoadsAndParks.lean), votes on amendments build two roads, although all members together lose. For two parks, votes on one park after the other do not change the medians, but a majority prefers another package.

**Plan & Read.** [Implementation plan](plans/8BB.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Ban02]` §§3–4.

### 8BC The Shapley value with many small players

For many players, the Shapley value is hard to compute. But if all players are small, then there is a simple formula. Each player brings a part of some resources, and the worth of a coalition is a smooth function of its resources.

- [x] **[Each player](GameTheoryLib/Coalitional/SmallPlayers.lean).** The Shapley value is close to the diagonal formula (`exists_forall_abs_shapleyValue_sub_le`). This is the mean derivative of the function in the direction of the player's resources, at the points with equal shares of all resources. The distance does not depend on the number of players.
- [x] **[Each coalition](GameTheoryLib/Coalitional/SmallPlayers.lean).** The same is true for the sum of the values of all members (`exists_forall_abs_sum_shapleyValue_sub_le`). The diagonal formula divides the whole worth (`diagonalValue_one`).
- [x] **[One resource](GameTheoryLib/Coalitional/SmallPlayers.lean).** Then each player gets about the same share of the worth as of the resource (`exists_forall_abs_shapleyValue_sub_mul_le`).

**Example.** [Many transmitters](GameTheoryLib/Examples/Coalitional/ManyTransmitters.lean) send to one receiver. Each of them is responsible for a part of the rate in proportion to its power. In a firm with the output `x ^ 2 * y`, two thirds of the output go to labor and one third goes to land.

**Plan & Read.** [Implementation plan](plans/8BC.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Ney02]` §2.

### 8BD Products of bargaining games

The payoff of each player can be a product, such as hours times wage. The players can bargain about the two factors one after the other, or about both at the same time.

- [x] **[The dual game](GameTheoryLib/Coalitional/Bargaining/Multiplication.lean).** It contains the prices such that no agreement costs more than one unit. A game times its dual game is always the game in which the players share one unit (`shareOne_eq_image2_dual`).
- [x] **[The theorem of Binmore](GameTheoryLib/Coalitional/Bargaining/Multiplication.lean).** The Nash solution is the only efficient and symmetric solution for which the order of the bargaining does not matter (`isSeparable_iff_eq_nashSolution`). The source has two players, and we prove it for any number.
- [x] **[Unequal weights](GameTheoryLib/Coalitional/Bargaining/Multiplication.lean).** Without symmetry, the weighted Nash solutions are the only ones, if everybody gains (`isSeparable_iff_exists_weights`).

**Example.** Two links bargain about [time and rate](GameTheoryLib/Examples/Coalitional/TimeAndRate.lean). With the Nash solution, the order does not matter. With the solution of Kalai and Smorodinsky, it can matter.

**Plan & Read.** [Implementation plan](plans/8BD.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Thoms94]` §4.4.

### 8BE Bargaining, tossing a coin, and measuring utility

Players who cannot agree can toss a coin: one of them is chosen and takes the best possible payoff. Bargaining should not be worse than this for anybody.

- [x] **[The theorem of Moulin](GameTheoryLib/Coalitional/Bargaining/RandomDictator.lean).** The Nash solution is the only solution with this property that is independent of irrelevant alternatives (`beatsRandomDictator_iff_nashSolution`). Symmetry, efficiency and the choice of units do not have to be assumed.
- [x] **[Unequal chances](GameTheoryLib/Coalitional/Bargaining/RandomDictator.lean).** If the lots have unequal probabilities, then the Nash solution with these weights is the only one (`beatsRandomDictator_iff`).
- [x] **[The theorem of Shapley](GameTheoryLib/Coalitional/Bargaining/OrdinalInvariance.lean).** For two players, no solution gives both a gain and only depends on how each player orders the outcomes (`IsOrdinallyInvariant.exists_le_disagreement`). So the players must be able to measure utility.

**Example.** [Two heirs](GameTheoryLib/Examples/Coalitional/TwoHeirs.lean) share a painting. If they want equal gains, then one of them would prefer to toss a coin. With the Nash solution, both get exactly what the coin gives them on average.

**Plan & Read.** [Implementation plan](plans/8BE.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Thoms94]` §§4.1 and 4.2.

### 8BF Bargaining with an uncertain disagreement point

The players do not know yet what happens without an agreement. They can agree now, with the expected disagreement point, or wait.

- [x] **[Directional solutions](GameTheoryLib/Coalitional/Bargaining/Directional.lean).** They go from the disagreement point in a fixed direction until they reach the boundary. Then nobody wants to wait (`isDisagreementConcave_directional`).
- [x] **[The theorem of Chun and Thomson](GameTheoryLib/Coalitional/Bargaining/Directional.lean).** There are no other solutions with this property (`isDisagreementConcave_iff_exists_directional`). We do not assume that the solution is continuous. But we assume that a player who gives up payoffs makes a gain possible for everybody.

**Example.** One of [two partners waits for a job offer](GameTheoryLib/Examples/Coalitional/JobOffer.lean). With equal gains, nobody wants to wait. With the Nash solution, this partner gets `1` today and `9 / 8` on average tomorrow.

**Plan & Read.** [Implementation plan](plans/8BF.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Thoms94]` §5.2.

### 8BG Three players can bargain with rankings only

In phase 8BE, two players must be able to measure utility. With three players, this is not necessary.

- [x] **[The ordinal solution](GameTheoryLib/Coalitional/Bargaining/OrdinalSolution.lean).** A construction with the boundary improves the disagreement point step by step (`IsProblem.strictMono_iterate`). The limit is efficient, and every player gains (`IsProblem.ordinalSolution_mem_boundary`, `IsProblem.lt_ordinalSolution`).
- [x] **[Only rankings matter](GameTheoryLib/Coalitional/Bargaining/OrdinalSolution.lean).** Increasing continuous functions can change the utilities, and the solution changes in the same way (`IsProblem.ordinalSolution_image`). The solution also treats all players in the same way (`IsProblem.ordinalSolution_comp`).

**Example.** Three players share [one cake](GameTheoryLib/Examples/Coalitional/OneCake.lean). Everybody gets a third, whatever the utility functions are.

**Plan & Read.** [Implementation plan](plans/8BG.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Thoms94]` §4.2.

### 8BH All first players lose the same percentage

In phase 8AX, we ask how much one player can lose when new players arrive. Here, we compare the losses of two first players.

- [x] **[Equal losses](GameTheoryLib/Coalitional/Bargaining/RelativeGuarantees.lean).** At the Kalai–Smorodinsky solution and at the egalitarian solution, all first players lose the same percentage (`hasRelativeGuarantee_kalaiSmorodinsky`, `hasRelativeGuarantee_egalitarian`). No solution can have a better relative guarantee (`HasRelativeGuarantee.le_one`).
- [x] **[Only two solutions](GameTheoryLib/Coalitional/Bargaining/RelativeGuarantees.lean).** If the units do not matter, then only the Kalai–Smorodinsky solution has equal losses (`eq_kalaiSmorodinsky_iff`). If irrelevant alternatives do not matter, then it is only the egalitarian solution (`eq_egalitarian_iff`). This holds for any number of players.

**Example.** A new player [shares the machine](GameTheoryLib/Examples/Coalitional/SharedMachine.lean) of one player. At the Nash solution, only this player loses. At the Kalai–Smorodinsky solution, another player also loses half, and this helps nobody.

**Plan & Read.** [Implementation plan](plans/8BH.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Thoms94]` §6.5.

### 8BI Fair shares with fixed rates of exchange

The members of a coalition can exchange payoffs, but not one for one. Each coalition has its own fixed rates. Maschler and Owen extend the Shapley value to these *hyperplane games*.

- [x] **[The consistent value](GameTheoryLib/Coalitional/ConsistentValue.lean).** The players arrive in a random order, and everybody takes as much as possible (`HyperplaneGame.consistentValue`). Efficiency and balanced contributions determine this value (`HyperplaneGame.eq_consistentValue_iff`). If all rates are one, then it is the Shapley value (`HyperplaneGame.consistentValue_toHyperplane`).
- [x] **[Consistent on average](GameTheoryLib/Coalitional/AverageConsistency.lean).** In the reduced games of Hart and Mas-Colell, the value can change. But the average over all reduced games of one size does not change (`HyperplaneGame.sum_consistentValue_reduced`). No other efficient, symmetric and covariant rule has this property (`HyperplaneGame.satisfiesAverageAxioms_iff`).

**Example.** Two players use [different coins](GameTheoryLib/Examples/Coalitional/CoinExchange.lean). With the notion of symmetry that is printed in the chapter, no rule is left. So we use a stronger notion, see the [errata](plans/HGT-errata.md#players-who-can-replace-each-other).

**Plan & Read.** [Implementation plan](plans/8BI.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[McL02]` §8.3.

### 8BJ The Shapley value without transferable utility

Players who cannot pay each other need another way to compare their payoffs. Shapley uses weights. With the right weights, the players can reach the shares that would be fair if they could pay each other.

- [x] **[Shapley payoffs](GameTheoryLib/Coalitional/ShapleyNTU.lean).** With transferable utility, the only Shapley payoff is the Shapley value (`NTUGame.isShapleyPayoff_toNTUGame_iff`). In a bargaining problem, it is the Nash solution (`BargainingGame.isShapleyPayoff_toNTUGame_iff`).
- [x] **[The theorem of Aumann](GameTheoryLib/Coalitional/ShapleyNTUAxioms.lean).** The axioms of Shapley and of Nash together describe this solution (`NTUGame.SatisfiesAumannAxioms.mem_iff`). Without the independence of irrelevant alternatives, all solutions are Shapley payoffs (`NTUGame.SatisfiesBasicAxioms.isShapleyPayoff`).

**Example.** The [banker](GameTheoryLib/Examples/Coalitional/Banker.lean) from phase 8AZ gets nothing now, although the other two players need the banker.

**Plan & Read.** [Implementation plan](plans/8BJ.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[McL02]` §3.

### 8BK One tax for a public good

The members of a group pay the same tax rate, and the taxes buy a public good for the group. A larger group gets more for the same rate, but its members can disagree about the rate. When should two groups merge?

- [x] **[Several coalitions side by side](GameTheoryLib/Coalitional/NTUStructures.lean).** We define efficient and stable payoffs for games without transfers. In a balanced game, the stable payoffs are the core (`NTUGame.IsBalanced.isStable_iff`).
- [x] **[The tax game](GameTheoryLib/Coalitional/TaxGame.lean).** Two groups can merge if each pair of players, one from each group, can agree on a rate. This holds for all groups if and only if the game is superadditive (`TaxEconomy.isSuperadditive_game_iff`). It holds for all ways to split the set of all players if and only if the game is balanced (`TaxEconomy.isBalanced_game_iff`), and if and only if all players together can reach all efficient payoffs (`TaxEconomy.isUniversallyEfficient_grand_iff`). Then the core is not empty (`TaxEconomy.CanMerge.core_nonempty`).

**Example.** Two neighbours pay for a [park](GameTheoryLib/Examples/Coalitional/SharedPark.lean). The core is empty if one of them does not care enough about the park.

**Plan & Read.** [Implementation plan](plans/8BK.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Kur94]` §2.3.

### 8BL Coalitions that see each other

Put the worth of each coalition above a corner of a cube, and take all averages of these points. Two coalitions see each other if the line between their points is on the upper boundary.

- [x] **[Covers](GameTheoryLib/Coalitional/CoverDomination.lean).** The superadditive cover and the totally balanced cover have the same domination as the game. If all players together are worth the same, then the imputations are also the same (`domination_superadditiveCover`, `domination_totallyBalancedCover`).
- [x] **[One picture for several classes](GameTheoryLib/Coalitional/Seeing.lean).** The core is not empty if and only if all players together see the empty coalition (`core_nonempty_iff_sees`). A game is totally balanced if and only if each coalition sees the empty coalition (`isTotallyBalanced_iff_sees`), and convex if and only if each coalition sees all its parts (`isConvex_iff_sees`).
- [x] **[Exact games](GameTheoryLib/Coalitional/Seeing.lean).** In an exact game, each coalition can get exactly its worth in the core. Then each coalition sees the empty coalition and all players. The converse in the source is false. We prove a correct converse with triangles (`isExact_iff`).

**Example.** [Six partners](GameTheoryLib/Examples/Coalitional/SixPartners.lean) have a game that is not exact, although each coalition sees the empty coalition and all players.

**Plan & Read.** [Implementation plan](plans/8BL.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Web94]` §§8–9.

### 8BM Committees and ministries that each decide one issue

With several issues, a majority can often improve on each outcome. Here each issue belongs to one committee or to one minister, and this makes outcomes stable.

- [x] **[Committees](GameTheoryLib/Coalitional/IssueCommittees.lean).** Each committee decides its issue by majority and takes the other decisions as given. With continuous and strictly convex preferences, an equilibrium exists (`exists_isCommitteeEquilibrium`). The proof uses Brouwer's theorem for the medians of the best numbers.
- [x] **[Ministries](GameTheoryLib/Coalitional/Ministries.lean).** Three parties form a government, and a party with a ministry chooses its own ideal for the issue. Some allocation of the ministries is stable, for any number of issues (`exists_isStableAllocation`). A party with more than half of the seats gets its ideal (`isStableAllocation_iff_of_lt`). If each party has less than half of the seats, then the party in the middle gets the ministry, for each issue (`isStableAllocation_iff_median`).

**Example.** [Three parties with two ministries](GameTheoryLib/Examples/Coalitional/ThreeMinistries.lean) form a government of two parties. In the same file, two committees of five voters choose an outcome although a majority of all voters prefers another one.

**Plan & Read.** [Implementation plan](plans/8BM.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Ban02]` §4, Propositions 8 and 9.

### 8BN Bargaining in a parliament with a random proposer

In each period, chance selects a member who makes a proposal. If a winning coalition accepts, then the proposal is the result. Otherwise, the next period starts.

- [x] **[Equilibria exist](GameTheoryLib/Coalitional/RandomProposer.lean).** With strictly concave utilities on a compact convex set, there is a stationary equilibrium in which the first proposal is accepted (`exists_isNoDelayEquilibrium`). This is true for each voting rule and in each dimension.
- [x] **[Patient members](GameTheoryLib/Coalitional/PatientProposers.lean).** If all members are patient, each outcome of the core gives an equilibrium (`isNoDelayEquilibrium_dirac`). There are no others if a member who can propose has a veto (`isNoDelayEquilibrium_iff_of_hasVeto`). This is also true if the outcomes are an interval, all members can propose, and any two winning coalitions have a common member (`isNoDelayEquilibrium_iff_of_interval`).

**Example.** In the source, some members may never propose. Then the second part is false. [Three members](GameTheoryLib/Examples/Coalitional/SilentMember.lean), one of whom never proposes, have an equilibrium outside the core.

**Plan & Read.** [Implementation plan](plans/8BN.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Ban02]` §4, Proposition 10.

### 8BO An income tax and the fear of ruin

A majority can tax the minority, but the minority can refuse to work. In the model of Aumann and Kurz, each agent then pays the fear of ruin at the net income, minus a credit for all. We study this tax, and do not derive it from the game.

- [x] **[Fear of ruin](GameTheoryLib/Coalitional/IncomeTax.lean).** It is the utility divided by the marginal utility. It tells how much risk of losing everything an agent accepts for a small gain (`tendsto_boldness`).
- [x] **[The tax](GameTheoryLib/Coalitional/IncomeTax.lean).** There is exactly one income tax whose proceeds are shared completely (`exists_isIncomeTax`, `IsIncomeTax.unique`). The credit is at least the mean income (`IsIncomeTax.integral_le`).
- [x] **[Who pays](GameTheoryLib/Coalitional/IncomeTax.lean).** Marginal tax rates are between one half and one (`marginal_tax_mem_Icc`). Agents with more fear of ruin pay more (`tax_le_tax_of_fearOfRuin_le`). For the utility `x ^ α`, the tax rate is `1 / (1 + α)` (`isIncomeTax_rpow`).

**Example.** [Three groups of households](GameTheoryLib/Examples/Coalitional/ThreeHouseholds.lean) with different incomes share more if they are more afraid of risks.

**Plan & Read.** [Implementation plan](plans/8BO.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Mer02b]` §3.

### 8BP Markets in which traders can have enough

If prices are fixed, each trader has a bounded set of possible trades and can have enough. Then a competitive equilibrium may not exist. With dividends, traders can spend more than their income from sales.

- [x] **[Existence](GameTheoryLib/Coalitional/SatiatedMarket.lean).** If each trader can make all small trades, then there is an equilibrium with the same dividend for all (`exists_isDividendEquilibrium`).
- [x] **[Welfare](GameTheoryLib/Coalitional/SatiatedMarket.lean).** In an equilibrium, it is impossible to make all traders better off (`IsDividendEquilibrium.not_forall_lt`). If no trader has two best trades, then the equilibrium is efficient (`IsDividendEquilibrium.isEfficient`).
- [x] **[Too many equilibria](GameTheoryLib/Coalitional/SatiatedMarket.lean).** Each efficient allocation with trades in the interior is an equilibrium for some dividends (`exists_isDividendEquilibrium_of_isEfficient`).

**Example.** [Two traders with enough bread](GameTheoryLib/Examples/Coalitional/EnoughBread.lean) have no equilibrium without dividends. In a second market, one trader has many best trades, and an equilibrium is not efficient.

**Plan & Read.** [Implementation plan](plans/8BP.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[Mer02b]` §5.

### 8BQ Markets with small and large traders

In a continuum of small traders, only competitive equilibria are stable. A large trader joins a coalition as a whole, so there can be more stable allocations. Shitovitz's theorem says who pays for this.

- [x] **[Shitovitz's theorem](GameTheoryLib/Coalitional/MixedMarket.lean).** For each stable allocation there are efficiency prices such that almost every small trader gets a bundle of at most the value of the own goods (`MixedMarket.IsStable.exists_prices`).
- [x] **[The gain of the large traders](GameTheoryLib/Coalitional/MixedMarket.lean).** With these prices, the large traders together do not lose. Without large traders, almost everybody comes out even (`MixedMarket.IsStable.exists_prices_and_gain`).
- [x] **[Equilibria are stable](GameTheoryLib/Coalitional/MixedMarket.lean).** This is also true with large traders (`MixedMarket.IsCompetitive.isStable`).

**Example.** [One company and many workers](GameTheoryLib/Examples/Coalitional/OneCompany.lean) have a stable allocation that is not a competitive equilibrium. The small traders lose half of the value of their goods.

**Plan & Read.** [Implementation plan](plans/8BQ.md) · [Consumer tests](tests/CoalitionalConsumer.lean) · `[GS92]` §§2–3.

---

## 9 Population games

In a [population game](GameTheoryLib/Population.lean), many agents choose actions, and payoffs depend
on the shares of the actions. Population games are the model. Evolutionary game theory studies the
stability of their states and how the shares change over time.

### 9A Population games and evolutionary stability

- [x] **Characterize evolutionarily stable states.**
  [The model](GameTheoryLib/Population/Defs.lean) assigns a payoff $F_a(x)$ to every action $a$ in every
  state $x$. Random matching in a symmetric two-player game is the case $F(x)=Ax$. A state $x$ is
  [evolutionarily stable](GameTheoryLib/Population/Stability.lean) if $y\cdot F(y)<x\cdot F(y)$ for all
  $y\ne x$ close to $x$. This holds if and only if $x$ has one invasion barrier for all mutants
  (`isEvolutionarilyStable_iff_hasInvasionBarrier`).

For Lipschitz payoffs, it is enough that $x$ is a Nash equilibrium that satisfies the inequality for the
nearby alternative best replies (`IsLipschitz.isEvolutionarilyStable`). In random matching, stability is
the definition of Maynard Smith and Price (`resistsMutants_matching_iff`,
`isEvolutionarilyStable_matching_iff`). A stable state that uses all actions is then globally stable and
the only Nash equilibrium.

Every population game with finitely many actions and continuous payoffs has a
[Nash equilibrium](GameTheoryLib/Population/Equilibrium.lean) (`exists_isNashEquilibrium`). For a
[contractive game](GameTheoryLib/Population/Contractive.lean), there is a proof without a fixed-point
theorem. If the game is strictly contractive, the equilibrium is unique and globally stable.

**Examples.** One [dove for every four hawks](GameTheoryLib/Examples/Population/HawkDove.lean) is
globally stable. With other payoffs, a population of hawks is a Nash equilibrium that is not stable. A
game with [square roots](GameTheoryLib/Examples/Population/RootPayoffs.lean) shows that continuous
payoffs are not enough above, so Theorem 13.8 of `[San15]` needs a stronger assumption. See the
[errata and proof notes](plans/San15-errata.md). In a game with
[polynomial payoffs](GameTheoryLib/Examples/Population/NoCommonBarrier.lean), every group of mutants
fails if it is small enough, but there is no common barrier, and the state is not stable. The
[crowded bar](GameTheoryLib/Examples/Population/CrowdedBar.lean) has no equilibrium, because its payoffs
are not continuous.

**Plan & Read.** [Implementation plan](plans/9.md#9a-population-games-and-evolutionary-stability).
`[San15]` §13.2.1 with Theorem 13.1, and §§13.7.1–13.7.4, `[MSZ20]` §5.9.

### 9B Replicator dynamics

- [x] **Prove that the replicator dynamics converge to evolutionarily stable states.**
  In the [replicator dynamics](GameTheoryLib/Population/Replicator.lean), the growth rate of an action is
  its payoff minus the average payoff. A globally stable state attracts every path that uses all of its
  actions, and an evolutionarily stable state is
  [asymptotically stable](GameTheoryLib/Population/Convergence.lean)
  (`IsGloballyEvolutionarilyStable.tendsto`, `IsEvolutionarilyStable.eventually_tendsto`).

For Lipschitz payoffs, exactly one path [starts at every state](GameTheoryLib/Population/Existence.lean).
[Strictly dominated actions](GameTheoryLib/Population/Dominance.lean) vanish if the actions that
dominate them are in use. If all actions are in use, this extends to iterated elimination. If all actions
are in use and the state converges, the limit is a Nash equilibrium. For Lipschitz payoffs, if paths that
start close to a state stay close to it, it is a Nash equilibrium. If matched agents always receive the same
payoff, the average payoff never decreases.

**Examples.** In [rock, paper, scissors](GameTheoryLib/Examples/Population/RockPaperScissors.lean), a win
yields $w$ and a loss costs $l$. The dynamics converge to $(1/3,1/3,1/3)$ from every state that uses all
actions if $w>l$. If $w\le l$, no path converges to it, except the constant one.
In a [game with two rounds of elimination](GameTheoryLib/Examples/Population/TwoRounds.lean), everybody
uses the same action in the long run.

**Plan & Read.** [Implementation plan](plans/9.md#9b-replicator-dynamics). `[San15]` Theorems 13.3 and
13.10, Lemma 13.1, §§13.5.1.3, 13.7.5.1, 13.8.1 and 13.9.1. The source proves many of these results for
all imitative dynamics.

### 9C Equilibria with an entropy reward

- [x] **Prove existence and uniqueness of logit equilibria.** Let the population maximize the average payoff
  plus $\eta$ times the entropy of its actions, with $\eta>0$.
  - The only best reply gives the action $a$ a weight proportional to $e^{F_a(x)/\eta}$. This is the
    [Gibbs variational principle](GameTheoryLib/MathlibExtras/Gibbs.lean) (`eq_gibbs_of_le`).
  - For continuous payoffs, a [logit equilibrium](GameTheoryLib/Population/Logit.lean) exists
    (`exists_isLogitEquilibrium`). A contractive game has exactly one
    (`IsContractive.existsUnique_isLogitEquilibrium`).
  - With $n$ actions, nobody gains more than $\eta\log n$ in payoff by a change
    (`IsLogitEquilibrium.groupPayoff_le`). If $\eta\to0$ and the equilibria converge, then the limit is a Nash
    equilibrium (`isNashEquilibrium_of_tendsto_isLogitEquilibrium`).

The set of actions is finite. Densities on a continuous set of actions are not covered.

**Example.** In [rock, paper, scissors](GameTheoryLib/Examples/Population/NoisyThrows.lean), the uniform state is a
logit equilibrium for every $\eta\ge0$. If a win is worth at least as much as a loss costs, it is the only one
for $\eta>0$.

**Plan & Read.** [Implementation notes](plans/9.md#9c-equilibria-with-an-entropy-reward) · `[MP95]`.

### 9E Conflicts with roles

- [x] **Find the stable behaviors if members of a population have roles.**
  An [asymmetric conflict](GameTheoryLib/Population/Roles.lean) is a meeting of two members who know their roles, such as owner and intruder. A behavior
  gives a mixed choice for each role. Suppose that two members in the same role never meet. Then a behavior is evolutionarily stable if and only if each
  role has one choice that is better than all others (`AsymmetricConflict.isEvolutionarilyStable_iff_exists`). This is Selten's theorem. If the roles
  are the two sides of several games, then the stable behaviors are the strict Nash equilibria of these games
  (`AsymmetricConflict.isEvolutionarilyStable_ofGames_iff`).
- [x] **Compare behaviors with complete plans.** A plan gives a choice for each role. If a mixture of plans resists all mutants, then its behavior is
  stable (`AsymmetricConflict.isEvolutionarilyStable_behavior`), but at most one role mixes its choices
  (`AsymmetricConflict.behavior_eq_single_or`).
- [x] **Haigh's test.** In random matching, only finitely many states resist all mutants (`PopulationGame.finite_setOf_resistsMutants`). If a Nash
  equilibrium uses all of its best replies, then [a matrix](GameTheoryLib/Population/Carrier.lean) decides if it resists all mutants
  (`PopulationGame.IsNashEquilibrium.resistsMutants_iff_sum_mul_lt_zero`).

**Example.** In a conflict of [hawks and doves](GameTheoryLib/Examples/Population/HawksWithRoles.lean), either all owners are hawks and all intruders are
doves, or the other way around. If both animals see the weather instead, then there is one stable behavior, but no mixture of plans resists all mutants.

**Plan & Read.** [Implementation plan](plans/9.md#9e-conflicts-with-roles). `[HaSe94]` §§3.4 and 6.

### 9F Averages over time

- [x] **The replicator dynamics do not always converge, but their averages can.** In random matching, suppose that no share comes close to zero in the
  long run. Then there is an equilibrium that uses all actions (`PopulationGame.IsReplicatorSolution.exists_isNashEquilibrium`). If there is only one,
  then the [averages over time](GameTheoryLib/Population/TimeAverage.lean) of the shares converge to it
  (`PopulationGame.IsReplicatorSolution.tendsto_timeAverage`). The average payoff converges to its payoff.
- [x] **Permanent dynamics.** If the shares have one lower bound in the long run for all paths, then there is exactly one equilibrium that uses all actions
  (`PopulationGame.IsPermanent.existsUnique_isNashEquilibrium`).
- [x] **[Jansen's test](GameTheoryLib/Population/Permanence.lean).** Look at the rest points at the border, where some action is not in use. If one state
  with all actions earns more against each of them than the rest point earns against itself, then the dynamics are permanent
  (`PopulationGame.isPermanent_of_forall_groupPayoff_lt`).

**Examples.** In [rock, paper, scissors](GameTheoryLib/Examples/Population/RockPaperScissors.lean), let a win be worth as much as a loss costs. Then the
shares do not converge to the equilibrium, but their averages do (`RockPaperScissors.tendsto_timeAverage`).
If each type [helps only the next type in a circle](GameTheoryLib/Examples/Population/HelpInACircle.lean), then no type dies out
(`HelpInACircle.isPermanent`), although no state is evolutionarily stable for four or more types.

**Plan & Read.** [Implementation plan](plans/9.md#9f-averages-over-time). `[HaSe94]` §5.2.

### 9G Rules for changing the action

- [x] **[Three rules](GameTheoryLib/Population/Revision.lean).** Agents can switch to actions that earn more than the average (Brown, von Neumann and
  Nash), to actions that earn more than their own (Smith), or they can imitate others. The first two rules rest exactly at the Nash equilibria
  (`PopulationGame.hasNashStationarity_excessPayoffRule`, `PopulationGame.hasNashStationarity_comparisonRule`). Imitation gives the replicator dynamics
  (`PopulationGame.drift_imitationRule`).
- [x] **Mixed populations.** Let agents move to better actions on average, for all rules in use. If one part of the population uses a rule that rests
  exactly at the equilibria, then this is true for the whole population (`PopulationGame.hasNashStationarity_mixture`).
- [x] **[Potential games](GameTheoryLib/Population/Potential.lean).** With such rules, a path comes close again and again only to equilibria
  (`PopulationGame.IsRevisionPath.isNashEquilibrium_of_mapClusterPt`). If the payoff of each action falls with its own share, then all paths converge
  to the only equilibrium (`PopulationGame.exists_forall_tendsto_loadGame`).
- [x] **[Existence](GameTheoryLib/Population/RevisionExistence.lean).** If the rates are Lipschitz, then a path starts at each state
  (`PopulationGame.IsLipschitzRule.exists_isRevisionPath`).

**Examples.** Users choose [one of two channels](GameTheoryLib/Examples/Population/ChannelLearning.lean). If all users imitate, then they can stay on the
worse channel forever. If one percent compares the rates, then the loads converge to the equilibrium.
[Two rules can cancel each other](GameTheoryLib/Examples/Population/CancellingRules.lean), although each of them rests only at the equilibrium.

**Plan & Read.** [Implementation plan](plans/9.md#9g-rules-for-changing-the-action). `[LT11]` §6.7, and `[San15]`.

### 9H Learning in contractive games

- [x] **[Contractive games](GameTheoryLib/Population/ContractiveLearning.lean).** In random matching, let moving not become more attractive after others
  have moved. If agents switch to actions that earn more than the average, or more than their own action, then a path comes close again and again only to
  equilibria (`PopulationGame.IsContractive.isNashEquilibrium_of_excessPayoffRule`,
  `PopulationGame.IsContractive.isNashEquilibrium_of_comparisonRule`). If there is only one equilibrium, then all paths converge to it.

**Example.** In [rock, paper, scissors](GameTheoryLib/Examples/Population/RockPaperScissors.lean), let a win be worth as much as a loss costs. If agents
imitate, then the shares do not converge to the equilibrium, except from the equilibrium itself. If they compare the payoffs, then the shares converge to
it from each start (`RockPaperScissors.tendsto_comparisonRule`).

**Plan & Read.** [Implementation plan](plans/9.md#9h-learning-in-contractive-games). `[LT11]` §6.7.

### 9I The logit rule

- [x] **[Users who make mistakes](GameTheoryLib/Population/LogitRule.lean).** Agents choose better actions with higher probabilities, but not always the best
  one. The number $\eta > 0$ is the noise. At a rest point, nobody can gain more than $\eta \log n$ with $n$ actions
  (`PopulationGame.groupPayoff_le_of_logit_eq`). If the noise goes to zero, then the limits of rest points are equilibria
  (`PopulationGame.isNashEquilibrium_of_tendsto_logit`). A rest point exists for all continuous payoffs (`PopulationGame.exists_logit_eq`).
  The rest points are the logit equilibria of 9C (`PopulationGame.logit_eq_iff_isLogitEquilibrium`).
- [x] **[Convergence](GameTheoryLib/Population/LogitLearning.lean).** In potential games, a path comes close again and again only to rest points
  (`PopulationGame.IsRevisionPath.logit_eq_of_isPotential`). In random matching with a contractive game, there is only one rest point, and all paths
  converge to it (`PopulationGame.IsContractive.exists_forall_tendsto_logitRule`).

**Examples.** In [rock, paper, scissors](GameTheoryLib/Examples/Population/RockPaperScissors.lean), the paths converge to the equilibrium for each noise, if
a loss costs at most as much as a win is worth. With [two channels](GameTheoryLib/Examples/Population/ChannelLearning.lean), they converge to loads
that are almost an equilibrium: nobody can gain more than $\eta \log 2$.

**Plan & Read.** [Implementation plan](plans/9.md#9i-the-logit-rule). `[LT11]` §6.7.

### 9J Tolls

- [x] **[Tolls lead to any state](GameTheoryLib/Population/Tolls.lean).** Let the payoff of an action fall strictly with its share. For each state, there
  are tolls that make it the only equilibrium (`PopulationGame.isNashEquilibrium_withTolls_iff`). For continuous payoffs, tolls that are not negative lead
  to the highest total payoff (`PopulationGame.exists_tolls_welfare`). This total does not count the tolls.
- [x] **[Negative tolls](GameTheoryLib/Population/Tolls.lean).** Take the difference of the payoffs in the new state and in the old one as the toll. If the
  two states are different, then some tolls are negative (`PopulationGame.exists_toll_neg_and_pos`).

**Example.** Many users choose one of several [base stations](GameTheoryLib/Examples/Population/BaseStations.lean). At the only equilibrium, the shares fill
water over the noise (`BaseStations.isNashEquilibrium_iff_waterFill`). If all stations have the same noise, then the total rate is as high as possible.
With two different stations, it can be too low, and a toll for the better station helps.

**Plan & Read.** [Implementation plan](plans/9.md#9j-tolls). `[LT11]` §8.3.2.

### 9K The price of anarchy

- [x] **[At least half of the best total](GameTheoryLib/Population/PriceOfAnarchy.lean).** Let the payoff of an action be nonnegative and fall with its
  share, but let the total payoff of its users rise with the share. Then the total payoff at each equilibrium is at least half of the total in any other
  state (`PopulationGame.IsNashEquilibrium.welfare_le_two_mul`).

**Example.** This holds for the choice of a [base station](GameTheoryLib/Examples/Population/ManyBaseStations.lean). No factor below two is enough
(`BaseStations.exists_welfare_lt`).

**Plan & Read.** [Implementation plan](plans/9.md#9k-the-price-of-anarchy). `[LT11]` §8.3.2.

### 9L Leaving crowded places

Many users share finitely many places, and each place has a limit. In each step, some users leave the places over the limit and choose a place by chance.

- [x] **[Everybody has enough in the end](GameTheoryLib/Population/CrowdedPlaces.lean).** Let there be room for all users. If the number of users who leave a
  place is between $c$ times its excess and the excess, then the sum of all excesses shrinks by the factor $1-c/n$ in each step
  (`CrowdedPlaces.excess_step_le`). The loads converge, and in the limit, no place is over its limit (`CrowdedPlaces.exists_tendsto_iterate`).

**Example.** On [crowded channels](GameTheoryLib/Examples/Population/CrowdedChannels.lean), the rule of the book works if the users share the rate of a channel. If
the rate falls too quickly with the load, then the users can go back and forth forever.

**Plan & Read.** [Implementation plan](plans/9.md#9l-leaving-crowded-places). `[LT11]` §6.8.

### 9M Several classes of users

The agents of a large population belong to finitely many classes. Each class has its own actions and payoffs.

- [x] **[Equilibria with classes](GameTheoryLib/Population/Classes.lean).** At an equilibrium, all actions in use have the highest payoff for their class. It
  is enough to look at the sum over all classes (`ClassGame.isNashEquilibrium_iff_sum_le`). For finitely many actions and continuous payoffs, there is an
  equilibrium (`ClassGame.exists_isNashEquilibrium`).
- [x] **[The loads are unique](GameTheoryLib/Population/Classes.lean).** Let the payoff at a place be a common part that falls with the load, plus a number for
  the class and the place. Then all equilibria have the same loads and payoffs (`ClassGame.iConvexComb_eq_of_isNashEquilibrium`).

**Example.** Users with [different powers](GameTheoryLib/Examples/Population/PowerClasses.lean) choose a base station. The total powers at the stations fill
water over the noise, but it is open which users go to which station.

**Plan & Read.** [Implementation plan](plans/9.md#9m-several-classes-of-users). `[LT11]` §3.5.3.2.

### 9N Learning with several classes

In each class, the share of an action grows if it is better than the average of the class. Where does this lead?

- [x] **[The loads converge](GameTheoryLib/Population/ClassReplicator.lean).** In the load games of 9M, there can be many equilibria. But the loads
  converge to the loads that all equilibria have in common (`ClassGame.IsReplicatorPath.tendsto_loads`).
- [x] **[Stable states](GameTheoryLib/Population/ClassStability.lean).** A state that beats all states close to it is an equilibrium, and it attracts all
  paths that start nearby (`ClassGame.IsEvolutionarilyStable.eventually_tendsto`).
- [x] **[Players as classes](GameTheoryLib/Population/Players.lean).** A finite game in normal form is a game with one class for each player. Only strict
  equilibria resist mutants (`StrategicGame.resistsMutants_toClassGame_iff`). They are asymptotically stable for the replicator dynamics
  (`IsStrictNashEquilibrium.eventually_tendsto`), and each stable profile is an equilibrium (`StrategicGame.isNashEquilibrium_of_forall_mem`). With
  5AI, this gives the evolutionary folk theorem for any finite number of players.

**Example.** Users in different places [choose a base station](GameTheoryLib/Examples/Population/OwnStations.lean) and pay for their power. The loads of the
stations converge. If each place has its own station with the best gain, then all users learn to use it.

**Plan & Read.** [Implementation plan](plans/9.md#9n-learning-with-several-classes). `[LT11]` §§3.5.3.2 and 3.5.4.

### 9O Other rules for several classes

The replicator dynamics never find an action that nobody uses. Do other rules help if there are several classes?

- [x] **[Rest points](GameTheoryLib/Population/ClassRevision.lean).** Each class uses its own rule from 9G. With the excess payoff rule and with the comparison
  rule, the population rests exactly at the equilibria (`ClassGame.hasNashStationarity_excessPayoffRule`,
  `ClassGame.hasNashStationarity_comparisonRule`). For Lipschitz payoffs, a path starts at each state.
- [x] **[Potential games](GameTheoryLib/Population/ClassRevision.lean).** If the payoffs come from a potential, then each limit point of a path is an
  equilibrium (`ClassGame.IsRevisionPath.isNashEquilibrium_of_mapClusterPt`). The load games from 9N have a potential. There, the loads converge
  from each start (`ClassGame.IsRevisionPath.tendsto_loads`).

**Example.** Users of the [base stations](GameTheoryLib/Examples/Population/OwnStations.lean) from 9N who compare the stations learn to use their own station from each
start. Users who imitate can stay at a wrong station forever.

**Plan & Read.** [Implementation plan](plans/9.md#9o-other-rules-for-several-classes). `[LT11]` §3.5.4.

### 9P The best response dynamics

Some agents change their action at each time, and they always choose a best action. The best action can jump. Is there still a path, and where does it go?

- [x] **[Paths and rest points](GameTheoryLib/Population/BestResponse.lean).** For Lipschitz payoffs, a path starts at each state
  (`ClassGame.exists_isBestResponsePath`). A path can rest at a state exactly if the state is an equilibrium (`ClassGame.isBestResponsePath_const_iff`).
- [x] **[Potential games](GameTheoryLib/Population/BestResponse.lean).** If the payoffs come from a potential that is Lipschitz, then each limit point is an
  equilibrium (`ClassGame.IsBestResponsePath.isNashEquilibrium_of_mapClusterPt`). In the load games from 9N, the loads converge from each start.
- [x] **[Finite potential games](GameTheoryLib/Population/PlayersPotential.lean).** For players with mixed strategies, a weighted potential of the game gives a
  potential of the classes. So with best responses and with the comparison rule, all limit points are equilibria
  (`StrategicGame.IsWeightedPotential.isNashEquilibrium_of_mapClusterPt`). This includes all congestion games.

**Example.** Users who always change to a best [base station](GameTheoryLib/Examples/Population/OwnStations.lean) learn to use their own station from each start.

**Plan & Read.** [Implementation plan](plans/9.md#9p-the-best-response-dynamics). `[LT11]` §3.5.4.

### 9Q Fictitious play in continuous time

Two players have opposite interests, and each one always moves to a best answer. The replicator dynamics can go around forever in such games. Do best answers lead to an
equilibrium, and how fast?

- [x] **[The rate](GameTheoryLib/Population/BestResponseRate.lean).** The gain of a state says how much the classes can win if they change their actions. Let the payoffs be
  linear in the state, plus a constant, and let moves never make their new actions more attractive. Then the gain at the time $t$ is at most $e^{-t}$ times the
  gain at the start (`ClassGame.IsBestResponsePath.gain_le`). This includes base stations whose payoffs fall linearly with the load
  (`ClassGame.IsBestResponsePath.gain_le_loadGame`).
- [x] **[Fictitious play](GameTheoryLib/Population/FictitiousPlay.lean).** In continuous time, this is the best response dynamics with another clock
  (`ClassGame.isFictitiousPlayPath_iff`). So a path starts at each state, and the factor $e^{-t}$ becomes $1/t$.
- [x] **[Finite games](GameTheoryLib/Population/PlayersFictitiousPlay.lean).** Let two players have payoffs with a constant sum. Then the profile at the time $t$ is an
  equilibrium up to an error of a constant divided by $t$ (`StrategicGame.isApproxNashEquilibrium_of_isFictitiousPlayPath`). All limit points are equilibria,
  also in potential games with any number of players.

**Example.** In [matching pennies](GameTheoryLib/Examples/Repeated/CirclingPennies.lean), fictitious play converges to the equilibrium from each start. The replicator
dynamics do not converge there.

**Plan & Read.** [Implementation plan](plans/9.md#9q-fictitious-play-in-continuous-time). `[LT11]` §3.5.4.

### 9R The logit rule with several classes

Users of different classes do not always choose a best action, but better actions are more likely. This is a smooth form of the best responses in 9P. Where does it lead?

- [x] **[Logit states](GameTheoryLib/Population/ClassLogit.lean).** A path can stay at a state exactly if each class is equal to its logit choice
  (`ClassGame.isLogitPath_const_iff`). There is such a state for continuous payoffs. If the noise goes to zero, then the limits are Nash equilibria.
- [x] **[Potential games](GameTheoryLib/Population/ClassLogit.lean).** All limit points of a path are logit states (`ClassGame.IsLogitPath.isLogitState_of_mapClusterPt`). If
  users choose between base stations, and more users never make a station better, then there is one logit state, and each path converges to it
  (`ClassGame.exists_forall_tendsto_logit_loadGame`).
- [x] **[The rate](GameTheoryLib/Population/ClassLogit.lean).** In the contractive games from 9Q, the distance to the logit choice, as a relative entropy, falls at least like
  $e^{-t}$ (`ClassGame.IsLogitPath.logitGain_le`).
- [x] **[Finite games](GameTheoryLib/Population/PlayersLogit.lean).** Let two players have payoffs with a constant sum. Then each path converges to the only logit equilibrium
  (`StrategicGame.exists_forall_tendsto_logitEquilibrium`). In potential games with any number of players, all limit points are logit equilibria.

**Example.** In [matching pennies](GameTheoryLib/Examples/Repeated/CirclingPennies.lean), each path converges to the Nash equilibrium, for all levels of the noise.

**Plan & Read.** [Implementation plan](plans/9.md#9r-the-logit-rule-with-several-classes). `[LT11]` §3.5.4.

### 9S One path from each start

Can two paths of the replicator dynamics meet? Does a small change of the start change the whole path?

- [x] **[Paths do not meet](GameTheoryLib/MathlibExtras/SimplexFlowStart.lean).** For Lipschitz rates, the distance of two paths grows or falls at most exponentially. So exactly one path of the
  replicator dynamics starts at each state, with several classes (`ClassGame.exists_isReplicatorPath_and_forall_eq`) and in each finite game
  (`StrategicGame.exists_isReplicatorPath_and_forall_eq`). Two paths of another rule with Lipschitz rates do not meet either (`ClassGame.IsRevisionPath.eq_of_eq`).
- [x] **[Continuity](GameTheoryLib/Population/ClassAttraction.lean).** For each fixed time, the present state depends continuously on the start. A stable state that attracts all paths from a compact
  set attracts them uniformly (`ClassGame.exists_forall_mem_of_isCompact`).

**Plan & Read.** [Implementation plan](plans/9.md#9s-one-path-from-each-start). `[San15]` §13.

### 9T Only strict equilibria attract

By 9N, a strict equilibrium attracts all paths of the replicator dynamics that start close to it. Is there any other profile with this property?

- [x] **[Finite games](GameTheoryLib/Population/PlayersAttraction.lean).** No. A mixed profile is asymptotically stable if and only if it is a strict equilibrium in pure actions
  (`StrategicGame.isAsymptoticallyStable_iff`).
- [x] **[Several classes](GameTheoryLib/Population/ClassAttraction.lean).** The same is true if the payoffs of a class do not depend on the choices in this class
  (`ClassGame.isAsymptoticallyStable_iff`). Without this condition, a mixed state can attract, as in hawk-dove.
- [x] **[Volumes](GameTheoryLib/MathlibExtras/ShearFlow.lean).** If the speed of each coordinate does not depend on this coordinate, then a motion cannot shrink volume
  (`MathlibExtras.volume_le_of_forall_mem`).

**Example.** Users learn [which channel to use](GameTheoryLib/Examples/Population/ChannelChoiceDynamics.lean). If the number of users is not the number of channels, then no profile attracts
all paths that start close to it.

**Plan & Read.** [Implementation plan](plans/9.md#9t-only-strict-equilibria-attract). `[HaSe94]` page 949.

### 9U Averages of the replicator dynamics

A path of the replicator dynamics can go around forever. What does its average over time do? The payoffs are linear in the state, plus a constant, as in all games with two players.

- [x] **[A logit choice](GameTheoryLib/Population/ReplicatorAverage.lean).** If all actions have the same share at the start, then the state at the time $T$ is the logit choice against the average
  state, with the noise $1/T$ (`ClassGame.IsReplicatorPath.eq_gibbs`). So the average follows best responses with an error that disappears.
- [x] **[Contractive games](GameTheoryLib/Population/ReplicatorAverage.lean).** The gain in the average state is at most a constant divided by $T$
  (`ClassGame.IsReplicatorPath.gain_averageState_le`).
- [x] **[Potential games](GameTheoryLib/Population/ReplicatorAverage.lean).** All limit points of the average state are equilibria
  (`ClassGame.IsReplicatorPath.isNashEquilibrium_of_isPotential`). This includes the average strategies of [two players](GameTheoryLib/Population/PlayersAverage.lean).
- [x] **[All games](GameTheoryLib/Population/ReplicatorAverage.lean).** Through each limit point of the average state, there is a path of the best response dynamics that only consists of limit points.
  If the average state converges, then the limit is an equilibrium.

**Plan & Read.** [Implementation plan](plans/9.md#9u-averages-of-the-replicator-dynamics). `[LT11]` §3.5.4.

### 9V Fictitious play in rounds with several classes

In 9Q, fictitious play is in continuous time. Now there are rounds. In each round, each class chooses a best reply to the average state of the earlier rounds.

- [x] **[Limit points](GameTheoryLib/Population/RoundPlay.lean).** Through each limit point of the play, there is a path of the best response dynamics that only consists of limit points
  (`ClassGame.IsRoundPlay.exists_forall_mapClusterPt`). The proof works for all [almost best responses](GameTheoryLib/Population/AlmostBestResponse.lean) with an error that disappears.
- [x] **[Equilibria](GameTheoryLib/Population/RoundPlay.lean).** In the contractive games from 9Q and in potential games, all limit points are equilibria. In load games, the average loads converge
  (`ClassGame.IsRoundPlay.tendsto_loads`).

**Plan & Read.** [Implementation plan](plans/9.md#9v-fictitious-play-in-rounds-with-several-classes). `[LT11]` §3.5.4.

### 9W Target projection dynamics

Each class adds its payoffs, times a step size, to its present shares, and takes the nearest law. This is the target. The shares always move in the direction of the target.

- [x] **[Equilibria](GameTheoryLib/Population/TargetProjection.lean).** A state is an equilibrium if and only if it is its own target (`ClassGame.isNashEquilibrium_iff_targetState_eq`). So the
  dynamics rest exactly at the equilibria.
- [x] **[Paths](GameTheoryLib/Population/TargetProjection.lean).** For Lipschitz payoffs, exactly one path starts at each state. In potential games, all limit points are equilibria. In load games, the
  loads converge (`ClassGame.IsTargetPath.tendsto_loads`).
- [x] **[Contractive games](GameTheoryLib/Population/TargetProjection.lean).** Let the payoffs be linear in the state, plus a constant. Then the projection gap never grows along a path. If each move
  becomes strictly less attractive after the move, then all paths converge to the only equilibrium (`ClassGame.IsTargetPath.tendsto_of_isContractive`).
- [x] **[A circle](GameTheoryLib/Examples/Repeated/CirclingPennies.lean).** The word "strictly" is necessary: in matching pennies, for each step size there is a path that goes around in a circle.

**Plan & Read.** [Implementation plan](plans/9.md#9w-target-projection-dynamics). `[LT11]` §3.5.4.

### 9X The strongest signal wins

Mobiles send to one receiver at the same time and choose a power level. A packet gets through if its level is higher than all others. This is an application of 9A and 9B.

- [x] **[Free power](GameTheoryLib/Examples/Population/PowerCapture.lean).** A pure profile is an equilibrium if and only if a mobile uses the highest level. If all use the same strategy, then all use
  the highest level, and no packet gets through (`PowerCapture.isNashEquilibrium_zero_iff_eq_single`).
- [x] **[Costs](GameTheoryLib/Examples/Population/PowerCapture.lean).** There is no pure equilibrium with at least two levels above zero. There is exactly one symmetric equilibrium in mixed strategies.
  With $k+1$ mobiles, a mobile uses a level below $a$ with the probability $c(a)^{1/k}$ (`PowerCapture.below_eq_rpow`). The expected payoff of each mobile is zero.
- [x] **[Evolution](GameTheoryLib/Examples/Population/PowerCapture.lean).** Let the mobiles meet at random in a large population. For each number of mobiles and all costs, there is one equilibrium
  state. It is globally evolutionarily stable, and the replicator dynamics converge to it (`PowerCapture.exists_forall_tendsto`).

**Plan & Read.** [Implementation plan](plans/9.md#9x-the-strongest-signal-wins). `[LT11]` §3.5.6, with a note on [Table 3.1](plans/LT11-errata.md#the-stable-state-without-costs).

### 9Y Dynamics in rounds

The replicator dynamics and the dynamics of Brown, von Neumann and Nash also have versions where the state jumps from round to round. A number $\kappa$ sets the size of the steps.

- [x] **[Rest points](GameTheoryLib/Population/Rounds.lean).** The rest points are the same as in continuous time (`PopulationGame.replicatorStep_eq_iff`, `PopulationGame.excessStep_eq_iff`).
- [x] **[Limits](GameTheoryLib/Population/Rounds.lean).** If all actions are in use at the start and the replicator dynamics in rounds converge, then the limit is an equilibrium
  (`PopulationGame.isNashEquilibrium_of_tendsto_iterate`).
- [x] **[Common payoffs](GameTheoryLib/Population/Rounds.lean).** Let two agents meet at random and get the same payoff. Then the average payoff grows in each round, except at the rest points
  (`PopulationGame.groupPayoff_lt_replicatorStep`). So all limit points are rest points. This also holds for large steps.

**Plan & Read.** [Implementation plan](plans/9.md#9y-dynamics-in-rounds). `[LT11]` §3.5.4.

### 9Z Small changes and small mistakes

Let agents meet at random. A state is *regular* if it uses all best replies to itself. Regular states that resist all mutants also survive other small changes.

- [x] **[Payoffs](GameTheoryLib/Population/Essential.lean).** If the payoffs change a little, then the new game has a regular state close to the old one that resists all mutants
  (`PopulationGame.ResistsMutants.eventually_exists_resistsMutants`). There is no second equilibrium close to the old state (`PopulationGame.ResistsMutants.exists_forall_eq`).
- [x] **[A state that is not regular](GameTheoryLib/Examples/Population/IrregularState.lean).** In a game with three actions, one state resists all mutants. After an arbitrarily small change of one payoff,
  no state resists all mutants (`IrregularState.not_resistsMutants`).
- [x] **[Mistakes](GameTheoryLib/NormalForm/StrictlyPerfect.lean).** An equilibrium is *strictly perfect* if it is close to equilibria for all small mistakes. The only Nash equilibrium of a finite game
  has this property (`isStrictlyPerfectEquilibrium_of_forall_eq`). [Some games](GameTheoryLib/Examples/NormalForm/MistakesDecide.lean) have no strictly perfect equilibrium
  (`MistakesDecide.not_isStrictlyPerfectEquilibrium`).
- [x] **[Refinements](GameTheoryLib/Population/RegularRefinements.lean).** Let two players both use a regular state that resists all mutants. This is a strictly perfect equilibrium and a proper equilibrium
  (`PopulationGame.ResistsMutants.isStrictlyPerfectEquilibrium`, `PopulationGame.ResistsMutants.isProperEquilibrium`).

**Plan & Read.** [Implementation plan](plans/9.md#9z-small-changes-and-small-mistakes). `[HaSe94]` §3.4 (historical: `[Oka81]`).

### 9AA Agents with mixed strategies

Agents can also use mixed strategies. Let there be finitely many types, and let all agents of a type use the same mixed strategy. The shares of the types follow the replicator dynamics.

- [x] **[Stability](GameTheoryLib/Population/MixedTypes.lean).** Let a state resist all mutants. If the mean strategy of the population starts close to this state, then it stays close to it
  (`PopulationGame.ResistsMutants.eventually_forall_mean_mem`). The shares of the types converge, and the mean strategy converges to the state
  (`PopulationGame.ResistsMutants.eventually_exists_tendsto`).
- [x] **[Converse](GameTheoryLib/Population/MixedTypes.lean).** If the mean strategy converges to the state for all finite sets of types, then the state resists all mutants
  (`PopulationGame.resistsMutants_iff_forall_attracts`).
- [x] **[Other columns](GameTheoryLib/Population/ScaledColumns.lean).** Multiply the columns of a game by positive numbers. If a state is globally evolutionarily stable, then a state with other shares
  attracts all paths of the new game that use all its actions (`PopulationGame.tendsto_scaledColumns`).
- [x] **[Only pure actions](GameTheoryLib/Examples/Population/StableWithoutBarrier.lean).** In a variant of rock, paper, scissors, one state attracts all paths that use all actions
  (`StableWithoutBarrier.tendsto_state`). But it does not resist all mutants (`StableWithoutBarrier.not_resistsMutants`). So agents with mixed strategies are necessary for the converse.

**Plan & Read.** [Implementation plan](plans/9.md#9aa-agents-with-mixed-strategies). `[HaSe94]` §5.1.

### 9AB Competition with the whole population

In a *field game*, an agent does not meet one opponent. The payoff of a strategy depends on the strategy of most agents, on the strategy of the mutants, and on the share of the mutants. A strategy can be
a number or a vector.

- [x] **[Model](GameTheoryLib/Population/PlayingTheField.lean).** Define strict equilibria, evolutionary stability and uniform invasion barriers (`FieldGame`). Strict equilibria are evolutionarily stable.
  A strategy with a uniform invasion barrier is evolutionarily stable if the payoffs are continuous in the share of the mutants (`FieldGame.HasUniformInvasionBarrier.isEvolutionarilyStable`).
- [x] **[Test](GameTheoryLib/Population/PlayingTheField.lean).** Let the payoffs be smooth. A strict equilibrium has a uniform invasion barrier if the first or the second derivative of the payoff is
  negative in all directions (`FieldGame.IsStrictEquilibrium.hasUniformInvasionBarrier`).
- [x] **[Seeds in the wind](GameTheoryLib/Examples/Population/SeedDispersal.lean).** Plants choose how many seeds fly away. The only equilibrium is $1/(2-s)$, where $s$ is the chance of a seed to survive in the
  wind (`SeedDispersal.isEquilibrium_iff`). It has a uniform invasion barrier (`SeedDispersal.hasUniformInvasionBarrier`).
- [x] **[A necessary condition](GameTheoryLib/Examples/Population/ShareMatters.lean).** If mutants use the same strategy as the others, then their share must not matter. Without this condition, the test fails
  (`ShareMatters.not_hasUniformInvasionBarrier`).

**Plan & Read.** [Implementation plan](plans/9.md#9ab-competition-with-the-whole-population). `[HaSe94]` §4.

### 9AC Continuously stable strategies

Strategies are numbers. A strategy $p$ is *continuously stable* if small mutations move a population close to $p$ in the direction of $p$. Let $E(q,r)$ be the payoff of a rare mutant $q$ in the population $r$.

- [x] **[Test](GameTheoryLib/Population/ContinuousStability.lean).** If $E_1=0$ and $E_{11}+E_{12}<0$ at $(p,p)$, then $p$ is continuously stable (`FieldGame.isContinuouslyStable_of_deriv_neg`). If $p$
  is continuously stable, then $E_1=0$ and $`E_{11}+E_{12}\le0`$ (`FieldGame.IsContinuouslyStable.deriv_invasionSlope_nonpos`).
- [x] **[Moving populations](GameTheoryLib/Population/ContinuousStability.lean).** Let a population move with the speed $E_1(r,r)$. If the first condition holds and the start is close to $p$, then it comes to $p$
  exponentially fast (`FieldGame.exists_forall_abs_sub_le`). If the payoffs change a little, then it comes to a new continuously stable strategy close to $p$ (`FieldGame.exists_track`).
- [x] **[Two kinds of stability](GameTheoryLib/Examples/Population/MovingTarget.lean).** A strategy can have a uniform invasion barrier although populations move away from it
  (`MovingTarget.stable_not_reached`). And populations can move to a strategy that is then the worst one (`MovingTarget.reached_not_stable`).

**Plan & Read.** [Implementation plan](plans/9.md#9ac-continuously-stable-strategies). `[HaSe94]` §4.

### 9AD One bound for all mutants

In a field game, let only the average strategy of the population matter, and let the payoff be linear in the own strategy. For an evolutionarily stable strategy, each kind of mutants has a bound on
its share. Is there one bound for all of them? The source says yes, but this is not always true.

- [x] **[Counterexample](GameTheoryLib/Examples/Population/NoCommonBarrier.lean).** With three pure strategies and polynomial payoffs, an evolutionarily stable strategy can have no uniform invasion barrier
  (`NoCommonBarrier.not_hasUniformInvasionBarrier`).
- [x] **[Strict equilibria](GameTheoryLib/Population/CommonBarrier.lean).** With finitely many pure strategies and continuous payoffs, each strict equilibrium has a uniform invasion barrier
  (`FieldGame.IsStrictEquilibrium.hasUniformInvasionBarrier_ofShort`).
- [x] **[Two pure strategies](GameTheoryLib/Population/CommonBarrier.lean).** With two pure strategies and continuous payoffs, each evolutionarily stable strategy has a uniform invasion barrier
  (`FieldGame.IsEvolutionarilyStable.hasUniformInvasionBarrier_Icc`).

**Plan & Read.** [Implementation plan](plans/9.md#9ad-one-bound-for-all-mutants) and [errata](plans/HGT-errata.md#one-bound-for-all-mutants). `[HaSe94]` §4.

### 9AE Strategies that depend on genes

Each agent has two chromosomes with two genes on each of them, and these genes determine its mixed strategy. A child gets one chromosome from each parent, and the two chromosomes of a parent can exchange genes. A *mutant* is a new
variant of the first gene. A state is stable if the mean strategy stays close to its old value and converges to it when a few mutants appear.

- [x] **[Model](GameTheoryLib/Population/Genes.lean).** The share of a variant of the first gene grows with the mean fitness of the agents who have it (`GeneModel.alleleShare_next`).
- [x] **[Stable states are equilibria](GameTheoryLib/Population/Genes.lean).** If all mutants use the strategy $s$ and the state is stable, then $s$ earns at most the mean payoff (`GeneModel.IsStableAt.groupPayoff_le`).
- [x] **[Evolutionary stability](GameTheoryLib/Population/Genes.lean).** Let all agents without mutants use $p$. Then $p$ is evolutionarily stable if and only if the state is stable for all mutants for which only the number
  of mutant genes matters (`GeneModel.resistsMutants_iff_forall_isStableAt`).
- [x] **[A share that grows](GameTheoryLib/Examples/Population/DriftAway.lean).** If the strategy of a mutant also depends on the other gene, then the share of the mutants can grow, although $p$ is evolutionarily stable
  (`DriftAway.frequently_alleleShare_lt`). The source says that this is impossible.

**Plan & Read.** [Implementation plan](plans/9.md#9ae-strategies-that-depend-on-genes) and [errata](plans/HGT-errata.md#a-share-of-mutants-that-grows). `[HaSe94]` §5.3.

---

## 10 Discounted repeated games

The [Phase 10 outline](plans/REPEATED_FOLK.md) moves from perfect to imperfect
public monitoring, then to belief-free equilibria under private monitoring.

### 10A Pure strategies and Nash reversion

- [x] Define [pure play, normalized discounted payoffs and subgame perfection](GameTheoryLib/Repeated/Discounted/Defs.lean).
- [x] Prove [continuity at infinity and the one-shot deviation principle](GameTheoryLib/Repeated/Discounted/OneShot.lean)
  by [telescoping along a path](GameTheoryLib/MathlibExtras/DiscountedStream.lean).
- [x] Characterize [Nash reversion](GameTheoryLib/Repeated/Discounted/NashReversion.lean)
  and prove Friedman's patient-player theorem.
- [x] Compute sharp thresholds for the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/PrisonersDilemma.lean)
  and [Cournot collusion](GameTheoryLib/Examples/Repeated/CournotCollusion.lean).

**Plan & Read.** [Implementation plan](plans/10A.md). `[MS06]` §§2.1–2.2, 2.6.1
and 3.3, `[MSZ20]` ch. 13 and `[Fri71]` §§III–IV, VI–VII.

### 10B1 Pure folk theorems and optimal penal codes

- [x] Prove [automaton verification](GameTheoryLib/Repeated/Discounted/Automaton.lean),
  [self-generation and compactness](GameTheoryLib/Repeated/Discounted/SelfGeneration.lean)
  and [Abreu's optimal penal codes](GameTheoryLib/Repeated/Discounted/PenalCodes.lean).
  Compactness allows an empty payoff set. Existence of an optimal code assumes a pure SPE.
- [x] [Track simplex weights](GameTheoryLib/MathlibExtras/SimplexTracking.lean) with explicit
  $O(1-δ)$ error. Realize [every convex-hull target](GameTheoryLib/Repeated/Discounted/Convexification.lean)
  exactly for patient players and extend Friedman's theorem.
- [x] Prove the [pure minmax bound and attainment](GameTheoryLib/Repeated/Discounted/PureMinmax.lean)
  and the [two-player and player-specific punishment theorems](GameTheoryLib/Repeated/Discounted/PureFolk.lean).
  A fixed punishment length suffices without public randomization.
- [x] Prove the [folk theorems under NEU and full dimension](GameTheoryLib/Repeated/Discounted/NonEquivalentUtilities.lean)
  using [coordinate separation](GameTheoryLib/MathlibExtras/CoordinateSeparation.lean).
  The result covers the lower boundary subject to strict individual rationality.
- [x] [Separate minmax punishment from Nash reversion and show failure for three players](GameTheoryLib/Examples/Repeated/MinimaxVsNashReversion.lean).

**Plan & Read.** [Implementation plan and proof notes](plans/10B1.md).
`[MS06]` §§2.3–2.6, 3.3–3.5 and 3.7, `[MSZ20]` §§13.6–13.7,
`[Abr88]`, `[ADS94]`, `[FM86]`, `[FM91]` and `[Sor86]`.

### 10B2 Behavioral strategies and the mixed-minmax folk theorem

- [x] Define [behavioral play and prove the one-shot deviation principle](GameTheoryLib/Repeated/Discounted/Behavioral.lean).
  Identify [bounded recursive values](GameTheoryLib/MathlibExtras/DiscountedExpectation.lean)
  with [expected discounted sums](GameTheoryLib/MathlibExtras/DiscountedTrajectory.lean).
  Embedding pure strategies preserves payoffs and subgame perfection.
- [x] Prove [self-generation and indifference on support](GameTheoryLib/Repeated/Discounted/BehavioralGeneration.lean),
  [independent mixed minmax attainment and two-player minimax](GameTheoryLib/Repeated/Discounted/MixedMinmax.lean)
  and the [lower bound for every behavioral SPE](GameTheoryLib/Repeated/Discounted/MixedIncentives.lean).
- [x] Use [realized-action compensation](GameTheoryLib/Repeated/Discounted/MixedBlock.lean)
  and fixed-length punishments to prove the [mixed-minmax folk theorem](GameTheoryLib/Repeated/Discounted/MixedFolk.lean).
  Full dimension and strict individual rationality suffice even on the lower boundary.
- [x] [Separate pure and behavioral payoffs, and independent and privately correlated punishments](GameTheoryLib/Examples/Repeated/MixedMinimaxPunishment.lean).

**Plan & Read.** [Implementation plan and proof notes](plans/10B2.md).
`[MS06]` §§2.1.3–2.1.4, 2.7.1, 3.2.4 and 3.8, `[FM86]` and `[FM91]`.

### 10C Imperfect public monitoring

- [x] Define [public plans](GameTheoryLib/Repeated/PublicMonitoring/Strategies.lean).
  Prove [public best replies](GameTheoryLib/Repeated/PublicMonitoring/BestReply.lean),
  the [one-shot test against private deviations](GameTheoryLib/Repeated/PublicMonitoring/Deviation.lean)
  and [equivalence with behavioral SPE under perfect monitoring](GameTheoryLib/Repeated/PublicMonitoring/Perfect.lean).
- [x] Prove [self-generation and factorization](GameTheoryLib/Repeated/PublicMonitoring/SelfGeneration.lean)
  with and without finite public lotteries, [compactness](GameTheoryLib/Repeated/PublicMonitoring/Compact.lean),
  [iteration from the feasible hull](GameTheoryLib/Repeated/PublicMonitoring/Iteration.lean)
  and [discount comparison and local self-generation](GameTheoryLib/Repeated/PublicMonitoring/Discount.lean).
- [x] Prove [Blackwell monotonicity with public correlation](GameTheoryLib/Repeated/PublicMonitoring/BlackwellOrder.lean).
  Solve the grim and forgiving incentives and exhibit strict payoff-set inclusion
  in the [noisy prisoners' dilemma](GameTheoryLib/Examples/Repeated/NoisyPrisonersDilemma.lean).

**Plan & Read.** [Implementation plan and proof notes](plans/10C.md).
`[MS06]` §§7.1–7.4, `[APS90]` and `[Kan92]`.

### 10D Public monitoring folk theorem

- [x] Prove [half-space bounds](GameTheoryLib/Repeated/PublicMonitoring/HalfSpace.lean)
  for every discount, including with finite public lotteries. The bounding
  set is compact, convex, feasible and weakly individually rational.
- [x] Prove [local self-generation and Hausdorff convergence](GameTheoryLib/Repeated/PublicMonitoring/Limit.lean)
  by [approximation from within](GameTheoryLib/MathlibExtras/ConvexApproximation.lean).
  Every compact subset of the interior is eventually sustainable without a lottery.
- [x] Derive [orthogonal transfers from rank](GameTheoryLib/Repeated/PublicMonitoring/Rank.lean)
  by [interpolating expectations](GameTheoryLib/MathlibExtras/SignalInterpolation.lean).
  Prove the [stage Nash and mixed minmax versions of the folk theorem](GameTheoryLib/Repeated/PublicMonitoring/FolkTheorem.lean).
- [x] [Compare pooled and named failures](GameTheoryLib/Examples/Repeated/NoisyPrisonersDilemma.lean)
  in the noisy prisoners' dilemma. Prove a binary welfare bound for arbitrary
  mixtures and full pairwise rank for the three-signal refinement.

**Plan & Read.** [Implementation plan and proof notes](plans/10D.md).
`[MS06]` §§8.1, 8.4, 9.1–9.2 and 9.4, `[FL94]` and `[FLM94]`.

### 10E1 Private monitoring

- [x] Define [joint private experiments and behavioral strategies](GameTheoryLib/Repeated/PrivateMonitoring/Strategies.lean)
  and [local automata](GameTheoryLib/Repeated/PrivateMonitoring/Automaton.lean)
  with each player's own action and signal history.
- [x] Prove [belief-free verification by one-shot deviations](GameTheoryLib/Repeated/PrivateMonitoring/BeliefFree.lean)
  against arbitrary private strategies. Each player's value is independent
  of their own state.
- [x] For two players, prove [strong self-generation](GameTheoryLib/Repeated/PrivateMonitoring/SelfGeneration.lean)
  and an [exact characterization by bounded sequences of menus](GameTheoryLib/Repeated/PrivateMonitoring/Factorization.lean)
  without public lotteries.
- [x] Exhibit a [three-player belief-free plan with a nonproduct payoff range](GameTheoryLib/Examples/Repeated/PrivatePayoffRange.lean)
  even though every tuple of states is reached with positive probability.
- [x] Prove [convexification within a regime and comparison of marginal experiments](GameTheoryLib/Repeated/PrivateMonitoring/BlackwellOrder.lean).
  Holding the marginal laws fixed preserves the two-player payoff set.
- [x] Solve the full-action regime in a [privately monitored prisoners' dilemma](GameTheoryLib/Examples/Repeated/PrivatePrisonersDilemma.lean).
  Derive the sharp cutoff, a finite implementation and a partial folk
  theorem for accurate, possibly correlated reports.

**Plan & Read.** [Implementation and handoff notes](plans/10E1.md).
`[MS06]` §12.2 and §§14.1–14.2, `[EV02]` §3 and `[EHO05]` §§2–3, 6.

### 10E2 Stochastic-game folk theorems

- [x] Connect [normalized public plans](GameTheoryLib/Repeated/StochasticFolk/Plan.lean)
  to the stationary values of 5G. Prove [one-shot verification](GameTheoryLib/Repeated/StochasticFolk/Verification.lean)
  against behavioral deviations and [pure self-generation](GameTheoryLib/Repeated/StochasticFolk/SelfGeneration.lean)
  indexed by the next physical state.
- [x] Attain the [pure dynamic minmax](GameTheoryLib/Repeated/StochasticFolk/Minmax.lean)
  with stationary policies and prove [convergence as patience increases](GameTheoryLib/Repeated/StochasticFolk/SecurityLimit.lean)
  by [finite Markov chain decomposition](GameTheoryLib/MathlibExtras/MarkovLimit.lean).
- [x] Use [public stopping rules](GameTheoryLib/Repeated/StochasticFolk/Renewal.lean)
  and [player-specific punishments](GameTheoryLib/Repeated/StochasticFolk/Punishment.lean)
  to sustain [stationary targets and targets feasible from every state](GameTheoryLib/Repeated/StochasticFolk/FolkTheorem.lean).
  Prove the [communicating and irreducible cases](GameTheoryLib/Repeated/StochasticFolk/Communication.lean),
  including the one-state test for interior targets under irreducibility.
- [x] In a [stochastic prisoners' dilemma](GameTheoryLib/Examples/Repeated/StochasticPrisonersDilemma.lean),
  verify a profitable deviation against unconditional cooperation and sustain
  its payoff in equilibrium for sufficiently high discounts.

**Plan & Read.** [Implementation and handoff notes](plans/10E2.md).
`[MS06]` §§5.5 and 5.7, especially Propositions 5.7.3–5.7.5 and p. 199.

### 10F Games with a fixed number of rounds

- [x] Play the same game `T` times, with the average payoff. [In every equilibrium](GameTheoryLib/Repeated/Finite/Defs.lean),
  each player gets at least the minmax value (`pureMinmax_le_payoff`). If no equilibrium of the stage game gives anybody
  more than this, then every equilibrium plays an equilibrium of the stage game in each round (`isNashEquilibrium_play`).
- [x] **The folk theorem for many rounds.** For each player, let the stage game have an equilibrium that is better than the
  minmax value. If there are enough rounds, then [every feasible payoff that gives everybody at least the minmax value](GameTheoryLib/Repeated/Finite/FolkTheorem.lean)
  is almost the payoff of an equilibrium (`folk`). One number of rounds is enough for all these payoffs.
- [x] In the repeated prisoners' dilemma, [nobody ever cooperates](GameTheoryLib/Examples/Repeated/FixedHorizon.lean). In
  the game of chicken, both players can get almost the payoff of full cooperation.

**Plan & Read.** [Implementation plan](plans/10F.md). `[MSZ20]` §§13.3 and 13.4 (historical: `[BK85]`).

### 10G Repeated games without a known end

- [x] [Two notions of equilibrium](GameTheoryLib/Repeated/LongRun/Defs.lean) for average payoffs. In a long-run equilibrium, no
  deviation is better in the limit. In a uniform equilibrium, the same number of rounds is enough for all deviations. A
  uniform equilibrium is almost an equilibrium of every long game (`IsUniformEquilibrium.eventually_le`), and of the
  discounted games with patient players (`IsUniformEquilibrium.eventually_payoffAt_le`).
- [x] **The folk theorem for the long run.** Every feasible payoff that gives everybody at least the minmax value is
  [the payoff of a uniform equilibrium](GameTheoryLib/Repeated/LongRun/FolkTheorem.lean) (`exists_isUniformEquilibrium`). If the
  set of feasible payoffs is closed, then there are no other payoffs (`exists_isLongRunEquilibrium_iff`).
- [x] [If the averages of a bounded sequence converge](GameTheoryLib/MathlibExtras/AbelAverage.lean), then its discounted averages have the
  same limit (`tendsto_discountedAverage`).
- [x] [Punishments that come later and later](GameTheoryLib/Examples/Repeated/LatePunishment.lean) give a long-run equilibrium that is not
  uniform.

**Plan & Read.** [Implementation plan](plans/10G.md). `[MSZ20]` §§13.5 and 13.8.

### 10H One plan for all patient players or for all long games

- [x] **Patient players.** [One plan](GameTheoryLib/Repeated/LongRun/ExactEquilibrium.lean) is an equilibrium for all discount factors
  close to one, and nobody gains anything from a deviation. Every feasible payoff that gives everybody more than the minmax value is
  the limit of the payoffs of such a plan (`exists_forall_patient_isNashEquilibrium`).
- [x] **Long games.** Let one plan be an equilibrium for every large number of rounds. Then from some round on, each
  round is an equilibrium of the stage game (`eventually_isNashEquilibrium_play`). For finitely many action profiles, the payoffs of such plans are the
  mixtures of the equilibrium payoffs of the stage game (`exists_forall_long_isNashEquilibrium_iff`).

**Example.** In the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/OnePlan.lean), one plan lets all patient players cooperate. A plan for
all long games gives them only the payoffs of mutual defection.

**Plan & Read.** [Implementation plan](plans/10H.md). `[MSZ20]` §13.8.

### 10I Power control again and again

This continues the power control of 2K. The same transmitters share a channel in every round. After each round, the game stops with a fixed
probability. The users only see the total power at the receiver.

- [x] **The exact condition.** All users keep [lower powers](GameTheoryLib/Examples/Repeated/PowerCooperation.lean) because a deviation ends the
  agreement for all time. This is a subgame-perfect equilibrium if and only if the probability to stop is small enough
  (`PowerControl.isSubgamePerfect_grimPlan_iff`).
- [x] **The condition of the book.** It is stronger than necessary (`PowerControl.isSubgamePerfect_grimPlan_of_le`).
- [x] **Patient users.** If the agreement is different from the equilibrium of one round, then patient users can keep it
  (`PowerControl.exists_isSubgamePerfect_grimPlan`).

**Example.** The users must [remember a deviation](GameTheoryLib/Examples/Repeated/PowerForgiveness.lean). If they only look at the last round, then one
user can end the punishment too early.

**Plan & Read.** [Implementation plan](plans/10I.md). `[LT11]` §7.6.1 with the [errata](plans/LT11-errata.md#repeated-power-control).

### 10J Power control with changing channels

In 10I, the channels never change. Here they can change from round to round. A user with a good channel wins more in this round. So the users play the same
game, but for different stakes.

- [x] **[Changing stakes](GameTheoryLib/Repeated/Discounted/ChangingStakes.lean).** All players keep an agreement until somebody deviates. Then they play a
  Nash equilibrium of one round for all time. The worst case is a deviation at the highest stakes, followed by a punishment at the lowest stakes. The
  agreement is stable for all stakes between two limits if and only if it is stable in this case
  (`RepeatedGame.forall_isSubgamePerfectWith_iff`).
- [x] **[Channels](GameTheoryLib/Examples/Repeated/PowerFading.lean).** This gives the exact condition for power control
  (`PowerControl.forall_isSubgamePerfectWith_grimPlan_iff`). The condition of the book is stronger than necessary
  (`PowerControl.isSubgamePerfectWith_grimPlan_of_le`).

**Example.** Two users stop after each round with the probability $1/10$. They keep the agreement if the gains change by the factor $10$, but not always
for the factor $15$ (`PowerControl.strong_channels`). The condition of the book already fails for the factor $2$.

**Plan & Read.** [Implementation plan](plans/10J.md). `[LT11]` §7.6.2 with the [errata](plans/LT11-errata.md#repeated-power-control).

### 10K Credible threats in a fixed number of rounds

In 10F, the players threaten each other with punishments. But would they really carry them out? In a *subgame-perfect* plan, they do: the plan is still an equilibrium after each history.

- [x] **[How to check a plan](GameTheoryLib/Repeated/Finite/SubgamePerfect.lean).** It is enough to know what each player gets from now on, and to look at one deviation (`isSubgamePerfectFor_of_value`).
- [x] **[No credible threat](GameTheoryLib/Repeated/Finite/SubgamePerfect.lean).** If all equilibria of the stage game give the same payoffs, then a subgame-perfect plan plays an equilibrium of the stage game after each history (`IsSubgamePerfectFor.isNashEquilibrium_action`).
- [x] **[The folk theorem with credible threats](GameTheoryLib/Repeated/Finite/CredibleFolk.lean).** For each player, let the stage game have a good and a bad equilibrium. If there are enough rounds, then every feasible payoff that gives everybody at least the payoff of the own bad equilibrium is almost
  the payoff of a subgame-perfect plan (`folk_subgamePerfect`).

**Examples.** In the [game of chicken](GameTheoryLib/Examples/Repeated/FixedHorizon.lean), almost full cooperation is possible with credible threats. Two stations [forward, drop, or jam](GameTheoryLib/Examples/Repeated/ForwardOrJam.lean) packets. They can forward almost all packets in an equilibrium, but only because of
threats that nobody would carry out. In a subgame-perfect plan, they drop all packets.

**Plan & Read.** [Implementation plan](plans/10K.md). `[LT11]` §3.2.3, `[MSZ20]` §13.4 (historical: `[BK85]`).

### 10L Reputation

A patient player meets a new opponent at each date. The opponents see all earlier actions, but not the *type* of the patient player. The normal type wants a large payoff, and another type always plays the same action $u$. Its probability $\mu$ can be very small. All other types can play in any way.

- [x] **[Few surprises](GameTheoryLib/Repeated/IncompleteInformation/Reputation.lean).** If the patient player always plays $u$, then the opponents give $u$ a probability of at most $\zeta$ at no more than $\log \mu / \log \zeta$ dates (`ReputationGame.finite_surprises`).
- [x] **[The reputation bound](GameTheoryLib/Repeated/IncompleteInformation/Reputation.lean).** Let $v$ be the least payoff from $u$ against best replies to $u$, and let $m$ be the least payoff from $u$. In each Nash equilibrium, the normal type gets at least $\delta^k v + (1 - \delta^k) m$. The number $k$ does not depend on the discount factor $\delta$ or on the equilibrium (`ReputationGame.exists_forall_bound`).
- [x] **[Patient players](GameTheoryLib/Repeated/IncompleteInformation/Reputation.lean)** get almost $v$ or more in each equilibrium, as if they could promise to play $u$ (`ReputationGame.exists_forall_le_longPayoff`).

**Example.** [A shop](GameTheoryLib/Examples/Repeated/HonestShop.lean) chooses between good and bad work. If the customers know that the shop is not honest, then bad work forever is an equilibrium with the payoff $1$. If the shop may be honest, then a patient shop gets almost $2$ in each equilibrium. There is also an equilibrium with exactly $2$.

**Plan & Read.** [Implementation plan](plans/10L.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[MS06]` §§15.1–15.3.

### 10M The chain store

A store meets one possible competitor in each of $N$ periods. After an entry, the store concedes or fights. A fight costs $1$, and no entry brings $a > 1$. A competitor gets $b$ if the store concedes, and $b - 1 < 0$ in a fight. All results are in [one file](GameTheoryLib/Examples/Repeated/ChainStore.lean).

- [x] **The paradox.** If everybody knows this, then each competitor enters and the store always concedes, for each $N$ (`ChainStore.eq_of_no_doubt`).
- [x] **The equilibrium of Kreps and Wilson.** With the probability $p$, the store is strong and likes to fight. We give a perfect Bayesian equilibrium for each $N$ (`ChainStore.isPerfectBayesian`).
- [x] **Entry starts late.** As long as $n$ periods remain with $b^n < p$, nobody enters (`ChainStore.enter_eq_zero`). So a weak store gets $a$ in all periods but the last ones (`ChainStore.le_payoff_weak`).
- [x] **A mistake in the chapter.** An indifferent competitor must enter with the probability $1 - 1/a$, not $1/a$ (`ChainStore.eq_of_isOptimal`).

**Plan & Read.** [Implementation plan](plans/10M.md) · [Consumer tests](tests/Examples/RepeatedConsumer.lean) · `[Wil92]` §4 with the [errata](plans/HGT-errata.md#when-a-competitor-is-indifferent).

### 10N Reputation with noisy signals

As in 10L, a patient player with a secret type meets a new opponent at each date. But now the opponents only see random signals, and some type always plays the same *mixed* action $\alpha$. Its probability is $\mu > 0$.

- [x] **[Information and payoffs](GameTheoryLib/Repeated/IncompleteInformation/NoisyReputation.lean).** Let $\alpha$ give at least $v - C d$, if the opponents make a forecast of the signal with the relative entropy $d$. Then the normal type gets at least $v - C (1 - \delta) \log (1/\mu)$ in equilibrium (`NoisyReputationGame.le_longPayoff_always`).
- [x] **[Patient players](GameTheoryLib/Repeated/IncompleteInformation/NoisyReputation.lean)** get almost the payoff of $\alpha$ against opponents who predict the signals correctly, in each Nash equilibrium (`NoisyReputationGame.exists_forall_le_longPayoff`).

**Example.** [A shop with reviews](GameTheoryLib/Examples/Repeated/ShopReviews.lean) has the payoffs of the shop in 10L. The customers only see reviews, which can be wrong. If some shops do good work in a share $x > 1/2$ of all cases, then a patient shop gets almost $3 - x$. This can be more than the payoff $2$ of a shop that always does good work.

**Plan & Read.** [Implementation plan](plans/10N.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[MS06]` §15.4.

### 10O A little irrationality makes players cooperate

In the prisoners' dilemma with a fixed number of rounds, rational players never cooperate (10F). This changes if each player can be *stubborn* with a small probability. A stubborn player cooperates until somebody defects.

- [x] **[Cooperation until the last round](GameTheoryLib/Repeated/Finite/TriggerTypes.lean).** Rational players imitate the stubborn ones, whoever is stubborn (`FinitelyRepeated.play_plans`). Only in the last round, they play their best action (`FinitelyRepeated.play_plans_last`).
- [x] **[When this is an equilibrium](GameTheoryLib/Repeated/Finite/TriggerTypes.lean).** The gain from leaving the plan once must not be larger than the gain from stubborn opponents in the last round. This does not depend on the number of rounds (`FinitelyRepeated.isBayesianEquilibrium_imitation_iff`). There can be any number of players, and their types can be correlated.

**Example.** In the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/StubbornPrisoners.lean) with the payoffs $6, 5, 1, 0$, the plan is an equilibrium if and only if each player is stubborn with a probability of at least $1/5$.

**Plan & Read.** [Implementation plan](plans/10O.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[Gea94]` §12.

### 10P Strong threats in a fixed number of rounds

In 10K, a player who deviates gets a bad equilibrium of the stage game. So nobody gets less than in this equilibrium. Benoît and Krishna showed that stronger threats are also credible, if there are enough rounds.

- [x] **[Simple plans](GameTheoryLib/Repeated/Finite/PenalCodes.lean).** There is a main path and a punishment path for each player, and they depend on the number of rounds that are left. It is enough to check one deviation from each path (`FinitelyRepeated.exists_isSubgamePerfectFor_of_deters`).
- [x] **[The theorem of Benoît and Krishna](GameTheoryLib/Repeated/Finite/MinmaxFolk.lean).** Each player has two equilibria of the stage game with different payoffs, and no two players have equivalent utilities. Then, for many rounds, each feasible payoff vector above the minmax values is almost the payoff of a subgame-perfect plan (`FinitelyRepeated.folk_subgamePerfect_minmax`).

**Example.** In a [game with two equilibria](GameTheoryLib/Examples/Repeated/SevereThreats.lean), each equilibrium gives both players at least $4$, but the minmax value is $1$. If there are enough rounds, then both players can get almost $2$, or almost $13$.

**Plan & Read.** [Implementation plan](plans/10P.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[MS06]` §4.4.

### 10Q Small gains do not matter

In a prisoners' dilemma with a fixed number of rounds, nobody cooperates in an equilibrium. But in a long game, the gain from the last round is small. Now a player only deviates for a gain of more than $\varepsilon$.

- [x] **[Two conditions](GameTheoryLib/Repeated/Finite/AlmostPerfect.lean).** The gain is measured in the payoff of the whole game, or in the payoff of the remaining rounds. The second condition is stronger. Without discounting, both allow cooperation (`RepeatedGame.exists_isExAntePerfect`, `RepeatedGame.exists_isContemporaneousPerfect`). With discounting and a small $\varepsilon$, the second condition excludes it for each number of rounds (`RepeatedGame.IsContemporaneousPerfect.action_eq`).
- [x] **[Long games and the infinite game](GameTheoryLib/Repeated/Finite/LongHorizon.lean).** With discounting, a profile is a subgame-perfect equilibrium of the infinite game if and only if it is a limit of almost perfect profiles for longer and longer games (`RepeatedGame.isSubgamePerfect_iff_exists_tendsto`). This is a theorem of Fudenberg and Levine.

**Example.** In the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/LastRoundTemptation.lean), both players work in all $T$ rounds if a gain of $1/T$ does not matter.

**Plan & Read.** [Implementation plan](plans/10Q.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[MS06]` §4.5.

### 10R Agreements that nobody wants to renegotiate

A threat can be a subgame-perfect equilibrium and still be bad for all players. After a deviation, they would rather forget about it and start again. In a weakly renegotiation-proof equilibrium, this does not happen: for no two histories, all players prefer what follows after the first one.

- [x] **[Good punishments](GameTheoryLib/Repeated/Discounted/Renegotiation.lean).** A profile can be played forever if each player can be punished in such a way that the others do not lose. This works for each large discount factor (`RepeatedGame.eventually_isWeaklyRenegotiationProof`).
- [x] **They are necessary.** For two players and finitely many actions, each weakly renegotiation-proof equilibrium needs such punishments (`RepeatedGame.IsWeaklyRenegotiationProof.exists_punishment`). The book refers to Farrell and Maskin for the proof, and our proof is our own.

**Examples.** In the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/PaidPenance.lean), a player who shirked works once while the other player shirks, and then all is forgiven. This works for $\delta \ge 1/3$. To shirk forever is not renegotiation proof. In the product-choice game, a firm cannot always offer high quality in such an equilibrium.

**Plan & Read.** [Implementation plan](plans/10R.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[MS06]` §4.6.2.

### 10S Renegotiation for a fixed number of rounds

If the number of rounds is fixed, then backward induction shows which plans survive renegotiation. In each round, the players only accept a plan if no other possible plan is better for everybody, and the later rounds follow the same rule.

- [x] **[The possible payoffs](GameTheoryLib/Repeated/Finite/Renegotiation.lean).** They are defined by backward induction (`StrategicGame.renegotiationSums`), and they come from subgame-perfect plans (`StrategicGame.exists_isSubgamePerfectFor_of_mem`).
- [x] **[Efficient limits](GameTheoryLib/Repeated/Finite/RenegotiationLimit.lean).** Let the sets of average payoffs converge for two players. If the limit has at least two points, then all its points are efficient (`StrategicGame.IsRenegotiationLimit.not_forall_lt_of_ne`). This is also true if the best equilibrium payoffs of the two players are not feasible at the same time (`StrategicGame.IsRenegotiationLimit.not_forall_lt_of_notMem`). Our proof is shorter than the proof in the book.

**Example.** In a [game with three equilibria](GameTheoryLib/Examples/Repeated/OscillatingHorizon.lean), the possible payoffs change between even and odd numbers of rounds. The average payoffs converge to $(5, 5)$, although $(7, 7)$ is feasible.

**Plan & Read.** [Implementation plan](plans/10S.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[MS06]` §4.6.1.

### 10T Agreements that no other agreement can replace

In 10R, the players only compare the parts of one plan. But they could also agree on a new plan. A strongly renegotiation-proof equilibrium survives this too: after no history, another weakly renegotiation-proof equilibrium is better for all players.

- [x] **[Efficient plans](GameTheoryLib/Repeated/Discounted/StrongRenegotiation.lean).** If all continuation payoffs are efficient, then no other plan can replace them (`RepeatedGame.IsWeaklyRenegotiationProof.isStronglyRenegotiationProof`).
- [x] **A new agreement after each punishment.** Two players have compact sets of actions and continuous payoffs. An efficient profile can be played forever if each player has a worst efficient agreement with a good punishment before it. This works for each large discount factor (`RepeatedGame.eventually_isStronglyRenegotiationProof`).

**Examples.** In the prisoners' dilemma, the penance of 10R is strongly renegotiation proof. In a [game with four actions](GameTheoryLib/Examples/Repeated/NoLastingAgreement.lean), no such equilibrium exists for $\delta = 1/5$: each agreement has a threat that another agreement replaces.

**Plan & Read.** [Implementation plan](plans/10T.md) · [Consumer tests](tests/RepeatedConsumer.lean) · `[MS06]` §4.6.2.

---

## Completion checks

For each implementation subphase, follow [ARCHITECTURE.md](ARCHITECTURE.md),
[REFERENCES.md](REFERENCES.md), [AGENTS.md](AGENTS.md), and
[CONTRIBUTING.md](CONTRIBUTING.md).

1. Document assumptions in Lean, ending textbook/paper theorem docstrings with
   `Reference: <Author>, *<Title>* (<edition or year>), <section or theorem>.`
   Prove the main result and example without `sorry`, warnings, or new axioms.
2. Export reusable theory through the pillar umbrella and
   [GameTheoryLib.lean](GameTheoryLib.lean), and examples through
   [GameTheoryLib/Examples.lean](GameTheoryLib/Examples.lean). Exercise the public
   result in the matching pillar suite under `tests/` (keeping
   [tests/Consumer.lean](tests/Consumer.lean) as a concise quickstart), list
   the headline theorem in [Audit.lean](Audit.lean), and add curated landmark
   definitions/theorems to `blueprint/src/`.
3. Tick the subphase (linking the proved result and example), update
   [ROADMAP.md](ROADMAP.md) (plus the pillar topic summary in
   [README.md](README.md) and module tree in [ARCHITECTURE.md](ARCHITECTURE.md)
   when adding modules), and record any new dependency or assumption that
   affects the next subphase.
4. Run `node check.mjs` and `git diff --check` (if you make doc-only edits
   afterward, re-run `node check.mjs --site` and `git diff --check`).
