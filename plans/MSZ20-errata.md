# MSZ20 · Errata and proof notes

These are GameTheoryLib's working notes on Maschler, Solan & Zamir, *Game
Theory*, 2nd edition, Cambridge University Press (2020). “Proved” refers to the
Lean statement or counterexample. Numbers and pages follow the printed book.
Only §§9.4, 10.5, 13.6–13.8, 14.1–14.8, 16.6, 18.8 and 18.9 and the exercises that these notes and the Lean files cite were read with these
notes in mind, for the Lean formalizations of [Bayesian games](5L.md), of [games without a common prior](5Q.md), of [approachability](5B.md), of
[repeated games with incomplete information](5H.md), of [repeated games with discounting](10B1.md), of [bargaining](8.md#8l-the-properties-of-the-nash-solution) and of
[network games](8.md#8j-network-games).

Blackwell's Theorem 14.14 stands. The library proves it for every B-set, and Theorem 14.24 for convex
targets.

| Finding | Printed book | Status |
|---|---|---|
| [Example 9.55](#example-955) | (9.101), p. 371 | Profit corrected in Lean, conclusions stand |
| [Example 10.41](#example-1041) | p. 420 | Two payoffs corrected in Lean, equilibrium stands |
| [Theorem 13.26](#theorem-1326) | p. 555 | Missing assumption for three or more players, counterexample proved for pure strategies, repaired theorems proved |
| [Target inside a ball](#target-inside-a-ball) | Proof of Theorem 14.14, p. 589 | Missing step, counterexample and repaired theorem proved |
| [Cross-references](#cross-references) | pp. 588, 597, 602 and 615–627 | Misprints |
| [Proposition 14.36](#proposition-1436) | p. 603 | Misprints, not in Lean |
| [Exercise 14.29 (d)](#exercise-1429-d) | p. 622 | False for $p\ne1/2$, counterexample proved, corrected set |
| [Exercise 14.33 (k)](#exercise-1433-k) | p. 627 | Misprint, corrected in Lean |
| [Exercise 14.33 (o)](#exercise-1433-o) | p. 627 | Holds up to every $\varepsilon>0$. Proved for a strategy that depends on $\varepsilon$ |
| [Example 16.25](#example-1625) | p. 691 | The solution is not efficient, another example proved |
| [Theorem 18.69](#theorem-1869) | p. 774 | Needs a condition on the sign of the worths, corrected theorem proved |
| [Theorem 21.25](#theorem-2125) | p. 864 | Needs a nonempty collection, small gap |
| [Exercise 21.27](#exercise-2127) | p. 895 | False for the nucleolus, counterexample proved, proved for the prenucleolus |

## Example 9.55

If the cost of Manufacturer 2 is known to both firms, (9.101) and the table give Manufacturer 1 the expected
profit $1/8$. The profits in the two cases are $(5/12)^2$ and $(1/4)^2$, and their mean is $17/144$. This is less than
$1/8$, but still more than $1/9=16/144$. So all comparisons in the example stand.

[PrivateCost.lean](../GameTheoryLib/Examples/Information/PrivateCost.lean) proves the value $17/144$
(`equilibriumPayoff_costs`). It also proves the comparisons for all pairs of costs in $[0,3/2]$
(`uninformed_le_private` and `private_le_public`). There the firms are exchanged.

## Example 10.41

In the last state, Player 2 gets $56/45$ in the equilibrium, not $70/45$. This is $\tfrac25\cdot\tfrac79\cdot1+\tfrac35\cdot\tfrac79\cdot2$. So the
second type of Player 2 expects $\tfrac45\cdot\tfrac4{45}+\tfrac15\cdot\tfrac{56}{45}=\tfrac8{25}$, not $86/225$. The equilibrium and the other expected
payoffs are correct. [IncompatibleBeliefs.lean](../GameTheoryLib/Examples/Information/IncompatibleBeliefs.lean) proves the four values
(`interimPayoff_profile`).

## Theorem 13.26

The folk theorem for subgame-perfect equilibria and patient players only asks for one feasible payoff vector in which every player
gets more than the minmax value. This is enough for two players, but not for three.

Let three players choose between two actions. If all choose the same action, then each gets one, and otherwise each gets zero. Two
players can choose different actions, so the minmax values are zero. The payoff vector $(1,1,1)$ satisfies the assumption. But in
each situation, some player gets at least $\tfrac14$ in the current round with the better one of the two actions. All players have the
same payoffs, so each subgame-perfect equilibrium gives each player at least $\tfrac14$, for each discount factor. Hence no equilibrium
comes close to $(\tfrac18,\tfrac18,\tfrac18)$. This game is from Fudenberg and Maskin (1986), see `[MS06]` §3.4.1.

[MinimaxVsNashReversion.lean](../GameTheoryLib/Examples/Repeated/MinimaxVsNashReversion.lean) proves this for pure strategies
(`three_spe_lower_bound` and `three_counterexample`), where the bound is even one. The bound $\tfrac14$ for mixed strategies is from
`[MS06]` and not in Lean.

**Repair.** For three or more players, one needs rewards that can punish each player alone. It is enough that the set of feasible payoffs
has interior points, or that no two players have equivalent payoffs. The library proves both versions for pure actions
([NonEquivalentUtilities.lean](../GameTheoryLib/Repeated/Discounted/NonEquivalentUtilities.lean)), and the first one also for mixed
actions ([MixedFolk.lean](../GameTheoryLib/Repeated/Discounted/MixedFolk.lean)).

## Target inside a ball

Let $M\ge1$ bound the norms of the payoffs. The proof of Theorem 14.14 assumes that the target $C$ lies in
the ball $B$ of radius $M$ around 0 and refers to Theorem 14.6: $C$ is approachable if and only if
$C\cap B$ is. But the strategy in the proof needs a B-set, and $C\cap B$ need not be one if $C$ is.

Here a B-set is meant as in the printed Definition 14.12 (p. 587). Its condition is only about the points
$x\in F\setminus C$, where $F$ is the convex hull of the payoffs. This is enough for the proof, because all
average payoffs lie in $F$. One could also ask for the condition at every $x\notin C$. The example below is
not a B-set in that stronger sense: at $x=(-1,0)$ the closest point is $z$, and both payoffs lie on the
wrong side. So it only concerns the printed definition.

For example, let Player 1 choose between the payoffs $(-4,0)$ and $(0,4)$, whatever Player 2 does. Let
$M=4$, and let $C$ consist of $y=(-3,4)$, $z=(0,-1)$ and $m=(-1,3)$. The set $F$ consists of the points
$x_t=(t-4,t)$ with $0\le t\le4$.

- For $t\le1/2$ the point $y$ is a closest point of $C$ to $x_t$. The payoff $(0,4)$ lies on the far
  side of the hyperplane through $y$ in Definition 14.12, because
  $\langle y-x_t,(0,4)-y\rangle=3(1-t)>0$.
- For $t>1/2$ the closest point is $m$, which lies in $F$, between the two payoffs. So one of the payoffs
  lies on the far side, and $C$ is a B-set.
- The norm of $y$ is 5, so $C\cap B$ does not contain $y$. The closest point of $C\cap B$ to
  $x_0=(-4,0)$ is $z$. Both payoffs lie strictly on the near side of the hyperplane through $z$, because
  $\langle z-x_0,(0,4)-z\rangle=-5$ and $\langle z-x_0,(-4,0)-z\rangle=-17$. So $C\cap B$ is not a B-set.

The set $C\cap B$ is still approachable, because Player 1 can reach $m$ by mixing the two payoffs. So
it also shows that an approachable set need not be a B-set, as in Exercise 14.15 (p. 618). All of this is
proved in [TruncatedTarget.lean](../GameTheoryLib/Examples/Repeated/TruncatedTarget.lean).

One repair is to choose $M$ larger. Fix $c\in C$. If the payoffs have norm at most $M_0$, the points of $C$
closest to a point of $F$ have norm at most $2M_0+\lVert c\rVert$. With this value as $M$, or 1 if it
is smaller, the set $C\cap B$ has the same closest points, so it is a B-set if $C$ is. Only the constant
in Lemma 14.15 changes.

The Lean proof works without the ball. Fix $z\in C$, and let $M$ now bound the distances from $z$ to the
payoffs. The average payoffs are within $M$ of $z$, so their closest points in $C$ are within $M$ of them,
and every payoff is within $3M$ of these points. The proof of Lemma 14.15 then gives
$`\mathbb E\,d_t^2\le9M^2/t`$. This is `IsBSet.exists_forall_integral_sq_infDist_le` in
[BSet.lean](../GameTheoryLib/Repeated/Approachability/BSet.lean), and Theorem 14.14 is
`IsBSet.isApproachable`. The target need not be closed. For convex targets the constant is $4M^2$, because
the projection does not increase distances (`Steers.integral_sq_infDist_le` in
[Steering.lean](../GameTheoryLib/Repeated/Approachability/Steering.lean)).

## Cross-references

On p. 588, the text after Remark 14.13 refers to Figure 4.7. This is Figure 14.7. On p. 597, the example
called 14.14 (Continued) continues Example 14.4. On p. 602, the proof of Theorem 14.33 exchanges two
equations: (14.76) is the guarantee of Player 1 and gives the lower bound, and (14.77) is the
guarantee of Player 2 and gives the upper bound.

There are more such misprints.

- On p. 588, the conditions (a) and (b) of Definition 14.12 are the conditions 1 and 2.
- On p. 615, the general result of Aumann and Maschler is Exercise 14.33, not 14.31.
- In Exercise 14.5 (a) on p. 616, the set in the ball is approachable by the same player, not by the
  other one. Compare Theorem 14.6.
- In Exercise 14.12 on p. 617, the convex sets are $C_1$ and $C_2$, not $C_2$ and $C_2$.
- In Exercise 14.22 on p. 620, $H_2(q)$ should be $R_2(q)$.
- In Exercise 14.33 (f) on p. 627, Corollary 14.26 needs a compact set, but $M_z$ is unbounded. The version
  in Exercise 14.23, with an infimum, applies.

## Proposition 14.36

The proposition is about a Player 2 who ignores the past actions of Player 1. The sets of strategies are
therefore $\mathcal B_1$ and $`\mathcal B_2^*`$, and not $`\mathcal B_1^*`$ and $\mathcal B_2$. For the printed sets,
Proposition 14.35 gives the value $1/4$. In (14.82) and (14.83), the sum over $t$ is missing in the second
expectation.

## Exercise 14.29 (d)

The exercise asks to prove that Player 2 can approach the box $C$ with the corners $(0,0)$ and
$`((1-p)/2,\,p/2)`$. This holds only for $p=1/2$. Let Player 1 always play $T$ with probability
$x=(1/2+1-p)/2$. If Player 2 plays $L$ with probability $y$, the expected payoffs are $xy$ and
$(1-x)(1-y)$. If they were at most $(1-p)/2$ and $p/2$, then $(p-1/2)^2\le0$. For $p=1/4$ and $x=5/8$, they
need $y\le3/5$ and $y\ge2/3$.

The corner $`((1-p)^2,\,p^2)`$ works. It gives the tangent of $p(1-p)$, and Player 2 can approach the box
below it. Then (c) and (e) hold as printed, with the value $p(1-p)$. The corner in Exercise 14.31 is the
tangent for its own game, so this is an isolated slip.

[HiddenState.lean](../GameTheoryLib/Examples/Repeated/HiddenState.lean) proves the counterexample
(`not_isApproachable_of_subset_below`). For the corrected corner, it proves that every mixture has a
response among the vectors below the corner (`isResponsive_below`), so this larger set is approachable.

## Exercise 14.33 (k)

The right-hand side of (14.137) is $\langle\hat q,z\rangle$, and not $\langle q,z\rangle$. The Lean proof of
`isResponsive_costVector` in
[Uninformed.lean](../GameTheoryLib/Repeated/IncompleteInformation/Uninformed.lean) uses the normalized
weights $\hat q$.

## Exercise 14.33 (o)

The strategy that approaches $M_{z_0}$ guarantees $`(\mathrm{cav}\,w)(p)+\varepsilon`$ for every
$\varepsilon>0$, so it is optimal in the sense of Definition 14.28. It need not guarantee
$`(\mathrm{cav}\,w)(p)`$ itself, and in the game of §14.7 no strategy does. There, Player 1 can play
$[\tfrac12(T),\tfrac12(B)]$ until the last of $n$ stages, and then $T$ if $s=1$ and $B$ if $s=2$. This
yields $\tfrac14+\tfrac1{4n}$.

In Lean, `exists_forall_expectedCost_le` gives a strategy that depends on $\varepsilon$. It is not proved
there that one strategy works for every $\varepsilon$, or that no strategy guarantees
$`(\mathrm{cav}\,w)(p)`$.

## Example 16.25

The example is about the solution on the line through $d$ with an angle of 45°, where both players gain the same. It says that
this solution has all of Nash's properties except covariance. But the solution is only weakly efficient. For
$S=[0,1]\times[0,2]$ and $d=(0,0)$ it is $(1,1)$, and the agreement $(1,2)$ is better for one player and not worse for the other.
[LimitedGain.lean](../GameTheoryLib/Examples/Coalitional/LimitedGain.lean) proves this (`not_isEfficient_proportional`).

The conclusion of the section stands: covariance does not follow from the other three properties. In
[NashAxioms.lean](../GameTheoryLib/Examples/Coalitional/NashAxioms.lean), the largest sum of the square roots of the gains has the
other three properties but not covariance (`without_covariance`). Exercise 16.3 changes the solution to the
efficient agreement that is closest to the point on the line. This version was not checked.

## Theorem 18.69

The theorem says that a game is totally balanced if and only if it is a flow game. In a flow game, the worths are values
of flows, so they are not negative. But an additive game with a negative number is totally balanced. The proof uses
Theorem 18.70 for these additive games, and then a capacity would be negative.

The theorem holds with the condition $`v(\{i\})\ge0`$ for all players $i$. In the additive games of Theorem 18.44, one can then
replace negative numbers by zero. [Flow.lean](../GameTheoryLib/Coalitional/Flow.lean) proves this
(`isTotallyBalanced_and_nonneg_iff_exists_flowProblem`). In the same way, Corollary 18.76 needs the condition for its last
statement.

## Theorem 21.25

The theorem says that a collection of coalitions is balanced if and only if the system (21.78) is tight. The empty collection has no
inequalities, so its system is tight. But for a nonempty set of players it is not balanced, because the weights for each player would
have to add up to one. So the collection must not be empty. This does not matter for the results on the nucleolus.

## Exercise 21.27

The exercise says that the nucleolus lies in every nonempty $\varepsilon$-core, and so in the least core. The nucleolus has
to be an imputation, but the least core need not contain any imputation. Let $`v(\{1,2\})=1`$ and $v(S)=0$ for all other coalitions of
three players. The only imputation is $(0,0,0)$, so this is the nucleolus. The smallest $\varepsilon$ is $\tfrac12$, and
every $x$ in the least core has $x_3=-\tfrac12$. [ExpensivePair.lean](../GameTheoryLib/Examples/Coalitional/ExpensivePair.lean) proves this
(`disjoint_nucleolus_leastCore`).

The claim holds for the prenucleolus (`mem_epsilonCore_of_mem_prenucleolus`), and for the nucleolus if the $\varepsilon$-core
contains an imputation (`mem_epsilonCore_of_mem_nucleolus`). The second part of the exercise, that the nucleolus lies in a nonempty
core, stands. The method of Exercise 21.28 ends in the least core, so it cannot find the nucleolus in this example.

## Author follow-up

No correspondence is recorded.
