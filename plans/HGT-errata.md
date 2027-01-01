# HGT · Errata and proof notes for the Handbook of Game Theory

These are GameTheoryLib's working notes on the chapters of the *Handbook of Game Theory with Economic Applications*, volumes 1 to 3
(Elsevier, 1992, 1994 and 2002), that the library uses. For the chapter of Sandholm in volume 4, see [San15](San15-errata.md).
“Proved” refers to the Lean statement or counterexample. Numbers and pages follow the printed chapters. Only the sections that the
plans cite were read. The papers to which the chapters refer were not compared, so a mistake here can be a mistake of the survey only.

| Finding | Chapter | Status |
|---|---|---|
| [Six and more sellers](#six-and-more-sellers) | Ch. 9 `[GT92]`, §4.1, p. 300 | Conditions necessary but not enough, counterexample proved |
| [When a competitor is indifferent](#when-a-competitor-is-indifferent) | Ch. 10 `[Wil92]`, §4, pp. 320–321 | Wrong probability and assumption missing, corrected version proved |
| [Licenses for a fixed fee](#licenses-for-a-fixed-fee) | Ch. 11 `[Kam92]`, equation (22), p. 343 | Factor missing, correct formula proved |
| [Payments for each unit](#payments-for-each-unit) | Ch. 11 `[Kam92]`, Proposition 3, p. 347 | False for some whole numbers of licenses, counterexample and repair proved |
| [The risk of a weighted estimate](#the-risk-of-a-weighted-estimate) | Ch. 21 `[Schw94]`, appendix, p. 778 | Two misprints, conclusion stands and is proved |
| [Players who share a resource](#players-who-share-a-resource) | Ch. 23 `[ClWa94]`, (3.10), p. 807, and (3.13), p. 808 | Two misprints, strategies stand and are proved |
| [The best action of a concave function](#the-best-action-of-a-concave-function) | Ch. 26 `[DR94]`, before Proposition 3.2, p. 877 | False step, Proposition 3.2 proved in another way for finitely many actions |
| [Partners without marginal costs](#partners-without-marginal-costs) | Ch. 26 `[DR94]`, Proposition 5.1, pp. 888–889 | Assumption missing, corrected version proved |
| [Shares for two partners](#shares-for-two-partners) | Ch. 26 `[DR94]`, Theorem 5.2 (b), p. 890 | Misprint, corrected version proved |
| [Patient searchers](#patient-searchers) | Ch. 27 `[McRo94]`, §2, p. 910 | False if all offers are bad, counterexample proved |
| [One bound for all mutants](#one-bound-for-all-mutants) | Ch. 28 `[HaSe94]`, Result 7, p. 944 | First part false, counterexample and two repairs proved |
| [The share of the mutants](#the-share-of-the-mutants) | Ch. 28 `[HaSe94]`, Result 8, pp. 945–946 | Assumption missing, counterexample and repair proved |
| [A share of mutants that grows](#a-share-of-mutants-that-grows) | Ch. 28 `[HaSe94]`, Result 16, p. 961, and proof of Result 15, p. 960 | Result 16 false, counterexample proved. Gap in the proof of Result 15, special case proved |
| [Voting rules with fixed votes](#voting-rules-with-fixed-votes) | Ch. 31 `[Mou94]`, §2.2, p. 1104 | Two assumptions missing, corrected version proved |
| [Veto power](#veto-power) | Ch. 31 `[Mou94]`, equation (9), p. 1119 | Misprint, corrected version used |
| [Stable and efficient payoffs](#stable-and-efficient-payoffs) | Ch. 33 `[Kur94]`, §2.3, remark (1), p. 1167 | False as printed, counterexample proved |
| [Costs that grow](#costs-that-grow) | Ch. 34 `[You94]`, proof of Theorem 4, p. 1211 | One step of the proof is wrong, theorem stands, repair proved |
| [Guarantees for a group](#guarantees-for-a-group) | Ch. 35 `[Thoms94]`, Theorem 24, p. 1272 | Wrong number, corrected version proved |
| [Games in which all coalitions see each other](#games-in-which-all-coalitions-see-each-other) | Ch. 36 `[Web94]`, §9, p. 1296 | One direction false, counterexample and repair proved |
| [Players who agree about coalitions](#players-who-agree-about-coalitions) | Ch. 37 `[Gre94]`, §6, p. 1319 | Condition too weak, counterexample and repair proved |
| [Points for a shared secret](#points-for-a-shared-secret) | Ch. 38 `[Lin94]`, §3, p. 1367 | Condition missing, counterexample and repair proved |
| [The start of the baton game](#the-start-of-the-baton-game) | Ch. 38 `[Lin94]`, Example 4.6, p. 1383 | Misprint, corrected version proved |
| [A game that is almost common knowledge](#a-game-that-is-almost-common-knowledge) | Ch. 40 `[Gea94]`, §14, last theorem, p. 1483 | Assumption too weak, counterexample and two repairs proved |
| [Axioms for risk dominance](#axioms-for-risk-dominance) | Ch. 41 `[vDa02]`, §5.2, p. 1578 | One axiom too weak, counterexample and repair proved |
| [A few sensitive players](#a-few-sensitive-players) | Ch. 46 `[KhS02]`, Corollary 10, p. 1789 | False for all players, counterexample and repair for finitely many actions proved |
| [The best rule for trade](#the-best-rule-for-trade) | Ch. 50 `[ACD02]`, §2, p. 1904 | Misprint, corrected version used |
| [The mean loss of a buyer](#the-mean-loss-of-a-buyer) | Ch. 50 `[ACD02]`, §2, p. 1906 | Wrong formula, conclusion stands |
| [Players who can replace each other](#players-who-can-replace-each-other) | Ch. 55 `[McL02]`, §8.3, Theorem 8.3.3, p. 2112 | Theorem false as printed, corrected version proved |
| [Members who never propose](#members-who-never-propose) | Ch. 59 `[Ban02]`, Proposition 10 (b), p. 2219 | Assumption missing, counterexample and repair proved |
| [Voters who do not notice small differences](#voters-who-do-not-notice-small-differences) | Ch. 59 `[Ban02]`, Proposition 11 (b) and (c), p. 2221 | Assumption too weak, counterexample for (b) and repair proved |
| [The answer to an interval](#the-answer-to-an-interval) | Ch. 59 `[Ban02]`, §5, p. 2226 | Misprint, corrected version proved |
| [Damages for a lost investment](#damages-for-a-lost-investment) | Ch. 60 `[BeKo02]`, §2.3, p. 2239 | Conclusion has the wrong direction, corrected version proved |
| [Objections that depend on the own type](#objections-that-depend-on-the-own-type) | Ch. 61 `[Palf02]`, proof of Theorem 21, p. 2308 | Step not clear, repaired version proved |
| [Best outcomes for two players](#best-outcomes-for-two-players) | Ch. 61 `[Palf02]`, Theorem 22, p. 2309 | Gap in the proof, version with a stronger assumption proved |

## Six and more sellers

For at least six sellers on a line, the chapter says that four conditions characterize the equilibria: (i) at most two sellers have the same
place, (ii) the sellers at the borders are in pairs, (iii) sellers in pairs have equal sales, and (iv) sellers who are alone have at
least these sales, and at most two times these sales. The conditions are necessary. But the places $\frac14,\frac14,\frac13,\frac23,\frac34,\frac34$
satisfy all of them with the sales $\frac7{48}$ and $\frac5{24}$, and a seller who goes a little to the left of $\frac14$ gets nearly
$\frac14$ (`conditions_not_enough` in [SixStations.lean](../GameTheoryLib/Examples/NormalForm/SixStations.lean)).

**Repair.** Also ask that no left or right market is larger than the sales of a seller in a pair. See [2AA](2AA.md).

## When a competitor is indifferent

The chapter describes the equilibrium of Kreps and Wilson for a store that may be strong. With $n$ periods left and the belief $b^n$, the
competitor *enters* with the probability $1/a$. This is not an equilibrium for $a\ne2$. Before, a weak store must be indifferent between a
fight, which costs $1$, and no fight. So the competitor must *stay out* with the probability $1/a$, because then the store gets $a\cdot1/a=1$
in the next period (`eq_of_isOptimal` in [ChainStore.lean](../GameTheoryLib/Examples/Repeated/ChainStore.lean)). The chapter also assumes
only $a>0$, but $1/a$ is a probability only for $a\ge1$.

**Repair.** Assume $a>1$, and let the competitor enter with the probability $1-1/a$ (`isPerfectBayesian`). See [10M](10M.md).

## Licenses for a fixed fee

From (20) and (21), the most that a firm pays for one of $k\le K$ licenses is
$`\varepsilon^2n[n+2+2(K-k)]/(n+1)^2`$. The factor $n$ is missing in (22) (`feeValue_of_le` in
[Licensing.lean](../GameTheoryLib/Examples/NormalForm/Licensing.lean)).

## Payments for each unit

The last sentence of Proposition 3 says that the inventor earns less with a payment for each unit than with an auction, if the invention is
not drastic and there are finitely many firms. This is right if the number of licenses can be any real number. For whole numbers it can be
false: for $n=100$ firms and $K=19/10$, every auction gives less (`auctionRevenue_lt_royaltyRevenue` in
[Licensing.lean](../GameTheoryLib/Examples/NormalForm/Licensing.lean)).

**Repair.** The comparison holds if $K$ is a whole number or if $2K\ge n+1$ (`royaltyRevenue_lt_auctionRevenue`, for $K\ge1$).

## The risk of a weighted estimate

For the share $Q$ of successes in $n$ experiments, the chapter prints the estimate $wQ+(1-w)^{1/2}$. It should be $wQ+(1-w)\frac12$. The
printed risk $[(1-w)^2-w^2/n]p(1-p)+\frac14(1-w)^2$ has the wrong sign in the bracket: for $w=1$ it is negative. The risk is
$[w^2/n-(1-w)^2]p(1-p)+\frac14(1-w)^2$. The value $w=\sqrt n/(\sqrt n+1)$ and the minimax estimate do not change (`sum_linear` and
`minimaxRisk_binomial` in [ProportionEstimate.lean](../GameTheoryLib/Information/Statistics/ProportionEstimate.lean)). See [5BH](5BH.md).

## Players who share a resource

Together, $N$ identical players extract the share $Nr/[1-N(1+E)]$ of the stock. So the exponent in (3.10) should be $-Nrt/[1-N(1+E)]$. The factor $N$ is missing.

For two players with $r_1+r_2=1$ and $1+E_1+E_2<0$, the strategies (3.11) are positive if and only if $0 < r_2(1+E_1+E_2)-E_2 < 1$. The chapter prints condition (3.13)
with the opposite sign: $0 < E_2-r_2(1+E_1+E_2) < 1$. For example, $E_1=E_2=-\frac34$ and $r_1=r_2=\frac12$ are fine, but the printed expression is $-\frac12$.

The strategies (3.7) and (3.11) are correct (`sum_share` and `isEquilibrium_share` in
[CommonResource.lean](../GameTheoryLib/Dynamic/Differential/CommonResource.lean)). The two corrections were checked by hand. See [3P](3P.md).

## The best action of a concave function

The text before Proposition 3.2 says: if the payoff of the agent is concave in the action and $\hat a$ is better than all lower actions, then
$\hat a$ is better than all other actions. This is false. If the payoff always grows, then $\hat a$ is better than all lower actions, but higher actions are
better still.

**Repair.** The step is right if some lower action is equally good, and this is the case that matters: otherwise the cheapest contract is constant, and
a higher effort only costs more. The library proves Proposition 3.2 in this way, for finitely many actions, see [2V](2V.md).

## Partners without marginal costs

The proof adds up the equations (5.5) and (5.6) over all partners and says that the two sums differ, because there is more than one partner. They
only differ if they are not zero. If the marginal costs of all partners are zero at the efficient efforts, then there is no contradiction.

**Repair.** Assume that some marginal cost is not zero. The library proves that all of them are zero if such shares exist
(`IsEfficient.marginal_cost_eq_zero` in [Partnership.lean](../GameTheoryLib/NormalForm/Partnership.lean)).

## Shares for two partners

Condition (b) of Theorem 5.2 has the ratio $\varphi_{22}(\hat a_1,\cdot)/\varphi_{21}(\hat a_1,\cdot)$. It should be
$\varphi_{22}/\varphi_{12}$. This is the ratio of the effects of the second partner on the second and on the first output, as for the
first partner. The proof needs this ratio (`IsEfficient.exists_isNashEquilibrium_of_ratio` in
[PartnershipShares.lean](../GameTheoryLib/NormalForm/PartnershipShares.lean)).

## Patient searchers

The chapter says that $`dx^*/d\delta>0`$: a more patient searcher is pickier. This is false if all offers are bad. If each offer is worth
$-10$ and costs $1$, then the reservation value is $-2$ for $\delta=\frac12$, but $-3$ for $\delta=\frac23$ (`patience_lowers_value` in
[PickySearcher.lean](../GameTheoryLib/Examples/Information/PickySearcher.lean)). A patient searcher values the later costs more.

**Repair.** It is enough that $`x^*+k\ge0`$. See [5AP](5AP.md).

On page 920, the chapter says that the two types of agents share a gain in the ratio $N_1:N_2$. It does not say which type gets which
part. Each type gets a share proportional to the number of agents of the *other* type, see [5AS](5AS.md).

## One bound for all mutants

Result 7 is about mixtures of finitely many pure strategies, where only the average strategy of the population matters and the payoff is
linear in the own strategy. The first part says that an evolutionarily stable strategy has a uniform invasion barrier if the payoffs are
continuous. This is false for three pure strategies. Let $`r_1`$ and $`r_2`$ be the probabilities of the second and the third pure strategy, and let
the payoff in a population with the average $x$ be $`-4r_1x_1^3+r_2(5x_1^2-x_2)`$. In the population $p=0$, all strategies earn zero. The mutants
$q$ with the share $\varepsilon$ earn less than $p$ if $\varepsilon$ is small, so $p$ is evolutionarily stable. But the mutants
$(\frac12,\frac\varepsilon2)$ with the share $\varepsilon$ earn $\frac18\varepsilon^3$ more than $p$, so there is no uniform barrier
(`not_hasUniformInvasionBarrier` in [NoCommonBarrier.lean](../GameTheoryLib/Examples/Population/NoCommonBarrier.lean)). The chapter gives no proof
and refers to two papers of Crawford. We do not have these papers.

**Repair.** The result is true if the strategy is a strict equilibrium
(`FieldGame.IsStrictEquilibrium.hasUniformInvasionBarrier_ofShort`), or if there are only two pure strategies
(`FieldGame.IsEvolutionarilyStable.hasUniformInvasionBarrier_Icc`). It is also true for random matching, where the payoff is linear in the
average strategy (`PopulationGame.isEvolutionarilyStable_matching_iff`). The second part of the result is about strict equilibria, and it is true.

## The share of the mutants

Result 8 says when a strict equilibrium has a uniform invasion barrier. Equation (14) in the proof uses that the share $\varepsilon$ of the mutants
does not matter if the mutants use the same strategy $p$ as the others. The proof refers to condition (iii) of Definition 2, but this
condition is only about $\varepsilon=0$. Without the assumption, the result is false: for strategies in $[-1,1]$ and the payoff
$\varepsilon r-r^2$, all other conditions hold for $p=0$, but there is no uniform barrier (`not_hasUniformInvasionBarrier` in
[ShareMatters.lean](../GameTheoryLib/Examples/Population/ShareMatters.lean)).

**Repair.** Assume that $E(r;p,p,\varepsilon)$ does not depend on $\varepsilon$. The library proves this version
(`FieldGame.IsStrictEquilibrium.hasUniformInvasionBarrier`), with slightly different conditions on the derivatives, see [9](9.md).

## A share of mutants that grows

In the model of §5.3, genes determine the strategies, and all agents without the mutant gene use an evolutionarily stable strategy $p$. Result 16
says that the share $b$ of the mutant gene never grows if the population is close to a state without mutants. This is false. Let two agents
earn $2$ for different actions and $1$ for equal actions, so $p=(\frac12,\frac12)$. Let there be two old variants of the gene. An agent with one
mutant gene uses the second action if the other gene is the first old variant, and the first action if it is the second old variant. An agent with
two mutant genes uses the second action. For the shares $`(1-b)(\frac12-\frac{3b}8)`$, $`(1-b)(\frac12+\frac{3b}8)`$ and $b$, the mean probability of the second action
is $`\frac12-\frac{b^2}4+\frac{3b^3}4`$, and the mutant genes have the mean probability $`\frac12+\frac b8+\frac{3b^2}8`$. So they earn more than the average for each small $b>0$, and
their share grows (`frequently_alleleShare_lt` in [DriftAway.lean](../GameTheoryLib/Examples/Population/DriftAway.lean)).

The proof of Result 15 contains the same step: for a small $b(0)$, the share $b(t)$ does not grow. The bound on $b$ there depends on the mean strategies
$`u_t`$ and $`v_t`$ of the agents with one and with two mutant genes. They change with $t$, and $`u_t`$ can be as close to $p$ as $b$ is to zero. So the proof
has a gap. We do not know if Result 15 is true in general.

**Repair.** If all agents with one mutant gene use the same strategy, and all agents with two mutant genes use the same strategy, then the proof
works, and Result 15 is true (`GeneModel.resistsMutants_iff_forall_isStableAt`). These cases are also enough to show that $p$ must be evolutionarily stable.

## Voting rules with fixed votes

The chapter says that all strategyproof voting rules for preferences with a single peak are medians of the $n$ votes and $n-1$ fixed votes.
This is not true for all of them. If one voter always decides, then the rule is strategyproof, but the voters are not equal. If
the outcome is always the same, then the rule is also strategyproof, but with $n-1$ fixed votes the voters could change the outcome.

**Repair.** Assume that all voters are treated in the same way and that each option can win
(`isStrategyproof_and_isAnonymous_and_surjective_iff` in [PhantomVoters.lean](../GameTheoryLib/NormalForm/PhantomVoters.lean), for
rules in which the voters report their favorite options). Without the second assumption, one needs $n+1$ fixed votes
(`isStrategyproof_and_isAnonymous_iff`).

## Veto power

On the right side of (9), $n$ should be $p$. This is the number of options, and the sum of all veto powers is $p-1$. The text below (9) says that a
coalition needs a veto power of at least the size of $N\setminus B$. It should be $A\setminus B$, because $B$ is a set of options. The same misprint is in the
text after the additive effectivity functions. The library uses the number of options (`vetoCore_eq_effectivityCore` in
[VetoCore.lean](../GameTheoryLib/ExtensiveForm/VetoCore.lean)).

## Costs that grow

Theorem 4 says that no rule for five or more players can always choose from the core and also be monotone for coalitions. In the proof, a coalition pays for the
cheapest of six sets that contain it. Then the costs of $`\{1,2,4,5\}`$ and of all players grow to $12$, and all other costs stay the same. The
text says that the core is now $(3,0,0,6,3)$. But $`\{1,4,5\}`$ still costs $9$, and it would pay $12$. In fact this core is empty.

One can also read the proof in another way and compute all costs again from the six sets with the new numbers. Then the core is
$(3,0,0,6,3)$, but the costs of other coalitions grow too, for example the cost of $`\{1,5\}`$ from $9$ to $12$. Players 2 and 4 are not in
this coalition, so the definition of monotone rules does not exclude that they pay less. This second reading is not in Lean.

**Repair.** The numbers work for profits: a coalition earns the most profitable of the sets that it contains. Then the two cores are as in the
text, and the theorem follows (`core_gameBefore`, `core_gameAfter` and `not_isCoalitionallyMonotone` in
[Windfall.lean](../GameTheoryLib/Examples/Coalitional/Windfall.lean)).

## Guarantees for a group

There are $m$ players, and then $n$ new players arrive. Theorem 24 says that the smallest sum of the ratios $F_i(T)/F_i(S)$ over the first players is $n/(n+1)$ at
the Nash solution. Take $m=1$ and $n=2$. Then the sum has only one term, and it is $1/3$ if three players share a fixed sum. But $n/(n+1)=2/3$. For $m=1$, the theorem also
contradicts Theorem 23.

**Repair.** The correct number is $m^2/(m+n)$ (`sq_div_le_sum_gain_nashSolution` and `exists_sum_gain_eq` in
[Guarantees.lean](../GameTheoryLib/Coalitional/Bargaining/Guarantees.lean)). The second claim of the theorem stands: no weakly efficient and anonymous solution has a larger number. In the
same section, Theorem 20 asks for Pareto-optimality, but the egalitarian solution only satisfies the weak form. See [8AX](8AX.md).

## Games in which all coalitions see each other

Two coalitions see each other if the line between them is on the upper boundary of the balanced extension. The chapter says that a game is clearly exact if and only if each
coalition sees all players and the empty coalition. Only one direction is true. In a game with six players, all players together are worth $4$, and the coalitions $`\{0,3,4\}`$, $`\{1,3,5\}`$ and
$`\{2,4,5\}`$ are worth $2$ each. The coalition $`\{3,4,5\}`$ is worth $1$. Each coalition sees all players and the empty coalition (`sees` in
[SixPartners.lean](../GameTheoryLib/Examples/Coalitional/SixPartners.lean)). But in the core, $`\{3,4,5\}`$ always gets at least $2$, because the three other coalitions contain each of its players two times (`not_isExact`).

**Repair.** The whole triangle of the coalition, the empty coalition and all players must be on the upper boundary (`isExact_iff` in
[Seeing.lean](../GameTheoryLib/Coalitional/Seeing.lean)). The descriptions of convex and totally balanced games in the same paragraph are right. See [8BL](8BL.md).

## Players who agree about coalitions

The chapter describes a game of Farrell and Scotchmer in which each coalition $S$ has one outcome $u(S)$. Players rank the coalitions in the
same way: for $i,j\in S\cap T$, $u^i(S)>u^i(T)$ if and only if $u^j(S)>u^j(T)$. It says that such games have a stable partition. This is false
with this condition alone. Let three players prefer pairs in a circle: player $0$ likes $`\{0,2\}`$ best and then $`\{0,1\}`$, player $1$ likes
$`\{1,0\}`$ best and then $`\{1,2\}`$, and player $2$ likes $`\{2,1\}`$ best and then $`\{2,0\}`$. All other coalitions give nothing. Two pairs have only
one common player, so the condition holds (`lt_iff_lt`). But no partition is stable (`not_isStablePartition` in
[RestlessPartners.lean](../GameTheoryLib/Examples/Coalitional/RestlessPartners.lean)).

**Repair.** Assume that one function ranks all coalitions for all of their members (`IsCommonRanking.exists_isStablePartition` in
[FixedPayoffs.lean](../GameTheoryLib/Coalitional/FixedPayoffs.lean)). This is true if all partners share their output equally, which the text
before the condition also says. The paper of Farrell and Scotchmer was not compared. See [8AU](8AU.md).

## Points for a shared secret

In the method of Shamir, each player gets the value of a polynomial at an own point of a finite field. The secret is the value at zero. The
chapter asks for a field with at least $n$ elements and for different points. But a player with the point zero sees the secret
(`secretShare_of_eq_zero` in [SecretSharing.lean](../GameTheoryLib/Information/Communication/SecretSharing.lean)).

**Repair.** The points must be different and not zero. So the field needs more than $n$ elements (`card_secretShare_eq`).

## The start of the baton game

For the probability $f(s,t)$ that the baton ends at one of the $t$ members of the group, the chapter has the initial condition
$f(s,s+1)=0$. This cannot be right: for $s=0$ it gives $f(0,1)=0$, but the other condition $f(s,1)=1/(s+1)$ gives $f(0,1)=1$. Probably
$f(s,0)=0$ is meant. The library uses $f(s,0)=0$ and $f(0,t)=1$ for $t\ge1$, and proves that the result is the probability in the game
(`chance_one` and `isGreatest_chance` in [BatonGame.lean](../GameTheoryLib/Coalitional/BatonGame.lean)).

## A game that is almost common knowledge

The theorem takes a game $`G`$ that is played in all states of an event $`E`$. It assumes that $`E`$ is $`p`$-common knowledge in one state $`\omega`$. Then there are
strategies that give the equilibrium actions of $`G`$ in all states of $`E`$, and nobody can gain more than $`M (1-p)`$ in any state. The proof uses that
a player who thinks that $`E`$ is possible gives it a probability of at least $`p`$. But this is only known near $`\omega`$, and not in all of $`E`$.

**Counterexample.** One player has three states with the same probability, and only recognizes the first one. The number $`b`$ between $`0`$ and $`1`$ gives $`-b`$ in the
first two states, and $`3b`$ in the third one. Let $`E`$ contain the first two states. It is common knowledge in the first state, so $`p=1`$, and $`0`$ is the best
number in $`E`$. But in the second state, the player expects to gain from $`b=1`$ (`commonKnowledge_not_enough` in
[OneMessage.lean](../GameTheoryLib/Examples/Information/OneMessage.lean)).

**Repair.** Assume that $`E`$ itself is $`p`$-public, as the proof does (`exists_approx_equilibrium_of_pBelief`). Or keep the assumption, but only ask for the given
actions in the state $`\omega`$, and allow a gain of $`2M(1-p)`$ (`IsCommonPBelief.exists_approx_equilibrium`, both in
[CommonPBelief.lean](../GameTheoryLib/Information/Knowledge/CommonPBelief.lean)). See [5BC](5BC.md).

## Axioms for risk dominance

The chapter says that four axioms characterize risk dominance. The third axiom is about two games with the same best responses. It only says that
$(a, a)$ dominates in one game if and only if it dominates in the other. So one game can have no order, and the other one can say that the second
equilibrium dominates. Take risk dominance, but if it gives no order and the symmetry axiom does not apply, then say that the second equilibrium
dominates. This rule satisfies the four axioms as printed (`weaker_axioms_not_enough` in
[SharedWell.lean](../GameTheoryLib/Examples/NormalForm/SharedWell.lean)).

**Repair.** Ask that the two games have the same order in all three cases. Then the axioms characterize risk dominance (`IsRiskOrder.eq_riskOrder` in
[RiskDominance.lean](../GameTheoryLib/NormalForm/RiskDominance.lean)). This is probably what the author means.

## A few sensitive players

Corollary 10 is about a tight sequence of games with $n$ players. It says that for each $\varepsilon>0$ and all large $n$, there is a pure profile
at which no player can gain more than $\varepsilon$, for the same distribution of the actions. This is false for two actions. Let all players but one prefer
the second action, whatever the others do. The last player gets zero for the second action and $`\max(-1,1-2c)`$ for the first one, where $c$ is the
number of players who use the first action. For each $n$ the payoffs are continuous in the distribution, and the sequence is tight, because only one player has
other payoffs. But if $c=0$, then the last player gains $1$ with the first action, and if $c=1$, then this player gains $1$ with the second action
(`not_exists_one` in [SensitivePlayer.lean](../GameTheoryLib/Examples/NormalForm/SensitivePlayer.lean)). The chapter refers to two papers of Khan and Sun
for details, which were not compared.

**Repair.** For a finite set of actions, the result is true for all players with payoff functions in a set with a common modulus of continuity
(`exists_forall_card_exists_gain_le` in [LargeGames.lean](../GameTheoryLib/NormalForm/LargeGames.lean)). In a tight sequence, these are all players
except a small part. See [2BE](2BE.md).

## The best rule for trade

In the formula for $p^\alpha(s,b)$, the seller's side is written as $c(b,\alpha)$ two times. It should be $c(s,\alpha)$, as in the line before. See
[5AA](5AA.md).

## The mean loss of a buyer

For a uniform quality $v$ and the value $\beta v$ for the buyer, the chapter has $E[\beta v-s\mid v\le s]=(\beta/2-1)s^2$. The
conditional mean is $(\beta/2-1)s$. With the factor $s^2$, it is the mean over all qualities, where the qualities above $s$ count as zero. The
condition $\beta<2$ is the same, so the conclusion stands. See [5AB](5AB.md).

## Players who can replace each other

Theorem 8.3.3 is about *hyperplane games*. In such a game, the members of each coalition $S$ can reach all payoffs $x$ with $\sum_{i \in S} a_i^S x_i \le b(S)$.
The theorem says that the consistent value is the only rule that is efficient, symmetric, covariant and globally consistent. Here *symmetric* means that substitutes get the same payoff. The
chapter calls $i$ and $j$ substitutes if, for every coalition $S$ without both of them, $i$ can reach the same with $S$ as $j$ can. It asks nothing about coalitions that contain both players.

This is enough for games with transferable utility, but not here. Let two players get $0$ alone, and let them reach all $x$ with $x_1 + 2 x_2 \le 2$ together. By the printed definition, they are
substitutes. The consistent value is $(1, 1/2)$, so it is not symmetric. In fact, no rule is efficient, symmetric and covariant in this sense: symmetry gives $(2/3, 2/3)$. But
if player 2 uses another unit, then the sum of both payoffs is at most $2$, and symmetry gives $(1, 1)$. In the old unit, this is $(1, 1/2)$. Lean proves this as `no_rule` in
[CoinExchange.lean](../GameTheoryLib/Examples/Coalitional/CoinExchange.lean).

**Repair.** Also ask that coalitions with both players do not change if $i$ and $j$ exchange their payoffs (`AreSubstitutes`). With this definition, the theorem is true
(`satisfiesAverageAxioms_iff` in [AverageConsistency.lean](../GameTheoryLib/Coalitional/AverageConsistency.lean)). Theorem 8.3.4 uses the same definition of symmetry, and there the consistent value is
not symmetric in this sense either. We did not read the papers of Maschler and Owen, Orshan, and Hart, so the mistake may only be in the survey.

## Members who never propose

A parliament bargains with a random proposer, and all members are patient. The chapter says that in each stationary equilibrium without delay, all members propose the same outcome of the core, if some
member has a veto or if the outcomes have one dimension. The chapter allows that a member proposes with probability zero. Then this is false. Three members have the ideal numbers $0$, $1$ and $-1$ and the utilities
$10-(x-p)^2$ on $[-1,1]$. The first member never proposes, and the other two propose with probability $\frac12$ each. Then the proposals $\frac12$ and $-\frac12$ are an equilibrium, but the core
is only $0$ (`isNoDelayEquilibrium` and `isCoreOutcome_iff` in [SilentMember.lean](../GameTheoryLib/Examples/Coalitional/SilentMember.lean)). This works for the majority rule and if the first member also has a veto.

**Repair.** Assume that a member with a veto has a positive chance to propose, or in one dimension that all members have a positive chance (`isNoDelayEquilibrium_iff_of_hasVeto` and
`isNoDelayEquilibrium_iff_of_interval` in [PatientProposers.lean](../GameTheoryLib/Coalitional/PatientProposers.lean)). We did not read the paper of Banks and Duggan, so the mistake may only be in the
survey. See [8BN](8BN.md).

## Voters who do not notice small differences

Two candidates only know the probability of each vote. It is an increasing and differentiable function of the difference of the two utilities. By Proposition 11 (b), both candidates then choose
the position with the largest sum of the utilities. This can be false if the derivative is zero for equal utilities. For the function $(1+t^3)/2$ and five voters with
the utilities $1+(g x-x^2)/20$ for $g=3,4,5,-6,0$, both candidates choose $0$ in an equilibrium on $[-1,1]$, but the sum is larger at $\frac35$ (`isSaddlePointOn_zero` and `sum_utility_lt` in
[CubicVoters.lean](../GameTheoryLib/Examples/NormalForm/CubicVoters.lean)). Part (c) has the same assumption.
The example does not satisfy the extra assumptions of part (a). If (a) and (b) are meant together, then the result is right for a strictly increasing function.

**Repair.** Assume that the derivative is positive (`eq_and_isMaxOn_sum_of_isSaddlePointOn` and `eq_and_isMaxOn_sum_log_of_isSaddlePointOn` in
[ProbabilisticVoting.lean](../GameTheoryLib/NormalForm/ProbabilisticVoting.lean)). See [2BT](2BT.md).

## The answer to an interval

Under the open rule, the floor learns that the state is between $t_{j-1}$ and $t_j$. The chapter says that the best answer is $-(t_j-t_{j-1})/2$. The sign
must be changed: the best answer is $-(t_j+t_{j-1})/2$, which is minus the mean of the state. The chapter also says that the
equilibria are parametrized by $t_1$. But for a given number $N$ of intervals, the condition $t_N=1$ fixes $t_1$, so only $N$ is free. Proposition 13 is not affected.

**Repair.** Use the sum (`isOpenRuleEquilibrium_partition` in
[OpenRule.lean](../GameTheoryLib/Information/Communication/OpenRule.lean)). See [5BF](5BF.md).

## Stable and efficient payoffs

Remark (1) says that each C-stable solution is efficient. But a coalition only improves on a stable solution if *all* of its members are better off.
An outcome is already not efficient if *one* player can be better off and nobody is worse off. In our example, the payoffs $(1,1)$ are in the core and C-stable, but
the payoffs $(2,1)$ are also possible (`core_not_efficient` in [SharedPark.lean](../GameTheoryLib/Examples/Coalitional/SharedPark.lean)).
The utilities in the example are linear, as allowed in (11a). The problem does not need this: if one player has the favourite rate, then the sets $V(S)$ also contain
payoffs that give less to another player.

**Repair.** Stable payoffs are weakly efficient: no structure makes all players better off. Theorems 2.3A to 2.3D and remarks (2) to (4) do not need remark (1). See [8BK](8BK.md).

## Damages for a lost investment

A seller who does not deliver pays for the investment $y$ of the buyer. The chapter says that the buyer then invests too little if a failure is possible.
But its own condition for this investment is $v'(y_r)=1$, as for a seller who pays the full value $v(y)$. In that case, the chapter correctly says
that the buyer invests too much. Indeed, the payoff of the buyer is a constant plus $(1-p(x))(v(y)-y)$, and for an efficient investment, $v'(y^\ast)=1/(1-p(x^\ast))>1$.

**Repair.** The buyer invests too much in both cases (`investment_le_of_isMaxOn_welfare` in
[ContractDamages.lean](../GameTheoryLib/NormalForm/ContractDamages.lean)). The second claim of the chapter stands: for the given investment, the seller
takes too little care. See [2BI](2BI.md).

## Objections that depend on the own type

In the mechanism of Theorem 21, a player objects with an outcome $y$ that must not depend on the own type. Definition 19 does not ask for this. The
proof says that it is easy to change $y$ in this way and to keep all inequalities. We do not see how to do this for all types. The proof cites a
book of Palfrey and Srivastava, which was not read.

**Repair.** Put the condition into Definition 19. It is still a necessary condition (`Implements.isBayesianMonotonic` in
[Implementation.lean](../GameTheoryLib/Information/Bayesian/Implementation.lean)). We do not claim that Theorem 21 is false as printed.

## Best outcomes for two players

Theorem 22 replaces the good $w$ in the proof of Theorem 21 by a best outcome $b_i$ for each player. It asks that each player likes the own $b_i$ more
than the $b_j$ of all others. But another outcome can still be a best outcome for two players at the same time. Then these players have no reason to win the game with the highest number, and
the proof does not work.

**Repair.** Assume that no outcome is a best outcome for two players (`exists_implements_iff` in
[Implementation.lean](../GameTheoryLib/Information/Bayesian/Implementation.lean)). We do not know if the theorem is false as printed.

## Author follow-up

No correspondence is recorded.
