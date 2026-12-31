# LT11 · Errata and proof notes

These are GameTheoryLib's working notes from the Lean formalization ([2K](2K.md), [2O](2O.md), [2AG](2AG.md), [2AH](2AH.md), [2AJ](2AJ.md), [2AL](2AL.md), [2AP](2AP.md), [2AQ](2AQ.md), [2AR](2AR.md), [2AS](2AS.md), [2AT](2AT.md), [2AU](2AU.md), [2AW](2AW.md), [2AZ](2AZ.md), [2BA](2BA.md), [2BB](2BB.md), [5AE](5AE.md), [5AF](5AF.md), [5AG](5AG.md), [5AH](5AH.md), [5AI](5AI.md), [5AJ](5AJ.md), [5AK](5AK.md), [9G](9.md#9g-rules-for-changing-the-action), [9J](9.md#9j-tolls), [9L](9.md#9l-leaving-crowded-places), [9X](9.md#9x-the-strongest-signal-wins), [10I](10I.md), [10J](10J.md)) of Lasaulce and Tembine, *Game Theory
and Learning for Wireless Networks: Fundamentals and Applications* (Academic Press, 2011). “Proved” refers to the
Lean statement or counterexample. Numbers follow the printed book. They were checked in the text of its PDF,
for the passages that the note and the Lean files cite. The papers of Yates (1995) and Topkis (1979) and the book of
Young (2004), to which the book refers for the proofs, were not read.

The definitions and the uniqueness results that the library uses stand. Five statements on existence or on the form
of the equilibrium need more assumptions, and so do six on convergence and one on mixed learning rules. One rule for
learning converges, although the text says the opposite. Two formulas for
strategies and two formulas for relays need a correction. One statement on the sign of prices is wrong.
The words for the noise in §1.5.4.4 and §5.4 are exchanged. In the average joint play on page 108, one index is wrong.
Fictitious play converges in rock, paper, scissors, although the book says the opposite.
The time in Proposition 152 is too short for many players.
With several antennas, two theorems need conditions on the channel, and one game has only one equilibrium although the book says that it need not.
Without costs for power, the stable state is not an interior state.
Strong equilibria are not the same as Pareto-optimal Nash equilibria.
The number of schedules for a shared channel is too small, because the users have names.

| Finding | Book | Status |
|---|---|---|
| [The average joint play](#the-average-joint-play) | §3.5.4, page 108 | Misprint, corrected version proved |
| [The stable state without costs](#the-stable-state-without-costs) | Table 3.1, §3.5.6.1, page 113 | Not an interior state, the correct state proved |
| [Strong equilibria](#strong-equilibria) | Theorem 33, §1.5.4.2 | False in both directions, two counterexamples and a version for two players proved |
| [Better-reply secure games](#better-reply-secure-games) | Theorem 49, §2.2.1 | Assumption missing, counterexample and repair proved |
| [Mixed equilibria and better replies](#mixed-equilibria-and-better-replies) | Theorem 66, §2.2.6 | False if the condition is meant for the given game, counterexample and repair proved |
| [Existence for standard best responses](#existence-for-standard-best-responses) | Theorem 74, §2.3.2 | Assumption missing, counterexample and repair proved |
| [Submodular games](#submodular-games) | Theorem 59, §2.2.4 | False for three players, counterexample and two-player case proved |
| [Best-response dynamics](#best-response-dynamics) | Theorem 142, §5.2.2 | Assumption missing, counterexample and repair proved |
| [The temperature](#the-temperature) | Pages 32, 139 and 169, and the set $S^K$ on page 141 | Misprints, no effect on the results |
| [Fictitious play in rock, paper, scissors](#fictitious-play-in-rock-paper-scissors) | §5.3.1.2 and Table 5.1, page 131 | False, the opposite proved |
| [Costs of a change](#costs-of-a-change) | Theorem 155, §5.5 | Assumption missing, counterexample and repair proved |
| [Learning to share](#learning-to-share) | Theorem 156 and Example 157, §5.6.2 | Assumption missing and end false in general; counterexamples and repair proved |
| [Cross learning](#cross-learning) | §6.4.2, after equation (6.10) | False for payoffs between zero and one, the opposite proved |
| [The time with mistakes](#the-time-with-mistakes) | Proposition 152 and Example 153, §5.4 | False in general: Proposition 152 for the distance to the stationary law, Example 153 for the share of the users who have to change; three counterexamples and a repair proved |
| [The share of the experiments](#the-share-of-the-experiments) | Theorem 161, §6.3 | Too strong, counterexample and repair proved |
| [Limited powers](#limited-powers) | §7.3.2, after equation (7.5) | False in general, counterexample and repair proved |
| [Repeated power control](#repeated-power-control) | Theorem 185, equation (7.27), §7.6.1 | Wrong number, and the plan must remember all rounds; counterexample and repair proved |
| [Mixed learning rules](#mixed-learning-rules) | Proposition 174, §6.7 | False in general, counterexample and repair proved |
| [Too many users leave](#too-many-users-leave) | Proposition 175, §6.8 | Assumption missing, counterexample and repair proved |
| [Several antennas](#several-antennas) | §8.2.1.2, page 216, and Theorems 187 and 188, §8.2.2 | One statement false if all orders have a positive probability and no channel is zero; missing conditions in the theorems; repairs proved |
| [Convergence in random access](#random-access) | §9.2.1.6, after equation (9.16) | False for some starts, counterexample and repair proved |
| [Alone on the channel](#alone-on-the-channel) | §9.2.5, page 257 | Misprint, no effect on the results |
| [The number of schedules](#the-number-of-schedules) | §9.4, page 267 | Wrong number, not in Lean |
| [Requests to a server](#requests-to-a-server) | §9.5.1, table for state 0 and first slot of the equilibrium strategy | Misprints, corrected version proved |
| [Relays that send estimates](#relays-that-send-estimates) | §8.4.2, equation (8.37) | A term is missing; the theorem is proved with and without it |
| [The factor of a relay](#the-factor-of-a-relay) | §8.4.3, after equation (8.40) | Misprint, corrected version used |
| [The sign of the prices](#the-sign-of-the-prices) | §8.3.2, before equation (8.28) | Impossible except in one case, proved; repair proved |

## The average joint play

For two players, page 108 defines the average joint play as $`P^T_{s_js_k}:=\frac1T\int_0^Tx_{j,t}(s_j)x_{j,t}(s_k)dt`$. The second factor should be the strategy of the
other player, $`x_{k,t}(s_k)`$. The book says without a proof that the limits lead to coarse correlated equilibria. This is right for the corrected version, and for
any finite number of players (`IsReplicatorPath.isApproxCCE_of_tendsto` in [ReplicatorAverages.lean](../GameTheoryLib/NormalForm/ReplicatorAverages.lean)).

## The stable state without costs

In Table 3.1, two mobiles transmit or wait, and a packet gets through if the other mobile waits. The caption says that there is a unique interior equilibrium state, and that it is evolutionarily
stable. But a mobile that transmits is never worse off than a mobile that waits, and it is better off if some mobiles wait. So in the only equilibrium state, all mobiles transmit
(`isNashEquilibrium_zero_iff_eq_single` in [PowerCapture.lean](../GameTheoryLib/Examples/Population/PowerCapture.lean)). This state is on the boundary. It is evolutionarily stable
(`exists_forall_tendsto`), so this part of the caption is right.

**With costs.** If a transmission costs $c$ with $0<c<1$, then there is an interior equilibrium state: the mobiles wait with the probability $c$ (`isNashEquilibrium_iff`).

## Strong equilibria

Theorem 33 says that the strong equilibria are the Nash equilibria that are Pareto optimal. With three players, two of them can break a Pareto-optimal Nash equilibrium (`agreement_not_strong` in [TwoOfThree.lean](../GameTheoryLib/Examples/NormalForm/TwoOfThree.lean)).
And a strong equilibrium does not need to be Pareto optimal, because a change can be good for one player and leave another one indifferent (`strong_not_paretoOptimal`).

**Repair.** For two players, the strong equilibria are the Nash equilibria for which no profile is better for both players (`isStrongEquilibrium_iff_of_card_eq_two` in [StrongEquilibrium.lean](../GameTheoryLib/NormalForm/StrongEquilibrium.lean)).

## Better-reply secure games

Theorem 49 does not say that the payoffs are bounded. Without this, it is false. Let one player choose $x\in[0,1]$, with the payoff $1/(1-x)$ for $x<1$ and $0$ for $x=1$. This game satisfies all conditions of the theorem, but no choice is best (`not_isNashEquilibrium` and `isBetterReplySecure` in
[NoLargestPayoff.lean](../GameTheoryLib/Examples/NormalForm/NoLargestPayoff.lean)).

**Repair.** The theorem holds for bounded payoffs (`exists_isNashEquilibrium_of_isBetterReplySecure` in [DiscontinuousExistence.lean](../GameTheoryLib/NormalForm/DiscontinuousExistence.lean)).

## Mixed equilibria and better replies

Theorem 66 says that a compact convex game that is better-reply secure has a mixed equilibrium. The game of Sion and Wolfe satisfies this condition, with payoffs from $-1$ to $1$. But it has no mixed equilibrium (`isBetterReplySecure` and `not_isNashEquilibrium` in
[NoMixedEquilibrium.lean](../GameTheoryLib/Examples/NormalForm/NoMixedEquilibrium.lean)).

**Repair.** The game with mixed strategies has to be better-reply secure, and the payoffs have to be measurable and bounded (`exists_isNashEquilibrium_measureExtension_of_isMixedBetterReplySecure` in [DiscontinuousMixed.lean](../GameTheoryLib/NormalForm/DiscontinuousMixed.lean)). Then the strategy sets do not need to be convex.

## Existence for standard best responses

Theorem 74 says that a game with standard best responses has a unique pure equilibrium, and the text before it says that
a standard function has a unique fixed point. There is at most one (`IsStandard.eq_of_isFixedPt`), but there can be none.
The map $x\mapsto2x+1$ is standard and has no nonnegative fixed point.

**Repair.** A fixed point exists if and only if $g(y)\le y$ for some $y$ (`IsStandard.exists_isFixedPt_iff`). This always
holds if the actions are bounded (`existsUnique_isNashEquilibrium_of_isStandard`), as in Chapter 7.
For the unbounded power control game with $K$ users it means $`(K-1)\beta^*<1`$
(`PowerControl.exists_isNashEquilibrium_iff`), which is the condition for equation (7.5) to give positive powers.

## Submodular games

Definition 57 calls a game S-modular if it is supermodular or submodular, and Theorem 59 claims a pure
equilibrium for both. The supermodular case holds.

**Counterexample.** Let three players in a cycle choose $`a_i\in\{0,1\}`$, and let player $i$ get one if
$a_i\ne a_{i+1}$ and zero otherwise. If $a_{i+1}$ rises from zero to one, then the gain from $a_i=1$ over $a_i=0$ falls from one to
minus one. So the game is submodular. At an equilibrium all three neighbors would differ, which two values do not
allow. This is proved in [CyclicSubmodular.lean](../GameTheoryLib/Examples/NormalForm/CyclicSubmodular.lean)
(`decreasing_differences` and `not_exists_isNashEquilibrium`).

**Repair.** With two players a pure equilibrium exists (`TwoPlayerGame.exists_isNashEquilibrium_of_submodular`).

## Best-response dynamics

Definition 141 calls a game weakly acyclic if a path of improvements by single players leads from every profile to a pure
Nash equilibrium. Theorem 142 says that sequential best-response dynamics then converge to such an equilibrium with
probability one. But an improvement does not have to be a best reply.

**Counterexample.** Let the payoffs be

| | Left | Middle | Right |
|---|---|---|---|
| Top | 2, 0 | 0, 2 | 0, 1 |
| Center | 0, 2 | 2, 0 | 0, 1 |
| Bottom | 1, 0 | 1, 0 | 3, 3 |

Bottom and Right are the only pure equilibrium. The game is weakly acyclic, because the players can improve by choosing
Bottom and Right one after the other. But as long as nobody has done this, the best replies are Top, Center, Left and
Middle, as in matching pennies. So best replies never reach the equilibrium from Top and Left. This is
proved in [SecondBest.lean](../GameTheoryLib/Examples/NormalForm/SecondBest.lean) (`isWeaklyAcyclic`,
`exists_eq_profile_of_bestResponds` and `ae_forall_not_isNashEquilibrium`).

**Repair.** Assume that the paths to the equilibria consist of best replies. If players only move when they improve, and each
such move has a positive probability at each time, then the play ends in a Nash equilibrium with probability one
(`isWeaklyAcyclicUnderBestReplies_iff_ae_eventually`). This includes finite potential games, for which the book states the
result as Corollary 143. If each improvement has a positive probability, and not only best replies, then
Definition 141 is enough (`isWeaklyAcyclic_iff_ae_eventually`).

In the book, a player with several best replies chooses one of them at random. Then the play can also leave an
equilibrium. For example, if a player always gets the same payoff, then all actions are best replies. So the repair needs
players who stay if they cannot improve.

## Limited powers

Equation (7.5) gives the equilibrium powers if no user reaches its limit. The text then says that otherwise each power has
to be replaced by the minimum of this power and the limit.

**Counterexample.** Take two users with gains and noise equal to one and $`\beta^*=1/2`$. Without limits both powers are
$1$. If the first user is limited to $1/2$ and the second to $2$, then the second user faces less interference and
lowers its power to $3/4$, not $1$ (`PowerControl.isNashEquilibrium_limited_iff`).

**Repair.** There is exactly one equilibrium. It is the fixed point of the best responses cut off at the limits, and
iterating them converges to it (`PowerControl.existsUnique_isNashEquilibrium_boundedGame`).

## Repeated power control

Theorem 185 gives a plan for a game with many rounds. All users see the total power $`\omega=\sigma^2+\sum_i\eta_ip_i`$ at the receiver. The formula (7.27)
says that a user has the power of the agreement if $`\omega(t)=2\sigma^2/(1-(K-1)\gamma^*)`$, and the power of the equilibrium of one round
otherwise.

**The number.** In the agreement, each received power is $`\sigma^2\gamma^*/(1-(K-1)\gamma^*)`$ by (7.28). So the total is
$`\sigma^2(1+\gamma^*)/(1-(K-1)\gamma^*)`$ (`PowerControl.signal_equalPowers`). The printed number has $2$ instead of
$`1+\gamma^*`$. The same number is in (7.33) and in the text on page 201. Both are equal only for $`\gamma^*=1`$, and this is not possible for
two or more users.

**The memory.** The formula only uses one total. The text says that a user plays the punishment if a deviation was detected, and this can also mean
for all time. If the users only look at the last round, then the plan is not a subgame-perfect equilibrium in general, even with the right number.

**Counterexample.** Take two users with noise, gains and rates equal to one, $`f(x)=e^{-1/(4x)}`$ and $`\lambda=1/10`$. Then
$`\beta^*=1/4`$ and $`\gamma^*=1/5`$, and the condition (7.26) is true. In the punishment, both users should have the power $1/3$. If one user takes $1/6$, then the
total is $3/2$, as in the agreement. So the punishment ends, and this user gains (`PowerControl.grim_but_not_forgetful` in
[PowerForgiveness.lean](../GameTheoryLib/Examples/Repeated/PowerForgiveness.lean)).

**Repair.** A user has the power of the agreement only if the total was the right one in all earlier rounds. Then (7.26) is enough
(`PowerControl.isSubgamePerfect_grimPlan_of_le`). The exact condition is weaker (`PowerControl.isSubgamePerfect_grimPlan_iff`).
Theorem 186 has the same formula for the plan in (7.33). With the same repair, its condition (7.32) is enough
(`PowerControl.isSubgamePerfectWith_grimPlan_of_le`).

## Random access

**Convergence to a solution.** Page 252 says that the steps (9.16) converge to a satisfaction solution from each start. If two users need a success
rate of $1/10$ each and start with $19/20$, then both always transmit after one step, and nobody is successful any more
(`AccessAdjustment.adjust_iterate_crowded`).

**Repair.** The steps converge if all users start at or below the smallest solution, for example with zero (`AccessAdjustment.tendsto_adjust`).

## Mixed learning rules

Proposition 174 is about a population in which several learning rules are in use. It says: if each rule rests exactly at the equilibria, then the whole
population also rests exactly at the equilibria. The proof says that at each other state, one of the rules is not at rest. But the movements of
different rules can cancel each other.

**Counterexample.** There are three actions. The last one always earns $1$, and the others earn $0$. One rule moves agents from the first action to the
second one, from there to the third one, and back to the first one, with the rates $1$, $1/4$ and $x_1/2$. The other rule is the same with the first
two actions exchanged. Each rule rests only at the equilibrium. If each rule is used by one half of the population, then the shares $1/4$, $1/4$ and
$1/2$ do not change. This is not an equilibrium (`CancellingRules.not_hasNashStationarity_mixture` in
[CancellingRules.lean](../GameTheoryLib/Examples/Population/CancellingRules.lean)).

**The reading.** Page 173 describes the flows of the whole population as a weighted combination of the rules. So we take the weighted sum of the
movements, and the population rests if this sum is zero. One could also give each part of the population its own state and ask that each part rests.
Then the proof in the book can work. But the remark after the proposition would be false, because a part that only imitates can rest at an action that
is not a best one.

**Repair.** Assume also that agents move to better actions on average, for each rule. Then the movements cannot cancel each other
(`PopulationGame.hasNashStationarity_mixture`). The rules (6.28) and (6.29) and the pairwise comparison have this property. So the remark after the
proposition is right for the weighted sum: a few players who compare are enough if all others imitate.

## Alone on the channel

In the game with regret, the first list item after (9.34) says that a user who transmits alone gets the utility $1$. By (9.34), it is $1-\delta$, because
the transmission costs $\delta$. The results of the section do not use this number.

## The number of schedules

Page 267 says that the number of TDM policies is the Stirling number $S(T,K)$. This is the number of ways to split $T$ slots into $K$ nonempty parts
without names. But in Definition 193, the part $i$ belongs to the user $i$. So there are $K!S(T,K)$ policies in which each user has a slot. For
$T=K=2$, there are two policies and not one: the first user takes the first slot or the second one. If a user can also get no slot, then
there are $K^T$ policies.

This correction is not in Lean. The library only proves that all these $K^T$ policies are different equilibria if each user has enough energy, see [2AH](2AH.md).

## Requests to a server

Section 9.5.1 lists properties of a game with two transmitters without proofs. The properties of the strategies that we checked are right after two
corrections.

**The first slot.** For $t=1$, page 271 prints $`\pi_i^*(1)=(1/2,2/3,0)`$. These numbers do not add up to one. With $(1/3,2/3,0)$, as after a packet,
the strategy is optimal (`ServerRequests.value_zero` in [ServerRequests.lean](../GameTheoryLib/Examples/Repeated/ServerRequests.lean)).

**The table for state 0.** The table on page 270 and Figure 9.2 do not agree at (TD, W), (SR, W), (W, TD) and (W, SR). For example, nobody sends a request
at (TD, W). In the figure, the server then stays free, but in the table, it goes to state 1. We follow the figure and the text. Also, the text says
that state 1 waits for transmitter 1. In the figure, the server goes there if only the transmitter with the second coordinate sends a request. So the
two transmitters change places there. This does not matter for the results, because both have the same position.

## Relays that send estimates

The rate (8.37) is for a receiver that combines the direct signal with an estimate from the relay. Both signals contain the signal of the other user, so their
disturbances are correlated. The denominator of (8.37) and the noise (8.38) take this into account, but the numerator does not. For user 1 with the powers
$x=\theta_1P_1$ and $y=\theta_2P_2$, the term $`-2xy\mathrm{Re}(h_{11}h_{1r}^*h_{21}^*h_{2r})`$ is missing there.

**Counterexample.** Let all gains, the powers $x$ and $y$, and the noises be one. If the receiver knew the exact signal of the relay, then the ratio of signal and
noise would be $2/3$. With the estimate, (8.37) gives more than $2/3$ if the relay has enough power (in
[NormalFormConsumer.lean](../tests/Examples/NormalFormConsumer.lean)).

**Repair.** With this term, the ratio agrees with the determinants of the covariance matrices (`one_add_estimateRatio`), and an estimate is never better than the
signal itself (`estimateRatio_le`). Theorem 190 is true with and without the term (`exists_isNashEquilibrium_estimated` in
[RelaysWithEstimates.lean](../GameTheoryLib/Examples/NormalForm/RelaysWithEstimates.lean)).

## The factor of a relay

After equation (8.40), the factor of the relay is written as a function $`\tilde a_r(\theta_1,\theta_2)`$ of the shares of the powers that the two users
spend on the channel. But the shares do not appear in the formula, which has the full budgets $P_1$ and $P_2$. The relay only receives the powers
$`\theta_1P_1`$ and $`\theta_2P_2`$ on this channel. So we read the formula with these powers (`ParallelChannels.fullPowerFactor` in
[ChannelsWithRelays.lean](../GameTheoryLib/Examples/NormalForm/ChannelsWithRelays.lean)). Then the relay uses its whole power, as the text says.

## The sign of the prices

Equation (8.28) defines a price $`\beta_s`$ for each base station, so that the users move from the equilibrium to a state that the operator wants. The text
before the equation asks for prices that are not negative. But the shares of the users add up to one in both states. If the states are different, then
some station gets more users. There, the rate falls and the time of a transmission rises, so the price is negative
(`PopulationGame.exists_toll_neg_and_pos` in [Tolls.lean](../GameTheoryLib/Population/Tolls.lean)). After equation (8.27), the text allows negative prices.

**Repair.** Negative prices are payments to the users. With them, the equation works (`BaseStations.isNashEquilibrium_tolls_iff`). Or add the same number
to all prices. This does not change the equilibrium (`PopulationGame.isNashEquilibrium_withTolls_iff`), and then no price is negative.

## The temperature

Page 139 says that $`1/\epsilon_j`$ corresponds to the temperature, and that high values of $`\epsilon_j`$ are low temperatures. In physics, the weights are
$`e^{-E/T}`$ with the energy $E$ and the temperature $T$ (in suitable units). So $`\epsilon_j`$ corresponds to the temperature. The rest of the paragraph is
right: for high $`\epsilon_j`$, the choice is almost uniform. Page 32 calls the factor $\alpha$ in the exponent $\alpha u$ the temperature. It is the inverse
of the temperature. Page 169 has the same mistake for $`1/\epsilon`$.

On page 141, the numbers $`x_a`$ in the definition of $S^K$ count the players, so their sum is $K$ and not $n$. The proof on page 142 also has $n$ instead
of $K$ in some multinomial coefficients.

## Fictitious play in rock, paper, scissors

Definition 144 says that fictitious play converges if the frequencies of the actions converge. The text after it and the caption of Table 5.1 (page 131) say that fictitious play
does not converge in rock, paper, scissors, and they refer to Shapley (1964). In the table, the winner gets one and the loser pays one. This is a zero-sum game.

**The opposite is true.** In each fictitious play of this game, the frequencies converge to one third for each action (`tendsto_beliefs` in
[RockPaperScissorsPlay.lean](../GameTheoryLib/Examples/Repeated/RockPaperScissorsPlay.lean)). By Robinson's theorem, such a result holds in each finite zero-sum game with only one
equilibrium. The actions themselves do not settle. But this is not what Definition 144 asks for. Table 6.2 of the book
(page 178) also lists zero-sum games as a case where fictitious play converges in frequencies.

In the game of Shapley, the sum of the payoffs is not constant: the players get $(2,1)$, $(1,2)$ or $(0,0)$ (*Handbook of Game Theory*, vol. 3, ch. 44, §12). There, the
frequencies do not converge for a good start (`not_tendsto_beliefs` in [ShapleyCycle.lean](../GameTheoryLib/Examples/Repeated/ShapleyCycle.lean)). His paper was not read.

## The time with mistakes

In §5.4, one of $K$ players chooses again in each step and sometimes makes a mistake. Proposition 152 says that the time to an $\eta$-equilibrium is of the order
$K\log\log K+\log(1/\eta)$ if the players make few mistakes. The proof compares the law of the play with the stationary law. Example 153 says the same for the time to come
close to the highest potential, from every start. Here $\epsilon$ is the noise.

**The order is too small.** Let all payoffs be zero, and let each player have two actions. Then each player throws a fair coin in turn. If all start with the same action, then
after $\frac{K-1}{2}\log(\delta K/8)$ steps there still is a set of profiles whose probability is wrong by at least $1-\delta$ (`exists_le_sum_logitLaw_sub` in
[CoinsOneByOne.lean](../GameTheoryLib/Examples/NormalForm/CoinsOneByOne.lean)). This holds for each noise, and the set only depends on how many players choose each action, as
in the book. The formula in the proof also gives a larger order: the smallest stationary probability is $2^{-K}$ here, so $\log\log$ of its inverse is about $\log K$.
And $1/\lambda$ is of the order $K$ here, so it also multiplies $\log(1/\eta)$. This example is about the stationary law. All its profiles are equilibria.

**Little noise can make the play slow.** In [LargeHunt.lean](../GameTheoryLib/Examples/NormalForm/LargeHunt.lean), $K$ players hunt a stag or hares. The payoffs are between
$0$ and $4$, and the noise is at most $1/4$. In the long run, more than half of the players hunt the stag with a probability of at least $3/4$. But if all start with hares,
then this probability is at most $1/4$ during the first $e^K/4$ steps (`exponential_time`). The payoff only depends on the own action and on the share of the players for each
action, as in the book. The start is an equilibrium, but it does not have the highest potential. The payoffs are not those of a congestion game with increasing costs, as in
Example 153. But the proof of Proposition 152 does not use such an assumption. So the two examples do not contradict Example 153 as it is stated, but they show that it does not
follow from the proof of Proposition 152.

**Example 153.** Let two channels cost $wk$ and $1+wk$ with $k$ users, with $w>0$ and $wK<1$. This is a congestion game with increasing costs, and the potential is only maximal if all users
are on the cheap channel. All start on the other one. Then at least $(K-1)\log(1/\eta)$ steps are needed until the average share of the users on the expensive channel is at most
$\eta$ (`le_of_average_share_le` in [ExpensiveChannel.lean](../GameTheoryLib/Examples/NormalForm/ExpensiveChannel.lean)). This holds for each noise. So no constant
$C$ gives the bound $C(K\log\log K+\log(1/\eta))$ for all $K$ and $\eta$: take $K-1>C$ and a small $\eta$. The book does not say how it measures the distance to the maximizer. We use this share.

**Repair.** If the noise is large compared with the influence of the other players, then the order is $K\log(K/\eta)$, where $\eta$ is the error
(`HasInfluence.abs_sum_logitLaw_sub_le` in [LogitTime.lean](../GameTheoryLib/NormalForm/Potential/LogitTime.lean)).

## Costs of a change

Theorem 155 has no assumption on the coupling term $c$. But the proof on page 146 uses
$`\beta(t+1)c\le\beta(t)c`$ and $`\beta(T+1)c\ge0`$, and these need $c\ge0$.

**Counterexample.** Let only player 1 matter, with $f_1=f_2=0$, $c(a)=-a_1$ on the real line, $\beta=1$, and the cost $`(a'_1-a_1)^2`$ for a change. Then
the player moves by $1/2$ in each step. This costs $1/4$ each time, so the sum of the costs is infinite, and $\xi_t$ goes to $-\infty$. The file
[PotentialConsumer.lean](../tests/PotentialConsumer.lean) proves this for a game with one player.

**Repair.** The theorem is right for $c\ge0$. The same file proves the sum of the costs in this case, from `IsCostlyPlay.summable_cost` in
[MovingCosts.lean](../GameTheoryLib/NormalForm/Potential/MovingCosts.lean).

The first line of the last display on page 146 also has a wrong sign. The sum of the costs is at most $`\xi_0-\xi_{T+1}`$, and equality is not true in
general.

## Learning to share

In §5.6.2, two players share the amount $v$ and use fictitious play. Let $a$ and $b$ be the first demands. Theorem 156 has no proof in the book.

**The second round.** The theorem says that the players ask for $v-b$ and $v-a$ in the second round. This needs $v-b\le\bar a_1$ and $v-a\le\bar a_2$, since no
player may have more. For the start $(0,0)$, both ask for the highest own demand. This is less than $v$ (`demand_one_of_zero` in
[SharedReceiver.lean](../GameTheoryLib/Examples/Repeated/SharedReceiver.lean)).

**The result.** The last point says that the agreement has the largest weighted product of the payoffs. But the players only use the demands $a$, $b$, $v-a$ and
$v-b$, as the theorem itself says. So the result depends on the start. For $v=10$, limits $9$, and payoffs equal to the shares, the start $(1,2)$ leads to
$(8,2)$, and not to $(5,5)$ (in [RepeatedConsumer.lean](../tests/RepeatedConsumer.lean)). The book does not say what the weights are. But the start $(2,1)$
leads to $(2,8)$, and no fixed weights give both results.

**Time sharing.** Example 157 says that the result is the same as time sharing between $(a,v-a)$ and $(v-b,b)$. But from some round on, the players always
play one of them if the products are different. If two equal players start with the same demand, then both products are equal, and the players can make the
same demand in all rounds. Then they never use the whole amount (`exists_isFictitiousPlay_forall_ne` in [SharingGame.lean](../GameTheoryLib/Repeated/Learning/SharingGame.lean)).

**Repair.** If $v-b\le\bar a_1$ and $v-a\le\bar a_2$, then the first two points are true (`demand_one` and `demand_eq_or`). If the products of the payoffs at
$(a,v-a)$ and $(v-b,b)$ are different, then the players always play the one with the larger product from some round on (`exists_forall_eq_left` and
`exists_forall_eq_right`). For the weighted product, replace each payoff by its power with the weight.

## Cross learning

In §6.4.2, the strategy of each player moves towards the own last action, and the payoff says how far. The text compares this with the replicator dynamics
for very small steps. It says that cross learning does not converge in general, since the replicator dynamics may not converge.

**Repair.** The steps of (6.10) do not get smaller with the time, so this conclusion is wrong. Let the game be finite, and let all payoffs be between zero
and one, but not equal to these numbers. Then the strategies come close to a pure profile, from each start and in each game. The probability of the opposite
goes to zero exponentially (`exists_far_le_cross` in [Reinforcement.lean](../GameTheoryLib/Repeated/Learning/Reinforcement.lean)). The players can settle at each
profile with a positive probability at the start (`exists_forall_le_close_cross`). So the result does not have to be an equilibrium. Only for smaller and
smaller steps, the replicator dynamics describe the rule, and only for a fixed time (`exists_sq_le_mul` in
[SmallSteps.lean](../GameTheoryLib/Repeated/Learning/SmallSteps.lean)). The payoffs must be positive: if all payoffs are zero, then the strategies never change.
In matching pennies with positive payoffs, the replicator dynamics do not converge, but cross learning settles (`not_tendsto` and `exists_far_le` in
[CirclingPennies.lean](../GameTheoryLib/Examples/Repeated/CirclingPennies.lean)).

**Two misprints.** In the second formula of (6.10), the payoff must be the one of the action that was used, $`u_{j',t}`$ and not $`u_{i',t}`$. Otherwise, the
probabilities do not add up to one in general. In the line before the result of (6.15), the sum has the payoffs with a minus sign and is also subtracted. One of
the two signs must go. The result is correct (`iConvexComb_revise_cross`).

## The share of the experiments

Theorem 161 says that for small $\epsilon$, a Nash equilibrium is played at least $1-\epsilon$ of the time, where $\epsilon$ is the probability of an
experiment for each player. But all players make experiments, and each experiment can disturb the equilibrium.

**Counterexample.** Three players each have a good and a bad action, and the others do not matter. They start at the equilibrium and never leave it. But an
experiment is the bad action with probability $1/2$. So the equilibrium is only played with the probability $`(1-\epsilon/2)^3`$, and this is less than
$1-\epsilon$ for $`0<\epsilon\le1/2`$ (`equilibriumChance_lt` in [KeepTrying.lean](../GameTheoryLib/Examples/NormalForm/KeepTrying.lean)).
The book does not say what a player without an experiment remembers if the payoff changes. This does not matter here, since the payoff of a player does
not depend on the others.

**Repair.** For each $\delta>0$, the share is at least $1-\delta$ in the long run if $\epsilon$ is small enough
(`IsWeaklyAcyclic.exists_forall_share_le` in [Experiments.lean](../GameTheoryLib/NormalForm/Experiments.lean)). The share of the other steps is at most a constant times
$\epsilon$. This is for the expected number of steps, and for players without an experiment who remember the new payoff.

## Too many users leave

In §6.8, users with less than the rate $U$ leave their channel with the probability $`(U-f_j)/(Af_j)`$. Page 175 says that the total load over the limits,
$L(x)$, falls in each step until it is zero. Proposition 175 gives a time to come close to zero for any start. But if many users leave at once, then
the load of the other channels can grow more.

**Counterexample.** Take two channels with the rate $`(1+A/2)^{7-14y}`$ for the load $y$, and $U=1$. This rate is positive, continuous and falls with the
load. Each channel has room for half of the users. With the loads $4/7$ and $3/7$, half of the users of the first channel leave, and half of these come back.
Then the loads are $3/7$ and $4/7$, and so on forever. So $L$ is always $1/14$, for each $A>0$ (`excess_iterate` in
[CrowdedChannels.lean](../GameTheoryLib/Examples/Population/CrowdedChannels.lean)). Page 175 measures the distance to a solution by the total load of the
channels whose rate is below $(1-\eta')U$. This is $4/7$ here in each step for small $\eta'$, since one channel always has the rate $1/(1+A/2)$.

**Repair.** Assume that not more users leave a channel than its load over the limit, and at least a fixed fraction of this. Then $L$ goes to zero
exponentially, and the loads converge (`excess_iterate_le` and `exists_tendsto_iterate` in [CrowdedPlaces.lean](../GameTheoryLib/Population/CrowdedPlaces.lean)).
This holds if the users share the rate of the channel and no load is higher than $A$ times the limit.

## Several antennas

**Fixed channels, one user after the other.** Page 216 has three games for a receiver that decodes the users in a random order. The book says that the equilibrium is unique in the first two
games, but not for the budget (8.9) for the average power, and it gives conditions on the ranks of the channels. But let all orders have a positive probability, and let no channel be zero. Then
the equilibrium is unique in all three games, for all ranks (`exists_only_equilibrium_fixed`, `existsUnique_isNashEquilibrium_fixed_budget` and
`existsUnique_isNashEquilibrium_fixed_temporal` in [MultipleAntennasFixed.lean](../GameTheoryLib/Examples/NormalForm/MultipleAntennasFixed.lean)). If an order has the probability zero, then the
payoffs do not depend on the matrices for this order. In this sense the equilibrium is not unique, and the budget does not limit these matrices.

**Theorems 187 and 188.** The variance profile in (8.10) is arbitrary, and $p_\pi\in[0,1]$. If the variance profile of a user is zero, then its rate is always zero. So each choice is as good
as any other, and the equilibrium is not unique (`not_existsUnique_of_ae_eq_zero` in [MultipleAntennas.lean](../GameTheoryLib/Examples/NormalForm/MultipleAntennas.lean)). In Theorem 188, the orders
also need a positive probability, as above.

**Repair.** Let each transmit antenna reach at least one receive antenna, and let all orders have a positive probability. Then both theorems hold
(`existsUnique_isNashEquilibrium_sameTime` and `existsUnique_isNashEquilibrium_oneAfterOther` in
[MultipleAntennasFading.lean](../GameTheoryLib/Examples/NormalForm/MultipleAntennasFading.lean)). We do not know if a weaker condition is enough.

**Two small points.** After (8.6), the set of the users that are decoded after user $k$ is defined with $\pi(\ell)\ge\pi(k)$. It should be $\pi(\ell)>\pi(k)$, because user $k$ is not
its own interference. On page 213, condition (ii) for a receiver that treats all others as noise follows from condition (i), and condition (i) alone is enough
(`existsUnique_isNashEquilibrium_fixed_sameTime`).
