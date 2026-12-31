# 5AO implementation notes · The replicator dynamics and rationalizable actions

`[LT11]`, §6.4.3, treats the replicator dynamics with several players, but not this result. It is well known in evolutionary game theory. The proof here is our own. For fictitious play and
regret matching, see [5AM](5AM.md) and [5AN](5AN.md).

1. Let $D_j$ be the set of the actions of player $j$ whose probability does not go to zero. It is not empty. We show that each action in $D_j$ is a best reply to a belief on $D$.
   Then all these actions are rationalizable by correlated beliefs, by definition.
2. **If not,** then a mixed strategy $p$ of player $j$ is better than the action $a\in D_j$ against all profiles in $D$. This is the lemma behind Pearce's theorem, see
   [2L](2L.md). The own action in the profile does not matter, so the lemma is used with all own actions.
3. **The profiles outside of $D$ become rare.** So from some time on, the average payoff of $p$ is higher than the one of $a$ by at least a fixed number $c/2>0$.
4. Let $H$ be the relative entropy of $p$ with respect to the strategy at the time $t$. The product of the probability of $a$ and $e^H$ has the growth rate
   $u(a)-u(p)\le-c/2$. So it goes to zero. Since $H\ge0$, the probability of $a$ also goes to zero.

There is no induction over the rounds of the elimination. The mixed strategy $p$ can use actions that disappear later.

**All actions at the start.** This is needed: an action that is not in use at the start never appears. If only bad actions are in use, then they stay.

Not covered: how fast the actions disappear, and actions that are only weakly dominated.
