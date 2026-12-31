# 5AJ implementation notes · Averages of the replicator dynamics

`[LT11]` §3.5.4 (page 108) says for two players: if the average strategies of a path converge, then the limit is an equilibrium, and the limits of the average joint
play lead to coarse correlated equilibria. There is no proof. A path has to use all actions at the start. The formula for the average joint play has a misprint, see
the [errata](LT11-errata.md#the-average-joint-play).

1. In [TimeMean.lean](../GameTheoryLib/MathlibExtras/TimeMean.lean), the average of the distributions $q_t$ until the time $T$ is again a distribution.
2. In [ReplicatorAverages.lean](../GameTheoryLib/NormalForm/ReplicatorAverages.lean), the *average joint play* is the average of the products of the strategies. The growth
   rate of the probability $y_i(c)$ is $`u_i(c,y_{-i})-u_i(y)`$. So the average gain of $c$ until the time $T$ is $`\frac1T(\log y_i(T)(c)-\log y_i(0)(c))`$.
3. The first logarithm is at most zero, and the second one is at least $\log\delta$. So the average gain is at most $\log(1/\delta)/T$. This is the condition for an
   approximate coarse correlated equilibrium. The error tends to zero.
4. With two players, $`u_i(c,y_j)`$ is an average over the actions of the other player. So $`u_i(c,\bar y_j(T))`$ is the average of $`u_i(c,y_j(t))`$ over the time.
5. Let the average strategies converge to $z$, and let $c$ be worse than $b$ against $z$. By step 3 for $b$, the average payoff is at least the one from $b$ minus the
   error. So by step 2, $`y_i(T)(c)`$ is at most $e^{-\epsilon T}$ for large $T$. Then its average tends to zero, and $c$ is not in use in $z$. So $z$ is an equilibrium.
6. Now let the sum of the payoffs be $k$. Then the average payoffs $m_1$ and $m_2$ have the sum $k$. By steps 3 and 4, no strategy gets more than
   $m_i+\log(1/\delta)/T$ against the average strategy of the other player. So the average strategies give at least $m_i-\log(1/\delta)/T$.
7. In an equilibrium $p$, the strategy $p_i$ gets at least $u_i(p)$ against each strategy. So $`|m_i-u_i(p)|\le\log(1/\delta)/T`$.

**Example.** [CirclingPennies.lean](../GameTheoryLib/Examples/Repeated/CirclingPennies.lean) now also shows that the equilibrium of matching pennies is unique. So the average
strategies converge to it.

Not covered: limits along a sequence of times for two players, and the averages of cross learning itself.
