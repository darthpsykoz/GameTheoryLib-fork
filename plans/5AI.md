# 5AI implementation notes · Paths of the replicator dynamics

`[LT11]` §6.4.3 (page 165) says that the replicator dynamics may not lead to equilibria, and that rest points do not have to be equilibria. This phase makes both
statements precise for finite games. The proofs follow the case of one population in Sandholm (2015), Sections 13.5.1.3, 13.7.5.1
and 13.8.1.

1. [GrowthRate.lean](../GameTheoryLib/MathlibExtras/GrowthRate.lean) has facts about functions with $f'=f\cdot g$. They come from
   [Population/Replicator.lean](../GameTheoryLib/Population/Replicator.lean), which now uses this file. The public statements there are the same as before.
2. In [ReplicatorPaths.lean](../GameTheoryLib/NormalForm/ReplicatorPaths.lean), an action in use at the start always stays in use, since its growth rate is bounded. If
   the path converges to a profile where an action is better than the average, then this action would grow exponentially. So the limit is an equilibrium.
3. If $b$ is always worse than $c$, then the ratio of their probabilities shrinks exponentially.
4. For a profile $p$, the sum of the relative entropies of $p_i$ with respect to $y_i$ has the derivative $`\sum_i(u_i(y)-u_i(p_i,y_{-i}))`$. With two players and a
   constant sum of the payoffs, $`u_i(p_i,y_j)`$ is this constant minus $`u_j(y_j,p_i)`$. At an equilibrium $p$, the last number is at most $u_j(p)$. So the derivative
   is at most zero.
5. If $p$ uses all actions, then it is zero. If $z$ is another equilibrium, then all actions of a player give the same payoff against $z$: the average with
   the weights of $p_i$ is the largest payoff, and all weights are positive. So the entropy is constant also for $z$.
6. If the path converges to $z$, then the entropy with respect to $z$ converges to zero. But it is constant. So it is zero, and the path is at $z$ all the time.

**Example.** [CirclingPennies.lean](../GameTheoryLib/Examples/Repeated/CirclingPennies.lean) has matching pennies with the payoffs $3/4$ and $1/4$. By 5AH, cross learning
with small steps follows the replicator dynamics for a fixed time. By 5AG, it settles at a pure profile in the end, and no pure profile is an equilibrium.

Not covered: periodic paths, the averages of the paths over time, and iterated elimination of actions.
