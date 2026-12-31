# 2AR implementation notes · Learning by experiments

Follow `[LT11]`, §6.3 (page 158). The book states Theorem 161 without a proof and refers to a paper of Marden and others. We did not read this paper. The
proof is our own.

1. **The rule.** The state of a player is an action and a payoff. The player repeats the action, or tries another one with a small probability. A new action
   is only kept if it gives more than the remembered payoff. The book does not say what a player without an experiment remembers if the payoff changes. Here,
   such a player remembers the new payoff. Otherwise, an old high payoff could stay in the memory forever.
2. **Close to an equilibrium.** In a finite weakly acyclic game, let $\rho(\sigma)$ be the number of improvements to the closest pure Nash equilibrium. Take
   the function $`V=1-\beta^\rho`$, plus $2(n+1)\varepsilon$ if somebody remembers a wrong payoff. Here $n$ is the number of players.
3. **Drift.** The number $\beta$ is small. So one step closer to the equilibrium outweighs all steps away from it. If the players are not at an equilibrium
   with correct memories, then $V$ goes down by at least
   $`\kappa\varepsilon-C\varepsilon^2`$ on average. At such an equilibrium, one experiment does not change the actions,
   so $V$ goes up by at most $`C\varepsilon^2`$.
4. **Sum.** Add this for $T$ steps ([DriftBound.lean](../GameTheoryLib/MathlibExtras/DriftBound.lean)). The expected number of steps at other states is at
   most $`(L+C)/\kappa\cdot(\varepsilon T+1/\varepsilon)`$, where $L$ is a bound for $V$. An experiment at the equilibrium is also a step without an
   equilibrium. This adds $n\varepsilon T$.
5. **Example.** In [KeepTrying.lean](../GameTheoryLib/Examples/NormalForm/KeepTrying.lean), nobody leaves the equilibrium, but the experiments themselves cost more
   than the share $\varepsilon$ of the steps. See the [errata](LT11-errata.md#the-share-of-the-experiments).

Not covered: Theorem 162 (trial and error learning, for almost all games with a pure Nash equilibrium). There, the players also have moods.
