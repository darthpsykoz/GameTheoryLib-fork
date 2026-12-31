# 8AO implementation notes · Large markets with smooth utilities

Follow `[Kann92]`, §8, pages 386–387: the strong `ε`-core and Theorem 8.2 (Shapley and Shubik), and the competitive payoffs at the end of §7, page 385. The source gives no proof of Theorem 8.2. The paper of Shapley and Shubik was not read, so the proof is our own.

1. **Average market prices.** In [StrongEpsilonCore.lean](../GameTheoryLib/Coalitional/StrongEpsilonCore.lean), players of the same type may take different bundles. This replaces the concave cover of the source in the main step, and the types can have different utilities.
2. **Rounding.** Round the numbers of players for the bundles, and scale each bundle along its ray, so that the market still clears. The loss of one player has a minimum at the scale one, so its derivative is zero there. The total loss goes to zero.
3. **The own worth.** Each player loses the same part of the gain. So nobody falls below the own worth, for any `k`. This step works for all games.
4. **The concave cover.** A [supergradient](../GameTheoryLib/MathlibExtras/Supergradient.lean) of the cover at the average of the goods gives the prices. If nobody owns a good, then the average is at the boundary, and there may be no supergradient. So we only compare bundles of goods that somebody owns.
5. **An example.** The game in [OddPlayer.lean](../GameTheoryLib/Examples/Coalitional/OddPlayer.lean) comes from a market with a continuous utility that has kinks. Its `ε`-core is empty for small `ε` and each odd number of three or more players. The example is our own.

**Differences from the source.** In the source, the concave function is a mean of $m+1$ values of the utility at each point, for $m$ goods. We only need this at the average of the goods, and for any finite number of bundles. The source asks for a utility that is differentiable along all rays from zero.
We only need this at the bundles that are used. The worth of a coalition is a supremum, as in [8AL](8AL.md). In (7.7) and (7.8), a bundle can contain goods that nobody owns, and each player has an own bundle. Our bundles belong to the types.

The converse of Shapley and Shubik (1976), which says that each core payoff of a totally balanced game comes from prices in its direct market, is in [8AP](8AP.md).

Not covered: the approximate cores with a cost for each unit of goods.
