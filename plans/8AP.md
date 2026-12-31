# 8AP implementation notes · The core and the wages in a direct market

Follow the end of `[Kann92]`, §7, page 385, on competitive payoffs with money, and `[MSZ20]`, §18.4, pages 757–760, on the direct market. The theorem on the core is by Shapley and Shubik (1976). `[Kann92]` only states it, and the paper was not read, so the proof is our own.

1. **Prices.** In [DirectMarket.lean](../GameTheoryLib/Coalitional/DirectMarket.lean), define competitive prices and payoffs for the markets of 8I, and show that the payoffs are in the core.
2. **Working hours.** Define the production function of the direct market as a supremum over the ways to divide the time among the coalitions. The set of these ways is compact, so the supremum is a maximum.
3. **Continuity.** `[MSZ20]` leaves this to Exercise 18.40. For the lower bound, use the old plan for almost all the time, and let each player work alone for the rest. For the upper bound, use a projection of a compact set.
4. **The game.** A coalition makes the most if one member hires everybody. For a totally balanced game, this gives the worth. This is a second proof that such a game comes from a market. In 8I, the market depends on a choice of finitely many linear functions, and so its prices may give fewer payoffs.
5. **Wages.** A core vector is a price vector for which nobody can make a profit. Each player hires everybody for the same part of the time.
6. The example in [OnePrice.lean](../GameTheoryLib/Examples/Coalitional/OnePrice.lean) is our own.

**Differences from the sources.** The empty coalition gets no time, because the time for it would not be bounded. `[Kann92]` states the theorem for totally balanced games. We only need that the core is not empty.

Not covered: games with an empty core, where the competitive payoffs are the core of the game of the direct market, and markets with other sets of competitive payoffs.
