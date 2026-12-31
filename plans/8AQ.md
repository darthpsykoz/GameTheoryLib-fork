# 8AQ implementation notes · Many copies of the players in a market with money

`[Kann92]`, §7, page 385, describes the theorem of Debreu and Scarf for markets without money, see [8AI](8AI.md). It also defines competitive payoffs with money in (7.7) and (7.8), see [8AP](8AP.md). It does not state the theorem for markets with money. This version is well known, and the proof here is our own.

1. **Prices from a convex set.** In [Supergradient.lean](../GameTheoryLib/MathlibExtras/Supergradient.lean), start from a convex set of trades with their gains. The largest gain is a concave function of the trade, and a supergradient at zero gives the prices.
2. **Existence.** In [MarketCopies.lean](../GameTheoryLib/Coalitional/MarketCopies.lean), use step 1 for all changes of the total amounts of goods. Somebody must own each good, so that zero is an inner point.
3. **Copies.** Concavity shows that copies do not help all players together. So copies get the same payoffs in the core.
4. **Only prices survive.** Use step 1 for the convex hull of the trades of single players. Debreu and Scarf round the weights to numbers of copies, and mix the trades with the own goods. With money, no continuity is needed in this step.
5. The example in [OnePrice.lean](../GameTheoryLib/Examples/Coalitional/OnePrice.lean) is our own.

**Compared with 8AI.** The players do not need to own something of each good, and more goods do not need to be better. But the production functions are concave, and prices can be negative.

Not covered: how fast the core shrinks, and markets with a good that nobody owns.
