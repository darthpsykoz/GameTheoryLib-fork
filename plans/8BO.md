# 8BO implementation notes · An income tax and the fear of ruin

Follow `[Mer02b]` §3. The chapter derives equation (2) informally from the value of a game with a continuum of agents, and refers to Aumann and Kurz (1977) for the proofs.

1. **What we prove.** In [IncomeTax.lean](../GameTheoryLib/Coalitional/IncomeTax.lean), start from equation (2). The chapter says that it has exactly one solution and that the credit is positive.
   We prove both for each finite measure space of agents, so also for finitely many agents.
2. **One fact is enough.** The fear of ruin grows at least as fast as the wealth. This gives the marginal tax rates, the comparison of two agents, the uniqueness and the size of the credit.
3. **The credit.** The chapter only says that the credit is positive. It is at least the mean income, with equality if the agents do not fear risks.
4. **Measurability.** The net income of an agent is the inverse of a function. So describe when it is at most `b`, which only needs the fear of ruin at `b`.

EconCSLib and LeanInfoTheory are not used here.

Not covered: the derivation of equation (2) from the game, the public goods in §4, and the economies with fixed prices in §5 (see [8BP](8BP.md)).
