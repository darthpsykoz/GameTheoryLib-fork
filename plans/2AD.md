# 2AD implementation notes · A price for power

Follow `[LT11]`, §7.4 (pages 190–191). The source describes the model of Saraydar and others (2002).

1. In [PowerPricing.lean](../GameTheoryLib/Examples/NormalForm/PowerPricing.lean), the payoff is (7.9). Each user can have a different price here. In the
   source, the price is the same for all users.
2. The source takes the lower limit of the powers such that a user reaches the inflection point $\beta_0$ of the success rate. This power depends on the
   powers of the others. We assume that the limit is high enough for all possible powers of the others. Then the success rate is concave for all ratios
   that can occur, and this gives increasing differences. The source has no proof of this step.
3. Existence follows from the theorem about supermodular games, as in the source.
4. The source says that uniqueness is not trivial, and that only simulations have been used. We prove it for positive prices. Compare two
   equilibria, and look at the user whose power grows by the largest factor. This is the idea behind the uniqueness of equilibria for standard best
   responses of 2K. We did not look for a proof in the later literature.
5. The source says that the price can be tuned to reach a higher sum of the payoffs. We give explicit prices for the best powers with equal received
   powers, which are also the agreement in the repeated game of [10I](10I.md). For users with the same rate and the same gain, this is one price for all.
6. In the comparison with the game without prices, we count the successful transmissions per unit of power, but not the payments. That game has no
   limits on the powers. So it is not the game with the price zero, where the limits $L_i$ and $P_i$ still apply.

Not covered: the sum of the payoffs for users with different rates, and prices when a user can choose any power.
