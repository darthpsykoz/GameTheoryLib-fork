# 5AA implementation notes · The best possible trade

Follow `[ACD02]`, §2 (pages 1904–1905). The first part continues [5Z](5Z.md).

1. In [Possible.lean](../GameTheoryLib/Information/Trade/Possible.lean), the condition holds for any number of players and any bounded rule. It needs no
   densities. The source only treats one seller and one buyer. The payoff of a player is an integral of the mean amount, plus a constant. Small
   increments give this formula, as in 5Z.
2. In [SecondBest.lean](../GameTheoryLib/Information/Trade/SecondBest.lean), the densities are positive and measurable, but not necessarily continuous.
   Fubini's theorem gives the virtual values. The source writes down the constraints and refers to Myerson and Satterthwaite (1983) for the proof. It
   states only that monotone probabilities are necessary. We prove that they are also sufficient, together with the inequality for the gain.
3. The source finds the best rule with a Lagrangian. We prove directly that the rule is best: a mixture with the weights $1 - \alpha$ and $\alpha$
   replaces the multiplier.
4. The source chooses $\alpha \in (0, 1]$ such that the constraint holds with equality. We assume such an $\alpha < 1$ and do not prove that it exists.
   For $\alpha = 1$, the mean gain for the virtual values is not zero in general, and our proof does not work.
5. The virtual values must be monotone (the regular case) for the rule to be possible. The bound for the mean gain does not need this.
6. In [DoubleAuction.lean](../GameTheoryLib/Examples/Information/DoubleAuction.lean), we check the linear strategies against all offers. The source gives
   the strategies, the number $\alpha = 1/3$ and the share of 84% without a proof. The exact share is $(9/64) / (1/6) = 27/32$.

Not covered: the existence of $\alpha$, other equilibria of the double auction, more than two traders, and the trade in several steps.
