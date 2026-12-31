# 5AB implementation notes · When does a market break down?

Follow `[ACD02]`, §2 (pages 1904–1906). The first item completes [5AA](5AA.md).

1. In [BestTrade.lean](../GameTheoryLib/Information/Trade/BestTrade.lean), we prove that the number $\alpha$ of 5AA exists in the regular case. The
   source only states this. We need that both orders of the values are possible. Then $0 < \alpha < 1$. The proof uses the intermediate value theorem.
2. In [AdverseSelection.lean](../GameTheoryLib/Information/Trade/AdverseSelection.lean), we prove Theorem 2. The source refers to Samuelson (1984) and
   Myerson (1985) for the proof. We do not need that the value of the buyer grows with the quality, or that it is larger than the value of the seller.
   The payoff formula `IsPossibleSale.payoff_eq` has the constant $k$ of the source.
3. The source says that everything can be sold *only if* the mean value for the buyer is at least the highest value of the seller. We prove both
   directions, and we do not need a density.
4. The source says that Theorem 2 can show that Akerlof's condition excludes all trade. It shows this only for the linear example. We prove the general
   case with an integral over the levels of $p$. The source uses the mean value for the qualities up to $s$. We multiply with the probability of these
   qualities, which is positive. For the linear example, page 1906 has $(\beta/2 - 1) s^2$ for the conditional mean, but this is the mean after the
   multiplication. The conditional mean is $(\beta/2 - 1) s$. The condition $\beta < 2$ is the same.
5. At the worst quality, the probability of trade can be positive, because this quality has the probability zero. So we only state $p(s) = 0$ for
   better qualities.
6. The formula for $p^\alpha$ on page 1904 has $c(b, \alpha)$, but it must be $c(s, \alpha)$. For both points see the [errata](HGT-errata.md#the-best-rule-for-trade).

Not covered: many sellers and buyers, buyers who also have private information, and the best possible sale if not everything can be sold.
