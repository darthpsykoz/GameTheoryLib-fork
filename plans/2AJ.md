# 2AJ implementation notes · Random access with regret

Follow `[LT11]`, §9.2.5 (pages 257–258), with the disturbance of §9.3.3 (pages 262–264).

1. In [RandomAccessRegret.lean](../GameTheoryLib/Examples/NormalForm/RandomAccessRegret.lean), the payoffs are those of (9.34). But we say with a relation who
   disturbs whom. In (9.34), all users disturb each other.
2. The threshold $\frac{\gamma + \delta}{1 + \gamma + \kappa}$ is the number $\beta_r$ of the book.
3. The book counts the equilibria in three groups: $K$ pure ones, $2^K - (K + 2)$ in which some users wait and at least two decide by chance, and one in which all
   decide by chance. The sum is $2^K - 1$, as in 2AB. We prove the sum for all $K \ge 1$.
4. The book says that a user who transmits alone gets the utility $1$. By (9.34), it is $1 - \delta$, see the [errata](LT11-errata.md#alone-on-the-channel).
5. The results for users with the same number of neighbors are our own. They show that the users in an odd circle, who have no pure equilibrium with a
   price (2AI), have one by chance.

Not covered: the evolutionarily stable strategy with regret. The payoffs differ from 2AB only by a term that depends on the others, so the result for 2AB
suggests the same threshold.
