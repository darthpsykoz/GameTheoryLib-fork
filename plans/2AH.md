# 2AH implementation notes · Users of a shared channel with a limited amount of energy

Follow `[LT11]`, §9.4 (pages 265–267). The book lists results of Altman et al. (2009) without proofs. We do not have this paper. All proofs are our own.

1. In [EnergyBudget.lean](../GameTheoryLib/Examples/NormalForm/EnergyBudget.lean), a strategy is a list of probabilities, one for each slot. In the book,
   a user can react to the own earlier probabilities. These are not random, so this gives the same lists. As in (9.55), the payoff is a sum, although the
   text calls it a mean. The budget limits the expected number of transmissions, as in (9.56).
2. A TDM policy (Definition 193) is our `schedule`. The budgets can be any real numbers. The book asks for natural numbers.
3. In a strong equilibrium, no group has a change for which each of its users gains. This is the definition of the book.
4. The book says that the number of TDM policies is the Stirling number $S(T, K)$. This counts partitions without names. But here it matters which user
   gets which part, so there are $K! S(T, K)$ policies in which each user has a slot, and $K^T$ policies in total. See the [errata](LT11-errata.md#the-number-of-schedules).
5. The book gives $\sum_{i=1}^K i T! S(T, i)$ as an upper bound for the number of equilibria that are Pareto efficient. We do not prove this. We
   only prove that $K^T$ is a lower bound if each user has enough energy for all slots. For $K \le T$, as in the book, this is not above its bound.
6. For equal budgets, the book has the equilibrium $x = E / T$ for $E < T < K E$. The condition $T < K E$ is not necessary.
7. For $E > T$, the book says that no symmetric equilibrium is between zero and one. We prove this without symmetry, and also for $E = T$.

Not covered: is each strong equilibrium a schedule? The book says this for the sum of payoffs ("the strong price of anarchy is one"). We only prove
that the schedules are strong equilibria with the best sum.
