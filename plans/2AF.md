# 2AF implementation notes · Users who only need a minimum quality

Follow `[LT11]`, §1.5.4.11 (pages 36–37), §6.8 (pages 174–176) and §9.2.1.6 (pages 250–251).

1. In [Satisfaction.lean](../GameTheoryLib/NormalForm/Satisfaction.lean), we use the version of Definition 40 with a minimum payoff for each player. The
   general version has any set of good actions for each profile of the others. The book says that a satisfaction equilibrium is a Nash equilibrium of a
   game with the payoffs 1 and 0. We prove this direction, and we say exactly what is missing for the converse.
2. In [ServiceDemands.lean](../GameTheoryLib/Examples/NormalForm/ServiceDemands.lean), the results for power control are not in these sections of the book.
   They are well known, and we prove them ourselves. The step to the smallest solution uses standard maps (§2.3.2, phase 2K). Here each user can need a
   different ratio. For equal ratios, the condition $\Theta < 1$ is the condition $(K - 1) \beta < 1$ of 2K.
3. For random access, the book says that the rate $1/K$ is not possible for all users, and that $\frac{1}{K} (1 - \frac{1}{K})^{K - 1}$ is possible. We
   prove that this is the largest common rate, also if the users have different probabilities. In 2AB, all users have the same probability.
4. In [ChannelLoads.lean](../GameTheoryLib/Examples/NormalForm/ChannelLoads.lean), we change the procedure of §6.8. In the book, many users move at the
   same time, each with some probability, and the new channel is random. Then the function $L$ does not fall in each step: a user can move from one
   crowded channel to another. Here one user moves at a time, and only to a channel that is good enough. We do not prove Proposition 175, which is about
   very many users and an approximate solution.
5. The book has a minimum rate $U$ and rates that fall with the load. We only need the numbers $M_c$: channel $c$ is good enough if and only if it has at
   most $M_c$ users.

Not covered: generalized Nash equilibria with minimum payoffs, different needs in the choice of a channel, power limits, and Proposition 175. For
random access with different needs, see [2AG](2AG.md).
