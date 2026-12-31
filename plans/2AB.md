# 2AB implementation notes · Random access to one channel

Follow `[LT11]`, §9.2 (pages 247–257). There are three games in this section: with a price for each transmission (§9.2.2), with a different price for
each user (§9.2.3), and with a cost for collisions only (§9.2.4). One game covers all of them.

1. In [RandomAccess.lean](../GameTheoryLib/Examples/NormalForm/RandomAccess.lean), a user who is alone gets `a i`, and a user in a collision pays `b i`.
   For a price `c`, let `a = 1 - c` and `b = c`. For a cost `γ` of collisions, let `a = 1` and `b = γ`. Only the threshold `b / (a + b)` matters for the
   equilibria. It is `c` in the first case and `γ / (1 + γ)` in the second one.
2. The game has two actions, and the equilibria are those of its mixed extension. The expected payoff is a product (`expectedPayoff_accessGame`).
3. The book gives the formula (9.32) for different users "under feasibility conditions". Here these conditions are explicit: the total silence `ω` must be
   smaller than the threshold of each user in the group, and at most the threshold of each other user. The list also has the equilibria in which only
   some users are active.
4. In [RandomAccessCount.lean](../GameTheoryLib/Examples/NormalForm/RandomAccessCount.lean), the conditions are always true for equal users. So each
   nonempty group gives one equilibrium. The book states the number `2 ^ K - 1` without a proof.
5. The book says that the equilibria with several active users are not Pareto optimal. More is true: all users get zero there. This also explains the ratio
   zero in the book between the worst equilibrium and the best sum of payoffs.
6. In [RandomAccessStability.lean](../GameTheoryLib/Examples/NormalForm/RandomAccessStability.lean), use the population games of [9](9.md). The convergence of
   the replicator dynamics is not in this section of the book. It follows from a theorem of phase 9.
7. For the best common rate, the book only gives the value and the limit `1 / e`. Here we prove that no other common rate is better, and that `1 / e` is a
   lower bound for every number of users.

Not covered: costs equal to zero (§9.2.1), more than one power level, the first user as a leader, correlated equilibria, and
several receivers (§9.3). Limited energy (§9.4) is in [2AH](2AH.md),
and random access in space (§9.3.3) in [2AI](2AI.md). Satisfaction solutions (§9.2.1.6) are in [2AF](2AF.md). Regret costs (§9.2.5) are in
[2AJ](2AJ.md).
