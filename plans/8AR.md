# 8AR implementation notes · The bargaining set with three players

`[MSZ20]`, Theorem 20.16, states the result and leaves the proof to Exercise 20.11. The proof here is our own. The definitions and the general theorems are in [8H](8.md), and the kernel is in [8AS](8AS.md).

1. **Equal excesses.** In [ThreePlayers.lean](../GameTheoryLib/Coalitional/ThreePlayers.lean), let $x$ be in the bargaining set but not in the core. Then some pair of players could gain. By 0-monotonicity, the third player $l$ gets more than the own worth. So $l$ cannot answer an objection alone, and needs a coalition that could gain at least as much. This shows that all three pairs could gain the same amount.
2. **The sum of the excesses.** For three players, the sum of the excesses of the pairs does not depend on $x$. In the core, this sum is not positive. So a point as in step 1 cannot exist if there is a core.
3. **One point.** Without a core, steps 1 and 2 determine $x$. The bargaining set is not empty by Theorem 20.19, and it contains the nucleolus by Theorem 21.21.
4. The two games in [UnequalPairs.lean](../GameTheoryLib/Examples/Coalitional/UnequalPairs.lean) are our own. The second game shows that 0-monotonicity is needed if the core is empty.

**Compared with the source.** The formula for the point, and the nucleolus, are additions. The book defines 0-monotonic games by the monotonicity of the 0-normalization. We use the form in its Exercise 17.28.

Not covered: the systems of inequalities in Theorem 20.15 and for the coalition of all players, and other coalition structures.
