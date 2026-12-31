# 8AG implementation notes · Coin-flipping games

Follow `[Lin94]`, §4.3, Theorem 4.6 (pages 1381–1382).

1. In [CoinFlipping.lean](../GameTheoryLib/Coalitional/CoinFlipping.lean), a game is an inductive type: a leaf with an answer, or a node with a player and two games. This is the standard form of the source.
2. The best probability of a group is a recursive function. To show that it has the right meaning, we also define plans and prove that it is the maximum over all plans.
3. **The product inequality.** The source gives it for single players and leaves out the induction. We prove it for each family of groups for which each player is outside of the same number $e\ge 1$ of groups. Groups with $k$ players are the main
   example. The proof uses the inequality between the geometric and the arithmetic mean.
4. **The average.** Use $x-1\ge\log x$. The constant is $`p\log(1/p)`$. This counts only the change in the direction of one answer.
5. The theorem is for each $p$. In the source, $p$ is bounded away from zero and one.

Not covered: the reduction of general games to the standard form, and votes at the same time as a special case.

The baton-passing game (Example 4.6) and the equality game (Example 4.7) are in [8AM](8AM.md). A game in which no small group has a large influence (the second part of Theorem 4.6) is in [8AN](8AN.md).
