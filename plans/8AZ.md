# 8AZ implementation notes · The egalitarian value

Follow `[McL02]`, §§6 and 7.1. The chapter states the results of Kalai and Samet (1985) and of Hart and Mas-Colell (1989) without proofs. The proofs here are our own, and the papers were not compared.

1. **The game.** [Egalitarian.lean](../GameTheoryLib/Coalitional/Egalitarian.lean) uses `NTUGame` from Phase 8O. A coalition gives a set of payoffs for all players, and only the payoffs of its members matter.
2. **Limits.** The chapter supposes that each increasing sequence of possible payoffs has an upper bound. We only need that a coalition cannot give more and more to all of its members (`HasLimits`). We do not need convex sets.
3. **The potential.** `potential` is a recursion on the number of members. It takes the largest common gain.
4. **Uniqueness.** One comparison of two potentials (`IsPotential.mono`) gives the uniqueness and the monotonicity.
5. **Solutions.** `IsEgalitarianSolution` is Definition 6.1.1 with dividends. A Möbius inversion connects it with the potential.
6. **Special cases.** The weighted potential from [WeightedShapley.lean](../GameTheoryLib/Coalitional/WeightedShapley.lean) is the potential of a game with transferable utility. For bargaining, we get `d + t w` on the boundary.
7. **The example.** [Banker.lean](../GameTheoryLib/Examples/Coalitional/Banker.lean) has the numbers of Example 5.3.1, after Owen (1972). The chapter gives (2/5, 2/5, 1/5) as the value of Harsanyi.

The consistent value of Maschler and Owen is in [phase 8BI](8BI.md), and the value of Shapley is in [phase 8BJ](8BJ.md).

Not covered: the axioms that single out the egalitarian value (Theorem 6.2.1), and the value of Harsanyi for games without transferable utility.
