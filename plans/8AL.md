# 8AL implementation notes · Large games almost have a core

Follow `[Kann92]`, §8, pages 385–389: the definitions of the weak and the strong `ε`-core, Theorem 8.1 (Shapley and Shubik), Remark 8.1 and Theorem 8.3 (Wooders). The source gives an outline of the proof of Theorem 8.3.

1. **The weak `ε`-core.** The strong `ε`-core is already the `ε`-core in `LeastCore`. Remark 8.1 follows from the stable worth in `BalancedCover`. See [WeakEpsilonCore.lean](../GameTheoryLib/Coalitional/WeakEpsilonCore.lean).
2. **A different proof.** The source uses balanced collections with rational weights in each replica game. In [Technology.lean](../GameTheoryLib/Coalitional/Technology.lean), we use mixtures of groups of any size, and round the number of copies down. So the weights can be real numbers,
   and we get one vector of payoffs for all replica games. The separation lemma from 8AK gives these payoffs.
3. **More than the source.** Players of the same type get the same payoff, each player gets at least the own worth, and the payoffs are close to a fixed vector.
4. **Markets.** Theorem 8.1 of the source has players with the same utility, and a continuous lower bound for the utility. In [LargeMarket.lean](../GameTheoryLib/Coalitional/LargeMarket.lean), we apply Wooders' theorem, so the types can have different utilities, and we need no lower bound.
   The bundles are all vectors with nonnegative coordinates. The worth of a coalition is a supremum, because the utilities do not need to be continuous.
5. The example in [OddPlayer.lean](../GameTheoryLib/Examples/Coalitional/OddPlayer.lean) is our own.

We also complete the list of differences from the source in [the plan of 8AK](8AK.md).

The strong `ε`-core of large markets (Theorem 8.2) is in [8AO](8AO.md).

Not covered: a compact space of types (Theorems 8.4 and 8.5), and games without transferable utility.
