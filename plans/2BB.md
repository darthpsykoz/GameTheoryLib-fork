# 2BB implementation notes · Mixed equilibria if the payoffs can jump

Follow `[LT11]`, §2.2.6. The source gives no proof. The paper of Reny (`[Ren99]`) was not read, so the proofs here are our own.

1. **Mixed strategies as points of a vector space.** In [ProbabilityMeasureFixedPoint.lean](../GameTheoryLib/MathlibExtras/ProbabilityMeasureFixedPoint.lean), a probability measure is already described by its integrals of continuous functions. Make these lemmas public, and add that mixtures of measures give mixtures of integrals.
2. **Reny's theorem for mixed strategies.** In [DiscontinuousMixed.lean](../GameTheoryLib/NormalForm/DiscontinuousMixed.lean), apply the theorem of [2BA](2BA.md) to this description. The expected payoff is linear in the own mixed strategy.
3. **Lower bounds for integrals.** In [WeakLowerBound.lean](../GameTheoryLib/MathlibExtras/WeakLowerBound.lean), compare the integrals of two functions for two close measures. The functions do not need to be continuous. A small set of exceptions is allowed.
4. **Safe replies.** The condition for mixed strategies is hard to check directly. With a continuous sum of the payoffs, a condition on the pure payoffs is enough. The safe reply may depend on the mixed strategies of the others.
5. **Sellers on a line.** In [PlacesOnLineMixed.lean](../GameTheoryLib/NormalForm/PlacesOnLineMixed.lean), use the model of [2AA](2AA.md). The safe reply for a place is a small step to the left or to the right, each with probability $1/2$.
6. **A game without a mixed equilibrium.** In [NoMixedEquilibrium.lean](../GameTheoryLib/Examples/NormalForm/NoMixedEquilibrium.lean), use the game of Sion and Wolfe. `[BO99]`, §4.3, mentions their paper, but does not describe the game. The game is well known. The paper (`[SW57]`) was not read.

**Differences from the source.** Theorem 66 asks that the game itself is better-reply secure. This is not enough, see the [errata](LT11-errata.md#mixed-equilibria-and-better-replies). We ask this for the game with mixed strategies. We also ask that the payoffs are measurable and bounded. The actions do not need to be convex. The condition with safe replies and the result on random places are not in the sources that we used.

For the equilibrium of three sellers in a closed form, see [2BC](2BC.md).
