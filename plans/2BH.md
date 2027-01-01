# 2BH implementation notes · Subjective probabilities and stochastic dominance

Follow `[Fis94]` §7 (Theorem 7.2), §4 (Theorem 4.2) and §8, and `[MSZ20]` §2.7. The chapter of Fishburn states the theorems without proofs. The proofs here are our own.

1. **Acts are points of a convex set.** In [SubjectiveProbability.lean](../GameTheoryLib/NormalForm/SubjectiveProbability.lean), an act is a function from the states to a convex set of lotteries. The acts are a convex set again. So phase 2BG gives a linear utility function for acts.
2. **One state at a time.** The function is a sum over the states. In each state, it increases with the utility of constant acts. Harsanyi's theorem for one player then gives a multiple of this utility. Here the version with indifference is enough.
3. **Step functions.** In [StochasticDominance.lean](../GameTheoryLib/NormalForm/StochasticDominance.lean), only finitely many amounts matter. We add them one after the other, and change the weight of one step or one kink each time.
4. **The example.** [UnknownUrn.lean](../GameTheoryLib/Examples/NormalForm/UnknownUrn.lean) works for any two different prizes. A player who looks at the worst case is only described by the number of winning balls.

**Compared with the sources.**

- Fishburn allows infinitely many states, but uses acts with finitely many values. We have finitely many states. So we do not need measures.
- His condition A5 is about events that matter for the player. Our condition is about single states, and it is weaker: if a lottery is at least as good, then it is not worse in any state. The theorem shows that it is enough.
- His Theorem 4.2 has strict inequalities. We use weak inequalities, for weakly increasing functions. Instead of an integral of the probabilities, we write the mean of the missing amount. Both are equal.
- The proof of Theorem 2.27 in `[MSZ20]` is the same as here. We only treat risk aversion, and not the two other cases.

EconCSLib and LeanInfoTheory are not used here. Mathlib has Jensen's inequality.

Savage's theorem on probabilities is in [phase 2BQ](2BQ.md), and his theorem on acts is in [phase 2BR](2BR.md).

Not covered: infinitely many states, preferences without probabilities such as the worst case over a set of beliefs, and measures of risk aversion (Arrow and Pratt).
