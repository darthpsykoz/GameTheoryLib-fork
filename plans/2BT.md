# 2BT implementation notes · An election with uncertain votes

Follow `[Ban02]` §5, Proposition 11. The chapter gives no proof, and refers to Hinich, Ledyard and Ordeshook, and to Lindbeck and Weibull. We did not read these papers.

1. **The game.** In [ProbabilisticVoting.lean](../GameTheoryLib/NormalForm/ProbabilisticVoting.lean), use the zero-sum games of the library. The second player is the maximizer, so the
   second player is the first candidate.
2. **Existence.** Use the theorem of Sion. No joint continuity of the probabilities is necessary.
3. **The position.** Do not differentiate the utilities, because the source does not assume that this is possible. A concave utility lies above its chords, and this is enough for the first-order condition.
   Both candidates then maximize the same weighted sum. This gives the result without any existence theorem.
4. **The quotient.** Take logarithms. The logarithm of a positive and strictly concave function is strictly concave.
5. **The assumption.** The source says that the probability is increasing and differentiable. In [CubicVoters.lean](../GameTheoryLib/Examples/NormalForm/CubicVoters.lean), the derivative is zero
   for equal utilities, and the result is false. So assume a positive derivative.

See the [errata notes](HGT-errata.md#voters-who-do-not-notice-small-differences).

EconCSLib and LeanInfoTheory are not used here.

Not covered: candidates who maximize the probability to win, and voters who abstain.
