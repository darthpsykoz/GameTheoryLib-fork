# 2BG implementation notes · Expected utility and social utility

Follow `[Fis94]` §4, with the conditions of Jensen, and `[Har92]` §4. Both chapters state the theorems without proofs. The proofs here are our own.

1. **Convex sets, not lists of outcomes.** In [ExpectedUtility.lean](../GameTheoryLib/NormalForm/ExpectedUtility.lean), a lottery is a point of a convex set in a real vector space. So the theorem is also true for infinitely many outcomes, and no best or worst outcome is needed. Maschler, Solan and Zamir treat finitely many outcomes, and infinitely many if there is a best and a worst one.
2. **Relations.** `R p q` says that `p` is at least as good as `q`. `p` is better than `q` if `R q p` is false. Nothing is assumed for points outside the convex set.
3. **The opposite preference.** It satisfies the same conditions. So we prove the lemma on mixtures of equally good lotteries only if some lottery is better. The other case follows.
4. **One utility function.** We first find a function between two lotteries. Two such functions agree if they have the values `0` and `1` at two fixed lotteries. So we do not need separate formulas for lotteries that are better or worse than both fixed ones.
5. **Harsanyi's theorem.** In [SocialUtility.lean](../GameTheoryLib/NormalForm/SocialUtility.lean), one separation theorem gives both versions, with positive weights and with any weights.
6. **The examples.** In [LotteryChoices.lean](../GameTheoryLib/Examples/NormalForm/LotteryChoices.lean), the certain prize is from `[Fis94]` §5. The coin is a well-known objection to Harsanyi's theorem.

**Compared with the sources.**

- Harsanyi's Theorem 3 assumes that the utility functions of the players are linearly independent. This is not needed for the existence of positive weights.
- The source writes the social utility as a sum without a constant. A utility function is only unique up to a constant, so we write `+ b` for a given one.
- Equal weights need a comparison of the units of different players (Axiom 5). This is not covered.

**Other Lean proofs.** There is another [Lean proof](https://arxiv.org/abs/2506.07066) of the theorem of von Neumann and Morgenstern, in a separate project. We did not compare it or use it. EconCSLib and LeanInfoTheory are not used here.

Not covered: risk aversion, subjective probabilities (Savage), and preferences that are not complete.
