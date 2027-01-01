# 2BN implementation notes · Preferences that can go in a circle

Follow `[Fis94]` §5. The chapter states the results and refers to other papers for the proofs. The proofs here are our own. Lotteries and linear utility functions are from [2BG](2BG.md).

1. **The definition.** In [ComparisonUtility.lean](../GameTheoryLib/NormalForm/ComparisonUtility.lean), a comparison utility is the SSB function of the chapter. We only ask that it is linear in the first lottery. By symmetry, it is also
   linear in the second one.
2. **Uniqueness.** If a lottery is between two others, then it is as good as a mixture of them. This gives the same ratio of the two functions for both pairs. Then go from one pair to all pairs.
3. **Best lotteries and games.** Both use the theorem on [products of simplices](../GameTheoryLib/MathlibExtras/SimplexProduct.lean), which follows from Ky Fan's inequality. For a given profile, compare all outcomes with the
   outcome of this profile. This is a usual game with payoffs, and the own payoff of the profile is zero.
4. **The examples.** In [LaptopChoice.lean](../GameTheoryLib/Examples/NormalForm/LaptopChoice.lean), the three rankings are those of Condorcet. In [LotteryChoices.lean](../GameTheoryLib/Examples/NormalForm/LotteryChoices.lean), the weights for the choices of Allais are our own.

**Compared with the source.** The chapter states the theorem on games for players who compare lotteries on finitely many pure strategies. Here the actions can also lead to lotteries in any convex set.

EconCSLib and LeanInfoTheory are not used here.

Not covered: the conditions on preferences that give a comparison utility (Fishburn 1982), the conditions for weighted utilities, lotteries with infinitely many outcomes, and the other models in §5.
