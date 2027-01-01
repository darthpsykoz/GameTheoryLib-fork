# 8BE implementation notes · Bargaining, tossing a coin, and measuring utility

Follow `[Thoms94]` §4.1 (Theorem 4) and §4.2 (Theorem 5). The chapter gives no proof of Theorem 4, and the proof here is our own. For Theorem 5, it draws the two functions in a figure.

1. **Random dictators.** In [RandomDictator.lean](../GameTheoryLib/Coalitional/Bargaining/RandomDictator.lean), the lots can have unequal probabilities. Then the weights of the Nash solution are these probabilities.
2. **The large game.** It is the game of phase 8BD in which the players share one unit, with other units. In this game, the random dictator already gives an efficient agreement, so the solution has no choice.
3. **Ordinal invariance.** In [OrdinalInvariance.lean](../GameTheoryLib/Coalitional/Bargaining/OrdinalInvariance.lean), we use the square function for one player and the same function from the other end for the other player. This is one explicit choice of the two functions in the figure.
4. **The example.** In [TwoHeirs.lean](../GameTheoryLib/Examples/Coalitional/TwoHeirs.lean), the Nash solution is exactly as good as the coin.

**Compared with the source.**

- The chapter has the disagreement point zero. Here it can be any point.
- In the chapter, Theorem 5 is for a larger domain with games that are not convex. Here a solution only has to work for convex games, so this is a stronger theorem.
- Unequal probabilities are not in the chapter.

EconCSLib and LeanInfoTheory are not used here.

The ordinal solution for three players (Theorem 6) is in [phase 8BG](8BG.md). Not covered: the theorem on the same function for all players (Theorem 7).
