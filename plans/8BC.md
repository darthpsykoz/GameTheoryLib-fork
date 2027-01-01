# 8BC implementation notes · The Shapley value with many small players

Follow `[Ney02]` §2, Proposition 1. The chapter refers to Kannai (1966) and Dubey (1980) for the proof. The proof here is our own.

1. **Owen's formula.** In [SmallPlayers.lean](../GameTheoryLib/Coalitional/SmallPlayers.lean), the Shapley value is an integral over the probability `t`, see phase 8V. So each player joins independently of the others, and we do not need random orders.
2. **The mean squared distance.** It has an exact formula, by induction over the players. So we do not need measure theory for the random coalition.
3. **Close and far coalitions.** Close to the diagonal, the derivative changes little. Far from the diagonal, the squared distance is large. One inequality for both cases is enough: the error is at most `ε / 2` plus a constant times the squared distance.
4. **The derivative.** It only has to exist on the cube, in the sense of `HasFDerivWithinAt`. The mean value inequality is used on a segment.
5. **The examples.** [ManyTransmitters.lean](../GameTheoryLib/Examples/Coalitional/ManyTransmitters.lean) has one resource and two resources.

**Compared with the source.**

- The statement is the same. The number `δ` does not depend on the number of players, and the error is in proportion to the resources of the player.
- We also state that the diagonal formula divides the whole worth.

EconCSLib and LeanInfoTheory are not used here.

Not covered: weighted majority games with many small players (Propositions 2 and 3), and games with infinitely many players.
