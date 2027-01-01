# 8BD implementation notes · Products of bargaining games

Follow `[Thoms94]` §4.4, Theorem 11. The chapter refers to Binmore (1984) and gives no proof. That paper was not read. The proof here is our own.

1. **The idea.** In [Multiplication.lean](../GameTheoryLib/Coalitional/Bargaining/Multiplication.lean), we multiply each game with its dual game. The product is always the game in which the players share one unit. So the solution of this one game determines all others.
2. **Why the product is so simple.** For given positive shares, the Nash solution with these weights and its supporting hyperplane give the two factors. This uses the theorem of phase 8L. Shares that are zero follow by a limit.
3. **Separability.** A product of two convex sets is often not convex. So the condition is only for games `K` whose agreements are the products.
4. **Unequal weights.** The same proof works without symmetry, if everybody gains.
5. **The example.** In [TimeAndRate.lean](../GameTheoryLib/Examples/Coalitional/TimeAndRate.lean), the theorem gives the Nash solution of the dual game without a computation. It also shows that the solution of Kalai and Smorodinsky is not separable.

**Compared with the source.**

- The theorem in the chapter is for two players. Here it is for any positive number of players.
- The version with unequal weights is not in the chapter.

EconCSLib and LeanInfoTheory are not used here.

Not covered: linear and super-additive solutions (Theorems 8 to 10), and a variable number of players (Theorem 18).
