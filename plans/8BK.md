# 8BK implementation notes · One tax for a public good

Follow `[Kur94]` §2.3, Theorems 2.3A to 2.3D. The chapter gives no proofs, and refers to Guesnerie and Oddou (1981), and to Greenberg and Weber (1986). We did not
read these papers. The proofs here are our own. Games without transferable utility and Scarf's theorem are from [phase 8](8.md).

1. **Structures.** In [NTUStructures.lean](../GameTheoryLib/Coalitional/NTUStructures.lean), a structure of coalitions is a partition of the players. It gives balanced
   weights, so a balanced game can do everything in one coalition.
2. **Pairs of players.** In [TaxGame.lean](../GameTheoryLib/Coalitional/TaxGame.lean), the rates that are good enough for one player form an interval. Helly's theorem on the line
   reduces all questions to two players.
3. **Balanced games.** Let two players never be together in a coalition with a positive weight. Take the poorest coalition of each of them. Together, they are not richer than all
   players, because the two families of coalitions are disjoint. Only the total income matters for the tax, so we can replace one of them by the complement of the other.
4. **The core.** Apply Scarf's theorem.

**Compared with the source.**

- The chapter uses strictly quasi-concave utilities for Theorems 2.3A to 2.3C. We only need the weaker conditions of Theorem 2.3D. The incomes can be zero.
- We do not need that more of the private good is better.
- The chapter only considers nonnegative payoffs. We allow all real payoffs.
- Remark (1) of the chapter is false as printed, see the [errata](HGT-errata.md#stable-and-efficient-payoffs). Our version of remark (3) assumes that the game is balanced. For tax games, this is the
  same condition.

EconCSLib and LeanInfoTheory are not used here.

Not covered: local public goods (§3), and the Shapley value of games with public goods (§2.4).
