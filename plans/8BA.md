# 8BA implementation notes · The disagreement point in bargaining

Follow `[Thoms94]` §§5.1, 5.2 and 5.3. The chapter states the facts without proofs. The proofs here are our own.

1. **A new disagreement point.** In [DisagreementPoint.lean](../GameTheoryLib/Coalitional/Bargaining/DisagreementPoint.lean), the new game only keeps the agreements that are not worse than the new point. Then the players can still give up a part of their gains, and the largest payoffs of the Kalai–Smorodinsky solution are the right ones.
2. **A better fallback position.** For the Nash solution, compare the products of the gains in both games. For the two other solutions, the new solution would be worse for everybody than the old one.
3. **Concavity and moves.** A mixture of two proportional solutions lies on the line of the mixed game. For the Nash solution, use the supporting hyperplane.
4. **Risk sensitivity.** In [RiskSensitivity.lean](../GameTheoryLib/Coalitional/Bargaining/RiskSensitivity.lean), a new unit for one player is a special case of phase 8AW, and so is the way back. Then change the units one after the other.
5. **The example.** [ThreeLinks.lean](../GameTheoryLib/Examples/Coalitional/ThreeLinks.lean) has one formula for all fallback positions of the first link.

**Compared with the source.**

- Thomson only says that the Nash solution violates the stronger condition and the concavity. The example with the links is our own.
- In the second part of Theorem 16, he also asks for efficient agreements. This is not needed.
- His solutions are defined for all concrete problems. We use the set of payoffs from sure outcomes, as in phase 8AW.

EconCSLib and LeanInfoTheory are not used here.

Not covered: the characterizations with the disagreement point (Theorems 12, 13 and 14), Theorem 17, and the continuous Raiffa solution.
