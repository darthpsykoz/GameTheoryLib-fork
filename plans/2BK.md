# 2BK implementation notes · Which of two equilibria is less risky

Follow `[vDa02]` §5.2. The chapter gives the main steps for the axioms, and a short argument for the game with noise. It refers to Harsanyi and Selten (1988) and to Carlsson and van Damme (1993).

1. **The games.** In [RiskDominance.lean](../GameTheoryLib/NormalForm/RiskDominance.lean), a game is a `TwoPlayerGame Bool Bool ℝ`. The losses and the thresholds have one formula for both equilibria.
2. **Best responses.** We use the mixed best-response equivalence in [BestResponseEquivalence.lean](../GameTheoryLib/NormalForm/BestResponseEquivalence.lean). One direction uses a game in which both players have the same mixed action. The other direction is the theorem on affine changes of the payoffs.
3. **The axioms.** A risk order has values in `SignType`. So the first axiom of the chapter (exactly one of three cases) is part of the type.
4. **The symmetric game.** For a threshold `t`, the payoffs are `2 - t`, `0`, `1` and `t`. Then player 1 prefers the first equilibrium and player 2 the second one.
5. **Noise.** In [GlobalGame.lean](../GameTheoryLib/Information/Bayesian/GlobalGame.lean), the difference of the two errors has no atoms, and it is negative with the probability one half. The proof takes the lowest number at which a player can choose not to invest.
6. **The example.** [SharedWell.lean](../GameTheoryLib/Examples/NormalForm/SharedWell.lean) has the two games of Figure 10.

**Compared with the source.**

- "Symmetric" means here that the players change their roles and the actions change their names. Otherwise both players would prefer the same equilibrium, and the axiom would be empty.
- We ask that games with the same best responses have the same order in all three cases. The chapter only asks this for one case, and this is not enough; see the [notes](HGT-errata.md#axioms-for-risk-dominance).
- In the game with noise, the chapter has costs that are uniform on an interval, and an approximate equation. We let all real costs be equally likely. Then the belief of a player has the same form for each number, and the result is exact.
- The chapter eliminates dominated actions step by step. We take any sets of actions that the players can justify. This includes all actions that survive such an elimination, and all equilibria.

EconCSLib and LeanInfoTheory are not used here.

Not covered: games with more players or actions, the tracing procedure (§5.3), and payoffs that change in a more general way with the noisy number.
