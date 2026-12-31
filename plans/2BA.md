# 2BA implementation notes · Pure equilibria if the payoffs can jump

Follow `[LT11]`, §§2.2.1, 2.2.2 and 2.2.5. The source gives no proofs. The papers of Reny (`[Ren99]`) and Tian (`[Tia15]`) were not read, so the proofs here are our own.

1. **Definitions.** In [BetterReplySecure.lean](../GameTheoryLib/NormalForm/BetterReplySecure.lean), use games with action sets in larger spaces (`ConstrainedGame`), because the proof needs averages of actions. "Near $x$" means near $x$ among the feasible profiles.
2. **Two simple conditions.** Continuous payoffs are enough. The second condition, with a continuous sum of the payoffs, is easy to check in examples in which players share something.
3. **Reny's theorem.** In [DiscontinuousExistence.lean](../GameTheoryLib/NormalForm/DiscontinuousExistence.lean), reduce it to a game with continuous linear payoffs, in which the players choose weights on finitely many actions. This game has an equilibrium by the theorem in [2J](2J.md). No new fixed-point theorem is needed.
4. **Tian's theorem.** In [RecursiveUpset.lean](../GameTheoryLib/NormalForm/RecursiveUpset.lean), prove it for a relation on a compact space. Then apply it to the sum of the gains of all players.
5. **Examples.** [StationsOnStreet.lean](../GameTheoryLib/Examples/NormalForm/StationsOnStreet.lean) uses Reny's theorem. [NoLargestPayoff.lean](../GameTheoryLib/Examples/NormalForm/NoLargestPayoff.lean) shows that the payoffs have to be bounded.

**Differences from the source.** Theorem 49 does not mention bounded payoffs, see the [errata](LT11-errata.md#better-reply-secure-games). The condition with payoff-secure games is not in the source. Theorem 65 is stated for strategies; we allow all compact topological spaces, also without the Hausdorff property. In the example of the
stations, one can also find the equilibrium directly: both stations go to a point with half of the users on each side.

For mixed equilibria if the payoffs can jump (Theorem 66 of the source), see [2BB](2BB.md).
