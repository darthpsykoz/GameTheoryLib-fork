# 8AX implementation notes · Bargaining when new players arrive

Follow `[Thoms94]` §§6.2, 6.3 and 6.5.

1. **Fewer players.** In [NewPlayers.lean](../GameTheoryLib/Coalitional/Bargaining/NewPlayers.lean), `among G f` is the game among the players `f i`, for an injective map `f`. The set of alternatives is a projection. If players can give up gains, then this is the section in which all others get nothing. A permutation of the players is a special case, so anonymity needs no new definition of a game.
2. **Different numbers of players.** The chapter has one solution concept for all finite sets of players. For Theorem 19, we only need one for two players and one for three players. For Theorem 20, we take a family `φ n`.
3. **Simpler games.** The chapter builds the large game as the convex hull of several sets. We use conditions on neighbors on a circle (Theorem 19), or the intersection of two conditions (Theorem 20). So we do not have to compute sections of a convex hull.
4. **Guarantees.** [Guarantees.lean](../GameTheoryLib/Coalitional/Bargaining/Guarantees.lean) has our own proofs of Theorems 23 and 24. One family of games is enough for both upper bounds: some players share one budget.
5. **The example.** [ThreeGardens.lean](../GameTheoryLib/Examples/Coalitional/ThreeGardens.lean) shows that the Nash solution is not population monotone. The chapter only states this.

**Compared with the source.**

- The number in Theorem 24 is wrong, see the [errata](HGT-errata.md#guarantees-for-a-group).
- Theorem 20 asks for Pareto-optimality, but the egalitarian solution is only weakly efficient. We ask for weak efficiency.
- Theorem 19 is only proved for two players, as in the chapter. Theorem 20 is proved if the egalitarian solution is efficient. In general, we only prove one inequality. The chapter uses continuity for the rest.

EconCSLib and LeanInfoTheory are not used here.

Theorem 25 in §6.5 is in [phase 8BH](8BH.md).

Not covered: Theorem 18 (consistency and the Nash solution), Theorem 19 for more players, and the other comparisons in §6.5 and §6.6.
