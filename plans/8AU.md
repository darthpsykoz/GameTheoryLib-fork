# 8AU implementation notes · Partners who share equally, and moves of single players

Follow `[Gre94]` §§5 and 6. The chapter states the results without proofs and refers to `[DrGr80]` and `[FaSc88]`. The proofs here are our own, and the papers were not compared.

1. **Fixed payoffs.** In [FixedPayoffs.lean](../GameTheoryLib/Coalitional/FixedPayoffs.lean), a coalition `S` gives `u S i` to its member `i`. The values of players outside `S` have no meaning and are never used.
2. **One ranking.** The condition of the chapter compares two players who belong to both coalitions. This is too weak, see the [errata](HGT-errata.md#players-who-agree-about-coalitions). `IsCommonRanking` asks for one function that ranks all coalitions.
3. **Similar abilities.** The chapter only says that the coalitions in stable partitions are consecutive. We use the assumption that a coalition gets better if an able player replaces a less able one.
4. **Single moves.** In [SingleMoves.lean](../GameTheoryLib/Coalitional/SingleMoves.lean), the payoffs can be transferred. A move with the consent of all partners increases the sum of all worths. So a structure with the largest sum is stable.
5. **The example.** [RestlessPartners.lean](../GameTheoryLib/Examples/Coalitional/RestlessPartners.lean) has the game of the chapter with the worths `1`, `4` and `0`, and the counterexample to the condition in point 2.

**Compared with the source.**

- For stability under contracts, the old and the new partners may also pay each other. So fewer structures are stable, and the existence theorem is stronger.
- The chapter says that the stable partition is unique "generically". Here it is unique if the common ranking has no ties.

Not covered: stability under contracts without transferable utility, and a process that leads to it.
