# 8BL implementation notes · Coalitions that see each other

Follow `[Web94]` §8 and the part of §9 on the balanced extension. The chapter gives no proofs for these claims.

1. **Covers.** In [CoverDomination.lean](../GameTheoryLib/Coalitional/CoverDomination.lean), show that a coalition that reaches a payoff vector only in the cover has a part that already
   reaches it in the game. One lemma covers both covers.
2. **Seeing.** In [Seeing.lean](../GameTheoryLib/Coalitional/Seeing.lean), do not define the extension of the game to the cube. Define directly when a line is on the upper boundary.
   The theorem of Bondareva and Shapley for a small auxiliary game turns this into prices.
3. **Exact games.** The chapter says that a game is exact if and only if each coalition sees all players and the empty coalition. One direction is false. We looked for a
   counterexample with linear programs. Small random games gave none, and a game with six players was found from three teams that overlap in pairs.
4. **Repair.** Replace the two lines by the triangle of the coalition, the empty coalition and all players. This is the theorem of Bondareva and Shapley for a game in
   which the other players can also claim what the coalition does not need.
5. **The example.** In [SixPartners.lean](../GameTheoryLib/Examples/Coalitional/SixPartners.lean), give explicit prices and let the kernel check all pairs of coalitions.

See the [errata notes](HGT-errata.md#games-in-which-all-coalitions-see-each-other).

EconCSLib and LeanInfoTheory are not used here.

Not covered: the picture for symmetric games, and the theorem that market games are the totally balanced games, which is already in [Market.lean](../GameTheoryLib/Coalitional/Market.lean).
We do not know if there is a counterexample with fewer than six players.
