# 8AC implementation notes · Stable sets

Follow `[Luc92]`, §2 (pages 547–549), §4 (pages 554–556) and §6.1 (pages 567–568).

1. In [StableSet.lean](../GameTheoryLib/Coalitional/StableSet.lean), first define stable sets for any relation. The source calls this an abstract game.
   Existence and uniqueness without cycles are known results for directed graphs that the source does not state. The proofs are our own.
2. For coalitional games, use the relation `Dominates` of [Domination.lean](../GameTheoryLib/Coalitional/Domination.lean) and the imputations. The same
   file has another version, `IsStableSet`, in which all feasible vectors are allowed, as in the paper of Shapley. We keep both versions.
3. The source gives short proofs for the stable set of a minimal winning coalition, and states the main simple solution without a proof. Our proof uses the
   players who get less than their prize: either they win, or the others do.
4. For three players with majority, the source says that the two kinds of stable sets are all, without a proof. It refers to
   the book of von Neumann and Morgenstern (1944) for complete proofs, so the result is not new. The proof in
   [StandardsOfBehavior.lean](../GameTheoryLib/Examples/Coalitional/StandardsOfBehavior.lean) is our own.
5. For one seller and two buyers, the source gives the condition for a stable set as necessary. In
   [SellerAndTwoBuyers.lean](../GameTheoryLib/Examples/Coalitional/SellerAndTwoBuyers.lean), it is also sufficient if the curve starts where the seller gets
   nothing and ends where the seller gets everything.

Not covered: other games with three players (Examples 5 and 6), games with four players, the game with ten players without a stable set, and symmetric games
(§§6.2–9).
