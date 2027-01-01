# 8AS implementation notes · The kernel and the prekernel

`[Masc92]`, §§4 and 6, states the results and leaves most of the proofs to the original papers. The proofs here are our own. The original papers were not compared. The bargaining set is in [8H](8.md), and games with three players are in [8AR](8AR.md).

1. **The nucleolus.** In [BargainingSet.lean](../GameTheoryLib/Coalitional/BargainingSet.lean), the proof that the nucleolus is in the bargaining set already used the right idea: if the surplus of one player is larger, then a small payment makes the nucleolus better. This step is now a separate lemma (`exists_excess_le_of_mem_nucleolusOn`).
2. **Coalitions, not surpluses.** The surplus is a maximum over coalitions. In [Kernel.lean](../GameTheoryLib/Coalitional/Kernel.lean), we use it only through an upper bound, a lower bound, and a coalition that gives the maximum. For a player against the same player there is no such coalition, and the value has no meaning. All statements are about two different players.
3. **0-monotonic games.** For the kernel, we take a largest coalition among those with the largest excess. It contains all players who get only their own worth. For the prekernel, a player with less than the own worth would be in all coalitions with the largest excess.
4. **Peleg's theorem.** In [PrekernelConsistency.lean](../GameTheoryLib/Coalitional/PrekernelConsistency.lean), the reduced game keeps the surpluses. For two players, four of the properties leave only one payoff vector. So two solutions with all properties are contained in each other.
5. **Examples.** In [MyAunt.lean](../GameTheoryLib/Examples/Coalitional/MyAunt.lean), the first game is Example 4.15 with the worth 7 in place of 100. We use its superadditive cover, which the source calls a weighted majority game, because in the source the coalition of all players is worth nothing. The second game is our own. It shows that Theorem 4.9 is only true for the coalition of all players, as the source says.

**Compared with the source.**

- Theorem 4.8 is stated there for games in which single players are worth nothing. This is not needed.
- Theorem 4.10 is stated there for the kernel without a coalition structure. Here it is for all coalition structures.
- Theorem 4.14 is stated there for all coalition structures. Here it is for the coalition of all players.
- In Theorem 6.5, covariance is only assumed for additive games that are added, and consistency only for two players. So the uniqueness is a little stronger. The set of possible players can be finite.
- The one-element kernel for three players is an addition.

Not covered: the kernel as a union of polytopes, its dimension (Theorem 4.6), the seven-person projective game (Example 4.5), Theorem 4.11, and the axioms for the prenucleolus (Theorem 6.3).
