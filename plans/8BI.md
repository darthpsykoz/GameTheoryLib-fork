# 8BI implementation notes · Fair shares with fixed rates of exchange

Follow `[McL02]` §8.3, Theorem 8.3.3, and §8.4, Theorem 8.4.3 for hyperplane games. The chapter refers to Maschler and Owen (1989), Orshan (1992), and Hart and Mas-Colell (1996), which we did not read. It gives no proofs. The proofs here are our own.

1. **The value.** In [ConsistentValue.lean](../GameTheoryLib/Coalitional/ConsistentValue.lean), an order is a list, and the last player is the head of the list. So the recursion for the last player comes from the recursion on lists.
2. **Balanced contributions.** With efficiency, this condition is the same as the recursion. So it determines the value, and the Shapley value is a special case.
3. **Reduced games.** In [AverageConsistency.lean](../GameTheoryLib/Coalitional/AverageConsistency.lean), a rule gives payoffs for each game and each coalition of a fixed set of players. This is the same style as for the theorem of Hart and Mas-Colell in phase 8R. The reduced game depends on the coalition of outside players.
4. **The average.** The proof is an induction on the number of players. It uses the recursion in all reduced games at the same time.
5. **Uniqueness.** Two players are a special case, and here we need symmetry and covariance. For three or more players, we compare the largest difference with its average.

**Compared with the source.**

- The printed definition of substitutes is too weak, and then no rule has the properties, see the [errata](HGT-errata.md#players-who-can-replace-each-other). We use a stronger definition.
- A rule in the chapter is a function of the sets that the coalitions can reach. Here it could also depend on the rates and numbers that describe these sets. So our uniqueness is a bit stronger. The consistent value does not depend on the description (`consistentValue_congr`).

EconCSLib and LeanInfoTheory are not used here.

Not covered: the theorem of Hart (1994) with marginal contributions (Theorem 8.3.4), and the consistent value of general games without transferable utility (§8.4).
