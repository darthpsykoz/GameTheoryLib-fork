# 8AD implementation notes · Influence on a vote

Follow `[Lin94]`, §4.1 (pages 1373–1377).

1. In [Influence.lean](../GameTheoryLib/Coalitional/Influence.lean), a rule is any family $W$ of groups. It does not need to be monotone, so it is more general than a voting game. The influence is a number of groups divided by
   $2^n$, and this is the probability in the source.
2. For one player in a voting game, the influence is the index of Banzhaf. The source says this without a proof.
3. **Proposition 4.1.** The source gives no proof. Replace a group $S\in W$ by $`S\cup\{j\}`$ if the larger group is not in $W$. The number of groups stays the same. For a set $T$ without $j$, the votes from which $T$ can reach yes change in the same way, or
   there are fewer of them. For no, look at the votes from which $T$ cannot reach no.
4. Repeat this until the rule is monotone. In Lean, we take a rule with the largest groups among all rules with these bounds.
5. **Hart's bound.** In [InfluenceBound.lean](../GameTheoryLib/Coalitional/InfluenceBound.lean), use induction on the players. The source only states the case $p=1/2$. We have the bound $`2p\log_2(1/p)`$ for each $p$. It is exact for $`p=2^{-r}`$. For other
   values of $p$, Hart's theorem gives a better bound, which is not covered.
6. The proof uses families of sets with and without one element from Mathlib (`Finset.memberSubfamily`).

The theorem of Kahn, Kalai and Linial (some player has at least the influence $c\log n/n$) is in [8AE](8AE.md).

Not covered: the influences in the example "majority". Games in which the players act one after the other (§4.3) are in [8AG](8AG.md).
