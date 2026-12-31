# 8AN implementation notes · Elections that no small group can rig

Follow `[Lin94]`, §4.3: the second part of Theorem 4.6 and Proposition 4.2 (pages 1381–1384). The source only sketches the proof. The papers of Alon and Naor and of Boppana and Narayanan were not read.

1. In [HardToRig.lean](../GameTheoryLib/Coalitional/HardToRig.lean), an election is an inductive type, like the coin-flipping games of [8AG](8AG.md). The winner can flip one more coin.
2. **Random trees.** The complete trees of depth $d$ form a finite type. Use averages over this type, not measures.
3. **Mean and variance.** This is Proposition 4.2. Its text in our copy is damaged at the factor of the mean. We use the factor $3/4$, which is a little larger than $1/\sqrt2$. This avoids roots.
4. **All groups at once.** The sum of the variances over all groups goes to zero. So one tree is close to the mean for all groups. We do not need Chebyshev's inequality as a separate step.
5. The bound for the group is linear in its share because the distance to the mean is at most $1/n$.

**Differences from the source.** The source allows all shares $δ<1/2$, by a method with higher moments. The variance is enough for $δ<1/3$. The source also says that the protocol of Alon and Naor is immune against $n/3$ players. We only treat groups with a share below $1/3$, but we get a bound that is linear in the share.

Not covered: shares from $1/3$ to $1/2$, an explicit tree, and the depth of the tree.
