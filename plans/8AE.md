# 8AE implementation notes · The theorem of Kahn, Kalai and Linial

Follow `[Lin94]`, §4.1, Theorems 4.1 and 4.2 and Corollary 4.1 (pages 1375–1376).

1. The source sketches a proof with Fourier analysis and an inequality of Beckner. Mathlib does not have this inequality for the cube. We use a different proof with a logarithmic Sobolev inequality. The idea is from `[FS07]` and `[Ross06]`, and
   the details are our own.
2. [CubeVariance.lean](../GameTheoryLib/MathlibExtras/CubeVariance.lean) is about functions on the subsets of a finite set and has no game semantics. The mean is a finite sum divided by $2^n$, so no measure theory is necessary.
3. **The logarithmic Sobolev inequality.** Prove it for two points with $`\log x\le x-1`$. Then take averages over one coordinate after the other. The constant is two times the best one. This only changes the constants in the results.
4. **Orthogonal changes.** Take averages of $f$ over one coordinate after the other. Induction on the set of coordinates gives the changes $d_j$ with all properties at the same time.
5. In [InfluenceLogBound.lean](../GameTheoryLib/Coalitional/InfluenceLogBound.lean), first prove the bound for the sum of the squares. The bound for one player follows. The source has no explicit constant. We have $`\frac{2}{3}p(1-p)`$ for each $p$, where
   $\log$ is the natural logarithm.
6. **Corollary 4.1.** The source says that one can use the theorem again and again. We give an explicit bound for groups with at most $k$ players. The rule does not need to be monotone.

The example "tribes" in [8AF](8AF.md) shows that the order $\log n/n$ is the best possible one.

Not covered: votes with more than two options for each player (Theorem 4.3). Games in which the players act one after the other (§4.3) are in [8AG](8AG.md).
