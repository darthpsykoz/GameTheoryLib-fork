# 2AT implementation notes · How long players with mistakes need

`[LT11]`, Proposition 152 (page 143) gives a time for the players of [2AO](2AO.md). It does not hold in general, see the
[errata](LT11-errata.md#the-time-with-mistakes). The statements and proofs here are our own. The methods are well known for Markov chains.

1. **Influence.** If player $j$ changes the action, then the difference of the payoffs of two actions of $i$ changes by at most $L_{ij}$. Let
   $\sum_{j\ne i}L_{ij}\le c\eta$ for each $i$.
2. **Two Gibbs laws.** Let the values of $u-v$ differ by at most $D$. Then the Gibbs law of $u$ is at least $e^{-D/\eta}$ times the one of $v$. So the averages of a
   function with values in an interval of length $C$ differ by at most $(1-e^{-D/\eta})C\le DC/\eta$. This is `iConvexComb_gibbs_sub_le` in
   [GibbsLaw.lean](../GameTheoryLib/MathlibExtras/GibbsLaw.lean).
3. **One step.** Let $f$ change by at most $d_j$ if only player $j$ changes. After one step, the average of $f$ changes by at most
   $`\sum_{i\ne j}m_i(d_j+L_{ij}d_i/\eta)`$ if player $j$ changes at the start. The sum over $j$ is at most $`\sum_i(1-m_i(1-c))d_i`$.
4. **Fast.** So after $n$ steps, two starts give averages of $f$ that differ by at most $(1-\nu(1-c))^n\sum_jd_j$, where $\nu\le m_i$ for all $i$. For the indicator of
   a set, all $d_j$ are one. With $m_i=1/K$, use $1-x\le e^{-x}$.
5. **Slow.** In [SlowChain.lean](../GameTheoryLib/MathlibExtras/SlowChain.lean), let the first law be at most $C$ times a stationary law $q$. Then this holds at each time.
   If a set $B$ can only be reached from $D$, then its probability grows by at most $C q(D)$ in each step. For the start $\sigma$, take $C=1/q(\sigma)$.

**Examples.**

- In [SharedChannels.lean](../GameTheoryLib/Examples/NormalForm/SharedChannels.lean), one more user of a channel costs $w$. So $L_{ij}=2w$, and $c=1/2$ if
  $\eta\ge4wK$.
- In [CoinsOneByOne.lean](../GameTheoryLib/Examples/NormalForm/CoinsOneByOne.lean), let $S$ be the number of players with the first action minus the number of the others.
  At the start, $S=K$. After $n$ steps, the average is $M=K(1-1/K)^n$, and the average of $S^2$ is at most $K+M^2$. In the stationary law, they are $0$ and $K$. So the
  set $S>M/2$ shows the start if $M^2$ is much larger than $K$. This is true for about $\frac12K\log K$ steps.
- In [LargeHunt.lean](../GameTheoryLib/Examples/NormalForm/LargeHunt.lean), there are $2r$ players. With $k$ hunters of the stag, the potential is
  $4\max(k-r,0)+2r-k$. It is $2r$ at the start and $r$ for $k=r$. There are $4^r$ profiles, and $4^re^{-r/\eta}\le e^{-2r}$ for $\eta\le1/4$.

Not covered: the time for little noise in games without such a passage, and the best constants.
