# 2AS implementation notes · Relays that send estimates

Follow `[LT11]` §8.4.2 (pages 231–232), Theorem 190. The book refers to Belmega et al. (2011) for the proof. This paper was not read. The proof in
[RelaysWithEstimates.lean](../GameTheoryLib/Examples/NormalForm/RelaysWithEstimates.lean) is our own.

1. Consider one user with the power $x$ on one channel. Let $g$ and $a$ be the gains to the receiver and to the relay. The receiver has the disturbance $I$, the
   relay has the disturbance $B$, and $m$ is their correlation. By the inequality of Cauchy and Schwarz, $|m|^2<IB$.
2. Let $U=|g|^2B+|a|^2I-2\mathrm{Re}(g\bar a\bar m)$ and $D=IB-|m|^2$. The compression noise (8.38) is $n=(xU+D)/W$, where $W$ is the power from the relay. The terms
   with $x^2$ cancel, so $n$ is affine in $x$.
3. The ratio of signal and noise is $`x(U+|g|^2n)/(D+In)`$. This has the form $x(u+vx)/(w+zx)$. For $vw\le zu$, it is the sum of $(v/z)x$ and a multiple of
   $x/(w+zx)$, so it is concave.
4. Here, $vw\le zu$ means $|g|^2D\le IU$. The difference is $`|aI-g\bar m|^2`$, so it is never negative. The same inequality shows that the relay helps,
   and that the estimate is not better than the signal itself.
5. Then the existence theorem from [2K](2K.md) and [2AK](2AK.md) for concave games applies.

**Differences from the source.**

- The book has two users. Here, there are finitely many.
- In the book, $U$ is replaced by $|g|^2B+|a|^2I$ in the ratio, but not in the noise. We think that this is an error, see the
  [errata](LT11-errata.md#relays-that-send-estimates). A number $\kappa\in[0,1]$ covers both versions.
- We multiply the numerator and the denominator by $W$. So the case $W=0$ is allowed. Then the relay sends nothing, and the rate is the one without a relay.
- We use the natural logarithm.
