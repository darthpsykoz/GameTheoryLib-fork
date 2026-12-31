# 2AV implementation notes · Correlated equilibria of concave games

`[LT11]`, page 220, reports a result of Neyman (1997): a game with a strictly concave potential has only one correlated equilibrium. We have not compared the paper. The proofs here are our own,
and they also work with the condition of `[Ros65]`. The Lean file is [CorrelatedConcave.lean](../GameTheoryLib/NormalForm/CorrelatedConcave.lean).

1. **Small steps.** Let $\mu$ be a correlated equilibrium. Player $i$ can answer the recommendation $x_i$ with $x_i+t(y_i-x_i)$, where $y_i$ can depend on $x_i$. The average gain is not
   positive for each $t\in[0,1]$. So the average slope at $t=0$ is also not positive (`IsOwnSlope.iConvexComb_nonpos`). This only needs slopes along lines. In 2AW, this is important,
   because the average rate need not have a derivative at the boundary.
2. **Rosen's condition.** Let $z$ be an equilibrium. Take $y_i=z_i$, and add the slopes at $z$ towards $x_i$, which are also not positive. Rosen's condition says that the sum
   is positive for $x\ne z$. So $\mu$ only recommends $z$ (`IsOwnSlope.gap_eq_zero`).
3. **Without strictness,** use a fixed profile $y$. Then the average of $\langle F(x),y-x\rangle$ is not negative, where $F$ is the negative weighted gradient. Since $F$ is monotone, we can
   replace $F(x)$ by $F(y)$. Now the expression is linear in $x$, so the mean of $\mu$ satisfies it. By Minty's lemma, the mean is an equilibrium.
4. **A concave potential.** The sum of the slopes towards $y$ is at least $P(y)-P(x)$. So the average of $P(x)$ is at least $P(y)$ for each $y$.

Step 1 depends on the recommendation. So the result is not about coarse correlated equilibria.

Not covered: laws without a finite support, since the library defines correlated equilibria for laws with a finite support, and correlated equilibria that are only approximate.
