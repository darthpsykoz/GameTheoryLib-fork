# 5AQ implementation notes · Buyers who compare prices

[`McRo94`](../REFERENCES.md), pages 913–914, describes the model of Burdett and Judd (1983) in words and refers to their paper for the proofs. We do not have the paper, so the proofs here are our own. For
buyers who see one price after the other, see [5AP](5AP.md).

All sellers have the cost $c$, and each buyer pays at most $v$. The share $q$ of the buyers sees one price, and the others see two. Let $S(p)$ be the share of the sellers with a price above $p$.

## The sellers

1. **No atoms.** Let $q<1$ and let the sellers earn something. If a price has a positive probability, then a slightly lower price wins against all these sellers and earns more.
2. **The highest prices.** So a price close to the top only sells to the buyers who see one price. This gives the profit $q(v-c)$, and all sellers earn it.
3. **The share $S(p)$.** The profit at $p$ is $(p-c)(q+2(1-q)S(p))$. It is at most $q(v-c)$, with equality for almost all prices of the sellers. The bound for $S(p)$ falls in $p$. If $S(p)$ were below the
   bound and below one, then the same would be true for prices just below $p$, with the same gap. But almost all prices of the sellers have equality.
4. **Existence.** Sort the sellers by their prices. The seller at the rank $u\in[0,1]$ asks $c+q(v-c)/(q+2(1-q)u)$. For the uniform law of $u$, step 3 holds with equality.
5. **Extreme cases.** For $q=1$, all sellers ask $v$. For $q=0$, steps 1 and 2 show that nobody earns anything, so nobody asks more than $c$. Here we suppose that no price is below $c$.

## The buyers

1. A buyer pays $k$ for each price after the first one. The gain from one more price is the mean of $\max(L-x,0)$, where $L$ is the lowest price up to now, and $x$ is a new price. Since $L$ falls, the gains
   fall. So a buyer who is indifferent between one and two prices does not want three.
2. For the equilibrium prices, let $a=2(1-q)/q$. The gain from the second price is $(v-c)g(a)$ with $`g(a)=((a+2)\ln(1+a)-2a)/a^2`$. This is a double integral over the ranks.
3. We have $g(a)\le a$ and $`g(t^2-1)\le2/(t-1)`$. So the gain is small if almost all buyers see one price, and also if almost all see two. In between, $g(3)=(10\ln2-6)/9>1/10$. For
   $0<k\le(v-c)/10$, the intermediate value theorem gives one solution of $(v-c)g(a)=k$ on each side of $a=3$.

The bound $1/10$ is not the best one.

Not covered: that there are at most two such equilibria, equilibria where buyers see more than two prices (the source shows in words that there are none), and which equilibrium is stable.
