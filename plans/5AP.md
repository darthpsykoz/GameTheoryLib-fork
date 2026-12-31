# 5AP implementation notes · Search

[`McRo94`](../REFERENCES.md) is a survey chapter on search. We use §§1–3. The source gives short arguments and refers to papers for the details. The proofs here are our own.

## The best stopping rule

Each offer costs $k$ and comes one period later. The discount factor is $\delta\le1$. Let $`g(x)=E[\max(y-x,0)]`$ be the expected gain from one more offer if the searcher can keep $x$. The reservation
value satisfies $x=\delta(x+g(x))-k$.

1. **It exists and is unique** if $\delta<1$ or $k>0$. The function $g$ is continuous, falls strictly until it is zero, and goes to zero. The function $x+g(x)$ rises, but not faster than $x$. Use the
   intermediate value theorem.
2. **A stopping rule** is a stopping time for a filtration. The offers are independent of the past. The filtration can contain more than the offers, so the searcher can also toss a coin.
3. **Write the payoff with the mean gains.** Let the searcher stop with offer $n$ and get the value $z$. The equation for $x$ gives the payoff
   $`x+\delta^{n+1}(z-x)-\sum_{i\le n}\delta^{i+1}g(x)`$.
4. **Compare the gains.** The searcher decides to pay for offer $i$ before it is known. So the sum of $`\delta^{i+1}\max(X_i-x,0)`$ over all paid offers has the same mean as the sum of
   $`\delta^{i+1}g(x)`$. Each value $`z\le\max_{i\le n}X_i`$ satisfies $`\delta^{n+1}(z-x)\le\sum_{i\le n}\delta^{i+1}\max(X_i-x,0)`$. So the expected payoff is at most $x$, also with recall.
5. **The reservation rule** has equality in step 4, because all offers before the last one are below $x$.

This needs no dynamic programming. The source assumes a finite second moment. We only need a finite mean, but for $\delta=1$ we only compare rules with a finite expected number of offers. All other rules
have infinite expected costs.

**The discount factor.** The source says that a more patient searcher is pickier. This needs $x+k\ge0$. If all offers are bad, then a more patient searcher values the later costs more. See
`GameTheoryLib/Examples/Information/PickySearcher.lean` and the [errata](HGT-errata.md#patient-searchers).

## Prices

The buyers use the reservation rule for the utilities at the prices of the sellers, with $\delta=1$ and $k>0$.

1. **Equal sellers.** Since $g(x)=k>0$, some sellers offer strictly more utility than $x$. If the price of such a seller is below the monopoly price, then a slightly higher price is also accepted, and
   it earns more. If it is above the monopoly price, then buyers also accept the monopoly price, and it earns more. So the monopoly price is accepted, and all sellers ask it.
2. **Different sellers.** First let all sellers ask their monopoly prices, and let $`p_s`$ be the highest price that buyers accept. Now cut all higher prices to $`p_s`$. The utilities below $x$ become
   $x$, so the gains do not change, and $x$ is still the reservation value. The source does this for a demand with constant elasticity. We only need that the profit rises up to the monopoly price.
3. **The prices are different** if the monopoly prices are different: some sellers have a monopoly price below $`p_s`$, and these prices do not change.

For buyers who see several prices at once, see [5AQ](5AQ.md).

For sellers who advertise their prices, see [5AR](5AR.md).

Not covered: search with a chosen intensity, and the decision of buyers to start the search.
