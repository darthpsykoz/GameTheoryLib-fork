# 5AS implementation notes · Bargaining in a market

[`McRo94`](../REFERENCES.md), page 920, describes the model of Rubinstein and Wolinsky (1985) in words and states the limit. We do not have the paper, so the equations and the proofs here are our own. For two players
without other partners, see `GameTheoryLib/Dynamic/AlternatingOffers.lean`.

## The model

A seller and a buyer share one unit. In each period, one of them makes an offer, each with the probability $1/2$. After a rejection, type $i$ meets a new partner with the probability $m_i$ in the next period and then drops
the old one. So type $i$ is alone in the next period with the probability $`(1-m_i)m_j`$. The number $w_i$ is the payoff with a partner, $u_i$ the payoff without one, and $c_i$ the payoff after a rejection.

All agents of one type use the same plan in all periods. The definition of an equilibrium says that no agent gains by another decision in one period. Plans that depend on the past are not covered.

## The proof

1. We have $`c_i=\kappa_iw_i`$ with $`0\le\kappa_i<1`$, and no $w_i$ is negative.
2. In each period, the two get one unit together, or $`c_1+c_2`$ after a rejection. If $`c_1+c_2\ge1`$, then $`w_1+w_2\le c_1+c_2`$. This contradicts step 1.
3. So an offer slightly above $`c_j`$ is accepted and is better than a rejection. Hence the best offer is exactly $`c_j`$, and it is accepted. We do not assume that agents accept if they are indifferent. This is a result.
4. We get $`w_1+w_2=1`$ and $`w_1-c_1=w_2-c_2`$. A calculation gives $`w_i-c_i=w_iK/(1-(1-m_i)\delta)`$ with the same $K$ for both types. So the shares are proportional to $`1-(1-m_i)\delta`$.

For $\delta\to1$, the shares are proportional to $m_i$. If $k$ agents of each type meet a partner in each period, then $`m_i=k/n_i`$. So the share of a type is proportional to the number of agents of the other type. The
source writes that the surplus is divided in the ratio $`N_1:N_2`$ and does not say which side gets which part.

Not covered: agents who choose how much they search, pairs with different gains (Wolinsky 1987), and markets in which the numbers of agents change.
