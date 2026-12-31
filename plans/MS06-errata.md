# MS06 · Errata and proof notes

These are GameTheoryLib's working notes from the Lean formalizations ([10B1](10B1.md), [10B2](10B2.md), [10C](10C.md), [10D](10D.md),
[10E1](10E1.md), [10E2](10E2.md)) of Mailath and Samuelson, *Repeated Games and Reputations: Long-Run Relationships* (Oxford
University Press, 2006). “Proved” refers to the Lean statement or counterexample. Numbers and pages follow the printed book. Only the
sections that the plans cite were read.

The folk theorems that the library uses stand.

| Finding | Book | Status |
|---|---|---|
| [Payoffs with a product structure](#payoffs-with-a-product-structure) | Remark 14.1.1, p. 446 | True for two players, false for three, counterexample proved; already corrected by the authors |

## Payoffs with a product structure

The remark is about equilibria in which no player has to know the private states of the others. It says that the set $V$ of continuation
payoffs is the product of its projections $V_i$, because the payoff of each player does not depend on the own state (Lemma 14.1.1).

For two players this is right: the payoff of each player depends only on the state of the other one, so the two payoffs can be chosen
independently (`IsBeliefFree.range_payoff_eq` in [Factorization.lean](../GameTheoryLib/Repeated/PrivateMonitoring/Factorization.lean)).

For three players it is false. Let the action of Player 1 alone decide the payoffs of Players 2 and 3: both get $1$ or both get $-1$.
Each player gets a private fair bit in each round and plays it in the next round. No player can change the own payoff, so this is an
equilibrium for all beliefs. All states are possible. But Players 2 and 3 always have the same continuation payoff, so $V$ is not a
product. This is proved in [PrivatePayoffRange.lean](../GameTheoryLib/Examples/Repeated/PrivatePayoffRange.lean) (`isBeliefFree`,
`reachable` and `range_ne_product`).

**Known.** The authors already correct this. Their [list of corrections](https://web.sas.upenn.edu/gmailath/book) restricts the remark to two players.

**Repair.** State the remark for two players. The characterization in §14.2 is for two players.

## Author follow-up

No correspondence is recorded.
