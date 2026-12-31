# 2AP implementation notes · Logit equilibria

Follow `[LT11]`, §1.5.4.4 (page 32) and §5.4.1 (pages 138–139). Definitions 35 and 150 are the logit equilibrium: each player uses the probabilities (5.14) for the expected
payoffs against the mixed strategies of the others. The noise can depend on the player. The book gives no proofs here. The proofs are our own.

1. **Existence.** The logit choices for all players are a continuous map on the product of the simplices. Use Brouwer's theorem, as in
   [9I](9.md#9i-the-logit-rule).
2. **Almost a Nash equilibrium.** The bound $\eta\log n$ is the same as in 9I. The proof is now in
   [GibbsLaw.lean](../GameTheoryLib/MathlibExtras/GibbsLaw.lean), and both phases use it. The book says on page 32 that a logit equilibrium is a
   special $\epsilon$-Nash equilibrium, but it gives no value for this $\epsilon$.
3. **Entropy** (Lemma 5). For a law $p$, the average of $u$ plus $\eta$ times the entropy is $\eta\log Z$ minus $\eta$ times the relative entropy of
   $p$ with respect to the Gibbs law. Here $Z$ is the sum of the weights. So the Gibbs law is the only maximizer.
4. **Potential games.** Add the entropies of all players to the potential. A maximizer is a logit equilibrium, by item 3 for each player alone.
5. **Zero-sum games.** Let $\mu$ and $\nu$ be two logit equilibria. For player $i$, let $D_i$ be the sum over the own actions $a$ of
   $`(\mu_i(a)-\nu_i(a))(U_i(a,\mu)-U_i(a,\nu))`$. By item 3, $D_i\ge0$, and $D_i=0$ only if $\mu_i=\nu_i$. In a zero-sum game, $D_1+D_2=0$.
6. **Example.** In [UnevenPennies.lean](../GameTheoryLib/Examples/NormalForm/UnevenPennies.lean), suppose that the row player does not show heads more
   often than tails. Then the column player shows heads at least as often as tails. So heads is better for the row player, a contradiction.

Not covered: the text says that the logit equilibrium is the limit of the learning procedure if the procedure converges. The book has no exact statement.
See [2AO](2AO.md) for the convergence in potential games, where the players are correlated in the limit.
