# 2AO implementation notes · Players who sometimes make mistakes

Follow `[LT11]`, §5.4 (pages 138–143). There, a player chooses an action with a probability proportional to $e^{u/\eta}$, where $u$ is its payoff
(5.14). For equilibria of such players, see [2AP](2AP.md).

1. A law $m$ draws one player in each step. Each player has a positive probability. In Proposition 151 of the book, all players have the same
   probability.
2. **The flows cancel each other.** Let the step from $\sigma$ to $\tau$ change only player $i$. The two weights
   $`e^{\Phi(\sigma)/\eta}e^{u_i(\tau)/\eta}`$ and $`e^{\Phi(\tau)/\eta}e^{u_i(\sigma)/\eta}`$ are equal, since
   $`\Phi(\tau)-\Phi(\sigma)=u_i(\tau)-u_i(\sigma)`$. The sums in the denominators are also equal. So the Gibbs law, with probabilities proportional
   to $e^{\Phi/\eta}$, is stationary. This holds for each law $m$.
3. **Convergence.** In [MixingChain.lean](../GameTheoryLib/MathlibExtras/MixingChain.lean), some power $P^n$ of the transition matrix has only
   positive entries. Let $\varepsilon$ be the smallest one, and let $S$ be the number of states. Then $n$ steps make the distance of two laws smaller
   by the factor $1-S\varepsilon$. Lemma 6 of the book states the convergence without a proof.
4. **Little noise.** In [GibbsLaw.lean](../GameTheoryLib/MathlibExtras/GibbsLaw.lean), divide all weights by $e^{\max\Phi/\eta}$. For $\eta\to0$, the
   weights tend to one at the maximizers and to zero at all other points.
5. In [HuntTogether.lean](../GameTheoryLib/Examples/NormalForm/HuntTogether.lean), the potential is $v$ if all hunt the stag, and $nh$ if all hunt
   hares. It is smaller than $nh$ at all other profiles.

Proposition 151 of the book has the same idea for players with the same action set. It only counts how many players choose each action. So the number
of profiles with these counts is a factor of the stationary law. Here we keep track of all players, and their action sets can differ.

The logit choice in the population games of [9I](9.md#9i-the-logit-rule) is now a special case of the same Gibbs law.

Not covered: Proposition 152 on the time until the play is close to an equilibrium, and all players who change at the same time.
