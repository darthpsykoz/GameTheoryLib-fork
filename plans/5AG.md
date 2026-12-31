# 5AG implementation notes · Learning from the own payoffs

Follow `[LT11]` §§6.4.1–6.4.2 (pages 160–163). The book gives Propositions 165 and 166 without proofs. They are due to Izquierdo, Izquierdo, Gotts and
Polhill (2007). This paper was not read. The proofs here are our own.

1. In [Reinforcement.lean](../GameTheoryLib/Repeated/Learning/Reinforcement.lean), a rule has two parts. After the profile $a$, the player $i$ moves
   towards the action $`\tau_i(a)`$, and $`\rho_i(a)\in(0,1)`$ says how far. Cross learning (6.10) has $\tau(a)=a$, and $\rho$ is the payoff. For (6.8) and (6.9),
   $`\tau_i(a)`$ is the other action if the player is disappointed, and $`\rho_i(a)=\lambda_i|s_i|`$ (`weights_revise_goal`).
2. The strategies after $t$ rounds have a finite law. So no measure theory is necessary.
3. **Distance.** A profile with $\tau(a)=a$ reinforces itself. Let $`g_a(x)=\sum_i\sqrt{1-x_i(a_i)}`$. If $a$ is played, then $g_a$ shrinks by a fixed factor
   $\kappa<1$. The probability of another profile is at most $`g_a^2`$. So for small $g_a$, the average of $\min(g_a/\eta,1)$ shrinks by the factor
   $(1+\kappa)/2$. The square root is necessary: without it, both changes would have the same order.
4. **From far away.** Each player has an action with a probability of at least one over the number of actions. From the profile of these actions, there is a
   path to a profile that reinforces itself. In each step, the players keep the last action or take the reinforced one, and both have a positive probability
   after the change. Then they play the last profile many times. So the smallest distance goes down with a positive probability in a fixed time.
5. Both parts together give a factor below one for a fixed number of rounds. With Markov's inequality, this gives the bound $`Cq^t/\sqrt\delta`$.
6. **Each profile is possible.** The average of $\min(g_a/\eta,1)$ does not grow. It gets smaller than one after some rounds. Close to another profile, it is one.
7. **Low levels.** Each player has an action that always satisfies. A disappointed player changes to this action and then stays. This works for any number
   of players, and the book has two.
8. **High levels.** Let $s$ satisfy both players. If only one player leaves $s$, then the other one is disappointed. The rest is a list of cases.

**Differences from the source.** The book says that the strategies converge with probability one. We prove that the probability to be away from the
profiles goes to zero exponentially. The book uses the maxmin level in pure strategies (§1.5.4.12), and so do we. For cross learning, see the
[errata](LT11-errata.md#cross-learning).

Not covered: ergodicity without a profile that satisfies both players (Proposition 166(b)), and the stability for the differential equation (Proposition
166(c) and (d)). In the example, a profile that satisfies both players is not an equilibrium.
